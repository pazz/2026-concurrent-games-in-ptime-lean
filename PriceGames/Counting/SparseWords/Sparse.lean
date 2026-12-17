import PriceGames.Foundations.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.LinearCombination

/-!
A sparse code uses at most K signed powers, with zero padding. Repetitions
are permitted. The order of the terms has no significance.
-/

noncomputable section
namespace PriceGames

def Digit (J : ℕ) (x : ℝ) : Prop :=
  x = 0 ∨ ∃ j : ℕ, j ≤ J ∧ |x| = 2^j

def Sparse (J K : ℕ) (x : ℝ) : Prop :=
  ∃ l : List ℝ, l.length = K ∧ l.sum = x ∧ ∀ a ∈ l, Digit J a

namespace Sparse
variable {J J' K K' : ℕ} {x y : ℝ}

theorem zero (J K : ℕ) : Sparse J K 0 := by
  refine ⟨List.replicate K 0, by simp, by simp, ?_⟩
  intro a ha
  exact Or.inl (List.mem_replicate.mp ha).2

theorem singleton (h : Digit J x) : Sparse J 1 x :=
  ⟨[x], by simp, by simp, by simpa⟩

theorem power {j : ℕ} (h : j ≤ J) : Sparse J 1 (2^j) :=
  singleton (.inr ⟨j,h,abs_of_nonneg (by positivity)⟩)

theorem add (hx : Sparse J K x) (hy : Sparse J K' y) : Sparse J (K+K') (x+y) := by
  obtain ⟨a,ha,rfl,hda⟩ := hx
  obtain ⟨b,hb,rfl,hdb⟩ := hy
  refine ⟨a++b, by simp [ha,hb], List.sum_append, ?_⟩
  intro i hi
  exact (List.mem_append.mp hi).elim (hda i) (hdb i)

theorem enlarge (hx : Sparse J K x) (hj : J ≤ J') (hk : K ≤ K') : Sparse J' K' x := by
  obtain ⟨l,hl,hx,hd⟩ := hx
  have h : Sparse J' K x := by
    refine ⟨l,hl,hx,?_⟩
    intro a ha
    rcases hd a ha with h0|⟨i,hi,e⟩
    · exact .inl h0
    · exact .inr ⟨i,hi.trans hj,e⟩
  simpa only [Nat.add_sub_of_le hk,add_zero] using h.add (zero J' (K'-K))

theorem extend (hx : Sparse J K x) (hk : K ≤ K') : Sparse J K' x := hx.enlarge le_rfl hk

theorem scale (hx : Sparse J K x) {r : ℝ} (h : ∀ a, Digit J a → Digit J' (r*a)) :
    Sparse J' K (r*x) := by
  obtain ⟨l,hl,rfl,hd⟩ := hx
  refine ⟨l.map (fun a => r*a), by simp [hl], ?_, ?_⟩
  · simpa using List.sum_map_mul_left l id r
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact h b (hd b hb)

theorem neg (hx : Sparse J K x) : Sparse J K (-x) := by
  rw [← neg_one_mul x]
  apply hx.scale
  intro a h
  rcases h with rfl|⟨i,hi,he⟩
  · exact .inl (by simp)
  · exact .inr ⟨i,hi,by simpa⟩

theorem sub (hx : Sparse J K x) (hy : Sparse J K' y) : Sparse J (K+K') (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem twice (hx : Sparse J K x) : Sparse (J+1) K (2*x) := by
  apply hx.scale
  intro a h
  rcases h with rfl|⟨i,hi,he⟩
  · exact .inl (by simp)
  · exact .inr ⟨i+1,by omega,by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),he,pow_succ]; ring⟩

/-- A short mantissa shifted to a possibly enormous binary position. -/
theorem mantissa (j k v : ℕ) (h : v < 2^k) :
    Sparse (j+k) k ((v:ℝ)*2^j) := by
  induction k generalizing j v with
  | zero =>
    have e : v = 0 := by simpa using h
    rw [e, Nat.cast_zero, zero_mul]
    exact zero _ _
  | succ k ih =>
    have hmod : Sparse (j+(k+1)) 1 (((v%2:ℕ):ℝ)*2^j) := by
      rcases Nat.mod_two_eq_zero_or_one v with e|e
      · rw [e,Nat.cast_zero,zero_mul]; exact zero _ _
      · rw [e,Nat.cast_one,one_mul]; exact power (by omega)
    have hh := ih (j+1) (v/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rwa [pow_succ] at h))
    have h1 := hh.enlarge (J':=j+(k+1)) (by omega) le_rfl
    have vv : ((v%2:ℕ):ℝ)+2*((v/2:ℕ):ℝ) = v := by exact_mod_cast Nat.mod_add_div v 2
    rw [show (v:ℝ)*2^j = ((v/2:ℕ):ℝ)*2^(j+1) + ((v%2:ℕ):ℝ)*2^j by
      rw [pow_succ]; linear_combination - (2:ℝ)^j * vv]
    exact h1.add hmod

/-- Round a real amount down, keeping at most k leading bits beyond the grid.
No binary expansion of the amount is needed in a search algorithm. -/
theorem round {H k : ℕ} {g x : ℝ} (hg : 0 < g) (hH : g*2^H = 1)
    (hk : 2 ≤ (2:ℝ)^k) (h0 : 0 ≤ x) (hx : x < 2) :
    ∃ y : ℝ, Sparse (H+k) k (y/g) ∧ 0 ≤ y ∧ y ≤ x ∧ x-y ≤ (2*x)/(2^k) + g := by
  let P := fun j : ℕ => x < 2^k * (g*2^j)
  have he : ∃ j, P j := ⟨H, by unfold P; rw [hH,mul_one]; linarith⟩
  let j := Nat.find he
  have hj : j ≤ H := Nat.find_min' he (by unfold P; rw [hH,mul_one]; linarith)
  let u := g*2^j
  have hu : 0 < u := by unfold u; positivity
  have hp : x < (2:ℝ)^k * u := Nat.find_spec he
  let v := ⌊x/u⌋₊
  have hn : v < 2^k := by
    apply (Nat.floor_lt (div_nonneg h0 hu.le)).mpr
    push_cast
    exact (div_lt_iff₀ hu).mpr hp
  have hlo : (v:ℝ)*u ≤ x := (le_div_iff₀ hu).mp (Nat.floor_le (div_nonneg h0 hu.le))
  have hhi : x < ((v:ℝ)+1)*u := (div_lt_iff₀ hu).mp (Nat.lt_floor_add_one _)
  refine ⟨(v:ℝ)*u, ?_,by positivity,hlo,?_⟩
  · rw [show (v:ℝ)*u/g = (v:ℝ)*2^j by unfold u; field_simp; ring]
    exact (mantissa j k v hn).enlarge (by omega) le_rfl
  · have hsize : u ≤ 2*x/2^k + g := by
      by_cases h : j = 0
      · unfold u
        rw [h,pow_zero,mul_one]
        exact le_add_of_nonneg_left (by positivity)
      · have hprev : ¬ P (j-1) := Nat.find_min he (show j-1 < j by omega)
        unfold P at hprev
        have hu' : u = (g*2^(j-1))*2 := by
          unfold u
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ j)]
        apply le_add_of_le_of_nonneg _ hg.le
        rw [le_div_iff₀ (by positivity : 0 < (2:ℝ)^k),hu']
        linarith
    linarith

end Sparse
end PriceGames
