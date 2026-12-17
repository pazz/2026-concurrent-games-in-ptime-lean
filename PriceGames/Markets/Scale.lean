import PriceGames.Markets.Boxes
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
**Scale search.** The labels at intermediate radii need not be monotone.
The digit bound is existential. The algorithm does not need the locations.
-/

noncomputable section
open Finset
namespace PriceGames.Scale

open Market

/-- Return the upper end of the last interval. True denotes a far test. -/
def bisect (far : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, u => u
  | k+1, l, u =>
    let m := (l+u)/2
    if far m then bisect far k m u else bisect far k l m

theorem bisect_ok (far : ℕ → Bool) (k l u : ℕ)
    (h : l < u) (hs : u - l ≤ 2^k) (hl : far l = true) (hu : far u = false) :
    let r := bisect far k l u
    l < r ∧ r ≤ u ∧ far (r-1) = true ∧ far r = false := by
  induction k generalizing l u with
  | zero =>
    simp only [pow_zero] at hs
    have eq : u-1 = l := by omega
    simp only [bisect, eq, hl, hu, h, le_refl, and_self]
  | succ k ih =>
    rw [pow_succ] at hs
    simp only [bisect]
    split
    · rename_i hm
      obtain ⟨a,b,c,d⟩ := ih ((l+u)/2) u (by omega) (by omega) hm hu
      exact ⟨lt_of_le_of_lt (by omega) a,b,c,d⟩
    · rename_i hm
      have he : far ((l+u)/2) = false := by simpa using hm
      have hh : l < (l+u)/2 := by
        by_contra! h'
        have heq : (l+u)/2 = l := by omega
        rw [heq,hl] at he
        contradiction
      obtain ⟨a,b,c,d⟩ := ih l ((l+u)/2) hh (by omega) hl he
      exact ⟨a, le_trans b (by omega), c,d⟩

variable {I D : Type*}

/-- Only this implication is needed from a boxed price query. -/
def Accurate (p z q : I → ℝ) (R a : ℝ) : Prop :=
  Box z R p ∨ Box z (R/2) q → Box p (a/16) q

theorem near {p z q : I → ℝ} {R a : ℝ}
    (h : Accurate p z q R a) (ha : a ≤ R) (hc : Box z (R/2) q) :
    Box z (9*R/16) p := by
  intro i
  have hi := h (Or.inr hc) i
  rw [abs_sub_comm] at hi
  linarith [hc i, abs_sub_le (p i) (q i) (z i)]

theorem far {p z q : I → ℝ} {R a : ℝ}
    (h : Accurate p z q R a) (hr : 0 < R) (ha : a ≤ R) (hc : ¬Box z (R/2) q) :
    ∃ i, 7*R/16 < |p i - z i| := by
  by_contra! h'
  have hi : Box z R p := fun i => by linarith [h' i]
  apply hc
  intro i
  linarith [h (Or.inl hi) i, h' i, abs_sub_le (q i) (p i) (z i)]

def Grid (q x : ℝ) : Prop := ∃ k : ℤ, x = k*q

theorem grid_zero (q : ℝ) : Grid q 0 := ⟨0, by simp⟩

theorem grid_sub {q x y : ℝ} (hx : Grid q x) (hy : Grid q y) : Grid q (x-y) := by
  obtain ⟨i, rfl⟩ := hx
  obtain ⟨j, rfl⟩ := hy
  exact ⟨i-j, by push_cast; ring⟩

theorem grid_sep {q x : ℝ} (hq : 0 < q) (hx : Grid q x) (ha : |x| < q) : x = 0 := by
  obtain ⟨i,rfl⟩ := hx
  by_cases hi : i = 0
  · simp [hi]
  have h1 : (1 : ℝ) ≤ |(i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  rw [abs_mul, abs_of_pos hq] at ha
  nlinarith

theorem exact_centers {z p : I → ℝ} (hg : ∀ i, Grid 1 (p i)) (hz : ∀ i, Grid 1 (z i))
    (hb : Box z (9/16) p) : z = p := by
  funext i
  exact (sub_eq_zero.mp (grid_sep one_pos (grid_sub (hg i) (hz i)) (by linarith [hb i]))).symm

def nearest (q x : ℝ) := (⌊x/q + 1/2⌋ : ℝ)*q

theorem nearest_spec {q : ℝ} (hq : 0 < q) (x : ℝ) :
    Grid q (nearest q x) ∧ |nearest q x - x| ≤ q/2 := by
  refine ⟨⟨_, rfl⟩, ?_⟩
  unfold nearest
  have h1 := mul_le_mul_of_nonneg_right (Int.floor_le (x/q+1/2)) hq.le
  have h2 := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (x/q+1/2)) hq
  rw [add_mul (x/q), div_mul_cancel₀ x hq.ne'] at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- One update preserves the grid invariant. -/
theorem update {p z y : I → ℝ} {R a q : ℝ}
    (h : Accurate p z y R a) (hb : Box z R p) (ha : a ≤ q) (hq : 0 < q) :
    (∀ i, Grid q (nearest q (y i))) ∧ Box (fun i => nearest q (y i)) (9*q/16) p := by
  refine ⟨fun i => (nearest_spec hq _).1, ?_⟩
  intro i
  rw [abs_sub_comm]
  linarith [(nearest_spec hq (y i)).2, h (Or.inl hb) i,
    abs_sub_le (nearest q (y i)) (y i) (p i)]

variable [Fintype D]

/-- For a dyadic grid, every larger signed binary term lies on the grid. -/
theorem power_grid {a j : ℕ} (hj : a ≤ j) :
    Grid (2^a) (2^j) ∧ Grid (2^a) (-(2^j)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨⟨(2:ℤ)^k, ?_⟩, ⟨-((2:ℤ)^k), ?_⟩⟩ <;> push_cast <;> rw [pow_add] <;> ring

/-- A step with old grid q and new grid a must pass a genuine nonzero digit.
The distance lower bound comes from the failed test at R/2. -/
theorem charge (x : D → ℝ) {z q R a : ℝ} (hq : 0 < q) (hr : R ≤ q)
    (ha : 0 < a) (hs : Fintype.card D * a ≤ R/16)
    (hz : Grid q z) (hx : ∀ d, q ≤ |x d| → Grid q (x d))
    (hlo : 7*R/32 < |(∑ d, x d) - z|) (hhi : |(∑ d, x d) - z| ≤ 9*q/16) :
    ∃ d, a ≤ |x d| ∧ |x d| < q := by
  classical
  by_contra! bad
  let y := fun d => if q ≤ |x d| then x d else 0
  have hy : ∀ d, Grid q (y d) := by
    intro d
    unfold y
    split
    · exact hx _ (by assumption)
    · exact grid_zero _
  have hsum : Grid q (∑ d, y d) := by
    unfold Grid at *
    choose k hk using hy
    refine ⟨∑ d, k d, ?_⟩
    rw [Int.cast_sum, sum_mul]
    exact sum_congr rfl (fun d _ => hk d)
  have ht : |(∑ d, x d) - ∑ d, y d| ≤ R/16 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ hs
    have he : ∑ _ : D, a = Fintype.card D * a := by simp
    rw [← he]
    apply sum_le_sum
    intro d _
    unfold y
    split
    · simpa using ha.le
    · rename_i hneg
      rw [sub_zero]
      exact (lt_of_not_ge fun he => hneg (bad d he)).le
  have h0 := grid_sep hq (grid_sub hsum hz) (by
    rw [abs_sub_comm] at ht
    linarith [abs_sub_le (∑ d, y d) (∑ d, x d) z])
  have h1 := sub_eq_zero.mp h0
  rw [h1] at ht
  have hR : 0 ≤ R := by
    have hm : 0 ≤ (Fintype.card D : ℝ)*a := by positivity
    linarith
  linarith

/-- Disjoint scale intervals can be charged at most once per term per coordinate. -/
theorem refinement_bound [Fintype I] {k : ℕ} (x : I → D → ℝ)
    (lo hi : Fin k → ℝ) (sep : ∀ a b, a < b → hi b ≤ lo a)
    (hit : ∀ a, ∃ i d, lo a ≤ |x i d| ∧ |x i d| < hi a) :
    k ≤ Fintype.card I * Fintype.card D := by
  choose i d h using hit
  let f (a : Fin k) := (i a, d a)
  have aux (a b : Fin k) (hlt : a < b) (he : f a = f b) : False := by
    have h1 := (h a).1
    have h2 := (h b).2
    have e1 : i a = i b := congrArg Prod.fst he
    have e2 : d a = d b := congrArg Prod.snd he
    rw [e1,e2] at h1
    linarith [sep a b hlt]
  have hf : Function.Injective f := by
    intro a b he
    rcases lt_trichotomy a b with hlt|eq|hgt
    · exact (aux _ _ hlt he).elim
    · exact eq
    · exact (aux _ _ hgt he.symm).elim
  simpa only [Fintype.card_fin, Fintype.card_prod] using Fintype.card_le_of_injective f hf

end PriceGames.Scale
