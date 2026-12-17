import PriceGames.Markets.Search
import PriceGames.Counting.SparseWords.Sparse
import Mathlib.Algebra.BigOperators.Fin

/-! Concrete parameters and a complete reduction of exact price discovery
to the bounded, rounded, ordinary LPs. -/
noncomputable section
namespace PriceGames
open Finset

def width (m : ℕ) := m.log2 + 1

theorem width_pos (m : ℕ) : 0 < width m := Nat.succ_pos _

theorem lt_width (m : ℕ) : m < 2^(width m) := by
  by_cases h : m = 0
  · subst m; positivity
  · exact (Nat.log2_lt h).mp (Nat.lt_succ_self _)

theorem upper_width (m : ℕ) : 2^width m ≤ 2*(m+1) := by
  by_cases h : m = 0
  · subst m; simp [width,Nat.log2_zero]
  · rw [width,pow_succ]
    have := Nat.log2_self_le h
    omega

namespace Scale
open Market

variable {I E O : Type*} {B J : ℕ}

theorem sparse_array {x : ℝ} (hx : Sparse J B x) :
    ∃ y : Fin B → ℝ, x = ∑ j, y j ∧ ∀ j, Digit J (y j) := by
  obtain ⟨l,rfl,rfl,hd⟩ := hx
  exact ⟨l.get,by rw [← List.sum_ofFn,List.ofFn_get],fun i => hd _ (List.get_mem _ _)⟩

theorem digit_grid {x : ℝ} (hd : Digit J x) {k : ℕ} (h : rad k ≤ |x|) :
    Grid (rad k) x := by
  rcases hd with rfl|⟨j,_,hj⟩
  · exact grid_zero _
  rw [hj] at h
  have hk : k ≤ j := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp h
  rcases (abs_eq (by positivity : 0 ≤ (2:ℝ)^j)).mp hj with rfl|rfl
  · exact (power_grid hk).1
  · exact (power_grid hk).2

theorem digit_unit {x : ℝ} (hd : Digit J x) : Grid 1 x ∧ |x| ≤ rad J := by
  rcases hd with rfl|⟨j,hle,hj⟩
  · exact ⟨grid_zero _, by simpa using (rad_pos J).le⟩
  · have hu := digit_grid (J:=J) (x:=x) (.inr ⟨j,hle,hj⟩) (k:=0)
      (by rw [hj]; exact rad_mono (Nat.zero_le _))
    rw [hj]
    exact ⟨by simpa using hu,rad_mono hle⟩

theorem expansion {p : I → ℝ} (h : ∀ i, Sparse J B (p i)) :
    (∃ x : I → Fin B → ℝ, Expansion p x) ∧ (∀ i, |p i| ≤ B * rad J) := by
  choose x hx hd using fun i => sparse_array (h i)
  constructor
  · refine ⟨x,hx,fun i j _ => digit_grid (hd i j),?_⟩
    intro i
    choose k he using fun j => (digit_unit (hd i j)).1
    refine ⟨∑ j, k j,?_⟩
    rw [hx,Int.cast_sum,sum_mul]
    exact sum_congr rfl fun j _ => he j
  · intro i
    rw [hx]
    apply (abs_sum_le_sum_abs _ _).trans
    have hu := sum_le_sum (s:=univ) (fun j _ => (digit_unit (hd i j)).2)
    simpa using hu

def pad (B : ℕ) := width (16*B)

theorem pad_bound (B : ℕ) : 16 * (B:ℝ) ≤ rad (pad B) := by
  unfold rad pad
  exact_mod_cast (lt_width (16*B)).le

/-- The single LP grid, in units of the input prices. -/
def mesh (n B j : ℕ) : ℝ := rad (j - pad B) / (64 * (n + 1 : ℝ))

/-- The integer half-width of the scaled local LP. -/
def rangeSize (n B j : ℕ) := 64 * (n+1) * 2^(min j (pad B))

theorem mesh_pos (n B j : ℕ) : 0 < mesh n B j := by unfold mesh rad; positivity

theorem mesh_bound (n B j : ℕ) : 2*mesh n B j ≤ rad j := by
  unfold mesh
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  have h := rad_mono (Nat.sub_le j (pad B))
  linarith only [h,rad_pos j,mul_nonneg (rad_pos j).le (Nat.cast_nonneg (α:=ℝ) n)]

theorem mesh_error (n B j : ℕ) : n * (4 * mesh n B j) ≤ rad (j-pad B)/16 := by
  unfold mesh
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [rad_pos (j-pad B)]

theorem range_eq (n B j : ℕ) : (rangeSize n B j : ℝ) * mesh n B j = rad j := by
  unfold rangeSize mesh rad
  push_cast
  have h : (2:ℝ) ^ min j (pad B) * 2 ^ (j-pad B) = 2^j := by
    rw [← pow_add,show min j (pad B)+(j-pad B)=j by omega]
  field_simp
  rw [mul_assoc,h,mul_comm]

theorem range_bound (n B j : ℕ) : rangeSize n B j ≤ 128 * (n+1) * (16*B+1) := by
  have h : 2^min j (pad B) ≤ 2*(16*B+1) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ (pad B))).trans (upper_width _)
  unfold rangeSize
  exact (Nat.mul_le_mul_left _ h).trans_eq (by ring)

variable [Fintype I] [LinearOrder I] [Fintype E] [Fintype O] [Nonempty O]

def solve (A : Probe I) (J B : ℕ) := recover A (pad B) (width (J+pad B))
    (Fintype.card I * B + 1) 0 (J+pad B)

theorem solve_exact {slots : E → O → Slot I} {w : E → ℝ} {b : E → O → ℝ}
    {A : Probe I} {p : I → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hp : LexMin (fun _ => True) (cost slots w b) p)
    (hs : ∀ i, Sparse J B (p i))
    (lp : ∀ z j, LexMin (Box z (rad j))
      (localCost slots w b z (rad j) (mesh (Fintype.card I) B j)) (A z j)) :
    solve A J B = p := by
  obtain ⟨⟨x,hx⟩,hsize⟩ := expansion hs
  have he := recover_from_LPs hw hp hx (pad:=pad B) (by simpa using pad_bound B)
    (lt_width (J+pad B)).le (A:=A) (hstart:=by
      intro i
      have h := mul_le_mul_of_nonneg_right (pad_bound B) (rad_pos J).le
      rw [show rad (J+pad B) = rad J * rad (pad B) by unfold rad; rw [pow_add]]
      linarith only [h,hsize i,abs_nonneg (p i)]) _
    (mesh_pos _ B) (mesh_bound _ B) (mesh_error _ B) lp
  simpa [solve] using he

end Scale
end PriceGames
