import PriceGames.ArbitraryActions.Columns.Margin

/-! Row normalisation. Rows of weight zero have all entries zero. -/
noncomputable section
namespace PriceGames.Sign
open Finset Ratios

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def factor (U : A → B → ℝ) (t : B → ℝ) (i : A) :=
  topVal fun j => |U i j| * t j

def scaled (U : A → B → ℝ) (t : B → ℝ) (i : A) (j : B) :=
  U i j * t j / factor U t i

def volume (U : A → B → ℝ) (x : A → ℝ) (j : B) :=
  ∑ i, x i * |U i j|

variable {U : A → B → ℝ} {t : B → ℝ} {x : A → ℝ} {y : B → ℝ} {j : B} {k : ℕ}

omit [Fintype A] [Nonempty A] in
theorem factor_pos (U : A → B → ℝ) (ht : ∀ j, 0 < t j) (i : A) :
    0 ≤ factor U t i := by
  obtain ⟨j,hj⟩ := topVal_at (fun j => |U i j| * t j)
  unfold factor
  rw [← hj]
  exact mul_nonneg (abs_nonneg _) (ht j).le

omit [Fintype A] [Nonempty A] in
theorem scaled_abs (U : A → B → ℝ) (ht : ∀ j, 0 < t j) (i : A) (j : B) :
    |scaled U t i j| = |U i j| * t j / factor U t i := by
  rw [scaled,abs_div,abs_mul,abs_of_pos (ht j),abs_of_nonneg (factor_pos U ht i)]

omit [Fintype A] [Nonempty A] in
theorem scaled_le (U : A → B → ℝ) (ht : ∀ j, 0 < t j) (i : A) (j : B) :
    |scaled U t i j| ≤ 1 := by
  rw [scaled_abs U ht]
  exact div_le_one_of_le₀ (le_topVal (fun l => |U i l| * t l) j) (factor_pos U ht i)

omit [Fintype A] [Nonempty A] in
theorem undo (U : A → B → ℝ) (ht : ∀ j, 0 < t j) (i : A) (j : B) :
    factor U t i * scaled U t i j = U i j * t j := by
  unfold scaled
  by_cases h : factor U t i = 0
  · have hl : |U i j| * t j ≤ 0 := h ▸ (le_topVal (fun l => |U i l| * t l) j)
    have hz : U i j = 0 := abs_nonpos_iff.mp (le_of_mul_le_mul_right
      (by simpa using hl : |U i j| * t j ≤ 0*t j) (ht j))
    rw [h,hz,zero_mul,zero_mul]
  · exact mul_div_cancel₀ _ h

end PriceGames.Sign
