import PriceGames.ArbitraryActions.Columns.Margin

/-! Entry height and the two endpoint perturbations of Section 5. -/
noncomputable section
namespace PriceGames.Sign
open Ratios
open scoped Classical
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

def lower (U : A → B → ℝ) (k : ℕ) := fun i j => U i j - tiny k * |U i j|
def upper (U : A → B → ℝ) (k : ℕ) := fun i j => U i j + tiny k * |U i j|

def Height (E : ℕ) (U : A → B → ℝ) := ∀ i j, Envelope (tiny E) (2^E) (U i j)

theorem has_height (U : A → B → ℝ) : ∃ E, Height E U := by
  let f := fun ij : A × B => max |U ij.1 ij.2| (1/|U ij.1 ij.2|)
  obtain ⟨E,hE⟩ := pow_unbounded_of_one_lt (topVal f) (by norm_num : (1:ℝ) < 2)
  refine ⟨E,?_⟩
  intro i j
  have h := (le_topVal f (i,j)).trans hE.le
  obtain ⟨h1,h2⟩ := max_le_iff.mp h
  exact ⟨h1,fun h => (one_div_le (by positivity) (abs_pos.mpr h)).mpr h2⟩

def height (U : A → B → ℝ) := Nat.find (has_height U)

theorem height_spec (U : A → B → ℝ) : Height (height U) U := Nat.find_spec (has_height U)

theorem height_le {U : A → B → ℝ} {E : ℕ} (h : Height E U) : height U ≤ E :=
  Nat.find_min' (has_height U) h

def multiplier (b : Bool) (k : ℕ) (x : ℝ) : ℝ :=
  if b = decide (0 ≤ x) then 1 + tiny k else 1 - tiny k

theorem multiplier_ok (b : Bool) (k : ℕ) (x : ℝ) :
    1 - tiny k ≤ multiplier b k x ∧ multiplier b k x ≤ 1 + tiny k := by
  unfold multiplier
  split <;> constructor <;> linarith [tiny_pos k]

theorem multiplier_plus (x : ℝ) (k : ℕ) :
    multiplier true k x * x = x + tiny k * |x| := by
  rcases le_total 0 x with h|h
  · simp [multiplier,h,abs_of_nonneg h,add_mul]
  · by_cases he : x = 0
    · simp [he]
    · simp [multiplier,not_le.mpr (lt_of_le_of_ne h he),abs_of_nonpos h]
      ring

theorem multiplier_minus (x : ℝ) (k : ℕ) :
    multiplier false k x * x = x - tiny k * |x| := by
  rcases le_total 0 x with h|h
  · simp [multiplier,h,abs_of_nonneg h,sub_mul]
  · by_cases he : x = 0
    · simp [he]
    · simp [multiplier,not_le.mpr (lt_of_le_of_ne h he),abs_of_nonpos h]
      ring

end PriceGames.Sign
