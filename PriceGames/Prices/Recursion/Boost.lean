import PriceGames.Foundations.Values
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Indicator sums and the strict upper tail used for the analysis. -/
noncomputable section
open Finset Real
open scoped Classical
namespace PriceGames.Learn

def mark (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem mark_true {P : Prop} (h : P) : mark P = 1 := by simp [mark,h]
theorem mark_false {P : Prop} (h : ¬P) : mark P = 0 := by simp [mark,h]
theorem mark_nonneg (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num
theorem mark_le (P : Prop) : mark P ≤ 1 := by unfold mark; split <;> norm_num
theorem mark_mono {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases hp : P
  · rw [mark_true hp,mark_true (h hp)]
  · rw [mark_false hp]; exact mark_nonneg _

variable {U : Type*} [Fintype U]

def mass (μ : Mix U) (S : U → Prop) := μ.avg fun i => mark (S i)

theorem mass_le (μ : Mix U) {S T : U → Prop} (h : ∀ i, S i → T i) :
    mass μ S ≤ mass μ T := μ.mono (fun i => mark_mono (h i))

theorem log_low {x : ℝ} (hx : 0 < x) : 1-x⁻¹ ≤ log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [log_inv] at h
  linarith

def tail (μ : Mix U) (x : U → ℝ) (t : ℝ) := mass μ (fun i => t < x i)

end PriceGames.Learn
