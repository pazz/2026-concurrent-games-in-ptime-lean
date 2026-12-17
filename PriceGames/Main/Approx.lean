import PriceGames.MeanPayoff.Discount.Precision
import PriceGames.Foundations.Values

/-! Clip to the unit interval and round down to the dyadic output grid. -/

noncomputable section
namespace PriceGames.Algorithm
open Discount (bits bits_pos)

def clip (x : ℝ) := max 0 (min 1 x)

def binary (b : ℕ) (x : ℝ) : ℕ := ⌊clip x * 2^b⌋₊

theorem binary_le (b : ℕ) (x : ℝ) : binary b x ≤ 2^b := by
  have h : clip x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have he : clip x * 2^b ≤ (2:ℝ)^b := mul_le_of_le_one_left (by positivity) h
  have hl : (binary b x:ℝ) ≤ clip x * 2^b :=
    Nat.floor_le (mul_nonneg (le_max_left _ _) (by positivity))
  exact_mod_cast hl.trans he

theorem rounding (b : ℕ) (x y : ℝ) (h : 0 ≤ y ∧ y ≤ 1) :
    |(binary b x : ℝ)*bits b - y| ≤ |x-y| + bits b := by
  have h0 : 0 ≤ clip x := le_max_left _ _
  have lo : (binary b x : ℝ) ≤ clip x * 2^b := Nat.floor_le (mul_nonneg h0 (by positivity))
  have hi : clip x * 2^b < (binary b x:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 0 < (2:ℝ)^b := by positivity
  have h1 : |clip x - y| ≤ |x-y| := by
    unfold clip
    rw [abs_le]
    have hh := abs_le.mp (le_refl |x-y|)
    rcases le_total x 0 with hx|hx
    · rw [min_eq_right (by linarith),max_eq_left hx]; constructor <;> linarith
    · rcases le_total x 1 with hu|hu
      · rw [min_eq_right hu,max_eq_right hx]; exact hh
      · rw [min_eq_left hu,max_eq_right zero_le_one]; constructor <;> linarith
  have h2 : |(binary b x : ℝ)*bits b - clip x| ≤ bits b := by
    unfold bits
    rw [abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ hp
      rw [neg_mul,sub_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
      linarith
    · apply le_of_mul_le_mul_right _ hp
      rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hp.ne']
      linarith
  linarith only [abs_sub_le ((binary b x:ℝ)*bits b) (clip x) y,h1,h2]

end PriceGames.Algorithm
