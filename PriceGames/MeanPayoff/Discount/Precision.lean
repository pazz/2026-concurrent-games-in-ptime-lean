import PriceGames.Foundations.Basic

/-! Dyadic precision used for the error tolerance and stopping probabilities. -/

noncomputable section
namespace PriceGames.Discount

def bits (b : ℕ) : ℝ := 1/2^b

theorem bits_pos (b : ℕ) : 0 < bits b := by unfold bits; positivity

theorem bits_mono {i j : ℕ} (h : i ≤ j) : bits j ≤ bits i := by
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_right₀ (by norm_num) h

end PriceGames.Discount
