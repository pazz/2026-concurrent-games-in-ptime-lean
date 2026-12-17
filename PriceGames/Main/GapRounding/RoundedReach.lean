import PriceGames.Main.GapRounding.RoundedSearch

/-! Choosing the number of significant bits in Section 4. -/
noncomputable section
namespace PriceGames.Rises
open Discount (bits bits_pos)

def precision (N a : ℕ) := a + width N + 9

theorem sufficient (N a : ℕ) :
    4*(N:ℝ) ≤ bits (a+3) * 2^precision N a := by
  have hn : (N:ℝ) ≤ 2^width N := by exact_mod_cast (lt_width N).le
  unfold bits precision
  rw [pow_add,pow_add,pow_add]
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (2:ℝ)^a),
    show 0 ≤ (N:ℝ)*2^a by positivity]

end PriceGames.Rises
