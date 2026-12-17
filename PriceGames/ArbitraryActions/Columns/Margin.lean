import PriceGames.Foundations.Values

/-! Bounds for entries, dyadic errors and ceilings. -/
noncomputable section
namespace PriceGames.Ratios

structure Envelope (L U a : ℝ) : Prop where
  upper : |a| ≤ U
  lower : a ≠ 0 → L ≤ |a|

def tiny (e : ℕ) : ℝ := 1/2^e

theorem tiny_pos (k : ℕ) : 0 < tiny k := by unfold tiny; positivity

theorem tiny_le (k : ℕ) : tiny k ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ (by norm_num))

end PriceGames.Ratios

namespace PriceGames.Sign

theorem up_bits {Q : ℕ} {x : ℝ} (hx : |x| ≤ 1) : |⌈(Q:ℝ)*x⌉| ≤ (Q:ℤ) := by
  have h := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (Nat.cast_nonneg (α:=ℝ) Q)
  have h' := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 (Nat.cast_nonneg (α:=ℝ) Q)
  rw [abs_le]
  constructor
  · apply Int.cast_le (R:=ℝ) |>.mp
    push_cast
    linarith only [h,Int.le_ceil ((Q:ℝ)*x)]
  · simpa using Int.ceil_mono (show (Q:ℝ)*x ≤ Q by linarith)

end PriceGames.Sign
