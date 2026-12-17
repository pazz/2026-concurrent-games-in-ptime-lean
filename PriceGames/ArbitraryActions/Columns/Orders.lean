import PriceGames.ArbitraryActions.Columns.Normalize
import PriceGames.Prices.Spec
import PriceGames.Counting.SparseWords.Sparse

/-!
A demand is just an integer binary order after a common shift. A maximal
deficit for these integer demands is within a factor two of the extreme
scaled volume, with no extra factor from rounding the queried prices.
-/
noncomputable section
namespace PriceGames.Sign
open Ratios Price
variable {L D : ℕ} {c w : ℝ}

structure OrderCode (L : ℕ) (c w : ℝ) (d : ℕ) : Prop where
  pos : 0 < d
  bits : d ≤ L + 1
  lo : c*w ≤ 2^d
  hi : 2^d ≤ 2*(c*w)

theorem order_exists (h1 : 1 ≤ c*w) (h2 : c*w ≤ 2^L) :
    ∃ d, OrderCode L c w d := by
  have he : ∃ n : ℕ, c*w < 2^n := ⟨L+1,by rw [pow_succ]; linarith⟩
  let d := Nat.find he
  have hd : c*w < 2^d := Nat.find_spec he
  have hp : 0 < d := by
    by_contra! h
    rw [show d = 0 by omega,pow_zero] at hd
    linarith
  have hle : d ≤ L+1 := Nat.find_min' he (by rw [pow_succ]; linarith)
  have h := Nat.find_min he (show d-1 < d by omega)
  refine ⟨d,hp,hle,hd.le,?_⟩
  have e : (2:ℝ)^d = 2^(d-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hp]
  linarith

theorem OrderCode.short {d : ℕ} (x : OrderCode L c w d) (h : L+1 < 2^D) :
    Sparse D D (d:ℝ) := by
  simpa using (Sparse.mantissa 0 D d (lt_of_le_of_lt x.bits h))

def scale (x : ℝ) := (2:ℝ)^(-⌊x⌋)

theorem scale_pos (x : ℝ) : 0 < scale x := by
  exact zpow_pos (by norm_num : (0:ℝ) < 2) _

theorem compare {u v : ℕ} {x y : ℝ} {a b : ℝ}
    (ha : OrderCode L c a u) (hb : OrderCode L c b v)
    (hc : 0 < c) (hx : 0 < x) (hy : 0 < y)
    (h : x * 2^u ≤ y * 2^v) :
    x * a ≤ 2 * (y * b) := by
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_le_mul_of_nonneg_left ha.lo hx.le,
    mul_le_mul_of_nonneg_left hb.hi hy.le,h]

theorem top_row {u v : ℕ} {x y : ℝ} {a b : ℝ}
    (ha : OrderCode L c a u) (hb : OrderCode L c b v)
    (hc : 0 < c) (h : diff true u x ≤ diff true v y) :
    scale x * a ≤ 2 * (scale y * b) := by
  apply compare ha hb hc (scale_pos _) (scale_pos _)
  have h1 : y - v ≤ x - u := by simp only [diff,if_true] at h; linarith
  have h2 := Int.floor_mono h1
  rw [Int.floor_sub_natCast,Int.floor_sub_natCast] at h2
  have hh := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show -⌊x⌋ + (u:ℤ) ≤ -⌊y⌋ + (v:ℤ) by omega)
  simpa only [scale,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast] using hh

theorem top_column {u v : ℕ} {x y : ℝ} {a b : ℝ}
    (ha : OrderCode L c a u) (hb : OrderCode L c b v)
    (hc : 0 < c) (h : diff false (-u) x ≤ diff false (-v) y) :
    a / scale x ≤ 2 * (b / scale y) := by
  rw [div_eq_inv_mul,div_eq_inv_mul]
  apply compare ha hb hc (inv_pos.mpr (scale_pos _)) (inv_pos.mpr (scale_pos _))
  have h1 : x + u ≤ y + v := by simpa [diff,sub_neg_eq_add] using h
  have h2 := Int.floor_mono h1
  rw [Int.floor_add_natCast,Int.floor_add_natCast] at h2
  have hh := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) h2
  simpa only [scale,zpow_neg,inv_inv,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast] using hh

end PriceGames.Sign
