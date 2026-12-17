import PriceGames.Counting.Codes
import PriceGames.Prices.Program

/-! Sizes of the expert set and the recursive probe tree. -/
noncomputable section
namespace PriceGames.Program
open Bids Real

def atomBits (n m K : ℕ) := width n + width m * (2*K)
def expertBits (n m K D : ℕ) := 2 + 3 * atomBits n m K + width D

theorem atom_bound (n m K : ℕ) :
    n * Fintype.card (Binary.Code m K) + 1 ≤ 2 ^ atomBits n m K := by
  have hx := (Binary.card_code m K).trans
    (Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_width m)) _)
  have h1 := Nat.mul_le_mul (Nat.succ_le_of_lt (lt_width n)) hx
  rw [← pow_mul,← pow_add] at h1
  have h2 : 1 ≤ Fintype.card (Binary.Code m K) := Fintype.card_pos
  rw [Nat.succ_mul] at h1
  unfold atomBits
  omega

theorem pool_bound {x u : ℕ} (hu : x+1 ≤ 2^u) (D : ℕ) :
    1+2*(x^2*(D*x+1)) ≤ 2^(2+3*u+width D) := by
  have h1 : D*x+1 ≤ 2^(width D+u) := by
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul (Nat.succ_le_of_lt (lt_width D)) hu)
    nlinarith
  have h2 : 1 + 2 * (x^2 * (D*x+1)) ≤ 4 * ((x+1)^2 * (D*x+1)) := by
    have hp : 1 ≤ (x+1)^2 * (D*x+1) := Nat.succ_le_of_lt (by positivity)
    have hq : x^2*(D*x+1) ≤ (x+1)^2*(D*x+1) := Nat.mul_le_mul_right (D*x+1) (Nat.pow_le_pow_left (Nat.le_succ x) 2)
    omega
  apply h2.trans
  apply le_trans (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.pow_le_pow_left hu 2) h1))
  rw [show 4=(2:ℕ)^2 by decide,← pow_mul,← pow_add,← pow_add]
  exact le_of_eq (congrArg (fun k => (2:ℕ)^k) (by omega))

theorem expert_bound (I : Type*) [Fintype I] (m K D : ℕ) :
    1+Fintype.card (Expert I (Binary.Code m K) D) ≤
      2^expertBits (Fintype.card I) m K D := by
  simpa only [Expert,Atom,Pivot,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,
    Fintype.card_fin,Fintype.card_bool,expertBits] using pool_bound (atom_bound (Fintype.card I) m K) D

theorem log_bound {x u : ℕ} (h : x ≤ 2^u) : log x ≤ (u:ℝ) := by
  by_cases hx : x = 0
  · simp [hx]
  have hp : 0 < (x:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hx
  have hl := log_le_log hp (by exact_mod_cast h : (x:ℝ) ≤ 2^u)
  rw [log_pow] at hl
  linarith only [hl,mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) u)]

/-- Count all nonleaf probes, including those made in descendants. -/
def calls (T : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => T d * (1 + calls T d)

end PriceGames.Program
