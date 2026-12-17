import PriceGames.Prices.Schedule

/-! Separate the exact size of one probe tree from the cost of its LPs
and the searches it can trigger. -/
namespace PriceGames.Program

def leaves (T : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => T d * leaves T d

theorem uniform_leaves {T : ℕ → ℕ} {k c : ℕ} (h : ∀ j < k, T j = c) :
    leaves T k = c^k := by
  induction k with
  | zero => simp [leaves]
  | succ k ih =>
    rw [leaves,h k (by omega),ih (fun j hj => h j (by omega)),pow_succ']

theorem probes_le {T : ℕ → ℕ} {k : ℕ} (h : ∀ j, 2 ≤ T j) :
    2 + calls T k ≤ 2 * leaves T k := by
  induction k with
  | zero => simp [calls,leaves]
  | succ k ih =>
    rw [calls,leaves,mul_left_comm 2]
    apply le_trans _ (Nat.mul_le_mul_left (T k) ih)
    rw [Nat.mul_add,Nat.mul_add,mul_one]
    have := h k
    omega

end PriceGames.Program
