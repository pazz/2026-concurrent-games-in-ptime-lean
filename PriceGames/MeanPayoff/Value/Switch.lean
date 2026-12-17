import PriceGames.MeanPayoff.Value.Tent
import PriceGames.Foundations.Horizon

/-!
The memory is a level and a nonnegative real balance. The balance moves
by at most two, so crossing a boundary always leads to an adjacent level.
-/
noncomputable section
namespace PriceGames.Mean
variable {e : ℝ} {I : Type*}

structure Memory (T : Clock e) where
  k : ℕ
  b : ℝ
  valid : T.Valid k b

structure Tracks (T : Clock e) (v : ℕ → I → ℝ) (u : I → ℝ) : Prop where
  unit : ∀ k, UnitVec (v k)
  error : ∀ k i, |v k i - u i| ≤ e
  change : ∀ k i, |v (k+1) i - v k i| ≤ e*T.gap k/2

namespace Clock
variable (T : Clock e) {k : ℕ} {b y : ℝ}

def initial : Memory T := ⟨0,0,T.start⟩

def level (k : ℕ) (y : ℝ) :=
  if T.center (k+1) < y then k+1 else if y < T.center (k-1) then k-1 else k

theorem level_ok (h : T.Valid k b) (hy : 0 ≤ y) (hd : |y-b| ≤ 2) :
    T.Valid (T.level k y) y := by
  have hh := abs_le.mp hd
  unfold level
  split
  · rename_i he
    change T.center k ≤ y ∧ y ≤ T.center (k+1+1)
    exact ⟨(T.center_mono (Nat.le_succ k)).trans he.le,
      by linarith only [hh,T.move (k+1),T.long (k+1),h.2]⟩
  · rename_i he
    split
    · rename_i he'
      refine ⟨?_,he'.le.trans (T.center_mono (Nat.le_succ _))⟩
      rcases eq_zero_or_pos (k-1) with hz|hp
      · simpa [hz,T.first] using hy
      · let j := k-1-1
        have hm := T.move j
        rw [show j+1 = k-1 by dsimp [j]; omega] at hm
        linarith only [hh,hm,T.long j,h.1]
    · rename_i h'
      exact ⟨not_lt.mp h',not_lt.mp he⟩

variable {v : ℕ → I → ℝ} {u : I → ℝ}

def potential (v : ℕ → I → ℝ) (d : Memory T) (i : I) := v d.k i + T.bank d.k d.b

theorem switch_value (ht : Tracks T v u) (h : T.Valid k b) (hd : |y-b| ≤ 2) (i : I) :
    v k i + T.bank k y ≤ v (T.level k y) i + T.bank (T.level k y) y := by
  have hh := abs_le.mp hd
  unfold level
  split
  · rename_i he
    have hr := T.right he.le (show y ≤ T.center (k+1)+2 by linarith only [h.2,hh])
    linarith only [hr,(abs_le.mp (ht.change k i)).1]
  · split
    · rename_i he
      cases k with
      | zero => exact le_rfl
      | succ k =>
        change y < T.center k at he
        have h0 : T.center k ≤ b := h.1
        have hl := T.left he.le (show T.center k-2 ≤ y by linarith only [h0,hh])
        simp only [Nat.add_sub_cancel]
        linarith only [hl,(abs_le.mp (ht.change k i)).2]
    · exact le_rfl

theorem close (ht : Tracks T v u) (d : Memory T) (i : I) :
    |T.potential v d i - u i| ≤ 4*e := by
  unfold potential
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (ht.error d.k i),abs_le.mp (T.bound d.valid)]

/-- The signed difference between the payment and the discounted
continuation price, including a small allowance. -/
def change (v : ℕ → I → ℝ) (d : Memory T) (r : ℝ) (j : I) := r - v d.k j + 4*e

def balance (v : ℕ → I → ℝ) (d : Memory T) (r : ℝ) (j : I) :=
  max 0 (d.b + T.change v d r j)

def refund (v : ℕ → I → ℝ) (d : Memory T) (r : ℝ) (j : I) :=
  T.balance v d r j - (d.b + T.change v d r j)

theorem refund_nonneg (v : ℕ → I → ℝ) (d : Memory T) (r : ℝ) (j : I) :
    0 ≤ T.refund v d r j := sub_nonneg.mpr (le_max_right _ _)

theorem balance_bound (ht : Tracks T v u) (d : Memory T) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1)
    (j : I) : |T.balance v d r j - d.b| ≤ 2 := by
  have hb := (T.center_nonneg _).trans d.valid.1
  have hh := ht.unit d.k j
  unfold balance change
  rw [abs_le]
  exact ⟨by linarith [le_max_right 0 (d.b+(r-v d.k j+4*e)),T.pos],
    sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith [T.small]))⟩

theorem refund_cost (ht : Tracks T v u) (d : Memory T) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1)
    (j : I) : T.discount 1*T.refund v d r j ≤ T.discount d.k*T.refund v d r j := by
  rcases le_or_gt d.k 1 with h|h
  · have he : T.discount 1 ≤ T.discount d.k := by
      rcases (show d.k=0 ∨ d.k=1 by omega) with he|he
      · rw [he]; exact T.discount_le _
      · rw [he]
    exact mul_le_mul_of_nonneg_right he (T.refund_nonneg _ _ _ _)
  · have hb : T.center 1 ≤ d.b := (T.center_mono (show 1 ≤ d.k-1 by omega)).trans d.valid.1
    have hp : 0 ≤ d.b + T.change v d r j := by
      unfold change
      linarith only [hb,T.move 0,T.first,T.long 0,(ht.unit d.k j).2,T.pos,hr.1]
    simp [refund,balance,max_eq_right hp]

def shift (ht : Tracks T v u) (d : Memory T) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (j : I) : Memory T :=
  let y := T.balance v d r j
  ⟨T.level d.k y,y,T.level_ok d.valid (le_max_left _ _) (T.balance_bound ht d hr j)⟩

theorem drift (ht : Tracks T v u) (d : Memory T) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (j : I) :
    T.bank d.k d.b + ((1-T.discount d.k)*v d.k j + T.discount d.k*r) +
      T.discount 1*T.refund v d r j ≤ T.potential v (T.shift ht d hr j) j := by
  have hd := T.balance_bound ht d hr j
  apply le_trans _ (T.switch_value ht d.valid hd j)
  have he := T.refund_cost ht d hr j
  unfold refund change at *
  linarith only [he,T.increment d.k hd,mul_pos T.pos (T.lower d.k)]

theorem payment (ht : Tracks T v u) (d : Memory T) {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1) (j : I) :
    u j - 5*e + ((T.shift ht d hr j).b - d.b) - T.refund v d r j ≤ r := by
  change _ + (T.balance v d r j - d.b) - _ ≤ _
  unfold refund change
  linarith only [(abs_le.mp (ht.error d.k j)).1]

end Clock
end PriceGames.Mean
