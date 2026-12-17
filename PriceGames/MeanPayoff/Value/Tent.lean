import PriceGames.Foundations.Basic

/-!
For the uniform strategy use a discrete family of discounts. Attach a
piecewise-linear potential to each level. Near the next level's center
the gain in potential pays for changing the continuation values.
-/
noncomputable section
namespace PriceGames.Mean

structure Clock (e : ℝ) where
  pos : 0 < e
  small : e ≤ 1/8
  discount : ℕ → ℝ
  length : ℕ → ℝ
  base : ℕ → ℝ
  center : ℕ → ℝ
  lower : ∀ k, 0 < discount k
  upper : ∀ k, discount k ≤ 1
  long : ∀ k, 8 ≤ length k
  nonneg : ∀ k, 0 ≤ base k
  bounded : ∀ k, base k ≤ e
  first : center 0 = 0
  move : ∀ k, center (k+1) = center k + length k
  slower : ∀ k, discount (k+1) = (1-e/8)*discount k
  budget : ∀ k, base (k+1) = base k + discount k * length k

namespace Clock
variable {e : ℝ} (T : Clock e) {k : ℕ} {b y : ℝ}

def gap (k : ℕ) := T.discount k * T.length k

def bank (k : ℕ) (b : ℝ) :=
  T.base k + T.discount k*(b-T.center k) - e*T.discount k*|b-T.center k|

def Valid (k : ℕ) (b : ℝ) := T.center (k-1) ≤ b ∧ b ≤ T.center (k+1)

theorem start : T.Valid 0 0 := by
  simp only [Valid,Nat.zero_sub,T.first,T.move]
  exact ⟨le_rfl,by linarith [T.long 0]⟩

include T in
theorem le_one : e ≤ 1 := by linarith [T.small]

theorem gap_pos (k : ℕ) : 0 < T.gap k := mul_pos (T.lower k) (by linarith [T.long k])

theorem gap_bound (k : ℕ) : T.gap k ≤ e := by
  unfold gap
  linarith only [T.budget k,T.bounded (k+1),T.nonneg k]

theorem discount_le (k : ℕ) : T.discount (k+1) ≤ T.discount k := by
  rw [T.slower]
  linarith [mul_pos T.pos (T.lower k)]

theorem center_mono : Monotone T.center :=
  monotone_nat_of_le_succ fun k => by rw [T.move]; linarith [T.long k]

theorem center_nonneg (k : ℕ) : 0 ≤ T.center k := T.first.symm.trans_le (T.center_mono (Nat.zero_le _))

theorem distance (h : T.Valid k b) : T.discount k * |b - T.center k| ≤ e := by
  rcases le_total (T.center k) b with he|he
  · rw [abs_of_nonneg (sub_nonneg.mpr he)]
    exact (mul_le_mul_of_nonneg_left (by linarith only [h.2,T.move k] :
      b-T.center k ≤ T.length k) (T.lower k).le).trans (T.gap_bound _)
  · rw [abs_of_nonpos (sub_nonpos.mpr he)]
    cases k with
    | zero =>
      have he' := h.1
      rw [show T.center 0 = b from le_antisymm he' he]
      simp [T.pos.le]
    | succ k =>
      have he' := h.1
      change T.center k ≤ b at he'
      refine (mul_le_mul_of_nonneg_left (show -(b-T.center (k+1)) ≤ T.length k by
        linarith only [he',T.move k]) (T.lower _).le).trans ?_
      exact (mul_le_mul_of_nonneg_right (T.discount_le k) (by linarith [T.long k])).trans (T.gap_bound _)

theorem bound (h : T.Valid k b) : |T.bank k b| ≤ 3*e := by
  have h1 := T.distance h
  have h2 : |T.discount k*(b-T.center k)| ≤ e := by rw [abs_mul,abs_of_pos (T.lower k)]; exact h1
  have hp : 0 ≤ e*T.discount k*|b-T.center k| :=
    mul_nonneg (mul_pos T.pos (T.lower _)).le (abs_nonneg _)
  have h3 : e*T.discount k*|b-T.center k| ≤ e := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg (T.lower _).le (abs_nonneg _)) T.le_one).trans h1
  unfold bank
  rw [abs_le] at h2 ⊢
  constructor <;> linarith only [T.nonneg k,T.bounded k,h2,hp,h3,T.pos]

theorem increment (k : ℕ) (h : |y-b| ≤ 2) :
    T.bank k b + T.discount k*(y-b) - 2*e*T.discount k ≤ T.bank k y := by
  have hd : |y-T.center k| - |b-T.center k| ≤ 2 := by
    linarith only [abs_sub_le y b (T.center k),h]
  unfold bank
  linarith only [mul_le_mul_of_nonneg_left hd (mul_pos T.pos (T.lower k)).le]

theorem right_margin {a t l : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hu : t ≤ 2) (h : 8 ≤ l) :
    0 ≤ l/2 - (1-a)*t/8 := by linarith [mul_nonneg ha ht]

theorem left_margin {a t l : ℝ} (ha : a ≤ 1) (ht : 0 ≤ t) (hu : t ≤ 2) (h : 8 ≤ l) :
    0 ≤ (3-a)*l/8 - (1+a)*t/8 := by
  linarith [mul_le_mul_of_nonneg_right ha ht,
    mul_le_mul_of_nonneg_right ha (show 0 ≤ l by linarith)]

theorem right (h1 : T.center (k+1) ≤ y) (h2 : y ≤ T.center (k+1)+2) :
    T.bank k y + e*T.gap k/2 ≤ T.bank (k+1) y := by
  have h0 : T.center k ≤ y := (T.center_mono (Nat.le_succ k)).trans h1
  let t := y - T.center (k+1)
  have ht : 0 ≤ t := sub_nonneg.mpr h1
  have ha : t ≤ 2 := by unfold t; linarith
  have hb : 0 ≤ T.length k/2 - (1-e)*t/8 := by
    exact right_margin T.pos.le ht ha (T.long k)
  have hu : T.bank (k+1) y - (T.bank k y + e*T.gap k/2) =
      (e*T.discount k)*(T.length k/2-(1-e)*t/8) := by
    unfold bank gap t
    rw [abs_of_nonneg (sub_nonneg.mpr h1),abs_of_nonneg (sub_nonneg.mpr h0),
      T.move,T.slower,T.budget]
    ring
  exact sub_nonneg.mp (hu.symm ▸ mul_nonneg (mul_pos T.pos (T.lower _)).le hb)

theorem left (h1 : y ≤ T.center k) (h2 : T.center k-2 ≤ y) :
    T.bank (k+1) y + e*T.gap k/2 ≤ T.bank k y := by
  have h0 : y ≤ T.center (k+1) := h1.trans (T.center_mono (Nat.le_succ k))
  let t := T.center k - y
  have ht : 0 ≤ t := sub_nonneg.mpr h1
  have ha : t ≤ 2 := by unfold t; linarith
  have hb : 0 ≤ (3-e)*T.length k/8 - (1+e)*t/8 := by
    exact left_margin T.le_one ht ha (T.long k)
  have hu : T.bank k y - (T.bank (k+1) y + e*T.gap k/2) =
      (e*T.discount k)*((3-e)*T.length k/8-(1+e)*t/8) := by
    unfold bank gap t
    rw [abs_of_nonpos (sub_nonpos.mpr h1),abs_of_nonpos (sub_nonpos.mpr h0),
      T.move,T.slower,T.budget]
    ring
  exact sub_nonneg.mp (hu.symm ▸ mul_nonneg (mul_pos T.pos (T.lower _)).le hb)

end Clock
end PriceGames.Mean
