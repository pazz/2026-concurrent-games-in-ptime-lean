import PriceGames.BitCost.Unranked

namespace PriceGames.Priority.Signed
open Sorting Unranked

/-! Signed rational fields and a uniform dyadic enclosure. The low bit
of the first natural is the sign, the remaining bits are the magnitude.
No gcd, sorting or test for a constant payoff is needed. -/

inductive Kind | low | high

def obj : Kind → Objective
  | .low => .liminf
  | .high => .limsup

def numerator (x : Sorting.Field) : ℤ :=
  if x.1 % 2 = 0 then ↑(x.1 / 2) else -↑(x.1 / 2)

noncomputable def value (x : Sorting.Field) : ℝ := (numerator x : ℝ) / x.2

def word (L : ℕ) (x : Sorting.Field) : Sorting.Field :=
  ((((2^L*x.2 : ℕ) : ℤ) + numerator x).toNat, 2^(L+1)*x.2)

noncomputable def undo (L : ℕ) (y : ℝ) := 2^(L+1)*y - 2^L

theorem small {L : ℕ} {x : Sorting.Field} (h : digits x ≤ L) :
    (numerator x).natAbs < 2^L ∧ x.2 < 2^L := by
  unfold digits at h
  have hn : (numerator x).natAbs ≤ x.1 := by
    unfold numerator
    split <;> simp only [Int.natAbs_neg,Int.natAbs_natCast] <;> omega
  exact ⟨hn.trans_lt ((lt_width x.1).trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
    (lt_width x.2).trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem exact_word {L : ℕ} {x : Sorting.Field} (h : digits x ≤ L) (hd : 0 < x.2) :
    (0 < (word L x).2 ∧ (word L x).1 ≤ (word L x).2) ∧
    undo L (Sorting.label (word L x)) = value x := by
  have m := (small h).1.le.trans (Nat.le_mul_of_pos_right (2^L) hd)
  have hn : 0 ≤ ((2^L*x.2 : ℕ) : ℤ) + numerator x := by omega
  unfold Sorting.label word value undo
  dsimp only
  refine ⟨⟨by positivity,?_⟩,?_⟩
  · rw [pow_succ,mul_right_comm,Int.toNat_le]
    omega
  · rw [← Int.cast_natCast,Int.toNat_of_nonneg hn]
    push_cast
    have hp : (0:ℝ) < x.2 := by exact_mod_cast hd
    field_simp
    ring

theorem word_size {L : ℕ} {x : Sorting.Field} (h : digits x ≤ L) :
    digits (word L x) ≤ 4*(L+2) := by
  obtain ⟨hn,hd⟩ := small h
  have ha : (word L x).1 ≤ 2^(L+L) := by
    have hm := Nat.mul_le_mul_left (2^L) (Nat.succ_le_of_lt hd)
    rw [Nat.mul_succ] at hm
    rw [pow_add,word]
    simp only [Int.toNat_le]
    omega
  have hb : (word L x).2 ≤ 2^(L+1+L) := by
    rw [pow_add _ (L+1)]
    exact Nat.mul_le_mul_left _ hd.le
  refine ((Nat.add_le_add (Count.width_mono ha) (Count.width_mono hb))).trans ?_
  simp only [width,Nat.log2_two_pow]
  omega

variable (q : Packet)

/-- Raise the unary precision and rewrite just the label table.
The probabilities, dimensions and indexing do not change. -/
def normalize : Packet :=
  ⟨⟨{q.1.1 with precision := q.1.1.precision + (length q + 1)}, q.1.2⟩, word (length q) ∘ q.2⟩

structure Admissible (G : Game q.1.1.I q.1.1.A q.1.1.B) : Prop where
  game : RationalInput.Represents q.1.2 G
  pos : ∀ z, 0 < (q.2 z).2

variable {q} {G : Game q.1.1.I q.1.1.A q.1.1.B}

theorem normalized (k : Kind) (h : Admissible q G) : Valid (obj k) (normalize q) G := by
  refine ⟨h.game,fun z => ?_⟩
  cases k <;> exact (exact_word (field_size q z) (h.pos z)).1

theorem table_size (q : Packet) :
    RationalInput.digits (normalize q).2 ≤ length q * (4*(length q + 2)) := by
  have hn := (RationalInput.count_le q.2).trans
    ((Nat.le_add_left _ (RationalInput.size q.1)).trans (linear_length q).1)
  calc
    _ ≤ ∑ _z : RationalInput.Slot q.1.1.I q.1.1.A q.1.1.B, 4*(length q + 2) :=
      Finset.sum_le_sum (fun z _ => word_size (field_size q z))
    _ ≤ _ := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]; exact Nat.mul_le_mul_right _ hn

theorem expansion (q : Packet) : length (normalize q) + 2 ≤ 64*(length q + 2)^2 := by
  have hr : RationalInput.size q.1 ≤ length q :=
    (Nat.le_add_right _ _).trans (linear_length q).1
  have he : RationalInput.size (normalize q).1 = RationalInput.size q.1 + (length q + 1) := by
    simp only [RationalInput.size,normalize]
    omega
  have hc := (linear_length (normalize q)).2
  rw [size,he] at hc
  nlinarith [table_size q]

end PriceGames.Priority.Signed
