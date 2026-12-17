import PriceGames.BitCost.SignedValues

/-! The binary reduction for unrestricted rational liminf and limsup.
Use the same two tables as Unranked, with a sign bit in each label.
A fixed offset in the output lets us reuse the unsigned reply codec. -/

namespace PriceGames.Priority.Signed
open Exec Tape Degree Sorting Unranked Discount
open Asymptotics Filter

/-- The charge includes a scan, a shift of the denominator, adding
the signed numerator, a further shift and copying both fields. -/
def fieldCost (L : ℕ) (x : Sorting.Field) :=
  32 * (L + digits x + digits (word L x) + 4)^3

def rewriteCost (q : Packet) :=
  (∑ z, fieldCost (length q) (q.2 z)) + length (normalize q)

/-- Decode, check the round trip and update the unary precision. -/
def setup (L : ℕ) := 64*(L+2)^5

theorem preparation (q : Packet) :
    setup (length q) + rewriteCost q ≤ 32768*(length q + 2)^5 := by
  let L := length q
  let C := 32 * (8*(L+2))^3
  have hc (z) : fieldCost L (q.2 z) ≤ C := by
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    have h := field_size q z
    have u := word_size h
    unfold L
    omega
  have hn := (RationalInput.count_le q.2).trans
    ((Nat.le_add_left _ (RationalInput.size q.1)).trans (linear_length q).1)
  have hs : (∑ z, fieldCost L (q.2 z)) ≤ L*C := by
    refine (Finset.sum_le_sum (fun z _ => hc z)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hn
  have he : length (normalize q) ≤ 64*(L+2)^2 := (Nat.le_add_right _ 2).trans (expansion q)
  refine (Nat.add_le_add_left (Nat.add_le_add hs he) (setup L)).trans ?_
  change 64*(L+2)^5 + (L*C + 64*(L+2)^2) ≤ 32768*(L+2)^5
  unfold C
  have hl : L ≤ (L+2)^2 := by nlinarith
  have hp : (L+2)^2 ≤ (L+2)^5 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ 64*(L+2)^5 + ((L+2)^2*(32*(8*(L+2))^3) + 64*(L+2)^5) := by gcongr
    _ = 16512*(L+2)^5 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem expanded_base (q : Packet) : baseSize (length (normalize q)) ≤ (baseSize (length q))^2 := by
  unfold baseSize
  refine (Nat.mul_le_mul_left (2^24) (expansion q)).trans ?_
  rw [← mul_assoc,mul_pow]
  exact Nat.mul_le_mul_right _ (by decide)

variable (f : Binary.Solver Packet)

/-- There is one call to the unranked solver, on a canonical string.
On malformed strings we charge the same parsing allowance. -/
def timed (s : StringBits) : Option StringBits × ℕ :=
  match finish codec s with
  | none => (none,setup s.length)
  | some q =>
    if codec.put q = s then
      let z := f.timed (codec.put (normalize q))
      (z.1,setup s.length + rewriteCost q + z.2)
    else (none,setup s.length)

set_option exponentiation.threshold 1568000

theorem time_bound (s : StringBits) :
    (timed f s).2 ≤ 2^35 * (baseSize s.length)^1568000 := by
  let L := s.length
  let Z := baseSize L
  have hl : Lim Z 1 (L+2) := by
    rw [Lim,pow_one]
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2^24)
  have hb : 32768*(L+2)^5 ≤ 2^34 * Z^1568000 :=
    (((Degree.small Z 32768).mul (hl.pow 5)).raise (by decide : _ ≤ 1568000)).trans
      (Nat.le_mul_of_pos_left _ (by decide))
  have twice : 2^35 * (baseSize s.length)^1568000 =
      2^34 * Z^1568000 + 2^34 * Z^1568000 := by rw [← add_mul]; rfl
  have bad : setup s.length ≤ 2^34 * Z^1568000 + 2^34 * Z^1568000 :=
    ((Nat.mul_le_mul_right ((L+2)^5) (by decide : 64 ≤ 32768)).trans hb).trans
      (Nat.le_add_right _ _)
  rw [twice,timed]
  cases h : finish codec s with
  | none => exact bad
  | some q =>
    by_cases e : codec.put q = s
    · simp only [e,if_true]
      have eq : length q = L := congrArg List.length e
      have prep := preparation q
      rw [eq] at prep
      refine Nat.add_le_add (prep.trans hb) ((f.time_bound _).trans ?_)
      apply Nat.mul_le_mul_left
      have hsize := expanded_base q
      rw [eq] at hsize
      exact (Nat.pow_le_pow_left hsize 784000).trans_eq (pow_mul Z 2 784000).symm
    · simp only [if_neg e]
      exact bad

def states (k : Kind) := timed (Unranked.states (obj k))
def transitions (k : Kind) := timed (Unranked.transitions (obj k))

theorem polynomial (k : Kind) :
    ((fun s => ((states k s).2 : ℝ)) =O[comap List.length atTop]
      (fun s => (s.length : ℝ)^1568000)) ∧
    ((fun s => ((transitions k s).2 : ℝ)) =O[comap List.length atTop]
      (fun s => (s.length : ℝ)^1568000)) := by
  have hs := time_bound (Unranked.states (obj k))
  have ht := time_bound (Unranked.transitions (obj k))
  unfold baseSize at hs ht
  exact ⟨Degree.length_bound hs,Degree.length_bound ht⟩

/-- Offset binary. The scale and the bias are known from the input,
so every output word is exactly the one returned by the unit solver. -/
noncomputable def decode (L a u : ℕ) : ℝ :=
  ((u : ℝ) - 2^(L+(a+4))) * bits (a+4)

theorem decode_eq (L a u : ℕ) :
    decode L a u = undo L ((u:ℝ) * bits (a+(L+1)+1+3)) := by
  rw [show a+(L+1)+1+3 = (a+4)+(L+1) by omega]
  unfold decode undo bits
  rw [pow_add _ L (a+4),pow_add _ (a+4) (L+1)]
  field_simp
  ring

theorem accuracy (L a u : ℕ) {v : ℝ}
    (h : |(u:ℝ)*bits (a+(L+1)+1+3) - v| ≤ bits (a+(L+1))) :
    |decode L a u - undo L v| ≤ bits a := by
  rw [decode_eq,undo,undo,sub_sub_sub_cancel_right,← mul_sub,abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 2^(L+1))]
  refine (mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ 2^(L+1))).trans_eq ?_
  unfold bits
  rw [pow_add _ a (L+1)]
  field_simp
  exact mul_comm _ _

/-- Every coordinate approximates the common lower and upper value
of the original-unit payoff. The word bound is in the original input. -/
def Solves {M N : Type} (run : StringBits → Option StringBits × ℕ) (q : Packet)
    (F : q.1.1.I → M → N → ℝ) : Prop :=
  let L := length q
  let a := q.1.1.precision
  let out := run (codec.put q)
  let reply := RationalInput.reply q.1
  out.2 ≤ 2^35 * (baseSize L)^1568000 ∧
  ∃ u, out.1 = some (reply.put u) ∧
    finish reply (reply.put u) = some u ∧
    (reply.put u).length ≤ (q.1.1.states+1)*(2*(a+(L+1)+1)+9) ∧
    ∀ i, ∃ v, HasValue (F i) v ∧ |decode L a (u i) - v| ≤ bits a

theorem solves {M N : Type} (q : Packet) (F : q.1.1.I → M → N → ℝ)
    (v : q.1.1.I → ℝ) (hv : ∀ i, HasValue (F i) (undo (length q) (v i)))
    (ok : let L := length q
          let a := q.1.1.precision
          let reply := RationalInput.reply q.1
          ∃ u, (f.timed (codec.put (normalize q))).1 = some (reply.put u) ∧
            finish reply (reply.put u) = some u ∧
            (reply.put u).length ≤ (q.1.1.states+1)*(2*(a+(L+1)+1)+9) ∧
            ∀ i, |(u i:ℝ)*bits (a+(L+1)+1+3) - v i| ≤ bits (a+(L+1))) :
    Solves (timed f) q F := by
  obtain ⟨u,out,read,sz,err⟩ := ok
  refine ⟨time_bound f _,u,?_,read,sz,fun i => ⟨_,hv i,accuracy _ _ _ (err i)⟩⟩
  simpa only [timed,finish_put,if_true] using out

variable {q : Packet} {G : Game q.1.1.I q.1.1.A q.1.1.B}
  (k : Kind) (h : Admissible q G)

set_option maxHeartbeats 800000 in
theorem state_value :
    let S := stateGame (normalized k h)
    let e := stateOrder (obj k) (normalize q)
    Solves (states k) q (fun i => score (length q) S.original (amount S.pay) (e i)) := by
  intro S e
  exact solves (Unranked.states (obj k)) q _
    (fun i => Priority.lower S.original S.pay (e i))
    (fun i => state_game _ S (e i)) (Unranked.state_value (normalized k h)).2

set_option maxHeartbeats 800000 in
theorem transition_value :
    Solves (transitions k) q
      (score (length q) G (Transfer.amount (labels (q:=normalize q) (normalized k h)))) :=
  solves (Unranked.transitions (obj k)) q _ (Transfer.lower (labels (q:=normalize q) (normalized k h)) G)
    (edge_game (length q) (labels (q:=normalize q) (normalized k h)) G) (Unranked.transition_value (normalized k h)).2

end PriceGames.Priority.Signed
