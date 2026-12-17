import PriceGames.BitCost.SortingCost

/-! The two input formats share one codec. The ordinary table gives
the probabilities. A second table carries raw fields. A state objective
uses (i,0,0,none) and an edge objective uses (i,a,b,some j).
Padding can be (0,1). The precision field is unary. -/

namespace PriceGames.Priority.Unranked
open Exec RationalInput Sorting Tape Degree

abbrev Packet := Σ p : Request, p.1.Entries

def codec : Codec Packet := dependent request (fun p => p.1.fields)

variable (o : Objective) (q : Packet)

def length := (codec.put q).length

theorem bytes : length q = RationalInput.length q.1 + (q.1.1.fields.put q.2).length := by
  simp only [length,codec,dependent,List.length_append,RationalInput.length]

def size := RationalInput.size q.1 + RationalInput.digits q.2

theorem linear_length : size q ≤ length q ∧ length q ≤ 8 * size q := by
  obtain ⟨lo,hi⟩ := RationalInput.linear_length q.1
  have l := body_size q.1.1 q.2
  have u := body_upper q.1.1 q.2
  rw [bytes,size]
  omega

theorem field_size (z : Slot q.1.1.I q.1.1.A q.1.1.B) :
    Sorting.digits (q.2 z) ≤ length q := by
  have hz : Sorting.digits (q.2 z) ≤ RationalInput.digits q.2 :=
    Finset.single_le_sum (f:=fun w => Sorting.digits (q.2 w))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  rw [bytes]
  exact (hz.trans (body_size _ _)).trans (Nat.le_add_left _ _)

def table : q.1.1.Entries := fun z => Sorting.reward o (q.2 z)

def den := denominator q.1.2 * denominator (table o q)

theorem den_width : width (den o q) ≤ length q + 3 := by
  have h := ((Patience.Fits.direct (denominator q.1.2)).mul
    (Patience.Fits.direct (denominator (table o q)))).bound
  have h₁ := length_den q.1.2
  have h₂ := length_den (table o q)
  have ht := RationalInput.small q.1
  have hd := body_size q.1.1 q.2
  have hr : RationalInput.digits (table o q) ≤ RationalInput.digits q.2 :=
    Finset.sum_le_sum (fun z _ => reward_size o (q.2 z))
  rw [bytes,den]
  omega

theorem fits {k : ℕ} (g : Data (Fin k) q.1.1.A q.1.1.B)
    (hi : k ≤ EdgeInput.Size q.1) (he : g.den = den o q) :
    Costed.Fits g q.1.1.precision (length q) := by
  have hd := den_width o q
  have hm := EdgeInput.arcs q.1
  have ht := RationalInput.small q.1
  have hl : RationalInput.length q.1 ≤ length q := by rw [bytes]; omega
  simp only [EdgeInput.Size,Header.I,Fintype.card_fin] at hi
  constructor
  · unfold baseSize; omega
  · simp only [Lim,pow_one,Header.A,Fintype.card_fin,baseSize]
    omega
  · simp only [Header.B,Fintype.card_fin,baseSize]
    omega
  · rw [Lim,pow_one,he,baseSize]; omega
  · rw [Lim,pow_one,baseSize]; omega

/-- The untouched entries of the reward table may use the same padding
as in the original probability table. -/
structure Valid (G : Game q.1.1.I q.1.1.A q.1.1.B) : Prop where
  game : RationalInput.Represents q.1.2 G
  fields : ∀ z, valid o (q.2 z)

def stateField (i : q.1.1.I) := q.2 (i,0,0,none)

def stateOrder : q.1.1.I ≃ q.1.1.I := order o (stateField q) (Equiv.refl _)

def stateCost := charge o (stateField q) (Equiv.refl _) (length q)

theorem state_cost : stateCost o q ≤ Binary.sortBudget (length q) := by
  refine bit_time _ _ _ _ ?_ (fun i => field_size q (i,0,0,none))
  have h := RationalInput.small q.1
  rw [bytes]
  omega

def arcField (z : EdgeInput.Arc q.1) := q.2 (z.1,z.2.1,z.2.2.1,some z.2.2.2)

/-- Row-major indices provide a fixed tie breaker with no rank input. -/
def number (p : Request) : EdgeInput.Arc p ≃ Fin (EdgeInput.count p) :=
  let last := finProdFinEquiv (m:=p.1.cols+1) (n:=p.1.states+1)
  let mid := ((Equiv.refl p.1.A).prodCongr last).trans finProdFinEquiv
  let e := ((Equiv.refl p.1.I).prodCongr mid).trans finProdFinEquiv
  e.trans (finCongr (by
    simp only [EdgeInput.count,EdgeInput.Arc,Transfer.Edge,Header.I,Header.A,Header.B,
      Fintype.card_prod,Fintype.card_fin]))

def arcOrder := order o (arcField q) (number q.1)

def arcCost := charge o (arcField q) (number q.1) (length q)

theorem arc_cost : arcCost o q ≤ Binary.sortBudget (length q) := by
  refine bit_time _ _ _ _ ?_ (fun z => field_size q (z.1,z.2.1,z.2.2.1,some z.2.2.2))
  have h := EdgeInput.arcs q.1
  have ht := RationalInput.small q.1
  rw [bytes]
  omega

/-! Relabel both endpoints of each state transition. Return the
estimates in the caller's original state order. -/

def stateData : Data q.1.1.I q.1.1.A q.1.1.B where
  den := den o q
  jump i a b j := denominator (table o q) *
    (compile q.1.2).jump ((stateOrder o q).symm i) a b ((stateOrder o q).symm j)
  reward i _ _ := denominator q.1.2 *
    numerator (table o q) ((stateOrder o q).symm i,0,0,none)

theorem state_fits : Costed.Fits (stateData o q) q.1.1.precision (length q) := by
  refine fits o q _ ?_ rfl
  simp only [EdgeInput.Size,Header.I,Fintype.card_fin]
  exact Nat.le_add_right _ _

set_option maxHeartbeats 800000 in
def states : Binary.Solver Packet where
  codec := codec
  input := Sigma.fst
  sorting := stateCost o
  sort_cost := state_cost o
  run t :=
    let z := Costed.run (0 : t.1.1.B) (stateData o t) t.1.1.precision (length t)
    (fun i => z.1 (stateOrder o t i),z.2)
  cost t := Costed.bound (0 : t.1.1.B) (state_fits o t)

variable {o q} {G : Game q.1.1.I q.1.1.A q.1.1.B}

noncomputable def stateGame (h : Valid o q G) : Stopping q.1.1.I q.1.1.A q.1.1.B where
  next i a b :=
    let x := G.next ((stateOrder o q).symm i) a b
    ⟨fun j => x.prob ((stateOrder o q).symm j),fun _ => x.pos _,
      ((stateOrder o q).symm.sum_comp x.prob).trans x.mass⟩
  pay i := pay o (stateField q ((stateOrder o q).symm i))
  range i := pay_unit (h.fields ((stateOrder o q).symm i,0,0,none))
  jump _ := 0
  jump_range _ := ⟨le_rfl,zero_le_one⟩

theorem state_paths (h : Valid o q G) (s : ℕ → q.1.1.I) :
    o.Spec (stateField q ∘ s)
      (Path.payoff (stateGame h).pay (stateOrder o q ∘ s)) :=
  objective o (stateField q) (Equiv.refl _) (fun i => h.fields (i,0,0,none)) s

theorem state_encoded (h : Valid o q G) :
    Encodes (stateData o q) (stateGame h).original := by
  have hp : ∀ z, 0 < (table o q z).2 := fun z => (reward_valid (h.fields z)).1
  refine ⟨Nat.mul_pos (encoded h.game).pos (Finset.prod_pos (fun z _ => hp z)),?_,?_⟩
  · intro i a b j
    let u := (stateOrder o q).symm i
    let v := (stateOrder o q).symm j
    change ((denominator q.1.2 * denominator (table o q) : ℕ) : ℝ) *
      (G.next u a b).prob v = ((denominator (table o q) * (compile q.1.2).jump u a b v : ℕ) : ℝ)
    rw [Nat.cast_mul,Nat.cast_mul,← (encoded h.game).jump u a b v]
    change _ = (denominator (table o q) : ℝ) * (denominator q.1.2 * (G.next u a b).prob v)
    ring
  · intro i a b
    let z : Slot q.1.1.I q.1.1.A q.1.1.B := ((stateOrder o q).symm i,0,0,none)
    change ((denominator q.1.2 * denominator (table o q) : ℕ) : ℝ) * pay o (q.2 z) =
      ((denominator q.1.2 * numerator (table o q) z : ℕ) : ℝ)
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
    exact congrArg (fun x : ℝ => (denominator q.1.2 : ℝ) * x)
      (clears (t:=table o q) (s:=z) (pay_clear (h.fields z)))

set_option maxHeartbeats 800000 in
theorem state_value (h : Valid o q G) :
    (states o).Solves q (fun i =>
      Priority.lower (stateGame h).original (stateGame h).pay (stateOrder o q i)) :=
  (states o).solves q _ fun i =>
    Costed.correct (0 : q.1.1.B) (state_fits o q) (state_encoded h) (stateOrder o q i)

/-! Transition labels use the edge expansion directly. The rank table
is computed internally and does not enlarge the input length charged
to the sparse solver. -/

variable (o q)

def edgePacket : EdgeInput.Packet :=
  ⟨q.1,table o q,EdgeInput.ranks q.1 (arcOrder o q)⟩

theorem edge_fits :
    Costed.Fits (EdgeInput.data (edgePacket o q)) q.1.1.precision (length q) :=
  fits o q _ le_rfl rfl

def transitions : Binary.Solver Packet where
  codec := codec
  input := Sigma.fst
  sorting := arcCost o
  sort_cost := arc_cost o
  run t :=
    let z := Costed.run (0 : t.1.1.B) (EdgeInput.data (edgePacket o t))
      t.1.1.precision (length t)
    (fun i => z.1 (EdgeInput.original t.1 i),z.2)
  cost t := Costed.bound (0 : t.1.1.B) (edge_fits o t)

variable {o q}
noncomputable def labels (h : Valid o q G) :=
  EdgeInput.ranked q.1 (arcOrder o q) (pay o ∘ arcField q)
    (fun z => pay_unit (h.fields (z.1,z.2.1,z.2.2.1,some z.2.2.2)))

theorem edge_paths (h : Valid o q G) (s : ℕ → EdgeInput.Arc q.1) :
    o.Spec (arcField q ∘ s)
      (Path.payoff ((labels h).pay ∘ (labels h).order.symm) ((labels h).order ∘ s)) :=
  objective o (arcField q) (number q.1)
    (fun z => h.fields (z.1,z.2.1,z.2.2.1,some z.2.2.2)) s

theorem edge_encoded (h : Valid o q G) :
    EdgeInput.Represents (edgePacket o q) G (labels h) :=
  EdgeInput.pack _ _ _ _ _ h.game (fun z => (reward_valid (h.fields z)).1)
    (fun i a b j => pay_clear (h.fields (i,a,b,some j)))

theorem transition_value (h : Valid o q G) :
    (transitions o).Solves q (Transfer.lower (labels h) G) := by
  refine (transitions o).solves q _ ?_
  intro i
  have hr := edge_encoded h
  have e := Costed.correct (0 : q.1.1.B) (edge_fits o q) (EdgeInput.encoded hr)
    (EdgeInput.original q.1 i)
  have eq : EdgeInput.original q.1 i = Transfer.old (labels h) i := EdgeInput.original_eq hr i
  rw [eq] at e
  simp only [transitions,eq,(Transfer.values (labels h) G i).1]
  exact e

open Asymptotics Filter

set_option exponentiation.threshold 784000 in
/-- The two costs are in the length of the unranked binary string.
This includes all comparisons, construction of ranks and the full solve. -/
theorem polynomial (o : Objective) :
    ((fun s => (((states o).timed s).2 : ℝ)) =O[comap List.length atTop]
      (fun s => (s.length : ℝ)^784000)) ∧
    ((fun s => (((transitions o).timed s).2 : ℝ)) =O[comap List.length atTop]
      (fun s => (s.length : ℝ)^784000)) :=
  ⟨(states o).polynomial,(transitions o).polynomial⟩

end PriceGames.Priority.Unranked
