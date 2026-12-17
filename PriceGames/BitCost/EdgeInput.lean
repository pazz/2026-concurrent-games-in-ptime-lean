import PriceGames.BitCost.Priority
import PriceGames.BitCost.Theorem
import PriceGames.Priority.Transfer

/-!
# Transition-labelled inputs

List the transition probabilities in the ordinary input table and append
a rational payoff table and a table of ranks in the same order. Slots
with no successor are padding in the last two tables. Original states
are numbered first. A rank is an integer, with ties already broken.
The input contains no doubled game, auxiliary state or stopping exponent.
-/

namespace PriceGames.Priority.EdgeInput
open Exec Tape RationalInput Transfer

abbrev Packet := Σ p : Request, p.1.Entries × p.1.Entries

def codec : Codec Packet :=
  dependent request (fun p => pair p.1.fields p.1.fields)

abbrev Arc (p : Request) := Edge p.1.I p.1.A p.1.B
abbrev Node (p : Request) := p.1.I ⊕ Arc p
abbrev count (p : Request) := Fintype.card (Arc p)
abbrev Size (p : Request) := Fintype.card p.1.I + count p
abbrev Out (p : Request) := Fin (Size p)
abbrev Ranking (p : Request) := Labels p.1.I p.1.A p.1.B (count p)

variable (q : Packet)
def slot (z : Arc q.1) : Slot q.1.1.I q.1.1.A q.1.1.B :=
  (z.1,z.2.1,z.2.2.1,some z.2.2.2)

def index : Node q.1 → ℕ
  | .inl i => i.val
  | .inr z => Fintype.card q.1.1.I + (q.2.2 (slot q z)).1

def original (p : Request) (i : p.1.I) : Out p :=
  ⟨i.val,by
    simp only [Size,Header.I,Fintype.card_fin]
    exact i.isLt.trans_le (Nat.le_add_right _ _)⟩

/-- One full scan suffices to find the entry at any given rank. -/
def select (s : Out q.1) (f : Node q.1 → ℕ) :=
  ∑ z, if index q z = s.val then f z else 0

def den := denominator q.1.2 * denominator q.2.1

def data : Data (Out q.1) q.1.1.A q.1.1.B where
  den := den q
  jump s a b j := select q s (Sum.elim
    (fun i => ∑ k : q.1.1.I, if index q (.inr (i,a,b,k)) = j.val then
      denominator q.2.1 * (compile q.1.2).jump i a b k else 0)
    (fun z => if index q (.inl z.2.2.2) = j.val then den q else 0))
  reward s _ _ := select q s (Sum.elim (fun _ => 0)
    (fun z => denominator q.1.2 * numerator q.2.1 (slot q z)))

structure Represents (G : Game q.1.1.I q.1.1.A q.1.1.B) (R : Ranking q.1) : Prop where
  table : RationalInput.Represents q.1.2 G
  pos : ∀ s, 0 < (q.2.1 s).2
  reward : ∀ z, ((q.2.1 (slot q z)).2 : ℝ) * R.pay z = (q.2.1 (slot q z)).1
  rank : ∀ z, index q z = (code R z).val

variable {q} {G : Game q.1.1.I q.1.1.A q.1.1.B} {R : Ranking q.1}

theorem lookup (h : Represents q G R) (z : Node q.1) (f : Node q.1 → ℕ) :
    select q (code R z) f = f z := by
  have e (y : Node q.1) : index q y = (code R z).val ↔ y = z := by
    rw [h.rank,← Fin.ext_iff,Equiv.apply_eq_iff_eq]
  simp [select,e]

theorem original_eq (h : Represents q G R) (i : q.1.1.I) :
    original q.1 i = old R i := Fin.ext (h.rank (.inl i))

set_option maxHeartbeats 800000 in
theorem encoded (h : Represents q G R) :
    Encodes (data q) (expanded R G).original := by
  have hg := RationalInput.encoded h.table
  have hd : 0 < den q := Nat.mul_pos hg.pos (Finset.prod_pos (fun s _ => h.pos s))
  have e (z : Node q.1) (j : Out q.1) : index q z = j.val ↔ code R z = j := by
    rw [h.rank,Fin.ext_iff]
  refine ⟨hd,?_,?_⟩
  · intro s a b j
    obtain ⟨z,rfl⟩ := (code R).surjective s
    simp only [data,lookup h,Stopping.original,expanded,Equiv.symm_apply_apply]
    cases z with
    | inl i =>
      change (den q : ℝ) *
        (∑ k, if tag R (i,a,b,k) = j then (G.next i a b).prob k else 0) = _
      rw [Finset.mul_sum,Sum.elim_inl,Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [e,tag]
      split
      · have jump : (denominator q.1.2 : ℝ) * (G.next i a b).prob k =
            (compile q.1.2).jump i a b k := hg.jump i a b k
        rw [Nat.cast_mul,← jump,den,Nat.cast_mul]
        ring
      · simp
    | inr z =>
      change (den q : ℝ) * (Mix.pure (old R z.2.2.2)).prob j = _
      simp only [Sum.elim_inr,e,old,Mix.pure]
      by_cases hj : code R (.inl z.2.2.2) = j
      · subst j; simp
      · simp [hj,Ne.symm hj]
  · intro s a b
    obtain ⟨z,rfl⟩ := (code R).surjective s
    simp only [data,lookup h]
    change (den q : ℝ) * prizes R (code R z) = _
    rw [prizes,Equiv.symm_apply_apply]
    cases z with
    | inl i => simp
    | inr z =>
      simp only [Sum.elim_inr,den,Nat.cast_mul,mul_assoc]
      rw [clears (t:=q.2.1) (s:=slot q z) (h.reward z)]

variable (q)

instance size_pos (p : Request) : NeZero (Size p) :=
  ⟨(Nat.add_pos_left Fintype.card_pos _).ne'⟩

def length := (codec.put q).length

/-- This counts the two extra tables at their original dimensions. -/
def size := RationalInput.size q.1 + digits q.2.1 + digits q.2.2

theorem bytes : length q = RationalInput.length q.1 +
    ((q.1.1.fields.put q.2.1).length + (q.1.1.fields.put q.2.2).length) := by
  simp only [length,codec,dependent,pair,List.length_append,RationalInput.length]

theorem linear_length : size q ≤ length q ∧ length q ≤ 8 * size q := by
  obtain ⟨lo,hi⟩ := RationalInput.linear_length q.1
  have l := body_size q.1.1 q.2.1
  have r := body_size q.1.1 q.2.2
  have l' := body_upper q.1.1 q.2.1
  have r' := body_upper q.1.1 q.2.2
  rw [bytes,size]
  omega

theorem arcs (p : Request) : count p ≤ digits p.2 := by
  refine le_trans ?_ (slots p)
  simp only [count,Arc,Edge,Header.I,Header.A,Header.B,Fintype.card_prod,Fintype.card_fin]
  gcongr
  omega

/-- Each cleared coefficient uses at most the digits of the two rational
tables, up to a constant for the product. No rank enters the denominator. -/
theorem den_width : width (den q) ≤ length q + 3 := by
  have h := ((Patience.Fits.direct (denominator q.1.2)).mul
    (Patience.Fits.direct (denominator q.2.1))).bound
  have h₁ := length_den q.1.2
  have h₂ := length_den q.2.1
  have ht := RationalInput.small q.1
  have hd := body_size q.1.1 q.2.1
  rw [bytes,den]
  omega

theorem fits : Costed.Fits (data q) q.1.1.precision (length q) := by
  have hd := den_width q
  have hm := arcs q.1
  have ht := RationalInput.small q.1
  have hl : RationalInput.length q.1 ≤ length q := by rw [bytes]; omega
  constructor
  · simp only [Size,Header.I,Fintype.card_fin,Degree.baseSize]
    omega
  · simp only [Degree.Lim,pow_one,Header.A,Fintype.card_fin,Degree.baseSize]
    omega
  · simp only [Header.B,Fintype.card_fin,Degree.baseSize]
    omega
  · change Degree.Lim _ 1 (width (den q))
    rw [Degree.Lim,pow_one,Degree.baseSize]; omega
  · rw [Degree.Lim,pow_one,Degree.baseSize]; omega

def run : (q.1.1.I → ℕ) × ℕ :=
  let z := Costed.run (0 : q.1.1.B) (data q) q.1.1.precision (length q)
  (fun i => z.1 (original q.1 i),z.2)

theorem bound : (run q).2 ≤ Joint.budget (length q) :=
  Costed.bound _ (fits q)

variable {q}
theorem correct (h : Represents q G R) (i : q.1.1.I) :
    (run q).1 i ≤ 2^(q.1.1.precision+1+3) ∧
    |((run q).1 i : ℝ) * Discount.bits (q.1.1.precision+1+3) - Transfer.lower R G i| ≤
      Discount.bits q.1.1.precision := by
  have e := Costed.correct (0 : q.1.1.B) (fits q) (encoded h) (original q.1 i)
  rw [original_eq h] at e
  rw [(Transfer.values R G i).1]
  simp only [run,original_eq h]
  exact e


/-- Every ordering of the edges can use the original input numbering.
This aligned labelling is the one used at the binary interface. -/
def ranked (p : Request) (ord : Arc p ≃ Fin (count p))
    (pay : Arc p → ℝ) (unit : ∀ z, 0 ≤ pay z ∧ pay z ≤ 1) : Ranking p where
  order := ord
  pay := pay
  range := unit
  number := finCongr (by simp [Header.I])

def ranks (p : Request) (ord : Arc p ≃ Fin (count p)) : p.1.Entries := fun z =>
  let (i,a,b,j) := z
  ((match j with | none => 0 | some k => (ord (i,a,b,k)).val),1)

theorem ranks_size (p : Request) (ord : Arc p ≃ Fin (count p)) :
    digits (ranks p ord) ≤ digits p.2 * (width (count p) + width 1) := by
  let U := width (count p) + width 1
  have h (z : Slot p.1.I p.1.A p.1.B) :
      width (ranks p ord z).1 + width (ranks p ord z).2 ≤ U := by
    rcases z with ⟨i,a,b,_|k⟩
    · exact Nat.add_le_add_right (Count.width_mono (Nat.zero_le _)) _
    · exact Nat.add_le_add_right (Count.width_mono (ord (i,a,b,k)).isLt.le) _
  have hb := Finset.sum_le_sum (s:=Finset.univ) (fun z _ => h z)
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hb
  exact hb.trans (Nat.mul_le_mul_right _ (count_le p.2))

theorem pack (p : Request) (t : p.1.Entries) (ord : Arc p ≃ Fin (count p))
    (pay : Arc p → ℝ) (unit : ∀ z, 0 ≤ pay z ∧ pay z ≤ 1)
    {game : Game p.1.I p.1.A p.1.B} (ht : RationalInput.Represents p.2 game)
    (hp : ∀ s, 0 < (t s).2)
    (hr : ∀ i a b j, ((t (i,a,b,some j)).2 : ℝ) * pay (i,a,b,j) =
      (t (i,a,b,some j)).1) :
    Represents ⟨p,t,ranks p ord⟩ game (ranked p ord pay unit) := by
  refine ⟨ht,hp,fun z => hr _ _ _ _,?_⟩
  rintro (i|⟨i,a,b,j⟩)
  · simp [index,code,ranked,finSumFinEquiv_apply_left]
  · simp [index,code,ranked,slot,ranks,finSumFinEquiv_apply_right]

end PriceGames.Priority.EdgeInput
