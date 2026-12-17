import PriceGames.BitCost.EdgeInput

/-! Binary algorithms for ranked state and transition objectives in Appendix C.
The input tables are the original ones. The precision field is unary and
the exponent field can be zero. The solver constructs the schedule. -/

namespace PriceGames.Priority.Binary
open Exec Degree Tape RationalInput Discount
open Asymptotics Filter

/-- Allow for two denominator products, direct scans of the rank table,
expansion of the transitions, binary schedule arithmetic and output.
Each indexed field can be retrieved by a scan. There are at most L
arcs, at most 2L states before doubling, and at most L actions per
player. Even forming each of the O(L^4) entries by scans over all
states, edges and destinations fits this allowance. -/
def setup (L : ℕ) :=
  2 * preparation L + 64 * (L+2)^12 * ((baseSize L)^12)^3

/-- Extra allowance for pairwise ranking on unranked inputs. -/
def sortBudget (L : ℕ) := 2048 * (L+2)^5

set_option exponentiation.threshold 784000

theorem setup_bound (L : ℕ) : setup L + sortBudget L ≤ Joint.budget L := by
  let Z := baseSize L
  have hl : Lim Z 1 (L+2) := by
    rw [Lim,pow_one]
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2^24)
  have prep := ((hl.pow 2).mul (hl.add (hl.pow 3))).add (hl.pow 3)
  have word : Lim Z 12 (Z^12) := le_rfl
  have scans := ((Degree.small Z 64).mul (hl.pow 12)).mul (word.pow 3)
  have charge := (Degree.small Z 2048).mul (hl.pow 5)
  have total := (((Degree.small Z 2).mul prep).add scans).add charge
  exact (total.raise (by decide : _ ≤ 784000)).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^33))

structure Solver (X : Type) where
  codec : Codec X
  input : X → Request
  run : ∀ x, ((input x).1.I → ℕ) × ℕ
  sorting : X → ℕ
  sort_cost : ∀ x, sorting x ≤ sortBudget (codec.put x).length
  cost : ∀ x, (run x).2 ≤ Joint.budget (codec.put x).length

namespace Solver

variable {X : Type} (f : Solver X)

/-- The work bound holds on all strings. Accuracy is specified on
encodings of games, including their ranking and payoff conditions. -/
def timed (s : StringBits) : Option StringBits × ℕ :=
  match finish f.codec s with
  | none => (none,setup s.length)
  | some x =>
    if f.codec.put x = s then
      let z := f.run x
      (some ((reply (f.input x)).put z.1), setup s.length + f.sorting x + z.2)
    else (none,setup s.length)

theorem time_bound (s : StringBits) :
    (f.timed s).2 ≤ 2^34 * (baseSize s.length)^784000 := by
  have twice : 2^34 * (baseSize s.length)^784000 =
      Joint.budget s.length + Joint.budget s.length := by
    unfold Joint.budget
    rw [← add_mul]; rfl
  rw [twice,timed]
  have hs := ((Nat.le_add_right _ _).trans (setup_bound s.length)).trans (Nat.le_add_right _ (Joint.budget s.length))
  cases h : finish f.codec s with
  | none => exact hs
  | some x =>
    by_cases e : f.codec.put x = s
    · simp only [e,if_true]
      have hc := f.sort_cost x
      rw [e] at hc
      exact Nat.add_le_add ((Nat.add_le_add_left hc _).trans (setup_bound _)) (e ▸ f.cost x)
    · simp only [if_neg e]
      exact hs

theorem polynomial :
    (fun s => ((f.timed s).2 : ℝ)) =O[comap List.length atTop]
      (fun s => (s.length : ℝ)^784000) := by
  have h := f.time_bound
  unfold baseSize at h
  exact Degree.length_bound h

def Solves (x : X) (v : (f.input x).1.I → ℝ) : Prop :=
  let p := f.input x
  let a := p.1.precision
  let s := f.codec.put x
  (f.timed s).2 ≤ 2^34 * (baseSize s.length)^784000 ∧
  ∃ u, (f.timed s).1 = some ((reply p).put u) ∧
    finish (reply p) ((reply p).put u) = some u ∧
    ((reply p).put u).length ≤ (p.1.states+1)*(2*(a+1)+9) ∧
    ∀ i, |(u i : ℝ) * bits (a+1+3) - v i| ≤ bits a

theorem solves (x : X) (v : (f.input x).1.I → ℝ)
    (ok : ∀ i, let a := (f.input x).1.precision
      (f.run x).1 i ≤ 2^(a+1+3) ∧
      |((f.run x).1 i : ℝ) * bits (a+1+3) - v i| ≤ bits a) : f.Solves x v := by
  refine ⟨f.time_bound _,(f.run x).1,?_,finish_put _ _,
    answer_length _ _ _ (fun i => (ok i).1),fun i => (ok i).2⟩
  simp only [timed,finish_put,if_true]

end Solver

theorem state_fits (p : Request) :
    Costed.Fits (compile p.2) p.1.precision (length p) := by
  have ht := RationalInput.small p
  have hd := length_den p.2
  constructor
  · unfold baseSize; omega
  · simp only [Lim,pow_one,Header.A,Fintype.card_fin,baseSize]
    omega
  · simp only [Header.B,Fintype.card_fin,baseSize]
    omega
  · change Lim _ 1 (width (denominator p.2))
    rw [Lim,pow_one,baseSize]; omega
  · rw [Lim,pow_one,baseSize]; omega

def states : Solver Request where
  codec := request
  input := id
  run p := Costed.run (0 : p.1.B) (compile p.2) p.1.precision (length p)
  sorting _ := 0
  sort_cost _ := Nat.zero_le _
  cost p := Costed.bound _ (state_fits p)

def transitions : Solver EdgeInput.Packet where
  codec := EdgeInput.codec
  input := Sigma.fst
  run := EdgeInput.run
  sorting _ := 0
  sort_cost _ := Nat.zero_le _
  cost := EdgeInput.bound

theorem state_value (p : Request) {S : Stopping p.1.I p.1.A p.1.B}
    (h : RationalInput.Represents p.2 S.original) :
    states.Solves p (Priority.lower S.original S.pay) :=
  states.solves p _ (Costed.correct (0 : p.1.B) (state_fits p) (encoded h))

theorem transition_value (q : EdgeInput.Packet)
    {G : Game q.1.1.I q.1.1.A q.1.1.B} {R : EdgeInput.Ranking q.1}
    (h : EdgeInput.Represents q G R) :
    transitions.Solves q (Transfer.lower R G) :=
  transitions.solves q _ (EdgeInput.correct h)

end PriceGames.Priority.Binary
