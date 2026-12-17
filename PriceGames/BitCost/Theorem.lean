import PriceGames.BitCost.Joint
import PriceGames.BitCost.Encoding

namespace PriceGames.Degree
open Tape Asymptotics Filter

instance (s : ℕ) : Large (baseSize s) where
  big := Nat.le_mul_of_pos_right _ (by omega)

theorem length_bound {f : StringBits → ℕ} {C D k : ℕ}
    (h : ∀ s, f s ≤ C*(D*(s.length+2))^k) :
    (fun s => (f s : ℝ)) =O[comap List.length atTop] (fun s => (s.length : ℝ)^k) := by
  refine Asymptotics.IsBigO.of_bound (↑(C*(D*3)^k) : ℝ) ?_
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop 1)] with s hs
  have hx : s.length+2 ≤ 3*s.length := by omega
  have hu := (h s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left D hx) k))
  rw [← mul_assoc D,mul_pow,← mul_assoc] at hu
  simp only [Real.norm_natCast,norm_pow]
  rw [← Nat.cast_pow,← Nat.cast_mul]
  exact Nat.cast_le.mpr hu

end PriceGames.Degree

/-! A binary interface for the three objectives in Theorem 1.1.
The task is a fixed external tag. For reachability the positive reward
in action pair (0,0) indicates membership in the target. The other two
objectives use every reward. Only discounted inputs use the supplied M. -/

namespace PriceGames.RationalInput
open Tape Exec Degree
open Discount (bits)
open Asymptotics Filter

inductive Task
  | discounted | meanPayoff | reachability

variable (p : Request) (t : Task)

def reply := vec number (p.1.states+1)

def graph : Graph p.1.I p.1.A p.1.B :=
  let g := compile p.2
  ⟨g.den, g.jump, fun i => decide (0 < g.reward i 0 0)⟩

def data : Data p.1.I p.1.A p.1.B :=
  match t with
  | .reachability => (graph p).absorb
  | _ => compile p.2

theorem den_eq : (data p t).den = (compile p.2).den := by cases t <;> rfl

def rate := Patience.exponent (p.1.states+1) (p.1.rows+1) (p.1.cols+1)
  (compile p.2).den (p.1.precision+1)

def exponent := match t with
  | .discounted => p.1.exponent
  | _ => rate p

theorem rate_eq (G : Game p.1.I p.1.A p.1.B) :
    rate p = Patience.time G (compile p.2).den (p.1.precision+1) := by
  simp only [Patience.time, Header.I, Header.A, Header.B, Fintype.card_fin, rate]

/-- The large counts in the cutoff are formed by iterated multiplication.
The same bound covers each prefix, including the initial 1. -/
theorem power_width (j : ℕ) (hj : j ≤ p.1.states+1) :
    width ((p.1.rows+1)^j) ≤ (baseSize (length p))^4 ∧
    width ((p.1.cols+1)^j) ≤ (baseSize (length p))^4 := by
  let Z := baseSize (length p)
  have hs := small p
  have n : Lim Z 1 j := by rw [Lim,pow_one]; unfold Z baseSize; omega
  have r : Lim Z 1 (p.1.rows+1) := by rw [Lim,pow_one]; unfold Z baseSize; omega
  have q : Lim Z 1 (p.1.cols+1) := by rw [Lim,pow_one]; unfold Z baseSize; omega
  change Lim Z 4 _ ∧ Lim Z 4 _
  exact ⟨(r.log.bpow n).raise (by decide),(q.log.bpow n).raise (by decide)⟩

theorem fits (hv : Valid (compile p.2)) :
    Joint.FitsInput (Joint.parameters (Joint.ordinary (data p t)) (exponent p t) p.1.precision)
      (baseSize (length p)) := by
  let Z := baseSize (length p)
  have hs := small p
  have hd : width (compile p.2).den ≤ digits p.2 + 1 := length_den p.2
  have n : Lim Z 1 (p.1.states+1) := by rw [Lim,pow_one]; unfold Z baseSize; omega
  have r : Lim Z 1 (p.1.rows+1) := by rw [Lim,pow_one]; unfold Z baseSize; omega
  have q : Lim Z 1 (p.1.cols+1) := by rw [Lim,pow_one]; unfold Z baseSize; omega
  have d : Lim Z 1 (width (compile p.2).den) := by rw [Lim,pow_one]; unfold Z baseSize; omega
  have a : Lim Z 1 p.1.precision := by rw [Lim,pow_one]; unfold Z baseSize; omega
  have hm : Lim Z 1 (width p.1.exponent) := by rw [Lim,pow_one]; unfold Z baseSize; omega
  have hx : Lim Z 12 (width (rate p)) := by
    have h := Rises.exponent_width hv.game (compile p.2).den p.1.precision
    rw [← rate_eq p hv.game] at h
    simp only [Header.I,Header.A,Header.B,Fintype.card_fin] at h
    have u := Degree.small Z 1
    have det := (n.log.mul n).add (((u.add d).add u).mul n)
    have game := ((a.add u).add det).add u
    have bound := ((((Degree.small Z 2).mul (n.mul r.log)).add (n.mul q.log)).add game).add
      (Degree.small Z 5)
    exact (bound.raise (by decide : _ ≤ 12)).smaller h
  simp only [Joint.parameters,Joint.ordinary,Header.I,Header.A,Header.B,Fintype.card_fin,den_eq]
  refine ⟨?_,r,?_,d,?_,a⟩
  · change 2*(p.1.states+1+1) ≤ _
    unfold baseSize; omega
  · change 2*(p.1.cols+1+1) ≤ _
    unfold baseSize; omega
  · cases t
    · exact hm.raise (by decide)
    · exact hx
    · exact hx

/-- Every accepted input meets the work and width bounds of the plan. -/
theorem jobs (s : StringBits) (h : parse s = some p) :
    let g := Joint.ordinary (data p t)
    let x := Joint.parameters g (exponent p t) p.1.precision
    Pivot.Three.Billed (Joint.vector (0 : p.1.B) g x).spent (baseSize s.length) 84750 := by
  obtain ⟨hv,rfl⟩ := (parse_ok p s).mp h
  exact Joint.billed _ _ _ _ _ (fits p t hv)

/-- One allowance for clearing denominators, plus scans and arithmetic
for validation, the cutoff formula and output. The two powers in the
cutoff take at most L multiplications each. Allow 32(L+2)^2 operations
on words of the width budget for the exponent, with cubic bit cost. -/
def setup (L : ℕ) :=
  preparation L + 32*(L+2)^2 * ((baseSize L)^12)^3

def timed (s : StringBits) : Option StringBits × ℕ :=
  match parse s with
  | none => (none,setup s.length)
  | some q =>
    let run := Joint.timed (0 : q.1.B) (Joint.ordinary (data q t)) (exponent q t) q.1.precision s.length
    (some ((reply q).put run.1),setup s.length + run.2)

set_option exponentiation.threshold 784000

theorem setup_bound (L : ℕ) : setup L ≤ Joint.budget L := by
  let Z := baseSize L
  have hl : Lim Z 1 (L+2) := by
    rw [Lim,pow_one]
    exact Nat.le_mul_of_pos_left _ (by decide : 0 < 2^24)
  have prep := ((hl.pow 2).mul (hl.add (hl.pow 3))).add (hl.pow 3)
  have word : Lim Z 12 (Z^12) := le_rfl
  have total := prep.add (((Degree.small Z 32).mul (hl.pow 2)).mul (word.pow 3))
  exact (total.raise (by decide : _ ≤ 784000)).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^33))

theorem time_bound (s : StringBits) :
    (timed t s).2 ≤ 2^34 * (baseSize s.length)^784000 := by
  have twice : 2^34 * (baseSize s.length)^784000 =
      Joint.budget s.length + Joint.budget s.length := by
    unfold Joint.budget
    rw [← add_mul]; rfl
  rw [twice]
  cases he : parse s with
  | none =>
    rw [timed,he]
    exact (setup_bound _).trans (Nat.le_add_right _ _)
  | some q =>
    obtain ⟨hv,rfl⟩ := (parse_ok q s).mp he
    rw [timed,he]
    exact Nat.add_le_add (setup_bound _)
      (Joint.time_bound (0 : q.1.B) _ _ _ _ (fits q t hv)).2

theorem polynomial :
    (fun s => ((timed t s).2 : ℝ)) =O[comap List.length atTop]
      (fun s => (s.length : ℝ)^784000) := by
  have h := time_bound t
  unfold baseSize at h
  exact Degree.length_bound h

theorem rejected (s : StringBits) (h : parse s = none) : (timed t s).1 = none := by
  rw [timed,h]

theorem answer_length (a : ℕ) (u : p.1.I → ℕ) (h : ∀ i, u i ≤ 2^(a+3)) :
    ((reply p).put u).length ≤ (p.1.states+1)*(2*a+9) := by
  change ((vec number (p.1.states+1)).put u).length ≤ _
  apply vec_length
  intro i
  have hw := Count.width_mono (h i)
  rw [show width (2^(a+3)) = (a+3)+1 by simp [width,Nat.log2_two_pow]] at hw
  rw [number_length]
  omega

/-- The cost is for the entire vector. The reply is decodable with the
same state count as the request and uses a common dyadic scale. -/
def Solves (v : p.1.I → ℝ) : Prop :=
  let s := request.put p
  let a := p.1.precision
  (timed t s).2 ≤ 2^34 * (baseSize s.length)^784000 ∧
  ∃ u, (timed t s).1 = some ((reply p).put u) ∧
    finish (reply p) ((reply p).put u) = some u ∧
    ((reply p).put u).length ≤ (p.1.states+1)*(2*a+9) ∧
    ∀ i, |(u i : ℝ) * bits (a+3) - v i| ≤ bits a

theorem solves {G : Game p.1.I p.1.A p.1.B} {v : p.1.I → ℝ}
    (hv : Valid (compile p.2)) (hg : Encodes (data p t) G)
    (ok : ∀ i, |(Rises.Unit.answer (0 : p.1.B) G (compile p.2).den
      (exponent p t) p.1.precision i : ℝ) * bits (p.1.precision+3) - v i| ≤
      bits p.1.precision) : Solves p t v := by
  let u := Rises.Unit.answer (0 : p.1.B) G (compile p.2).den (exponent p t) p.1.precision
  refine ⟨time_bound t _,u,?_,finish_put _ _,answer_length p _ _ (Rises.Unit.answer_le _ _ _ _ _),ok⟩
  have he := (Joint.timed_eq (0 : p.1.B) hg _ _ _ (fits p t hv)).1
  rw [den_eq] at he
  rw [timed,(parse_ok p _).mpr ⟨hv,rfl⟩]
  exact congrArg (fun x => some ((reply p).put x)) he

theorem discounted {G : Game p.1.I p.1.A p.1.B} (hg : Represents p.2 G) :
    Solves p .discounted (limitValue (G.op (bits p.1.exponent))) := by
  refine solves p .discounted (valid hg) (encoded hg) ?_
  intro i
  apply Rises.Unit.combine _ G (encoded hg).pos
  rw [show exponent p .discounted = p.1.exponent from rfl,sub_self,abs_zero]
  exact (Discount.bits_pos _).le

theorem meanPayoff {G : Game p.1.I p.1.A p.1.B} (hg : Represents p.2 G) :
    Solves p .meanPayoff (Mean.value G) := by
  refine solves p .meanPayoff (valid hg) (encoded hg) ?_
  rw [show exponent p .meanPayoff = rate p from rfl,rate_eq p G]
  exact Rises.Unit.meanPayoff _ (encoded hg).common _

/-- The input lists the original transitions, including those at targets.
The solver makes the targets absorbing. -/
def marked (G : Arena p.1.I p.1.A p.1.B) : Game p.1.I p.1.A p.1.B where
  next := G.next
  reward i _ _ := if G.goal i then 1 else 0
  range i _ _ := by split <;> simp

theorem reachability {G : Arena p.1.I p.1.A p.1.B} (hg : Represents p.2 (marked p G)) :
    Solves p .reachability G.lower := by
  have he := encoded hg
  have hd : Describes (graph p) G := by
    refine ⟨he.pos,he.jump,?_⟩
    funext i
    have eq := he.reward i 0 0
    cases h : G.goal i
    · simp only [marked,h,Bool.false_eq_true,if_false,mul_zero] at eq
      have hz : (compile p.2).reward i 0 0 = 0 := by exact_mod_cast eq.symm
      simp [graph,hz]
    · simp only [marked,h,if_true,mul_one] at eq
      have hz : (compile p.2).reward i 0 0 = (compile p.2).den := by exact_mod_cast eq.symm
      simp [graph,hz,he.pos]
  have hc : G.Common (compile p.2).den := ⟨he.pos,fun i a b j => ⟨_,he.jump i a b j⟩⟩
  refine solves p .reachability (valid hg) hd.absorb ?_
  rw [show exponent p .reachability = rate p from rfl,rate_eq p G.absorb]
  exact Rises.Unit.reachability _ hc _

end PriceGames.RationalInput
