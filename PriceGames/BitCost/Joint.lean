import PriceGames.BitCost.Execution

namespace PriceGames.Route.Plan
variable {α : Type} {p : Plan α} {x : α} {b : Cost.Bill}
theorem Runs.bill (h : Runs p x b) : spent p = b := by
  induction h with
  | stop => rfl
  | step _ _ ih => rw [spent,ih]
  | many _ hs _ it ih =>
    have hv := funext fun i => (hs i).value
    rw [spent,hv,funext it,ih]
end PriceGames.Route.Plan

/-!
# Costed versions of the two searches of Theorem 1.1

The concrete search uses the sparse evaluator with three comparison
coordinates. Its output agrees with Live.output on all queried labels.
The inner dimension is the binary width of the measured exponent plus
the allowance for the number of columns. Only the designated column
needs to be inspected in the final vector.
-/
namespace PriceGames.Joint
open Exec Cost Degree Route Ledger Program Pivot.Three
open Route.Plan (Runs ask issue Fit live_ask live_table)
open Exec.Discounted (leastExponent)
open Discount (bits)
open Certificates (size)
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
  [DecidableEq A] [Nonempty B] [LinearOrder B] [LinearOrder I]

/-- Equality with the paper's search, including the tie-breaking rule. -/
theorem search_eq (J K : ℕ) {lab : Lab I} {l : Price.Label I}
    (hl : Reflects (J+K) K (Live.levels (Fintype.card I)+1) lab l) :
    view (Pivot.Three.search (solver I) J K lab).price = Live.output J K l := by
  let n := Fintype.card I
  let D := Live.levels n
  have hh : Layer (J+K) K (D+1) D (hist (fun _ : ℕ => (0 : Vec I))) :=
    fun _ _ => by simpa [hist,view] using Sparse.zero (J+K) (Program.budget n (2*K) (D+1) D)
  have he := Pivot.walk_ok (L:=Pivot.size n (J+K) K) (T:=Live.plan n (J+K) K)
    (Pivot.oracleOK I) hl (by unfold Live.levels; omega)
    (fun j => ⟨(by have := Live.plan_min n (J+K) K j;omega),Live.integral_plan _ _ _ _⟩)
    le_rfl hh Pivot.initial le_rfl
  have eq : hist (fun _ : ℕ => (0 : Vec I)) = fun _ => (0 : I → ℝ) := by funext _ _;simp [hist,view]
  have h := he.price
  rw [eq] at h
  rw [Pivot.Three.search_eq (Pivot.oracleOK I),← Live.Fixed.result_eq]
  exact h

structure Parameters where
  n : ℕ
  r : ℕ
  q : ℕ
  D : ℕ
  M : ℕ
  a : ℕ

namespace Parameters
variable (x : Parameters)
def size := x.n + x.r + x.q + width x.D + width x.M + x.a
def k := Rises.precision (x.n+1) x.a
def H := x.M + x.k
def J := x.H + x.k
def K := (x.n+1) * x.k + 2
def terms := Input.length x.n (width x.D+width x.D) 1 (Ledger.cap x.n x.K (Program.depth x.n))
def positions := Input.exponent (x.M+width x.D) x.M (x.J+x.K) x.H
def E := width x.terms + x.positions
def inner (e : ℕ) := width (e + width x.q + 1)
def column := lpSize x.r (x.r*2+x.q+1) (width (x.r*x.q*64*2^x.k + 2)+1)
def comparisons := width (x.E+1) * (2*x.r*x.q)

/-- One scan pays for the input fields, building the signed words,
testing both sides of each bisection and writing the dyadic answer.
Charge this again at each state of each outer query. -/
def preparation := x.size + x.k + width x.J + x.K + x.terms + width x.positions +
  width x.E + x.comparisons * (x.terms+1) * (width x.positions + width x.E + 1)
end Parameters

/-- The input denominator controls the number of terms. The matrix
evaluator can also shift the input words by up to M positions.
The potentially much larger clearing denominator occurs only in proofs. -/
structure Source (I A B : Type) where
  base : ℕ
  eval : ℕ → ℕ → Vec I → I → A → Vec B

def ordinary (g : Data I A B) : Source I A B :=
  ⟨g.den, fun H M => raw g H 1 (Num.pow2 M)⟩

def parameters (g : Source I A B) (M a : ℕ) : Parameters :=
  ⟨Fintype.card I, Fintype.card A, Fintype.card B, g.base, M, a⟩

variable (first : B) (g : Source I A B) (x : Parameters)

def radius (U : A → Vec B) := width (leastExponent U x.E + width (Fintype.card B) + 1)

def columns (U : A → Vec B) : Lab B :=
  let r := radius x U
  Exec.Signed.column LP.rescale (r+r) r (depth (Fintype.card B)) U x.k

def test (U : A → Vec B) : Bool :=
  let r := radius x U
  decide (0 < (Pivot.Three.search (solver B) r r (columns x U)).price first)

def matrix (p : Vec I) (i : I) := g.eval x.H x.M p i
def labels : Lab I := fun p i => test first x (matrix g x p i)
def result : I → ℕ :=
  let p := (Pivot.Three.search (solver I) x.J x.K (labels first g x)).price
  fun i => Exec.round x.H (x.a+3) (p i)

section Correct
variable [Nonempty A] {G : Game I A B} {g : Source I A B}

theorem test_eq (U : A → Vec B) (h : Sign.Height x.E (fun i => view (U i))) :
    test first x U = Sign.Threshold.UnitMargin.test first
      (Sign.height (fun i => view (U i))) (fun i => view (U i)) x.k := by
  let r := radius x U
  let l := Sign.Threshold.label (fun i => view (U i)) x.k
  have hl : Reflects (r+r) r (Live.levels (Fintype.card B)+1) (columns x U) l :=
    fun p hp => Exec.Signed.column_ok LP.rescale_ok _ _ _ _ U p (Pivot.wide _ _ hp)
  have hs := congrFun (search_eq r r hl) first
  apply Bool.eq_iff_iff.mpr
  simp only [test,Sign.Threshold.UnitMargin.test,decide_eq_true_eq,Num.lt_iff,Num.zero_val]
  change 0 < view (Pivot.Three.search (solver B) r r (columns x U)).price first ↔ _
  rw [hs]
  simp only [r,radius,Exec.Discounted.least_eq U h,l]

/-- The matrix on every possible query is short and represents exactly
the required multiple of the residual. D is a specification parameter. -/
def Represents (g : Source I A B) (G : Game I A B) (D M a : ℕ) : Prop :=
  let y := parameters g M a
  ∀ p : Vec I, Simple (y.J+y.K) y.K (depth y.n) (view p) → ∀ i,
    Sign.Height y.E (fun u => view (matrix g y p i u)) ∧
    (fun u => view (matrix g y p i u)) = fun u v =>
      Rises.Unit.factor D M y.k *
        Rises.matrix G (bits M) (fun j => bits y.H * view p j) i u v

omit [LinearOrder I] [LinearOrder B] [DecidableEq A] [Nonempty A] [Nonempty B] in
theorem ordinary_ok {d : Data I A B} (hg : Encodes d G) (M a : ℕ) :
    Represents (ordinary d) G d.den M a := by
  unfold Represents
  intro y p hp i
  refine ⟨?_,Exec.Discounted.cleared hg M y.k p i⟩
  simp only [matrix,ordinary,raw_ok hg,Num.one_val,Num.pow2_val]
  intro u v
  have h := Input.short hg.common (Input.dyadic M) hp y.H i u v
  have hs : Sparse y.positions y.terms
      (Input.raw G d.den y.H 1 (2^M) (view p) i u v) := by
    apply h.enlarge
    · change _ ≤ Input.exponent (M + width d.den) M (y.J+y.K) y.H
      unfold Input.exponent
      omega
    · change _ ≤ Input.length (Fintype.card I) (width d.den + width d.den) 1 (Ledger.cap (Fintype.card I) y.K (depth y.n))
      unfold Input.length
      gcongr <;> omega
  exact hs.envelope

omit [LinearOrder I] in
theorem label_eq {D M a : ℕ} (hg : Represents g G D M a) :
    let y := parameters g M a
    Reflects (y.J+y.K) y.K (Live.levels y.n+1) (labels first g y)
      (Rises.ask (fun _ => Rises.Unit.reply first (Rises.Unit.factor D M y.k) y.k)
        G (bits M) (bits y.H)) := by
  intro y p hp
  funext i
  obtain ⟨height,eq⟩ := hg p (Pivot.wide _ _ hp) i
  unfold labels
  rw [test_eq first y _ height,eq]
  rfl

/-- The executable numerator is identical to the one in the joint
correctness theorem for every state, not only close to the same value. -/
theorem result_eq {D M a : ℕ} (hg : Represents g G D M a) :
    result first g (parameters g M a) = Rises.Unit.answer first G D M a := by
  let y := parameters g M a
  let p := (Pivot.Three.search (solver I) y.J y.K (labels first g y)).price
  have eq := search_eq y.J y.K (label_eq first hg)
  funext i
  change Exec.round y.H (a+3) (p i) = _
  rw [Exec.round_ok,Rises.Unit.answer_eq]
  change Algorithm.binary (a+3) (bits y.H * view p i) = _
  unfold p
  rw [eq]
  rfl
end Correct

/-- Evaluate one matrix from the actual query. Recompute the bound
for the inner search from this matrix, including the zero case. -/
def sign (U : A → Vec B) : Plan Bool := do
  let _ ← ask (.scan x.preparation)
  let r := radius x U
  convertResult (fun p : Vec B => decide (0 < p first))
    (compute r r (Pivot.Three.Signed.columns U x.k r))

def signJobs (U : A → Vec B) : Bill :=
  let r := radius x U
  Bill.scan x.preparation + ledgerCost r r (columns x U)
    (Pivot.Three.Signed.columnCosts U x.k r)

theorem sign_runs (U : A → Vec B) :
    Runs (sign first x U) (test first x U) (signJobs x U) := by
  rw [sign]
  apply (issue (.scan x.preparation)).bind
  exact changeResult (fun p : Vec B => decide (0 < p first))
    (compute_runs (Pivot.Three.Signed.columns_run U x.k (radius x U)) _ _)

theorem sign_live (U : A → Vec B) : Plan.Live 3 (sign first x U) := by
  rw [sign]
  apply Plan.Live.bind (live_ask 3 _)
  intro
  apply Plan.Fit.map
  refine (compute_live _ le_rfl ?_ _).1
  intro p
  exact (live_table (r:=2) _ (fun _ => live_ask 2 _)).1

def stateBatch : Labels I := fun p => Plan.table false fun i =>
  sign first x (matrixRead (matrixTable (matrix g x p i)))

def stateJobs (p : Vec I) : Bill :=
  Bill.each I fun i => signJobs x (matrix g x p i)

theorem state_runs (p : Vec I) :
    Runs (stateBatch first g x p) (labels first g x p) (stateJobs g x p) := by
  unfold stateBatch
  simp only [matrix_stored]
  apply Plan.batch
  intro i
  exact sign_runs _ _ _

/-- One state search returns all numerators. -/
def vector : Plan (I → ℕ) := do
  let _ ← ask (.scan x.preparation)
  let p ← compute x.J x.K (stateBatch first g x)
  return readAt 0 (save fun i => Exec.round x.H (x.a+3) (p i))

def vectorJobs : Bill :=
  Bill.scan x.preparation + ledgerCost x.J x.K (labels first g x) (stateJobs g x)

theorem vector_runs :
    Runs (vector first g x) (result first g x) (vectorJobs first g x) := by
  rw [vector]
  apply (issue (.scan x.preparation)).bind
  simp only [saved]
  exact (compute_runs (state_runs first g x) x.J x.K).thenRet

theorem vector_live [Nonempty I] : Plan.Live 4 (vector first g x) := by
  unfold vector
  apply Plan.Live.bind (live_ask 4 _)
  intro
  apply Fit.bind
  · refine (compute_live _ (by decide : 3 ≤ 4) ?_ _).1
    intro p
    exact (live_table (r:=3) _ (fun _ => sign_live _ _ _)).1
  · intro
    exact Plan.fit_ret _ _

/-- The large numbers D, M and H enter only through their widths.
The input exponent M may itself have been computed from the table. -/
structure FitsInput (x : Parameters) (Z : ℕ) : Prop where
  states : 2*(x.n+1) ≤ Z
  rows : Lim Z 1 x.r
  cols : 2*(x.q+1) ≤ Z
  den : Lim Z 1 (width x.D)
  time : Lim Z 12 (width x.M)
  accuracy : Lim Z 1 x.a

structure Bounds (x : Parameters) (Z : ℕ) : Prop where
  outer : SearchBound x.n x.J x.K Z
  rowDim : Lim Z 64 x.r
  inner : ∀ e ≤ x.E, SearchBound x.q (x.inner e) (x.inner e) Z
  preparation : Lim Z 25600 x.preparation
  column : Lim Z 25600 x.column

variable {Z : ℕ} [Large Z]

theorem bounds (h : FitsInput x Z) : Bounds x Z := by
  have n : Lim Z 1 x.n := by rw [Lim,pow_one]; have := h.states; omega
  have r := h.rows
  have q : Lim Z 1 x.q := by rw [Lim,pow_one]; have := h.cols; omega
  have d := h.den
  have m := h.time
  have a := h.accuracy
  have sz := ((((n.add r).add q).add d).add m).add a
  have u := small Z 1
  have t := small Z 2
  have N := n.add u
  have k : Lim Z 4 x.k := (a.add N.log).add (small Z 9)
  have H := m.badd k.log
  have J := H.badd k.log
  have K : Lim Z 40 x.K := ((N.mul k).add t).raise (by decide)
  have positions := (m.badd ((m.badd d.log).badd (J.badd K.log))).badd H
  have depthBound : Lim Z 4 (Program.depth x.n) :=
    ((small Z 120).mul n.log).add u
  have w := d.add d
  have digits := w.mul (cap_deg (n.raise (by decide)) (K.raise (by decide)) depthBound)
  have terms := (((u.add u).mul (n.mul digits)).add (u.mul w)).add (u.mul digits)
  have E : Lim Z 24 (width x.E) := (terms.log.log.badd positions).raise (by decide)
  have scan := (E.badd u.log).mul ((t.mul r).mul q)
  have prep := (scan.mul (terms.add u)).mul ((positions.add E).add u)
  have start := (((((sz.add k).add J).add K).add terms).add positions).add E
  have Q := ((r.mul q).mul (small Z 64)).log.bmul (t.log.bpow k)
  have lp := linear (r.raise (by decide)) ((((r.mul t).add q).add u).raise (by decide))
    (((Q.badd t.log).add u).raise (by decide))
  have hn := (h.states.trans (Nat.le_pow (by decide : 0 < 64)))
  have hq := (h.cols.trans (Nat.le_pow (by decide : 0 < 64)))
  refine ⟨sizing hn ((J.badd K.log).raise (by decide)) (K.raise (by decide)),
    r.raise (by decide),?_,(start.add prep).raise (by decide),lp.raise (by decide)⟩
  intro y hy
  have h' : Lim Z 40 (x.inner y) :=
    (((E.smaller (Count.width_mono hy)).badd q.log.log).badd u.log).raise (by decide)
  exact sizing hq ((h'.add h').log.raise (by decide)) (h'.raise (by decide))

theorem sign_size (U : A → Vec B) (hr : x.r = Fintype.card A)
    (hq : x.q = Fintype.card B) (hg : Bounds x Z) :
    Billed (signJobs x U) Z 71667 := by
  have hi : SearchBound (Fintype.card B) (radius x U) (radius x U) Z := by
    have h := hg.inner _ (Exec.Discounted.least_le U x.E)
    unfold Parameters.inner at h
    rw [hq] at h
    exact h
  have h := hg.column
  unfold signJobs
  refine Billed.plus (e:=71666) (scan_deg hg.preparation) ?_
  refine ledger_deg (d:=27668) hi _ (fun p => ?_)
  refine each_deg (e:=27604) hi.dim fun j => ?_
  have hn : Lim Z 64 (Fintype.card A) := hr ▸ hg.rowDim
  have hj := (((hn.mul (small Z 2)).add hi.dim).add (small Z 1))
  apply system_deg
  · simp only [Parameters.column,hr,hq] at h
    exact (system_bound le_rfl (Exec.Signed.column_size _ _ _ _ _ _ _)).trans h
  · exact hn.raise (by decide)
  · exact (hj.raise (show _ ≤ 1000 by decide)).smaller (Exec.Signed.column_size _ _ _ _ _ _ _).rows

theorem vector_size (hn : x.n = Fintype.card I) (hr : x.r = Fintype.card A)
    (hq : x.q = Fintype.card B) (hg : Bounds x Z) :
    Billed (vectorJobs first g x) Z 84750 := by
  have hi : SearchBound (Fintype.card I) x.J x.K Z := by rw [← hn];exact hg.outer
  apply Billed.raise (d:=84733) _ (by decide)
  refine (scan_deg hg.preparation).plus (ledger_deg (d:=71731) hi _ (fun p => ?_))
  exact each_deg hi.dim (fun i => sign_size x _ hr hq hg)

/-- Cost in the sequential model of the earlier implementation. Each
indexed operation is charged a scan of the storage and cubic arithmetic
on the word bound. Only requests on the branch taken are accumulated. -/
def timed (M a L : ℕ) : (I → ℕ) × ℕ :=
  let x := parameters g M a
  let run := (vector first g x).meter lpBackend fee
  let W := baseSize L ^ 25600 + 2
  let u := L+2+run.2
  (run.1, (u*W^9+1)^2 * (W^2+1)^3)

/-- A large uniform polynomial suffices here. -/
def budget (L : ℕ) := 2^33 * (baseSize L)^784000

/-- This also checks the width conditions in the bill, in particular
the dimensions, coefficients and intermediate LP iterates. -/
theorem billed (M a L : ℕ) (h : FitsInput (parameters g M a) (baseSize L)) :
    Billed (vector first g (parameters g M a)).spent (baseSize L) 84750 := by
  letI : Large (baseSize L) := ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  rw [(vector_runs first g _).bill]
  exact vector_size first g _ rfl rfl rfl (bounds _ h)

variable [Nonempty I]

set_option exponentiation.threshold 784000 in
theorem time_bound (M a L : ℕ) (h : FitsInput (parameters g M a) (baseSize L)) :
    (timed first g M a L).1 = result first g (parameters g M a) ∧
    (timed first g M a L).2 ≤ budget L := by
  let Z := baseSize L
  let y := parameters g M a
  let p := vector first g y
  have hz : 2^24 ≤ Z := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  letI : Large Z := ⟨hz⟩
  have hr := vector_runs first g y
  have hb : Billed p.spent Z 84750 := billed first g M a L h
  have hc : p.calls ≤ p.spent.total := by
    unfold p
    rw [hr.bill]
    exact hr.requests.1.le.trans hr.requests.2
  have hf : p.frames ≤ 9*p.calls+1 := (vector_live first g y).1
  have hu : L+2+(p.frames+p.spent.total) ≤ 12*Z^84800 := by
    have hs : p.spent.total ≤ Z^84800 := hb.1.raise (by decide)
    have hl : L+2 ≤ Z^84800 := (show L+2 ≤ Z from
      Nat.le_mul_of_pos_left _ (by decide : 0 < 2^24)).trans (Nat.le_pow (by decide))
    omega
  have hx : 2 ≤ Z := le_trans (by decide) hz
  have hy : 1 ≤ Z^84800 := Nat.one_le_pow _ _ (by omega)
  have e := Pivot.estimate (hx.trans (Nat.le_pow (by decide : 0 < 25600))) hy hu
  rw [← pow_mul,← pow_mul,← pow_add] at e
  rw [timed,meter_exact]
  exact ⟨hr.value,e⟩

variable [Nonempty A] {g : Source I A B} {G : Game I A B}

/-- Equality holds for the vector of binary numerators, before converting
them into reals. This theorem also applies to the two limiting objectives. -/
theorem source_eq {D M a : ℕ} (hg : Represents g G D M a) (L : ℕ)
    (h : FitsInput (parameters g M a) (baseSize L)) :
    (timed first g M a L).1 = Rises.Unit.answer first G D M a ∧
    (timed first g M a L).2 ≤ budget L := by
  obtain ⟨he,hb⟩ := time_bound first g M a L h
  exact ⟨he.trans (result_eq first hg),hb⟩

theorem timed_eq {d : Data I A B} (hg : Encodes d G) (M a L : ℕ)
    (h : FitsInput (parameters (ordinary d) M a) (baseSize L)) :
    (timed first (ordinary d) M a L).1 = Rises.Unit.answer first G d.den M a ∧
    (timed first (ordinary d) M a L).2 ≤ budget L :=
  source_eq first (ordinary_ok hg M a) L h

end PriceGames.Joint
