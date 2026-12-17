import PriceGames.BitCost.Theorem

/-! Standalone sparse search (Theorem 2.5). Only signed words cross
the oracle boundary. Evaluation of a word as an integer is part of
the specification. The algorithm never sends a dense expansion. -/

namespace PriceGames.SparseSearch
open Exec Cost Degree Route Ledger Pivot.Three
open Route.Plan (Runs ask issue live_ask)
open Live.IntegerSearch (Oracle Consistent gap)
variable {I : Type} [Fintype I]

def size (n J K : ℕ) := n + K + width J
def terms (n K : ℕ) := cap n K (Live.levels n + 1)

/-- Fixed width fields for exponents and signs, plus a continuation
bit per digit and one terminator per coordinate. -/
def capacity (n J K : ℕ) := n * (terms n K * (width (J+K)+2) + 1)

def Short (J K : ℕ) (w : I → Radix.Word) : Prop :=
  ∀ i, Radix.Fits (J+K) (w i) ∧ (w i).length ≤ terms (Fintype.card I) K

/-- Length with one bit for each list delimiter, one sign bit and a
fixed width exponent for each digit. -/
def bitsUsed (J K : ℕ) (w : I → Radix.Word) :=
  ∑ i, ((w i).length * (width (J+K)+2) + 1)

theorem wire_bound {J K : ℕ} {w : I → Radix.Word} (hw : Short J K w) :
    bitsUsed J K w ≤ capacity (Fintype.card I) J K := by
  unfold bitsUsed
  refine (Finset.sum_le_sum (fun i _ =>
    Nat.add_le_add_right (Nat.mul_le_mul_right (width (J+K)+2) (hw i).2) 1)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact le_rfl

def encode (J K : ℕ) (x : Vec I) : I → Radix.Word :=
  fun i => (x i).word (J+K) (terms (Fintype.card I) K)

theorem short (J K : ℕ) (x : Vec I) : Short J K (encode J K x) :=
  fun _ => Num.word_size _ _ _

noncomputable def decode (w : I → Radix.Word) := fun i => ⌊Radix.eval (w i)⌋

theorem encode_exact (J K : ℕ) {x : Vec I}
    (h : Simple (J+K) K (Live.levels (Fintype.card I)+1) (view x)) :
    decode (encode J K x) = fun i => ⌊view x i⌋ := by
  funext i
  exact congrArg Int.floor (Num.word_val (h i))

abbrev Reply (I : Type) := (I → Radix.Word) → I → Bool

/-- No restriction on an oracle away from legal sparse inputs. -/
def Implements (J K : ℕ) (o : Reply I) (L : Oracle I) : Prop :=
  ∀ w, Short J K w → o w = L (decode w)

variable (J K : ℕ) (o : Reply I)

def labels : Lab I := fun x => o (encode J K x)

theorem reflects {L : Oracle I} (h : Implements J K o L) :
    Reflects (J+K) K (Live.levels (Fintype.card I)+1)
      (labels J K o) (Live.IntegerSearch.lift L) := by
  intro x hx
  rw [labels,h _ (short _ _ _),encode_exact _ _ hx]
  rfl

/-- Charge for preparing an entire vector and recording the signs.
The answer itself is supplied by the external oracle. -/
def copyCost (n J K : ℕ) := (capacity n J K + 2)^5

def probe (x : Vec I) : Plan (I → Bool) :=
  convertResult (fun _ : Unit => labels J K o x)
    (ask (.scan (copyCost (Fintype.card I) J K)))

theorem probe_runs (x : Vec I) :
    Runs (probe J K o x) (labels J K o x) (Bill.scan (copyCost (Fintype.card I) J K)) :=
  changeResult (fun _ : Unit => labels J K o x) (issue (.scan _))

variable [LinearOrder I]

def program := compute J K (probe J K o)

def logbook := Pivot.Three.search (solver I) J K (labels J K o)

def queries := (logbook J K o).events.map (fun e => encode J K e.point)

theorem run :
    Runs (program J K o) (logbook J K o).price
      (ledgerCost J K (labels J K o) (fun _ => Bill.scan (copyCost (Fintype.card I) J K))) :=
  compute_runs (probe_runs J K o) J K

theorem records {L : Oracle I} (ho : Implements J K o L) :
    let n := Fintype.card I
    let d := Live.levels n
    let z := logbook J K o
    Simple (J+K) K (d+1) (view z.price) ∧
    (queries J K o).length = Pivot.count n (J+K) K ∧
    ∀ e ∈ z.events, Simple (J+K) K (d+1) (view e.point) := by
  intro n d z
  have h := Pivot.search_ok (Pivot.oracleOK I) J K (reflects J K o ho)
  unfold queries logbook
  rw [search_eq (Pivot.oracleOK I),List.length_map]
  unfold z logbook
  rw [search_eq (Pivot.oracleOK I)]
  exact ⟨h.2.1,h.2.2.1,fun e he => (h.2.2.2 e he).short⟩

/-- Integer correctness for the same word returned by the measured plan. -/
theorem answer_eq {L : Oracle I} (ho : Implements J K o L) :
    decode (encode J K (logbook J K o).price) = Live.IntegerSearch.search J K L := by
  rw [encode_exact _ _ (records J K o ho).1]
  unfold logbook
  rw [Joint.search_eq J K (reflects J K o ho)]
  rfl

set_option exponentiation.threshold 784000
set_option maxRecDepth 3000

private theorem depth {Z n : ℕ} [Large Z] (hn : Lim Z 64 n) :
    Lim Z 4 (Live.levels n + 1) := by
  rw [Live.levels,Nat.add_assoc]
  exact ((small Z 10).mul hn.log).add (small Z 2)

theorem sizes (n J K : ℕ) :
    let Z := baseSize (size n J K)
    SearchBound n J K Z ∧ Lim Z 400 (capacity n J K) ∧ Lim Z 2100 (copyCost n J K) := by
  intro Z
  have hn : Lim Z 1 (2*(n+1)) := by rw [Lim,pow_one]; unfold Z baseSize size; omega
  have hj : Lim Z 1 (width J) := by rw [Lim,pow_one]; unfold Z baseSize size; omega
  have hk : Lim Z 1 K := by rw [Lim,pow_one]; unfold Z baseSize size; omega
  have hm := hj.badd hk.log
  have h := sizing (n:=n) (J:=J) (K:=K) (B:=Z) (hn.raise (by decide : 1 ≤ 64))
    (hm.raise (by decide)) (hk.raise (by decide))
  have dim : Lim Z 64 n := h.dim
  have t := cap_deg dim (hk.raise (by decide)) (depth dim)
  have c : Lim Z 400 (capacity n J K) :=
    (dim.mul ((t.mul (hm.add (small Z 2))).add (small Z 1))).raise (by decide)
  exact ⟨h,c,((c.add (small Z 2)).pow 5).raise (by decide)⟩

theorem billed :
    Billed (program J K o).spent (baseSize (size (Fintype.card I) J K)) 71666 := by
  obtain ⟨h,_,hc⟩ := sizes (Fintype.card I) J K
  rw [(run J K o).bill]
  exact ledger_deg (d:=2101) (c:=fun _ => Bill.scan (copyCost (Fintype.card I) J K))
    h (labels J K o) (fun _ => scan_deg hc)

variable [Nonempty I]

/-- The same sequential allowance as the game solver, plus a final
copy of the answer. There is no charge for evaluating the oracle. -/
def timed : (I → Radix.Word) × ℕ :=
  let n := Fintype.card I
  let s := size n J K
  let W := (baseSize s)^25600 + 2
  let z := (program J K o).meter lpBackend fee
  let u := s+2+copyCost n J K+z.2
  (encode J K z.1,(u*W^9+1)^2 * (W^2+1)^3)

theorem time_bound :
    let s := size (Fintype.card I) J K
    (timed J K o).1 = encode J K (logbook J K o).price ∧
    (timed J K o).2 ≤ 2^33*(baseSize s)^784000 := by
  intro s
  let n := Fintype.card I
  let Z := baseSize s
  let p := program J K o
  have hz : 2^24 ≤ Z := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hr := run J K o
  have hb := billed J K o
  have hc : p.calls ≤ p.spent.total := by
    unfold p
    rw [hr.bill]
    exact hr.requests.1.le.trans hr.requests.2
  have hf : p.frames ≤ 7*p.calls+1 := by
    refine (compute_live _ le_rfl ?_ _).1
    intro x
    exact ((live_ask 3 (.scan (copyCost n J K))).map
      (fun _ : Unit => labels J K o x)).1
  have hu : s+2+copyCost n J K+(p.frames+p.spent.total) ≤ 12*Z^84800 := by
    have hs : p.spent.total ≤ Z^84800 := hb.1.raise (by decide)
    have hw : copyCost n J K ≤ Z^84800 := (sizes n J K).2.2.raise (by decide)
    have hl : s+2 ≤ Z^84800 := (show s+2 ≤ Z from
      Nat.le_mul_of_pos_left _ (by decide : 0 < 2^24)).trans (Nat.le_pow (by decide))
    omega
  have hx : 2 ≤ Z := le_trans (by decide) hz
  have hy : 1 ≤ Z^84800 := Nat.one_le_pow _ _ (by omega)
  have e := Pivot.estimate (hx.trans (Nat.le_pow (by decide : 0 < 25600))) hy hu
  rw [← pow_mul,← pow_mul,← pow_add] at e
  rw [timed,meter_exact]
  exact ⟨congrArg (encode J K) hr.value,e⟩

/-- The sparse-search guarantee. The same output works for every
consistent hypothesis of either sign. This list of probes is in
ledger order, with multiplicities. The sequential bound includes
the complete search and excludes only the oracle's own work. -/
def Specification (L : Oracle I) : Prop :=
  let n := Fintype.card I
  let Z := baseSize (size n J K)
  let ans := (timed J K o).1
  Short J K ans ∧ bitsUsed J K ans ≤ capacity n J K ∧
  (∀ w ∈ queries J K o, Short J K w ∧ bitsUsed J K w ≤ capacity n J K ∧ o w = L (decode w)) ∧
  (queries J K o).length ≤ Z^13000 ∧
  capacity n J K ≤ Z^400 ∧
  (timed J K o).2 ≤ 2^33 * Z^784000 ∧
  ∀ (S : Finset I) (h : Bool) (b : I → ℤ), (∀ i ∈ S, Sparse J K (b i : ℝ)) →
    Consistent S h b L → ∀ i ∈ S, gap h (b i) (decode ans i) ≤ 0

theorem sparse_search {L : Oracle I} (ho : Implements J K o L) :
    Specification J K o L := by
  have ht := time_bound J K o
  have hs := sizes (Fintype.card I) J K
  unfold Specification
  dsimp only
  rw [ht.1]
  refine ⟨short _ _ _,wire_bound (short _ _ _),?_,(records J K o ho).2.1.trans_le hs.1.calls,hs.2.1,ht.2,?_⟩
  · intro w hw
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hw
    exact ⟨short _ _ _,wire_bound (short _ _ _),ho _ (short _ _ _)⟩
  · intro S h b hb hc i hi
    rw [answer_eq J K o ho]
    exact Live.IntegerSearch.extremal J K L S h b hb hc i hi

/-- Every integer sign function admits the word interface. Decoding
here specifies the oracle's mathematical answer, outside the meter. -/
theorem arbitrary (L : Oracle I) :
    Specification J K (fun w => L (decode w)) L :=
  sparse_search J K _ (fun _ _ => rfl)

end PriceGames.SparseSearch
