import PriceGames.BitCost.Grouped

/-! Metered plans for price minimization and column tests. -/

/- VectorPlan -/
section
namespace PriceGames.Route
open Exec
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq A]
    [Nonempty B] [LinearOrder B] [LinearOrder I]

def matrixTable (U : A → Vec B) : Snapshot (A × B) Num :=
  save fun ij => U ij.1 ij.2

def matrixRead (t : Snapshot (A × B) Num) (i : A) (j : B) := readAt 0 t (i,j)

omit [Nonempty B] in
theorem matrix_stored (U : A → Vec B) : matrixRead (matrixTable U) = U := by
  funext i j
  rw [matrixRead,matrixTable,saved]

end PriceGames.Route
end

/- PivotGrid -/
section
namespace PriceGames.Pivot
open Degree Cost Ledger Program Exec Scale Layout
variable {B n m J K D t A : ℕ}

theorem volume_le (T : ℕ → ℕ) (k : ℕ) :
    volume T k ≤ 4^(k+1)*(Program.calls T k + 1) := by
  induction k with
  | zero => simp [volume,calls]
  | succ k ih =>
    rw [volume,calls,pow_succ]
    have h : 1 ≤ 4^(k+1) := Nat.one_le_pow _ _ (by decide)
    have e : 2*volume T k+1+1 ≤ 4^(k+1)*4*(1+calls T k) := by nlinarith
    calc
      _ ≤ 2+T k*(4^(k+1)*4*(1+calls T k)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ e) _
      _ ≤ _ := by nlinarith
end PriceGames.Pivot
end

/- AskLP -/
section
namespace PriceGames.Route
open Cost Plan
variable {α β γ I : Type}

@[simp] theorem visits_nil (g : α → Bill) :
    Bill.visits [] g = 0 := rfl
@[simp] theorem visits_one (x : α) (l : List α) (g : α → Bill) :
    Bill.visits (x::l) g = g x + Bill.visits l g := by
  exact Multiset.cons_bind x (l : Multiset α) g
theorem visits_add (x y : List α) (g : α → Bill) :
    Bill.visits (x++y) g = Bill.visits x g + Bill.visits y g := by
  exact Multiset.add_bind (x : Multiset α) (y : Multiset α) g
theorem visits_map (x : List α) (f : α → β) (g : β → Bill) :
    Bill.visits (x.map f) g = Bill.visits x (fun a => g (f a)) := by
  induction x <;> simp_all

def convertResult (f : α → β) (p : Plan α) : Plan β := do
  let x ← p
  return f x

theorem changeResult {p : Plan α} {x : α} {b : Bill} (f : α → β)
    (h : Runs p x b) : Runs (convertResult f p) (f x) b := h.thenRet

def splitAt (test : ℕ → Plan Bool) : ℕ → ℕ → ℕ → Plan ℕ
  | 0,_,u => pure u
  | n+1,l,u => do
    let m := (l+u)/2
    let v ← test m
    if v then splitAt test n m u else splitAt test n l m

theorem split_runs {test : ℕ → Plan Bool} {t : ℕ → Bool} {c : ℕ → Bill}
    (h : ∀ i, Runs (test i) (t i) (c i)) (k l u : ℕ) :
    Runs (splitAt test k l u) (Scale.bisect t k l u) (Bill.visits (Scale.visits t k l u) c) := by
  induction k generalizing l u with
  | zero => rw [splitAt,Scale.bisect,Scale.visits,visits_nil]; exact ret _
  | succ n ih =>
    rw [splitAt,Scale.bisect,Scale.visits]
    rw [visits_one]
    apply (h _).bind
    split <;> exact ih _ _

open LP Optimize

def minQuery [Fintype I] [DecidableEq I] (S : System I) (a : I → ℚ) (B : ℕ) :
    Plan ℤ :=
  let t := fun k : ℕ => convertResult (fun v => decide (k = 0) || (decide (k < 2*B+2) && v))
    (ask (.lp (restrict S a (-((k:ℤ)-B-1)))))
  convertResult (fun z : ℕ => -((z:ℤ)-B-2)) (splitAt t (width (2*B+2)) 0 (2*B+2))

theorem min_runs [Fintype I] [DecidableEq I] (S : System I) (a : I → ℚ) (B : ℕ) :
    Runs (minQuery S a B) (minimize rescale S a B)
      (Bill.visits (questions rescale S a B) Bill.system) := by
  let f := Radix.below B (fun t => rescale (restrict S a (-t)))
  let test := fun k : ℕ => convertResult (fun v => decide (k = 0) || (decide (k < 2*B+2) && v))
    (ask (.lp (restrict S a (-((k:ℤ)-B-1)))))
  have h (k : ℕ) : Runs (test k) (f k) (Bill.system (restrict S a (-((k:ℤ)-B-1)))) :=
    changeResult (fun v => decide (k = 0) || (decide (k < 2*B+2) && v))
      (issue (.lp (restrict S a (-((k:ℤ)-B-1)))))
  rw [questions,visits_map]
  exact changeResult (fun z : ℕ => -((z:ℤ)-B-2))
    (split_runs h (width (2*B+2)) 0 (2*B+2))

variable [Fintype I] [LinearOrder I] {r : ℕ}

def coordinates (r : ℕ) : List I → System (Space I r) → Plan (I → ℤ)
  | [],_ => pure fun _ => 0
  | i::l,S => do
    let t ← minQuery S (coordinate r i) (2*r)
    let y ← coordinates r l (restrict S (coordinate r i) t)
    return fun j => if j = i then t else y j

theorem coordinates_run (l : List I) (S : System (Space I r)) :
    Runs (coordinates r l S) (Optimize.select rescale l S)
      (Bill.visits (ties rescale l S) Bill.system) := by
  induction l generalizing S with
  | nil => rw [coordinates,Optimize.select,ties,visits_nil]; exact ret _
  | cons i l ih =>
    rw [coordinates,Optimize.select,ties,visits_add]
    apply (min_runs _ _ _).bind
    exact changeResult (fun y : I → ℤ => fun j => if j = i then _ else y j) (ih _)

def optQuery (r : ℕ) (w : Exec.Key I r → ℚ) : Plan (I → ℤ) := do
  let t ← minQuery (constraints I r) (objective w) (load w (6*r))
  coordinates r (Finset.univ.sort (· ≤ ·)) (restrict (constraints I r) (objective w) t)

abbrev solver (I : Type) [Fintype I] [LinearOrder I] : Exec.Solver I :=
  market fun _ => rescale

theorem opt_runs (w : Exec.Key I r → ℚ) :
    Runs (optQuery r w) (solver I r w) (Bill.visits (probes rescale w) Bill.system) := by
  rw [optQuery,probes,visits_add]
  apply (min_runs _ _ _).bind
  exact coordinates_run _ _

end PriceGames.Route
end

/- PivotGame -/
section
namespace PriceGames.Pivot
open Exec Cost Route Ledger Program
open Discount (bits bits_pos)
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq A]
  [Nonempty A] [Nonempty B] [LinearOrder B] [LinearOrder I]

omit [LinearOrder I] in
theorem wide (m K : ℕ) {x : I → ℝ} (h : Simple m K (Live.levels (Fintype.card I)+1) x) :
    Simple m K (depth (Fintype.card I)) x := by
  intro i
  apply (h i).extend
  unfold cap budget depth Live.levels width
  apply Nat.mul_le_mul_right;omega

theorem oracleOK (I : Type) [Fintype I] [LinearOrder I] : MarketOK (solver I) :=
  Optimize.market_ok (fun _ => LP.rescale_ok)
end PriceGames.Pivot
end

/- ReplaceLP -/
section
namespace PriceGames.Route
open Cost Exec

abbrev Feasibility := ∀ (V : Type) [Fintype V] [DecidableEq V], LP.Test V

def AccurateLP (f : Feasibility) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], LP.Correct (f V)

variable {α : Type} {f : Feasibility}

def dispatch (f : Feasibility) : Request α → α
  | .scan _ => ()
  | @Request.lp V _ _ S => f V S
  | @Request.count _L _F _ _ _ _ K W P m a w s => Radix.count m K W P a w s

theorem dispatch_eq (h : AccurateLP f) (q : Request α) : dispatch f q = q.answer := by
  cases q with
  | scan => rfl
  | count => rfl
  | @lp V _ _ S =>
    exact Bool.eq_iff_iff.mpr ((h V S).trans (LP.rescale_ok S).symm)
end PriceGames.Route
end

/- Metered -/
section
namespace PriceGames.Route
open Exec Cost

abbrev Fee := {α : Type} → Request α → ℕ

namespace Plan

def meter (f : Feasibility) (c : Fee) : {α : Type} → Plan α → α × ℕ
  | _,.stop a => (a,1)
  | _,.step q next =>
    let z := meter f c (next (dispatch f q))
    (z.1,1+c q+z.2)
  | _,@Plan.many _ _I _β _ _ _ d tasks next =>
    let t := save fun i => toLex (meter f c (tasks i))
    let u := fun i => ofLex (readAt (toLex (d,0)) t i)
    let z := meter f c (next fun i => (u i).1)
    (z.1,1+(∑ i, (u i).2)+z.2)

end Plan
end PriceGames.Route
end

/- ThreeGrid -/
section
namespace PriceGames.Pivot.Three
open Exec Cost Degree Ledger Program Scale Layout
variable {B n m J K D t A : ℕ} [Large B]

theorem linear {n c d : ℕ} (hn : Lim B 931 n) (hc : Lim B 940 c) (hd : Lim B 15250 d) :
    Lim B 25590 (lpSize n c d) := by
  have one := small B 1
  have n1 := hn.add one
  have c1 := hc.add one
  have b := hd.add (hd.mul n1)
  have e := b.add one
  have a := (hc.add hn).log.add (e.add e)
  have z := (hn.log.mul hn).add (a.mul hn)
  have t := (z.add ((hn.log.add (e.add z)).add one)).add one
  have M := (t.add b).add one
  have F := n1.log.add (((M.add one).add z).add one)
  have T := n1.mul (((n1.log.add F).add one).mul (small B 2))
  have R := (((small B 12).mul (c1.add one)).mul ((n1.add one).pow 3)).pow 2
  have L := (((small B 3).mul n1).mul (R.pow 2)).log
  have W := M.add ((T.add one).mul L)
  exact (((((hn.add hc).add hd).add T).add (T.mul R)).add W).raise (by decide)

theorem market {n r d : ℕ} (hn : Lim B 64 n) (hr : Lim B 239 r) (hd : Lim B 14303 d) :
    Lim B 25600 (marketLoad n r d) := by
  have t := small B 2
  have u := small B 1
  have e := (((t.mul hn).add u).mul ((t.mul hr).add u)).pow 3
  have b := ((e.log.add (hd.add (hd.mul e))).add
    (((small B 6).mul hr).add t).log).add (small B 3)
  have c := (((hn.mul t).add (e.mul (small B 3))).add u).add hn
  have l := linear ((hn.add e).raise (show _ ≤ 931 by decide)) (c.raise (by decide))
    ((b.add u).raise (by decide))
  exact ((e.add ((hn.add u).mul (b.add t))).add l).raise (by decide)

theorem cap_deg (hn : Lim B 64 n) (hk : Lim B 101 K) (hD : Lim B 4 D) :
    Lim B 171 (cap n K D) := by
  simp only [cap,Program.budget,Nat.sub_zero]
  exact hD.mul (((small B 2).mul ((small B 2).mul hk)).mul hn)

structure GridBound (n m K D t A B : ℕ) : Prop where
  steps : Lim B 320 (scales n m A)
  layouts : Lim B 200 (shapes n D)
  price : Lim B 239 (Ledger.ref n A)
  words : Lim B 480 (cutTerms n A K D)
  fields : Lim B 67 (2*factor n)
  pos : Lim B 77 (width (m+pad A))
  limit : Lim B 76 (width m)
  budget : Lim B 101 K
  money : Lim B 14303 (purseBits n m K D t)

theorem grid_deg (hn : Lim B 64 n) (hm : Lim B 76 (width m)) (hk : Lim B 101 K)
    (hD : Lim B 4 D) (ht : Lim B 14300 t) (hb : Lim B 171 A) :
    GridBound n m K D t A B := by
  have u := small B 1
  have z := small B 2
  have y := (small B 16).mul hb
  have g := hm.badd y.log.log
  have C := (hn.mul hb).add u
  have a := C.mul (g.add z)
  have w := z.mul ((hn.pow 2).mul ((hD.mul hn).add u))
  have r := ((small B 128).mul (hn.add u)).mul (y.add u)
  have k := C.mul ((z.mul (y.add u)).add u)
  have q := (small B 64).mul (hn.add u)
  have v := hn.log.add (hm.mul (z.mul hk))
  have e := (z.add ((small B 3).mul v)).add hD.log
  have l := (e.add ((small B 22).mul ht)).add u
  have f := ((q.mul (z.mul ((cap_deg hn hk hD).add k))).add (z.mul r))
  exact ⟨a.raise (by decide),w.raise (by decide),r,f.raise (by decide),z.mul q,g,hm,hk,l⟩

omit [Large B] in
theorem first_deg (hn : 2*(n+1) ≤ B^64) : Lim B 64 n := by unfold Lim; omega

structure SearchBound (n J K B : ℕ) : Prop where
  dim : Lim B 64 n
  calls : Lim B 13000 (count n (J+K) K)
  nodes : Lim B 14300 (size n (J+K) K)
  grid : ∀ A ≤ cap n K (Live.levels n+1),
    GridBound n (J+K) K (Live.levels n+1) (size n (J+K) K) A B

theorem sizing (hn : 2*(n+1) ≤ B^64) (hm : Lim B 76 (width (J+K))) (hk : Lim B 101 K) :
    SearchBound n J K B := by
  let m := J+K
  have h := first_deg hn
  have u := small B 1
  have y : Lim B 64 (2*(n+1)) := hn
  have D : Lim B 4 (Live.levels n + 1) := by
    rw [Live.levels,Nat.add_assoc]
    exact ((small B 10).mul h.log).add (small B 2)
  have v := h.log.add (hm.mul ((small B 2).mul hk))
  have e := ((small B 2).add ((small B 3).mul v)).add D.log
  have r := (small B (2^20)).add ((small B 65536).mul e)
  have c : Lim B 13000 (count n m K) :=
    (((small B 2).mul r).mul (y.pow 200)).smaller (Live.probes n m K) |>.raise (by decide)
  have pp : Lim B 1281 (4^(Live.levels n+1)) := by
    rw [Live.levels, Nat.add_assoc,pow_add,show (4:ℕ) = 2^2 from rfl,← pow_mul,
      show 2*(10*width n) = width n * 20 by omega,pow_mul]
    exact ((y.smaller (upper_width n)).pow 20).mul (small B 16)
  have z : Lim B 14300 (size n m K) :=
    (u.add ((pp.mul (c.add u)).smaller (volume_le _ _))).raise (by decide)
  exact ⟨h,c,z,fun _ ha => grid_deg h hm hk D z
    ((cap_deg h hk D).smaller ha)⟩

end PriceGames.Pivot.Three
end

/- ThreeBounds -/
section
namespace PriceGames.Pivot.Three
open Exec Layout Finset
variable {I : Type*} {D : ℕ}

set_option maxHeartbeats 500000 in
theorem cut_slots [Fintype I] (a : Script I) (H : Exec.History I) (p : Vec I)
    (B j : ℕ) (s : Shape I (D+1)) :
    Fintype.card (Cell Axis (refineCuts (cuts a H p B j s))) ≤
      (2*(9*a.size + 9*(2*Ledger.ref (Fintype.card I) B+1))+1)^3 :=
  (cells _).trans (Nat.pow_le_pow_left (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (cut_size a H p B j s)) 1) _)

end PriceGames.Pivot.Three
end

/- GapBudget -/
section
namespace PriceGames.Gap

def passes (b d n : ℕ) := if n ≤ b*d then n else b*d+d

theorem passes_le (b d n : ℕ) : passes b d n ≤ (b+1)*d := by
  rw [add_mul,one_mul]
  unfold passes
  split <;> omega

def work (b d m : ℕ) : ℕ → List ℕ → ℕ
  | i, [] => passes b d (m-i)
  | i, j::js => passes b d (j-i) + 1 + work b d m (j+1) js

theorem work_le (b d m i : ℕ) (js : List ℕ) :
    work b d m i js ≤ (js.length+1)*((b+1)*d) + js.length := by
  induction js generalizing i with
  | nil => simpa [work] using passes_le b d (m-i)
  | cons j js ih =>
    rw [work,List.length_cons,Nat.succ_mul]
    have h := passes_le b d (j-i)
    specialize ih (j+1)
    omega

/-- The event bound counts positions, even if signs at a position cancel. -/
theorem event_bound {F : Type*} [Fintype F] {W : ℕ} {w : F → Radix.Word}
    (hw : ∀ f, (w f).length ≤ W) (m : ℕ) :
    ((Radix.events w m).sort (· ≤ ·)).length ≤ Fintype.card F * W := by
  have h := Radix.count_runs hw m
  rw [Radix.runs,Radix.blocks_length] at h
  omega

end PriceGames.Gap

namespace PriceGames.Pivot.Three
open Exec Layout
variable {W J : ℕ} {S : Finset Num}

def routeWork (m K H J W : ℕ) (r : Cell Axis (refineCuts S)) :=
  let w := fun z => (limit r z).word J (W+1)
  Gap.work (width H) (Fintype.card Lane*K+1) m 0 ((Radix.events w m).sort (· ≤ ·))

theorem routeWork_bound (m K H J W : ℕ) (r : Cell Axis (refineCuts S)) :
    routeWork m K H J W r ≤
      (6*(W+1)+1)*((width H+1)*(6*K+1)) + 6*(W+1) := by
  have h := Gap.event_bound (w:=fun z => (limit r z).word J (W+1))
    (fun z => (Num.word_size _ _ _).2) m
  rw [show Fintype.card (Axis × Bool) = 6 by simp [Axis]] at h
  unfold routeWork
  rw [show Fintype.card Lane = 6 by simp [Lane,Bids.Choice]]
  exact (Gap.work_le _ _ _ _ _).trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ h)) h)

end PriceGames.Pivot.Three
end

/- Frames -/
section
namespace PriceGames.Route.Plan
open Exec
variable {α β I : Type} {p : Plan α} {k : α → Plan β} {r : ℕ}

def frames : {α : Type} → Plan α → ℕ
  | _,.stop _ => 1
  | _,.step q next => 1 + frames (next q.answer)
  | _,@Plan.many _ _I _β _ _ _ _ tasks next =>
    1 + (∑ i, frames (tasks i)) + frames (next fun i => execute (tasks i))

theorem bind_counts (p : Plan α) (k : α → Plan β) :
    calls (p >>= k) = calls p + calls (k p.execute) ∧
    frames (p >>= k) + 1 = frames p + frames (k p.execute) := by
  change calls (chain p k) = _ ∧ frames (chain p k) + 1 = _
  induction p with
  | stop a => simp [chain,calls,frames,execute,add_comm]
  | step q next ih =>
    simp only [chain,calls,frames,execute]
    have h := ih q.answer k
    omega
  | many d tasks next _ ih =>
    simp only [chain,calls,frames,execute,saved]
    have h := ih (fun i => execute (tasks i)) k
    omega

/-- Budget used at table depth r. A sequential continuation can reuse
the depth of the table just finished. -/
def Fit (r : ℕ) (p : Plan α) : Prop := p.frames ≤ (2*r+1)*p.calls+1

/-- The positive request bound will pay for one table entry. -/
def Live (r : ℕ) (p : Plan α) : Prop := Fit r p ∧ 0 < p.calls

theorem fit_ret (r : ℕ) (x : α) : Fit r (pure x : Plan α) := by
  change Fit r (.stop x)
  simp [Fit,frames,calls]

theorem live_ask (r : ℕ) (q : Request α) : Live r (ask q) := by
  simp [Live,Fit,ask,frames,calls]

theorem Fit.bind (hp : Fit r p) (hk : ∀ a, Fit r (k a)) : Fit r (p >>= k) := by
  have h := hk p.execute
  unfold Fit at *
  obtain ⟨hc,hf⟩ := bind_counts p k
  rw [hc,mul_add]
  omega

theorem Live.bind (hp : Live r p) (hk : ∀ a, Fit r (k a)) : Live r (p >>= k) :=
  ⟨hp.1.bind hk,by rw [(bind_counts p k).1]; exact Nat.add_pos_left hp.2 _⟩

theorem Fit.then_live (hp : Fit r p) (hk : ∀ a, Live r (k a)) : Live r (p >>= k) :=
  ⟨hp.bind fun a => (hk a).1,by rw [(bind_counts p k).1]; exact Nat.add_pos_right _ (hk _).2⟩

theorem Fit.map (h : Fit r p) (f : α → β) : Fit r (convertResult f p) :=
  h.bind fun _ => fit_ret r _

theorem Live.map (h : Live r p) (f : α → β) : Live r (convertResult f p) :=
  h.bind fun _ => fit_ret r _

theorem live_table [Fintype I] [Nonempty I] [DecidableEq I] [LinearOrder β]
    (d : β) {f : I → Plan β} (h : ∀ i, Live r (f i)) : Live (r+1) (table d f) := by
  have hp : 0 < ∑ i, calls (f i) := Finset.sum_pos (fun i _ => (h i).2) Finset.univ_nonempty
  have hb : ∑ i, frames (f i) ≤ (2*r+2) * ∑ i, calls (f i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => (h i).1.trans ?_
    rw [show 2*r+2 = 2*r+1+1 from rfl,add_mul (2*r+1),one_mul]
    exact Nat.add_le_add_left (h i).2 _
  simp only [Live,Fit,table,calls,frames,add_zero]
  refine ⟨?_,hp⟩
  rw [show 2*(r+1)+1 = 2*r+2+1 by omega,add_mul (2*r+2),one_mul]
  omega

end PriceGames.Route.Plan
end

/- AskWeights -/
section
namespace PriceGames.Route
open Cost Exec Ledger Layout Scale
open Plan (Runs ask issue)
variable {I : Type} [Fintype I] [DecidableEq I]

def addUp (f : I → Plan ℚ) : Plan ℚ :=
  convertResult (fun y : I → ℚ => ∑ i, y i) (Plan.table 0 f)

theorem addUp_runs {f : I → Plan ℚ} {v : I → ℚ} {c : I → Bill}
    (h : ∀ i, Runs (f i) (v i) (c i)) : Runs (addUp f) (∑ i, v i) (Bill.each I c) :=
  changeResult (fun y : I → ℚ => ∑ i, y i) (Plan.batch 0 h)

section
end
end PriceGames.Route
end

/- AskScale -/
section
namespace PriceGames.Route
open Cost Exec Scale Ledger
open Plan (Runs ret ask issue)
variable {I : Type} [Fintype I] [DecidableEq I]
abbrev Probe (I : Type) := Vec I → ℕ → Plan (Snapshot I ℤ)

def far (probe : Probe I) (p : Vec I) (B k j : ℕ) : Plan Bool :=
  convertResult (fun a => check B k (fun _ => a) j) (probe p j)

def refinePrice (probe : Probe I) (B bits : ℕ) : ℕ → Vec I → ℕ → Plan (Vec I)
  | 0,p,_ => pure p
  | f+1,p,k => do
    let test := far probe p B k
    let ok ← test 0
    if ok then
      let j ← splitAt test bits 0 k
      let v ← probe p j
      let z := save (advance p B j (readAt 0 v))
      let y := readAt 0 z
      if j-pad B = 0 then pure y else refinePrice probe B bits f y (j-pad B)
    else pure p

theorem refine_runs {probe : Probe I} {o : Ask I} {c : Vec I × ℕ → Bill}
    (h : ∀ p j, Runs (probe p j) (o p j) (c (p,j))) (B bits f : ℕ) (p : Vec I) (k : ℕ) :
    Runs (refinePrice probe B bits f p k) (seek o B bits f p k)
      (Bill.visits (scalesUsed o B bits f p k) c) := by
  induction f generalizing p k with
  | zero =>
    simp only [refinePrice,seek,seekData,saved,scalesUsed,visits_nil]
    exact ret _
  | succ f ih =>
    have ht (j : ℕ) : Runs (far probe p B k j) (check B k (o p) j) (c (p,j)) :=
      changeResult (fun a => check B k (fun _ => a) j) (h p j)
    rw [refinePrice,seek_step,scalesUsed,visits_one]
    apply (ht 0).bind
    split
    · rw [visits_add,visits_map]
      apply (split_runs ht bits 0 k).bind
      rw [visits_one]
      apply (h p _).bind
      simp only [saved]
      split
      · rw [visits_nil]; exact ret _
      · exact ih _ _
    · rename_i hf
      simp only [hf, if_false, visits_nil]
      exact ret _

section
end
end PriceGames.Route
end

/- LocalFrames -/
section
namespace PriceGames.Route
open Plan LP Optimize
variable {I : Type} {r : ℕ}

theorem fit_split {t : ℕ → Plan Bool} (h : ∀ j, Fit r (t j)) (n l u : ℕ) :
    Fit r (splitAt t n l u) := by
  induction n generalizing l u with
  | zero => rw [splitAt]; exact fit_ret _ _
  | succ n ih =>
    rw [splitAt]
    apply Fit.bind (h _)
    intro v
    split <;> exact ih _ _

theorem live_split {t : ℕ → Plan Bool} (h : ∀ j, Live r (t j)) {n : ℕ}
    (hn : 0 < n) (l u : ℕ) : Live r (splitAt t n l u) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [splitAt]
    apply Live.bind (h _)
    intro v
    split <;> exact fit_split (fun j => (h j).1) _ _ _

theorem live_min [Fintype I] [DecidableEq I] (r : ℕ) (S : System I) (a : I → ℚ) (B : ℕ) :
    Live r (minQuery S a B) := by
  unfold minQuery
  apply Live.map
  exact live_split (fun _ => (live_ask r _).map _) (width_pos _) _ _

variable [Fintype I] [LinearOrder I]

theorem fit_coords (r R : ℕ) (l : List I) (S : System (Space I R)) :
    Fit r (coordinates R l S) := by
  induction l generalizing S with
  | nil => rw [coordinates]; exact fit_ret _ _
  | cons i l ih =>
    rw [coordinates]
    apply Fit.bind (live_min r _ _ _).1
    intro t
    exact (ih _).bind fun _ => fit_ret _ _

theorem live_opt (r R : ℕ) (w : Exec.Key I R → ℚ) : Live r (optQuery R w) :=
  (live_min r _ _ _).bind fun _ => fit_coords r _ _ _

open Exec Scale Ledger

omit [LinearOrder I] in
theorem fit_refine [DecidableEq I] {probe : Probe I}
    (h : ∀ p j, Fit r (probe p j)) (B bits n : ℕ) (p : Vec I) (k : ℕ) :
    Fit r (refinePrice probe B bits n p k) := by
  induction n generalizing p k with
  | zero => rw [refinePrice]; exact fit_ret _ _
  | succ n ih =>
    rw [refinePrice]
    have hf : ∀ j, Fit r (far probe p B k j) := fun _ => (h _ _).map _
    apply Fit.bind (hf _)
    intro ok
    split
    · apply Fit.bind (fit_split hf _ _ _)
      intro j
      apply Fit.bind (h p j)
      intro v
      dsimp only
      split
      · exact fit_ret _ _
      · exact ih _ _
    · exact fit_ret _ _

end PriceGames.Route
end

/- ThreeLocal -/
section
namespace PriceGames.Pivot.Three
open Exec Cost Layout Ledger Scale Route
open Route.Plan (Runs ask issue Fit fit_ret live_ask live_table)
variable {I : Type} [Fintype I] [LinearOrder I]

def dummyWork (m K : ℕ) :=
  Gap.work (width 0) (2*K+1) m 0
    ((Radix.events (fun _ : Empty => []) m).sort (· ≤ ·))

def cellWork {S : Finset Num} (m K J W P nodes : ℕ) (u : Cell Axis (refineCuts S)) :=
  let H := W+1+P
  let q := Fintype.card (Count.State Lane Field K H)
  let qd := Fintype.card (Count.State Bool Empty K 0)
  let p := routeWork m K H J W u
  let d := 6*K+1
  (q + qd + 1) * ((p + dummyWork m K + 2) * (128*(d+1))) +
    (nodes + W + P + width J + width m + K + 1)

def uses (solve : Solver I) (m K D B : ℕ) (e : Visit I) :=
  scalesUsed (request solve m K D (e.level+1) B e.history e.ledger)
    B (width (m+pad B)) (Fintype.card I * B + 1) 0 (m+pad B)

section
variable {X : Type} [Fintype X] [LinearOrder X] (m K D B : ℕ)
    (e : Visit X) (p : Vec X) (j : ℕ)

def weightCost : Bill :=
  let N := Fintype.card X
  Bill.each (Fast.Index X B j) fun _ => Bill.each (Shape X (D+1)) fun s =>
    Bill.each (Cell Axis (refineCuts (Pivot.cuts e.ledger e.history p B j s))) fun u =>
      Bill.scan (cellWork m K (m+pad B) (cutTerms N B K (D+1)) (2*factor N) e.ledger.size u)

def entries (k : Fast.Index X B j) : Plan ℚ :=
  let N := Fintype.card X
  let W := cutTerms N B K (D+1)
  addUp fun s : Shape X (D+1) =>
    addUp fun u : Cell Axis (refineCuts (Pivot.cuts e.ledger e.history p B j s)) =>
      convertResult (fun _ : Unit => (Three.tally m K (m+pad B) (W+1) (factor N) s u : ℚ) *
        share m K e.ledger (e.level+1) e.history p B j k s (liftCell u))
        (ask (.scan (cellWork m K (m+pad B) W (2*factor N) e.ledger.size u)))

def weights : Plan (Fast.Index X B j → ℚ) :=
  Plan.table 0 (entries m K D B e p j)

theorem weights_run : Runs (weights m K D B e p j)
    (charges m K D e.ledger (e.level+1) e.history p B j) (weightCost m K D B e p j) := by
  apply Plan.batch
  intro k
  dsimp only [entries,charges]
  apply addUp_runs
  intro s
  unfold sumCells
  apply addUp_runs
  intro u
  exact changeResult (fun _ : Unit => (tally m K (m+pad B)
    (cutTerms (Fintype.card X) B K (D+1)+1) (factor (Fintype.card X)) s u : ℚ) *
    share m K e.ledger (e.level+1) e.history p B j k s (liftCell u))
    (issue (.scan (cellWork m K (m+pad B) (cutTerms (Fintype.card X) B K (D+1))
      (2*factor (Fintype.card X)) e.ledger.size u)))

def scaleJobs (m K D B : ℕ) (e : Visit X) (x : Vec X × ℕ) : Bill :=
  let w := charges m K D e.ledger (e.level+1) e.history x.1 B x.2
  weightCost m K D B e x.1 x.2 +
    Bill.each X fun _ => Bill.visits (Optimize.probes LP.rescale w) Bill.system

/-- Use a full tie search for each returned coordinate, as in the upper
bound. Reusing its vector output is an optional saving. -/
def localLP : Plan (Snapshot X ℤ) := do
  let w ← weights m K D B e p j
  convertResult save (Plan.table 0 fun i : X =>
    convertResult (fun x : X → ℤ => x i) (optQuery (rangeSize (Fintype.card X) B j) w))

theorem local_runs :
    Runs (localLP m K D B e p j)
      (request (solver X) m K D (e.level+1) B e.history e.ledger p j)
      (scaleJobs m K D B e (p,j)) := by
  rw [localLP,request,saved,scaleJobs]
  apply (weights_run m K D B e p j).bind
  apply changeResult
  apply Plan.batch
  intro i
  exact changeResult (fun x : X → ℤ => x i) (opt_runs _)

end
section
variable {X : Type} [Fintype X] [LinearOrder X]

def offer (m K D n : ℕ) (H : History X) (a : Script X) : Plan (Vec X) :=
  let N := Fintype.card X
  let B := Program.budget N (2*K) (D+1) n
  let probe := localLP m K D B ⟨n,H,a,0⟩
  let y := refinePrice probe B (width (m+pad B)) (N*B+1) 0 (m+pad B)
  convertResult (fun p : Vec X => readAt 0 (save fun i => (p i).shorten m (cap N K (D+1)))) y

def offerCost (m K D : ℕ) (e : Visit X) :=
  let B := Program.budget (Fintype.card X) (2*K) (D+1) e.level
  Bill.visits (uses (solver X) m K D B e) (scaleJobs m K D B e)

theorem offer_runs (m K D : ℕ) (e : Visit X) :
    Runs (offer m K D e.level e.history e.ledger)
      (propose (solver X) m K D e.level e.history e.ledger) (offerCost m K D e) := by
  let N := Fintype.card X
  let B := Program.budget N (2*K) (D+1) e.level
  have h := refine_runs (c:=scaleJobs m K D B e)
    (local_runs m K D B e) B (width (m+pad B)) (N*B+1) 0 (m+pad B)
  exact changeResult (fun p : Vec X => readAt 0 (save fun i => (p i).shorten m (cap N K (D+1)))) h

end
theorem live_local [Nonempty I] (m K D B : ℕ) (e : Visit I) (p : Vec I) (j : ℕ) :
    Plan.Live 3 (localLP m K D B e p j) := by
  unfold localLP
  apply Plan.Live.bind
  · unfold weights
    apply live_table (r:=2)
    intro k
    unfold entries addUp
    apply Plan.Live.map
    apply live_table (r:=1)
    intro s
    apply Plan.Live.map
    apply live_table (r:=0)
    intro u
    apply Plan.Live.map
    exact live_ask 0 _
  · intro w
    apply Fit.map
    exact (live_table (r:=2) _ (fun _ => (live_opt 2 _ _).map _)).1

theorem fit_offer [Nonempty I] (m K D n : ℕ) (H : History I) (a : Script I) :
    Fit 3 (offer m K D n H a) :=
  (fit_refine (live_local m K D _ _ · · |>.1) _ _ _ _ _).map _

end PriceGames.Pivot.Three
end

/- ThreeBill -/
section
namespace PriceGames.Pivot.Three
open Cost Cost.Bill Degree Exec Layout
def Billed (b : Bill) (B d : ℕ) :=
  Lim B d b.total ∧ ∀ j ∈ b, j.checked (B^25600)

variable {X : Type*} {B d e : ℕ} {b c : Bill}

theorem bind_deg {s : Multiset X} {f : X → Bill} (h : Lim B d s.card)
    (hf : ∀ x ∈ s, Billed (f x) B e) : Billed (s.bind f) B (d+e) := by
  constructor
  · have t : Lim B e (B^e) := le_rfl
    exact (h.mul t).smaller (total_bind s f _ (fun x hx => (hf x hx).1))
  · intro j hj
    obtain ⟨x,hx,hj⟩ := Multiset.mem_bind.mp hj
    exact (hf x hx).2 j hj

theorem each_deg [Fintype X] (h : Lim B d (Fintype.card X)) {f : X → Bill}
    (hf : ∀ x, Billed (f x) B e) : Billed (each X f) B (d+e) :=
  bind_deg h (fun x _ => hf x)

theorem visits_deg {s : List X} {f : X → Bill} (h : Lim B d s.length)
    (hf : ∀ x ∈ s, Billed (f x) B e) : Billed (visits s f) B (d+e) :=
  bind_deg h (by simpa using hf)

variable [Large B]

theorem Billed.raise (h : Billed b B d) (a : d ≤ e) : Billed b B e :=
  ⟨h.1.raise a,h.2⟩

theorem Billed.plus (h : Billed b B d) (k : Billed c B e) : Billed (b+c) B (max d e + 1) := by
  refine ⟨?_,fun j hj => (Multiset.mem_add.mp hj).elim (h.2 j) (k.2 j)⟩
  rw [total_add]
  exact h.1.add k.1

theorem scan_deg {n : ℕ} (h : Lim B d n) (hd : d ≤ 25600 := by decide) :
    Billed (scan n) B (d+1) := by
  refine ⟨?_,(valid_scan (h.raise hd)).2⟩
  simp only [scan,total,Multiset.map_singleton,Multiset.sum_singleton]
  exact ((show Lim B 0 1 by simp [Lim]).add h).raise (by omega)

theorem system_deg {V : Type*} [Fintype V] [DecidableEq V] {S : LP.System V}
    (h : systemSize S ≤ B^25600) (hn : Lim B 1000 (Fintype.card V))
    (hc : Lim B 1000 S.card) : Billed (system S) B 27604 := by
  have u := small B 1
  have ht : Lim B 25600 (lpRows (Fintype.card V) S.card (LP.maxBits S) +
      lpUpdates (Fintype.card V) S.card (LP.maxBits S)) := by
    unfold systemSize lpSize at h
    unfold Lim
    omega
  refine ⟨?_,(system_ok h).2⟩
  simpa only [system,total,Multiset.map_singleton,Multiset.sum_singleton] using
    ((((hn.add u).mul (hc.add u)).mul (ht.add u)).raise (e:=27604) (by decide))

theorem dummy_deg (m K : ℕ) (hk : Lim B 101 K) : Lim B 110 (dummyWork m K) := by
  have h := Gap.work_le (width 0) (2*K+1) m 0
    ((Radix.events (fun _ : Empty => []) m).sort (· ≤ ·))
  have hl := Gap.event_bound (w:=fun _ : Empty => []) (W:=0) (fun _ => le_rfl) m
  simp only [Nat.mul_zero,Nat.le_zero] at hl
  rw [hl,zero_add,one_mul,add_zero] at h
  exact ((((small B 0).log.add (small B 1)).mul (((small B 2).mul hk).add (small B 1))).raise
    (show _ ≤ 110 by decide)).smaller h

theorem cell_deg {m K W P J nodes : ℕ} {S : Finset Num} (u : Cell Axis (refineCuts S))
    (hm : Lim B 76 (width m)) (hk : Lim B 101 K) (hw : Lim B 480 W)
    (hp : Lim B 67 P) (hj : Lim B 77 (width J)) (ht : Lim B 14300 nodes) :
    Billed (scan (cellWork m K J W P nodes u)) B 14310 := by
  have one := small B 1
  have two := small B 2
  have hh := (hw.add one).add hp
  have q := ((hk.add one).pow 6).mul (((two.mul hh).add one).pow 6)
  have qd : Lim B 204 (Fintype.card (Count.State Bool Empty K 0)) := by
    rw [Count.states]
    simpa using ((hk.add one).pow 2)
  have t := (small B 6).mul (hw.add one)
  have v := ((small B 6).mul hk).add one
  have p := (((t.add one).mul ((hh.log.add one).mul v)).add t).smaller
    (routeWork_bound m K (W+1+P) J W u)
  have y := (p.add (dummy_deg m K hk)).add two
  have run := ((q.add qd).add one).mul (y.mul ((small B 128).mul (v.add one)))
  have fields := (((((ht.add hw).add hp).add hj).add hm).add hk).add one
  dsimp only [cellWork]
  rw [states]
  exact scan_deg ((run.add fields).raise (e:=14309) (by decide))

end PriceGames.Pivot.Three
end

/- AskPrice -/
section
namespace PriceGames.Route
open Cost Exec Ledger Program
open Plan (Runs ret ask issue)
variable {I : Type} [Fintype I] [LinearOrder I]

abbrev Labels (I : Type) := Vec I → Plan (I → Bool)
end PriceGames.Route
end

/- SearchFrames -/
section
namespace PriceGames.Route
open Plan Exec Program Cost
variable {I : Type} {r : ℕ}

theorem Plan.Fit.raise {α : Type} {p : Plan α} (h : Fit r p) {s : ℕ}
    (hrs : r ≤ s) : Fit s p :=
  h.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
end PriceGames.Route
end

/- PivotPlan -/
section
namespace PriceGames.Pivot
open Exec Cost Route
open Route.Plan (Runs ret Fit fit_ret)
variable {I : Type} {r : ℕ}

abbrev TaskAt (I : Type) := Script I → Plan (Vec I × Script I)

def collect (f : TaskAt I) (a : Script I) : (n : ℕ) → Plan ((Fin n → Vec I) × Script I)
  | 0 => pure (Fin.elim0,.zero)
  | n+1 => do
    let y ← collect f a n
    convertResult (fun x : Vec I × Script I => (Fin.snoc y.1 x.1,Script.plus y.2 x.2)) (f (.plus a y.2))

theorem collect_runs {f : TaskAt I} {p : Stage I} {c : Visit I → Bill}
    (h : ∀ a, Runs (f a) ((p a).price,(p a).delta) (Bill.visits (p a).events c))
    (a : Script I) (n : ℕ) :
    Runs (collect f a n) ((sweep p a n).answers,(sweep p a n).delta)
      (Bill.visits (sweep p a n).events c) := by
  induction n with
  | zero => exact ret _
  | succ n ih =>
    rw [collect,sweep]
    simp only [visits_add]
    rw [add_comm (Bill.visits _ _)]
    apply ih.bind
    exact changeResult (fun x : Vec I × Script I =>
      ((Fin.snoc (sweep p a n).answers x.1 : Fin (n+1) → Vec I),Script.plus (sweep p a n).delta x.2)) (h _)

def close (n : ℕ) (y : (Fin n → Vec I) × Script I) : Vec I × Script I :=
  (if h : 0 < n then Exec.vote (Live.Fixed.duplicate y.1 h) else 0, .clip (n/128) y.2)

theorem close_runs {f : TaskAt I} {p : Stage I} {c : Visit I → Bill}
    (h : ∀ a, Runs (f a) ((p a).price,(p a).delta) (Bill.visits (p a).events c))
    (a : Script I) (n : ℕ) :
    Runs (convertResult (close n) (collect f a n)) ((finish p n a).price,(finish p n a).delta)
      (Bill.visits (finish p n a).events c) := by
  have u := changeResult (close n) (collect_runs h a n)
  simp only [finish,close] at u ⊢
  exact u

theorem collect_fit {f : TaskAt I} (h : ∀ a, Fit r (f a)) (a : Script I) (n : ℕ) :
    Fit r (collect f a n) := by
  induction n with
  | zero => rw [collect]; exact fit_ret _ _
  | succ n ih => rw [collect];exact ih.bind fun _ => (h _).map _

end PriceGames.Pivot
end

/- ThreePlan -/
section
namespace PriceGames.Pivot.Three
open Exec Cost Route
open Route.Plan (Runs ret ask issue Fit fit_ret live_ask)
variable {I : Type} [Fintype I] [LinearOrder I] {r : ℕ}

def once (m K D : ℕ) (get : Labels I) (n : ℕ) (child : History I → TaskAt I)
    (H : History I) (a : Script I) : Plan (Vec I × Script I) := do
  let _ ← ask (.scan a.size)
  let p ← offer m K D n H a
  let y ← child (fun j => if j = n then p else H j) (.copy n a)
  convertResult (fun flags => (y.1, Script.probe n (notice (n+1) H p y.1 flags) y.2)) (get y.1)

def loop (m K D : ℕ) (get : Labels I) (T : ℕ → ℕ) : ℕ → History I → TaskAt I
  | 0,H,_ => pure (Exec.vote (fun j : Fin D => H j.val),.zero)
  | n+1,H,a => convertResult (close (T n))
      (collect (once m K D get n (loop m K D get T n) H) a (T n))

def jobs (m K D : ℕ) (c : Vec I → Bill) (e : Visit I) :=
  Bill.scan e.ledger.size + offerCost m K D e + c e.point

variable {get : Labels I} {lab : Lab I} {c : Vec I → Bill}

set_option maxHeartbeats 650000 in
theorem loop_runs (hl : ∀ x, Runs (get x) (lab x) (c x)) (m K D : ℕ) (T : ℕ → ℕ)
    (n : ℕ) (H : History I) (a : Script I) :
    let y := walk (solver I) m K D lab T n H a
    Runs (loop m K D get T n H a) (y.price,y.delta) (Bill.visits y.events (jobs m K D c)) := by
  induction n generalizing H a with
  | zero => rw [loop,walk];exact ret _
  | succ n ih =>
    let p := single (solver I) m K D lab n (walk (solver I) m K D lab T n) H
    rw [loop,walk]
    refine close_runs (f:=once m K D get n (loop m K D get T n) H)
      (p:=p) (c:=jobs m K D c) ?_ a (T n)
    intro b
    let u := propose (solver I) m K D n H b
    let down := fun j => if j = n then u else H j
    let v := walk (solver I) m K D lab T n down (.copy n b)
    let e : Visit I := ⟨n,H,b,v.price⟩
    rw [once]
    change Runs _ ((p b).price,(p b).delta) (Bill.visits (e::v.events) _)
    rw [visits_one]
    unfold jobs
    rw [add_assoc,add_assoc,add_comm (c e.point)]
    apply (issue (.scan b.size)).bind
    apply (offer_runs m K D e).bind
    apply (ih down (.copy n b)).bind
    simp only [p,single,saved]
    exact changeResult (fun flags => (v.price,Script.probe n (notice (n+1) H u v.price flags) v.delta))
      (hl v.price)

def compute (J K : ℕ) (get : Labels I) : Plan (Vec I) :=
  let n := Fintype.card I
  let D := Live.levels n
  convertResult Prod.fst (loop (J+K) K D get (Live.plan n (J+K) K) D (fun _ => 0) .zero)

def ledgerCost (J K : ℕ) (lab : Lab I) (c : Vec I → Bill) :=
  Bill.visits (search (solver I) J K lab).events (jobs (J+K) K (Live.levels (Fintype.card I)) c)

theorem compute_runs (hl : ∀ x, Runs (get x) (lab x) (c x)) (J K : ℕ) :
    Runs (compute J K get) (search (solver I) J K lab).price (ledgerCost J K lab c) :=
  changeResult Prod.fst (loop_runs hl _ _ _ _ _ _ _)

variable [Nonempty I] (m K D : ℕ) (hr : 3 ≤ r) (hl : ∀ x, Fit r (get x))
include hr hl

theorem once_live (n : ℕ) {child : History I → TaskAt I} (hc : ∀ H a, Fit r (child H a))
    (H : History I) (a : Script I) : Plan.Live r (once m K D get n child H a) := by
  unfold once
  apply Plan.Live.bind (live_ask r _)
  intro
  apply Fit.bind ((fit_offer _ _ _ _ _ _).raise hr)
  intro
  apply Fit.bind (hc _ _)
  intro
  exact (hl _).map _

theorem loop_fit (T : ℕ → ℕ) (n : ℕ) (H : History I) (a : Script I) :
    Fit r (loop m K D get T n H a) := by
  induction n generalizing H a with
  | zero => rw [loop];exact fit_ret _ _
  | succ n ih =>
    rw [loop]
    exact (collect_fit (fun b => (once_live m K D hr hl n ih H b).1) _ _).map _

theorem compute_live (J : ℕ) : Plan.Live r (compute J K get) := by
  unfold compute
  apply Plan.Live.map
  dsimp only [Live.levels]
  rw [loop]
  apply Plan.Live.map
  have ne : ∀ n m K j, 0 < Live.plan n m K j :=
    fun n m K j => (by have := Live.plan_min n m K j;omega)
  generalize he : Live.plan _ _ _ _ = N
  have hn : 0 < N := by rw [← he];exact ne _ _ _ _
  cases N with
  | zero => omega
  | succ j =>
    rw [collect]
    exact (collect_fit (fun b => (once_live _ _ _ hr hl _ (loop_fit _ _ _ hr hl _ _) _ b).1) _ _).then_live
      fun _ => (once_live _ _ _ hr hl _ (loop_fit _ _ _ hr hl _ _) _ _).map _

end PriceGames.Pivot.Three
end

/- ThreePrice -/
section
namespace PriceGames.Pivot.Three
open Degree Cost Cost.Bill Scale Ledger Layout Exec Program Route
variable {I : Type} [Fintype I] [LinearOrder I]
    {Z m K J D t A : ℕ} {e : Visit I} [Large Z]

theorem scale_deg {solve : Solver I} (ho : MarketOK solve) (hs : Safe m K D t e)
    (hn : Lim Z 14300 e.ledger.size) (hi : Lim Z 64 (Fintype.card I))
    (hg : GridBound (Fintype.card I) m K (D+1) t A Z)
    {x : Vec I × ℕ} (hx : x ∈ uses solve m K D A e) :
    Billed (scaleJobs m K D A e x) Z 58344 := by
  let n := Fintype.card I
  let r := rangeSize n A x.2
  let d := purseBits n m K (D+1) t
  obtain ⟨w,ha⟩ := hs.account
  let U := fun z j => Local.small (coeff (Scores.weights w) (e.level+1) (hist e.history) z A j)
  have hv := scales_safe (B:=A) (spent:=0) (limit:=n*A+1) (fuel:=n*A+1)
    (p:=0) (J:=m+pad A) (U:=U)
    (ask:=request solve m K D (e.level+1) A e.history e.ledger)
    (fun _ hp _ hj => request_ok ho ha hs.prices.bounded hp hj _)
    le_rfl (fun _ => grid_zero _) (fun _ => Sparse.zero _ _) (by omega) (width (m+pad A))
  obtain ⟨hj,hp⟩ := hv x hx
  have hw (k : Fast.Index I A x.2) :
      LP.field (charges m K D e.ledger (e.level+1) e.history x.1 A x.2 k) ≤ d := by
    rw [charges_eq ha hs.prices.bounded hp hj]
    exact Pivot.charges_field ha hs.turns hs.prices.bounded hp hj _ _
  have rr : Lim Z 239 r := hg.price.smaller (range_bound _ _ _)
  have h : marketLoad n r d ≤ Z^25600 := market hi rr hg.money
  have z := small Z 2
  have o := small Z 1
  have hk : Lim Z 921 (Fintype.card (Key I r)) := by
    rw [Optimize.key_count]
    exact (((z.mul hi).add o).mul ((z.mul rr).add o)).pow 3
  have hc := (((hi.mul z).add (hk.mul (small Z 3))).add o).add hi
  obtain ⟨_,hl,hr⟩ := market_report LP.rescale hw
  dsimp only [scaleJobs,weightCost]
  refine Billed.plus (d:=58343) (e:=53268) ?_ ?_
  · refine each_deg (d:=921) (e:=57422) hk fun _ => ?_
    refine each_deg (d:=200) (e:=57222) ((shape_count I (D+1)).trans_le hg.layouts) fun s => ?_
    refine each_deg (d:=42912) (e:=14310) ?_ (fun u =>
      cell_deg u hg.limit hg.budget hg.words hg.fields hg.pos hn)
    have v := small Z 9
    exact (((z.mul ((v.mul hn).add (v.mul ((z.mul hg.price).add o)))).add o).pow 3).smaller
      (cut_slots _ _ _ _ _ s)
  · refine each_deg (e:=53204) hi fun _ => ?_
    refine visits_deg (d:=25600) (e:=27604) (hl.trans h) (fun S hS => ?_)
    refine system_deg ((hr S hS).trans h) ?_ ?_
    · rw [Fintype.card_sum]
      exact (hi.add hk).raise (by decide)
    · exact (hc.raise (show _ ≤ 1000 by decide)).smaller (Optimize.probes_size hw hS).rows

theorem visit_deg (h : SearchBound (Fintype.card I) J K Z)
    (he : Safe (J+K) K (Live.levels (Fintype.card I)) (size (Fintype.card I) (J+K) K) e) :
    Billed (Bill.scan e.ledger.size + offerCost (J+K) K (Live.levels (Fintype.card I)) e)
      Z 58665 := by
  have hn := h.nodes.smaller he.turns
  have hg := h.grid _ (Ledger.within _ _ _ e.level)
  refine Billed.plus (d:=14301) (e:=58664) (scan_deg hn) ?_
  refine visits_deg (d:=320) (e:=58344) ((scales_length _ _ _ _ _ _).trans hg.steps) ?_
  exact fun _ hx => scale_deg (oracleOK I) he hn h.dim hg hx

theorem ledger_deg {d : ℕ} (h : SearchBound (Fintype.card I) J K Z)
    (lab : Lab I) {c : Vec I → Bill} (hc : ∀ x, Billed (c x) Z d) :
    Billed (ledgerCost J K lab c) Z (13000 + (max 58665 d + 1)) := by
  obtain ⟨l,hl⟩ := represents lab (J+K) K (Live.levels (Fintype.card I)+1)
  obtain ⟨_,_,ht,hv⟩ := Pivot.search_ok (oracleOK I) _ _ hl
  unfold ledgerCost
  rw [search_eq (oracleOK I)]
  exact visits_deg (h.calls.smaller ht.le) (fun e he => (visit_deg h (hv e he)).plus (hc e.point))

end PriceGames.Pivot.Three
end

/- ThreeMeter -/
section
namespace PriceGames.Pivot
theorem estimate {x y u : ℕ} (hx : 2 ≤ x) (hy : 1 ≤ y) (hu : u ≤ 12*y) :
    (u*(x+2)^9+1)^2 * ((x+2)^2+1)^3 ≤ 2^33 * (y^2 * x^24) := by
  have hh : x+2 ≤ 2*x := by omega
  have h9 : 1 ≤ y*x^9 := Nat.mul_pos hy (by positivity)
  have h2 : 1 ≤ x^2 := Nat.one_le_pow _ _ (by omega)
  have ha : u*(x+2)^9+1 ≤ 8192*(y*x^9) := by
    have ht := Nat.mul_le_mul hu (Nat.pow_le_pow_left hh 9)
    rw [mul_pow,mul_mul_mul_comm] at ht
    omega
  have hw : (x+2)^2+1 ≤ 5*x^2 := by
    have ht := Nat.pow_le_pow_left hh 2
    rw [mul_pow] at ht
    omega
  apply le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) (Nat.pow_le_pow_left hw 3))
  rw [mul_pow,mul_pow (5:ℕ),mul_mul_mul_comm,mul_pow,← pow_mul,← pow_mul,
    mul_assoc (y^2),← pow_add]
  exact Nat.mul_le_mul_right _ (by decide)

end PriceGames.Pivot

namespace PriceGames.Pivot.Three
open Exec Cost Route Route.Plan Degree

def lpBackend : Feasibility := fun _ => LP.rescale

def fee : Fee := fun q => q.cost.total

theorem meter_exact {α : Type} (p : Plan α) :
    p.meter lpBackend fee = (p.execute,p.frames+p.spent.total) := by
  have ok : AccurateLP lpBackend := fun _ => LP.rescale_ok
  induction p with
  | stop => simp [meter,execute,frames,spent,Bill.total]
  | step q next ih =>
    rw [meter,dispatch_eq ok,execute,spent,frames,ih,Bill.total_add]
    simp only [fee]
    congr 1
    omega
  | many v tasks next it ih =>
    rw [meter,execute,frames,spent,Bill.total_add,total_each]
    simp only [saved,it,ofLex_toLex,ih,Finset.sum_add_distrib]
    congr 1
    omega

end PriceGames.Pivot.Three
end

/- SignedPlan -/
section
namespace PriceGames.Pivot.Three.Signed
open Exec Cost Degree Route Ledger
open Route.Plan (Runs ask issue Fit live_ask live_table)
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq A]
  [Nonempty B] [LinearOrder B] [LinearOrder I] {Z : ℕ} [Large Z]

open Program (depth)

def columns (U : A → Vec B) (k r : ℕ) : Labels B :=
  fun p => Plan.table false fun j =>
    ask (.lp (Exec.Signed.columnSystem (r+r) r (depth (Fintype.card B)) U k p j))

def columnCosts (U : A → Vec B) (k r : ℕ) (p : Vec B) : Bill :=
  Bill.each B fun j =>
    Bill.system (Exec.Signed.columnSystem (r+r) r (depth (Fintype.card B)) U k p j)

theorem columns_run (U : A → Vec B) (k r : ℕ) (p : Vec B) :
    Runs (columns U k r p)
      (Exec.Signed.column LP.rescale (r+r) r (depth (Fintype.card B)) U k p) (columnCosts U k r p) := by
  apply Plan.batch
  intro j
  exact issue (.lp (Exec.Signed.columnSystem (r+r) r (depth (Fintype.card B)) U k p j))

end PriceGames.Pivot.Three.Signed
end

/- DegreeAsymptotic -/
section
namespace PriceGames.Degree

def baseSize (s : ℕ) := 2^24*(s+2)

end PriceGames.Degree
end
