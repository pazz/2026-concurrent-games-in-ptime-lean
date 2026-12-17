import PriceGames.BitCost.Resources

/-! Run-length counters and the grouped implementation of the two-guess recursion. -/

/- LiveIntegers -/
section
namespace PriceGames.Live
theorem integral_plan (n m K j : ℕ) : 128 ∣ plan n m K j := by
  unfold plan rounds
  split
  · decide
  · exact Nat.dvd_add (by decide) (dvd_mul_of_dvd_left (by decide) _)

end PriceGames.Live
end

/- PivotVote -/
section
namespace PriceGames.Live.Fixed
open Learn Learn.Claim Scores Bids Price Real Finset
open scoped Classical
variable {I E U : Type*}

def atFirst (n : ℕ) (i : Fin (n+1)) : ℕ := i.val - 1

def duplicate {n : ℕ} {α : Type*} (f : Fin n → α) (h : 0 < n) (i : Fin (n+1)) :=
  f ⟨atFirst n i,by unfold atFirst;omega⟩

noncomputable section
def gatherVote (step : Step I E) (w : Wallet E) (n : ℕ) : Result I E :=
  ⟨if h : 0 < n ∧ n%2=0 then vote (duplicate (responses step w n) h.1) else vote (responses step w n), trajectory step w n⟩

end
end PriceGames.Live.Fixed

noncomputable section
namespace PriceGames.Live.Fixed
open Learn Learn.Claim Bids Price Real
open Scores (weights report discrete bids_discrete power_pos)
variable {I : Type*} [Fintype I] [LinearOrder I]

section LocalMarket
variable {A : Type*} [Fintype A] [Nonempty A]
def fixedRun (d : A → ℝ) (J K D : ℕ) (L : Label I) (T : ℕ → ℕ) :
    ℕ → Call I (Expert I A (D+1))
  | 0,H,_ => ⟨vote (fun j : Fin D => H j.val),0⟩
  | n+1,H,s =>
    let step := fun v : Wallet (Expert I A (D+1)) =>
      let p := Program.propose d J K n H (weights v)
      let sub := fixedRun d J K D L T n (put H n p) ((wire D n).copy v)
      let g := Bids.pay d L (n+1) H p sub.price
      (⟨sub.price,fun e => v e + g e + (wire D n).merge sub.funds e⟩ : Result I (Expert I A (D+1)))
    let r := gatherVote step s (T n)
    ⟨r.price,report s r.funds (T n)⟩

omit [Fintype I] [LinearOrder I] in
theorem gather_eq {E : Type*} (step : Step I E) (w : Wallet E) (n : ℕ) :
    gatherVote step w n = repeatStep step w n := by
  unfold gatherVote repeatStep
  split
  · rename_i h
    congr 1
    funext i
    exact (Learn.median_even h (fun j => responses step w n j i)).symm
  · rfl

omit [Nonempty A] in
theorem same {J K D : ℕ} (d : A → ℝ) (L : Label I) (T : ℕ → ℕ)
    (n : ℕ) (H : History I) (s : Wallet (Expert I A (D+1))) :
    fixedRun d J K D L T n H s = localRun d J K D L T n H s := by
  induction n generalizing H s with
  | zero => rfl
  | succ n ih =>
    rw [fixedRun,localRun]
    simp only [gather_eq,ih]

def result (J K : ℕ) (L : Label I) :=
  let n := Fintype.card I
  let D := levels n
  let T := plan n (J+K) K
  (fixedRun (@Binary.decode (J+K) K) (J+K) (2*K) D L T D (fun _ => 0) 0).price

theorem result_eq (J K : ℕ) (L : Label I) : result J K L = Live.output J K L := by
  simp only [result,Live.output,same]

theorem meets (J K : ℕ) (L : Label I) : Meets (Sparse J K) L (result J K L) := by
  rw [result_eq]
  exact Live.extremal J K L

end LocalMarket

end PriceGames.Live.Fixed
end
end

/- PivotScript -/
section
namespace PriceGames.Pivot
open Exec Layout Ledger Learn Finset Binary
variable {I : Type*} {m K D : ℕ}

inductive Script (I : Type*) where
  | zero
  | plus (a b : Script I)
  | copy (n : ℕ) (a : Script I)
  | probe (n : ℕ) (x : Notice I) (a : Script I)
  | clip (t : ℕ) (a : Script I)

def Script.size : Script I → ℕ
  | .zero => 1
  | .plus a b => a.size + b.size + 1
  | .copy _ a | .clip _ a => a.size + 1
  | .probe _ _ a => 2*a.size + 1

def fresh (n : ℕ) (s : Shape I (D+1)) : Bool :=
  match s.2.2 with
  | none => false
  | some (j,_) => decide (n < D ∧ j.val = n)

def shift (n : ℕ) (s : Shape I (D+1)) : Shape I (D+1) :=
  if h : n < D then
    (s.1,s.2.1,s.2.2.map fun a => (Equiv.swap (⟨n,by omega⟩ : Fin (D+1)) ⟨n+1,by omega⟩ a.1,a.2))
  else s

def source (n : ℕ) (s : Shape I (D+1)) := if fresh n s then shift n s else s

theorem shift_frame [Fintype I] (n : ℕ) (s : Shape I (D+1)) (z : Data m K) :
    Fast.frame (shift n s) z = Fast.frame s z := by
  rcases s with ⟨h,p,_|⟨j,i⟩⟩ <;> unfold shift <;> split <;> rfl

theorem source_frame [Fintype I] (n : ℕ) (s : Shape I (D+1)) (z : Data m K) :
    Fast.frame (source n s) z = Fast.frame s z := by
  unfold source; split
  · exact shift_frame _ _ _
  · rfl

theorem shift_real (n : ℕ) (s : Shape I (D+1)) (z : Data m K) :
    realize (shift n s) z = (Live.wire D n).swap (realize s z) := by
  rcases s with ⟨h,p,_|⟨j,i⟩⟩ <;> by_cases hn : n < D <;>
    simp [shift,Live.wire,hn,realize,expert,Live.turn]

theorem fresh_real (n : ℕ) (s : Shape I (D+1)) (z : Data m K) :
    fresh n s = true ↔ (Live.wire D n).fresh (realize s z) := by
  rcases s with ⟨h,p,_|⟨j,i⟩⟩ <;> by_cases hn : n < D <;>
    simp [fresh,Live.wire,hn,realize,expert]

theorem source_real (n : ℕ) (s : Shape I (D+1)) (z : Data m K) :
    realize (source n s) z = (Live.wire D n).src (realize s z) := by
  unfold source Live.Link.src
  rw [← fresh_real n s z]
  split <;> simp [shift_real]

variable [Fintype I]

def book : Script I → Shape I (D+1) → Finset Num
  | .zero,_ => ∅
  | .plus a b,s => book a s ∪ book b s
  | .copy n a,s => book a (source n s)
  | .clip _ a,s => book a s
  | .probe n x a,s => (book a s ∪ book a (shift n s)) ∪ recorded x s

def score : Script I → Shape I (D+1) → Vec Forms → ℤ
  | .zero,_,_ => 0
  | .plus a b,s,v => score a s v + score b s v
  | .copy n a,s,v => score a (source n s) v
  | .clip t a,s,v => max 0 (score a s v - (t:ℤ))
  | .probe n x a,s,v =>
    let z := shift n s
    let b := if fresh n s then 0 else if fresh n z then max (score a s v) (score a z v) else score a s v
    pay (factor (Fintype.card I)) s v x + b

theorem book_size (a : Script I) (s : Shape I (D+1)) : (book a s).card ≤ 9*a.size := by
  induction a generalizing s with
  | zero => simp [book]
  | plus a b ha hb =>
    rw [book,Script.size]; exact (card_union_le _ _).trans (by have := ha s; have := hb s;omega)
  | copy n a ha => rw [book,Script.size]; have := ha (source n s);omega
  | clip n a ha => rw [book,Script.size]; have := ha s;omega
  | probe n x a ha =>
    have hb : (recorded x s).card ≤ 9 := by
      unfold recorded limits
      exact card_image_le.trans (by rw [card_univ,Fintype.card_prod,forms,Fintype.card_fin])
    rw [book,Script.size]
    exact (card_union_le _ _).trans ((Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (ha s) (ha (shift n s)))) hb).trans (by omega))

theorem bound (a : Script I) (s : Shape I (D+1)) (v : Vec Forms) :
    -(a.size:ℤ) ≤ score a s v ∧ score a s v ≤ a.size := by
  induction a generalizing s with
  | zero => simp [score]
  | plus a b ha hb => rw [score,Script.size]; have := ha s; have := hb s;omega
  | copy n a ha => rw [score,Script.size]; have := ha (source n s);omega
  | clip n a ha => rw [score,Script.size]; have := ha s;omega
  | probe n x a ha =>
    have hb := ha s
    have hc := ha (shift n s)
    have he : -1 ≤ pay (factor (Fintype.card I)) s v x ∧ pay (factor (Fintype.card I)) s v x ≤ 1 := by
      have h := unit (factor (Fintype.card I)) s v x
      rcases h with h|h|h <;> exact_mod_cast (show -1 ≤ (pay (factor (Fintype.card I)) s v x:ℝ) ∧
        (pay (factor (Fintype.card I)) s v x:ℝ) ≤ 1 by constructor <;> linarith)
    simp only [score,Script.size]; split_ifs <;> omega

structure Tracks (a : Script I) (w : Wallet (Pool I m K (D+1))) : Prop where
  short : ∀ s : Shape I (D+1), ∀ t ∈ book a s, Sparse m (historyTerms (Fintype.card I) K (D+1)) t.val
  eq : ∀ (s : Shape I (D+1)) (z : Data m K) (v : Vec Forms),
    Cells.Same ((book a s).image Num.val) (view v) (Fast.frame s z) →
      (score a s v:ℝ) = w (realize s z)

variable {a b : Script I} {w u : Wallet (Pool I m K (D+1))}

theorem initial : Tracks (.zero : Script I) (0 : Wallet (Pool I m K (D+1))) :=
  ⟨by simp [book],by simp [score]⟩

theorem Tracks.add (ha : Tracks a w) (hb : Tracks b u) : Tracks (.plus a b) (w+u) := by
  constructor
  · intro s t ht
    exact (mem_union.mp ht).elim (ha.short _ _) (hb.short _ _)
  intro s z v hv
  rw [book,image_union] at hv
  rw [score,Int.cast_add,ha.eq s z v (hv.restrict subset_union_left),
    hb.eq s z v (hv.restrict subset_union_right)]
  rfl

theorem Tracks.copy (ha : Tracks a w) (n : ℕ) :
    Tracks (.copy n a) ((Live.wire D n).copy w) := by
  refine ⟨fun s => ha.short (source n s),?_⟩
  intro s z v hv
  rw [score,Live.Link.copy,← source_real n s z]
  apply ha.eq
  rw [source_frame];exact hv

theorem Tracks.clip (ha : Tracks a w) (s : Wallet (Pool I m K (D+1))) {t : ℕ} (ht : 128 ∣ t) :
    Tracks (.clip (t/128) a) (Scores.report s (s+w) t) := by
  refine ⟨ha.short,?_⟩
  intro r z v hv
  have he : ((t/128:ℕ):ℝ) = (t:ℝ)/128 := by
    rw [eq_div_iff (by norm_num : (128:ℝ) ≠ 0)]
    exact_mod_cast Nat.div_mul_cancel ht
  simp only [score,Int.cast_max,Int.cast_zero,Int.cast_sub,Int.cast_natCast,he,
    ha.eq r z v hv,Scores.report,Pi.add_apply,add_sub_cancel_left]

theorem Tracks.probe (ha : Tracks a w) (L : Price.Label I) (n : ℕ) (H : History I)
    (p x : Vec I) (hh : ∀ j, Simple m K (D+1) (hist H j)) (hp : Simple m K (D+1) (view p)) :
    Tracks (.probe n (notice (n+1) H p x (L (view x))) a)
      (fun e => Bids.pay decode L (n+1) (hist H) (view p) (view x) e +
        (Live.wire D n).merge w e) := by
  constructor
  · intro s t ht
    rw [book] at ht
    rcases mem_union.mp ht with h|h
    · exact (mem_union.mp h).elim (ha.short s _) (ha.short (shift n s) _)
    have he := mem_image_of_mem Num.val h
    rw [recorded,limits_eq] at he
    exact tests_short _ _ _ s hh hp (Nat.zero_le _) _ he
  intro s z v hv
  rw [book,image_union,image_union] at hv
  have hh' := hv.restrict subset_union_left
  have he := ha.eq s z v (hh'.restrict subset_union_left)
  have hg := ha.eq (shift n s) z v (by rw [shift_frame];exact hh'.restrict subset_union_right)
  have hf := fresh_real n (shift n s) z
  rw [shift_real] at hg hf
  have hpay := payment_ok s (n+1) H p x L z v (hv.restrict subset_union_right)
  simp only [score,Int.cast_add,hpay,Live.Link.merge,← fresh_real n s z,← hf,
    apply_ite (Int.cast : ℤ → ℝ),Int.cast_max,Int.cast_zero,he,hg]

end PriceGames.Pivot
end

/- PivotBatch -/
section
namespace PriceGames.Pivot
open Exec Ledger Learn Binary Live.Fixed
variable {I : Type*} {m K D N C L : ℕ}

structure Visit (I : Type*) where
  level : ℕ
  history : History I
  ledger : Script I
  point : Vec I

structure Output (I : Type*) where
  price : Vec I
  delta : Script I
  events : List (Visit I)

structure Partial (I : Type*) (n : ℕ) where
  answers : Fin n → Vec I
  delta : Script I
  events : List (Visit I)

abbrev Stage (I : Type*) := Script I → Output I

def sweep (p : Stage I) (a : Script I) : (n : ℕ) → Partial I n
  | 0 => ⟨Fin.elim0,.zero,[]⟩
  | n+1 =>
    let y := sweep p a n
    let x := p (.plus a y.delta)
    ⟨Fin.snoc y.answers x.price,.plus y.delta x.delta,x.events ++ y.events⟩

def finish (p : Stage I) (N : ℕ) (a : Script I) : Output I :=
  let y := sweep p a N
  let x := if h : 0 < N then Exec.vote (duplicate y.answers h) else 0
  ⟨x,.clip (N/128) y.delta,y.events⟩

variable [Fintype I]

structure Safe (m K D L : ℕ) (x : Visit I) : Prop where
  depth : x.level < D
  prices : Layer m K (D+1) (x.level+1) (hist x.history)
  account : ∃ w : Wallet (Pool I m K (D+1)), Tracks x.ledger w
  turns : x.ledger.size ≤ L
  short : Simple m K (D+1) (view x.point)

structure Sim (L C N : ℕ) (z : Output I) (v : Result I (Pool I m K (D+1))) : Prop where
  price : view z.price = v.price
  tracks : Tracks z.delta v.funds
  size : z.delta.size = C
  short : Simple m K (D+1) v.price
  count : z.events.length = N
  visits : ∀ e ∈ z.events, Safe m K D L e

variable {a : Script I} {w : Wallet (Pool I m K (D+1))}
  {p : Stage I} {s : Step I (Pool I m K (D+1))} {q : ℕ}

def StepOK (L C q : ℕ) (p : Stage I) (s : Step I (Pool I m K (D+1))) :=
  ∀ (a : Script I) (w : Wallet (Pool I m K (D+1))), Tracks a w →
    a.size + C + 1 ≤ L →
    Sim L C q (p a) ⟨(s w).price, (s w).funds - w⟩

theorem sweep_ok (h : StepOK L C q p s) (ha : Tracks a w)
    (hc : a.size + 2 + N*(C+1) ≤ L) :
    (fun i => view ((sweep p a N).answers i)) = responses s w N ∧
    Tracks (sweep p a N).delta (trajectory s w N - w) ∧
    (sweep p a N).delta.size = 1+N*(C+1) ∧
    (∀ i < N, Simple m K (D+1) (s (trajectory s w i)).price) ∧
    (sweep p a N).events.length = N*q ∧
    ∀ e ∈ (sweep p a N).events, Safe m K D L e := by
  induction N with
  | zero =>
    simp only [sweep,trajectory,sub_self,Script.size,Nat.zero_mul,Nat.add_zero,List.length_nil]
    exact ⟨funext (fun i => Fin.elim0 i),initial,trivial,by omega,trivial,by simp⟩
  | succ N ih =>
    rw [Nat.succ_mul] at hc
    obtain ⟨he,hw,hl,hs,hn,hv⟩ := ih (by omega)
    have hh := ha.add hw
    rw [add_comm w,sub_add_cancel] at hh
    have u := h _ _ hh (by rw [Script.size,hl];omega)
    have hu := hw.add u.tracks
    rw [add_comm,sub_add_sub_cancel] at hu
    simp only [sweep,Nat.succ_mul,Script.size,List.length_append]
    refine ⟨?_,hu,?_,?_,?_,?_⟩
    · funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last,u.price];rfl
      · rw [Fin.snoc_castSucc];exact congrFun he j
    · rw [hl,u.size];omega
    · intro i hi
      rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|hlt
      · exact u.short
      · exact hs i hlt
    · rw [hn,u.count];omega
    · intro e he
      exact (List.mem_append.mp he).elim (u.visits e) (hv e)

theorem finish_ok (h : StepOK L C q p s) (ha : Tracks a w)
    (hc : a.size + 2 + N*(C+1) ≤ L) (hn : 0 < N) (ht : 128 ∣ N) :
    Sim L (2+N*(C+1)) (N*q) (finish p N a)
      ⟨(gatherVote s w N).price, Scores.report w (trajectory s w N) N⟩ := by
  obtain ⟨he,hw,hl,hs,hk,hv⟩ := sweep_ok h ha hc
  have ho : N%2=0 := by omega
  have hd : Tracks (.clip (N/128) (sweep p a N).delta) (Scores.report w (trajectory s w N) N) := by
    have hh := hw.clip w ht
    rwa [add_comm w,sub_add_cancel] at hh
  simp only [finish,dif_pos hn,gatherVote,dif_pos (show 0 < N ∧ N%2=0 from ⟨hn,ho⟩)]
  refine ⟨?_,hd,by rw [Script.size,hl];omega,?_,hk,hv⟩
  · rw [vote_ok (by omega : (N+1)%2=1)]
    exact congrArg Learn.vote (congrArg (fun f => duplicate f hn) he)
  intro i
  obtain ⟨j,hj⟩ := (median_spec (Nat.succ_pos N)
    (fun j => duplicate (responses s w N) hn j i)).1
  change Sparse _ _ (median _)
  rw [← hj]
  exact hs _ (by unfold atFirst;omega) i

end PriceGames.Pivot
end

/- PivotMarket -/
section
namespace PriceGames.Pivot
open Exec Layout Learn Ledger Binary Finset Scale Bids
open Patience (Fits)
variable {I : Type*} [Fintype I] {m K D B j t : ℕ}
    {a : Script I} {w : Wallet (Pool I m K (D+1))} {H : History I} {p : Vec I}

def num (r : ℕ) (z : ℤ) : ℕ := 129^((r:ℤ)+z).toNat * 128^((r:ℤ)-z).toNat
def funds (a : Script I) (s : Shape I (D+1)) (v : Vec Forms) : ℚ :=
  (num a.size (score a s v) : ℚ) / (16512:ℚ)^a.size

theorem num_ok {r : ℕ} {z : ℤ} (h : -(r:ℤ) ≤ z ∧ z ≤ r) :
    num r z ≤ 2^(22*r) ∧ (num r z:ℝ) / (16512:ℝ)^r = Scores.power (z:ℝ) := by
  let i := ((r:ℤ)+z).toNat
  let j := ((r:ℤ)-z).toNat
  have he : i+j = 2*r := by unfold i j;omega
  constructor
  · calc
      _ ≤ 129^i * 129^j := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 128 ≤ 129) _)
      _ = (129^2)^r := by rw [← pow_add,he,pow_mul]
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left (by decide) _
  have hr : Scores.power (z:ℝ) = (129/128:ℝ)^z := by
    rw [Scores.power,mul_comm,Scores.rate,← Real.log_zpow,Real.exp_log (by positivity)]
  have h1 : (i:ℤ) = r+z := by unfold i;omega
  have h2 : (j:ℤ) = r-z := by unfold j;omega
  rw [hr, show num r z = 129^i * 128^j from rfl]
  push_cast
  rw [← zpow_natCast (129:ℝ) i,← zpow_natCast (128:ℝ) j,h1,h2,
    zpow_add₀ (by norm_num : (129:ℝ) ≠ 0), zpow_sub₀ (by norm_num : (128:ℝ) ≠ 0),
    zpow_natCast,zpow_natCast,div_zpow,show (16512:ℝ) = 129*128 by norm_num,mul_pow]
  field_simp
  ring

theorem Tracks.get (h : Tracks a w) {s : Shape I (D+1)} {S : Finset Num} (hs : book a s ⊆ S)
    (z : Data m K) : (funds a s (point (locate S (Fast.frame s z))):ℝ) = Scores.weights w (realize s z) := by
  simp only [funds,Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,
    (num_ok (bound a s _)).2,Scores.weights,h.eq s z _ (same _ hs)]

theorem Tracks.pos (_h : Tracks a w) : Positive (Scores.weights w) := fun _ => Scores.power_pos _

def cuts (a : Script I) (H : History I) (p : Vec I) (B j : ℕ) (s : Shape I (D+1)) :=
  book a s ∪ limits (factor (Fintype.card I)) s H p (rangeSize (Fintype.card I) B j) (j-pad B)

theorem cut_size (a : Script I) (H : History I) (p : Vec I) (B j : ℕ) (s : Shape I (D+1)) :
    (cuts a H p B j s).card ≤ 9*a.size + 9*(2*ref (Fintype.card I) B + 1) := by
  apply (card_union_le _ _).trans
  apply Nat.add_le_add (book_size a s)
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,forms,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ (range_bound _ _ _)) _)

theorem cut_short (ha : Tracks a w) (hh : ∀ l, Simple m K (D+1) (hist H l))
    (hp : ∀ i, Sparse (m+pad B) (terms (Fintype.card I) B) (view p i))
    (hj : j ≤ m+pad B) (s : Shape I (D+1)) :
    ∀ t ∈ cuts a H p B j s, Sparse (m+pad B) (cutTerms (Fintype.card I) B K (D+1)) t.val := by
  let N := Fintype.card I
  let Z := cap N K (D+1) + terms N B
  have hx (i l) : Sparse (m+pad B) Z (hist H i l) :=
    (hh i l).enlarge (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hy (i) : Sparse (m+pad B) Z (view p i) := (hp i).extend (Nat.le_add_left _ _)
  intro t ht
  rcases mem_union.mp ht with h|h
  · exact (ha.short _ _ h).enlarge (Nat.le_add_right _ _)
      (le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 (Nat.le_add_right _ (terms N B))))
        (Nat.le_add_right _ _))
  · have he := mem_image_of_mem Num.val h
    rw [limits_eq] at he
    have hu := tests_short (factor N) _ _ s hx hy ((Nat.sub_le j (pad B)).trans hj) _ he
    exact hu.extend (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (range_bound _ _ _)) _)

variable [LinearOrder I]

def amount (m K : ℕ) (a : Script I) (n : ℕ) (H : History I) (p : Vec I)
    (B j : ℕ) (e : Fast.Index I B j) (s : Shape I (D+1))
    (r : Cell Forms (cuts a H p B j s)) : ℚ :=
  let N := Fintype.card I
  let v := point r
  (if key (factor N) s n H p (rangeSize N B j) (j-pad B) v = e then funds a s v else 0)
    / (if s.2.2.isSome then 1 else (codes m K:ℚ))

theorem amount_ok (ha : Tracks a w) (n : ℕ) (H : History I) (p : Vec I)
    (B j : ℕ) (e : Fast.Index I B j) (s : Shape I (D+1)) (x : Data m K) :
    (amount m K a n H p B j e s (locate (cuts a H p B j s) (Fast.frame s x)):ℝ) =
      entry (Scores.weights w) n (hist H) (view p) B j e (realize s x) / mult (Code m K) s := by
  let S := cuts a H p B j s
  have h := same (Fast.frame s x) (S:=S) (T:=limits (factor (Fintype.card I)) s H p
    (rangeSize (Fintype.card I) B j) (j-pad B)) subset_union_right
  rw [limits_eq] at h
  simp only [amount,key_eq,entry,Rat.cast_div,apply_ite (Rat.cast : ℚ → ℝ),
    Rat.cast_natCast,Rat.cast_zero,Rat.cast_one,codes_eq,mult]
  rw [Fast.key_ok h n (mesh_pos _ _ _) (factor_pos _) (mesh_factor _ _ _),
    ha.get (show book a s ⊆ S from subset_union_left) x]

def charges (m K D : ℕ) (a : Script I) (n : ℕ) (H : History I) (p : Vec I)
    (B j : ℕ) (e : Fast.Index I B j) : ℚ :=
  let N := Fintype.card I
  ∑ s : Shape I (D+1), ∑ r : Cell Forms (cuts a H p B j s),
    (frequency m K (m+pad B) (cutTerms N B K (D+1)) (2*factor N)
      (formsOf (factor N) s) r:ℚ) * amount m K a n H p B j e s r

theorem charges_ok (ha : Tracks a w) (hh : ∀ l, Simple m K (D+1) (hist H l))
    (hp : ∀ i, Sparse (m+pad B) (terms (Fintype.card I) B) (view p i))
    (hj : j ≤ m+pad B) (n : ℕ) (e : Fast.Index I B j) :
    (charges m K D a n H p B j e:ℝ) = coeff (Scores.weights w) n (hist H) (view p) B j e := by
  have eq : coeff (Scores.weights w) n (hist H) (view p) B j e =
      ∑ t, entry (Scores.weights w) n (hist H) (view p) B j e t := by
    unfold coeff Local.weights Local.mass
    rw [sum_filter]
    rfl
  rw [eq,reindex]
  unfold charges
  rw [Rat.cast_sum]
  apply sum_congr rfl
  intro s _
  rw [aggregate (cut_short ha hh hp hj s) (forms_small _ s)]
  exact sum_congr rfl (fun x _ => amount_ok ha n H p B j e s x)

omit [LinearOrder I] in
theorem Tracks.rational (ha : Tracks a w) (e : Pool I m K (D+1)) :
    ∃ z : ℕ, z ≤ 2^(22*a.size) ∧ Scores.weights w e = (z:ℝ)/(16512:ℝ)^a.size := by
  obtain ⟨s,x,rfl⟩ := realizes e
  rw [← ha.get (s:=s) (S:=book a s) (by exact fun _ h => h) x]
  unfold funds
  rw [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_ofNat]
  exact ⟨_,(num_ok (bound a s _)).1,rfl⟩

omit [LinearOrder I] in
theorem Tracks.subset (ha : Tracks a w) (ht : a.size ≤ t)
    (S : Finset (Pool I m K (D+1))) {q : ℚ} (hq : (q:ℝ) = ∑ e ∈ S, Scores.weights w e) :
    LP.field q ≤ purseBits (Fintype.card I) m K (D+1) t := by
  choose z hz he using ha.rational
  let d := 16512 ^ a.size
  have hd : 0 < d := pow_pos (by  decide) _
  have hb : Fits d (22*t) := by
    have hp : Fits 16512 22 := by unfold Fits; decide
    exact (hp.power a.size).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ht))
  have hn : Fits S.card (Program.expertBits (Fintype.card I) m K (D+1)) :=
    (card_le_univ _).trans ((Nat.le_add_left _ 1).trans (Program.expert_bound I m K (D+1)))
  have hu : Fits (∑ i ∈ S, z i) (Program.expertBits (Fintype.card I) m K (D+1) + 22*t) := by
    refine (sum_le_card_nsmul S z _ (fun i _ => hz i)).trans ?_
    rw [smul_eq_mul]
    exact hn.mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ht))
  apply LP.field_nat hd _ hu
  · exact hb.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  · simp [hq,he,d,div_eq_mul_inv,sum_mul]

theorem charges_field (ha : Tracks a w) (ht : a.size ≤ t)
    (hh : ∀ l, Simple m K (D+1) (hist H l))
    (hp : ∀ i, Sparse (m+Scale.pad B) (Scale.terms (Fintype.card I) B) (view p i))
    (hj : j ≤ m+Scale.pad B) (n : ℕ) (e : Fast.Index I B j) :
    LP.field (charges m K D a n H p B j e) ≤ purseBits (Fintype.card I) m K (D+1) t :=
  ha.subset ht _ (charges_ok ha hh hp hj n e)

def request (solve : Solver I) (m K D n B : ℕ) (H : History I)
    (a : Script I) (p : Vec I) (j : ℕ) : Snapshot I ℤ :=
  let w := save (charges m K D a n H p B j)
  save (solve (rangeSize (Fintype.card I) B j) (readAt 0 w))

variable {solve : Solver I}

theorem request_ok (ho : MarketOK solve) (ha : Tracks a w)
    (hh : ∀ l, Simple m K (D+1) (hist H l))
    (hp : ∀ i, Sparse (m + pad B) (terms (Fintype.card I) B) (view p i))
    (hj : j ≤ m + pad B) (n : ℕ) (i : I) :
    ((readAt 0 (request solve m K D n B H a p j) i:ℤ):ℝ) =
      2 * Local.small (coeff (Scores.weights w) n (hist H) (view p) B j) i ∧
    |readAt 0 (request solve m K D n B H a p j) i| ≤ 2 * (rangeSize (Fintype.card I) B j:ℤ) := by
  simp only [request,saved]
  exact ho.eq (fun _ => Finset.sum_nonneg fun e _ => (ha.pos e).le)
    (charges_ok ha hh hp hj n) i

def prices (solve : Solver I) (m K D n B : ℕ) (H : History I) (a : Script I) : Snapshot I Num :=
  seekData (request solve m K D n B H a) B (width (m+pad B)) (Fintype.card I * B + 1) (save 0) (m+pad B)

def price (solve : Solver I) (m K D n B : ℕ) (H : History I) (a : Script I) : Vec I :=
  readAt 0 (prices solve m K D n B H a)

theorem price_eq (ho : MarketOK solve) (ha : Tracks a w)
    (hh : ∀ l, Simple m K (D+1) (hist H l)) (n B : ℕ) :
    view (price solve m K D n B H a) =
      Scale.solve (Local.probe (slots decode n (hist H)) (Scores.weights w) (offers decode n (hist H)) B) m B := by
  let U := fun z j => Local.small (coeff (Scores.weights w) n (hist H) z B j)
  exact seek_ok (spent:=0) (ask:=request solve m K D n B H a)
    (U:=U) (limit:=Fintype.card I*B+1) (p:=0)
    (fun _ hp _ hj => request_ok ho ha hh hp hj n) le_rfl
    (fun _ => grid_zero _) (fun _ => Sparse.zero _ _) (by omega) _

def produce (solve : Solver I) (m K D n : ℕ) (H : History I) (a : Script I) : Snapshot I Num :=
  let N := Fintype.card I
  let B := Program.budget N (2*K) (D+1) n
  let t := prices solve m K D (n+1) B H a
  save (fun i => (readAt 0 t i).shorten m (cap N K (D+1)))

def propose (solve : Solver I) (m K D n : ℕ) (H : History I) (a : Script I) : Vec I :=
  readAt 0 (produce solve m K D n H a)

theorem propose_ok (ho : MarketOK solve) (ha : Tracks a w)
    (hn : n < D) (hh : Layer m K (D+1) (n+1) (hist H)) :
    view (propose solve m K D n H a) = Program.propose decode m (2*K) n (hist H) (Scores.weights w) := by
  let p := price solve m K D (n+1) (Program.budget (Fintype.card I) (2*K) (D+1) n) H a
  have he : view p = Program.propose decode m (2*K) n (hist H) (Scores.weights w) :=
    price_eq ho ha hh.bounded _ _
  have hs : Simple m K (D+1) (view p) := he.symm ▸ (step_price (by omega) hh ha.pos).2.2
  have eq : propose solve m K D n H a = p := by
    simp only [propose,produce,saved]
    exact funext (fun i => Num.shorten_ok (hs i))
  exact (congrArg view eq).trans he

end PriceGames.Pivot
end

/- PivotRun -/
section
namespace PriceGames.Pivot
open Exec Ledger Learn Binary Live.Fixed
variable {I : Type*} [Fintype I] [LinearOrder I] {m K D n L : ℕ}
  {T : ℕ → ℕ} {solve : Solver I} {lab : Lab I} {l : Price.Label I}
  {a : Script I} {w : Wallet (Pool I m K (D+1))} {H : History I}

def volume (T : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => 2 + T n * (2*volume T n+1+1)

def single (solve : Solver I) (m K D : ℕ) (lab : Lab I) (n : ℕ)
    (next : History I → Stage I) (H : History I) (a : Script I) : Output I :=
  let p := propose solve m K D n H a
  let child := next (fun j => if j = n then p else H j) (.copy n a)
  let flags := save (lab child.price)
  ⟨child.price,.probe n (notice (n+1) H p child.price (readAt false flags)) child.delta,
    ⟨n,H,a,child.price⟩ :: child.events⟩

def walk (solve : Solver I) (m K D : ℕ) (lab : Lab I) (T : ℕ → ℕ) :
    ℕ → History I → Stage I
  | 0,H,_ => ⟨Exec.vote (fun j : Fin D => H j.val),.zero,[]⟩
  | n+1,H,a => finish (single solve m K D lab n (walk solve m K D lab T n) H) (T n) a

noncomputable def ideal (m K D : ℕ) (l : Price.Label I) (T : ℕ → ℕ) :=
  fixedRun (@decode m K) m (2*K) D l T

noncomputable def roundStep (m K D : ℕ) (l : Price.Label I) (T : ℕ → ℕ)
    (n : ℕ) (H : Learn.Claim.History I) : Step I (Pool I m K (D+1)) := fun v =>
  let p := Program.propose decode m (2*K) n H (Scores.weights v)
  let sub := ideal m K D l T n (Claim.put H n p) ((Live.wire D n).copy v)
  let g := Bids.pay decode l (n+1) H p sub.price
  ⟨sub.price,fun e => v e + g e + (Live.wire D n).merge sub.funds e⟩

theorem walk_ok (ho : MarketOK solve) (hl : Reflects m K (D+1) lab l)
    (hD : D%2 = 1) (hT : ∀ j, 0 < T j ∧ 128 ∣ T j) (hn : n ≤ D)
    (hh : Layer m K (D+1) n (hist H)) (ha : Tracks a w)
    (hc : a.size + volume T n ≤ L) :
    Sim L (volume T n) (Program.calls T n) (walk solve m K D lab T n H a)
      (ideal m K D l T n (hist H) w) := by
  induction n generalizing a w H with
  | zero =>
    rw [walk,ideal,fixedRun]
    refine ⟨vote_ok hD _,initial,rfl,?_,rfl,by simp⟩
    intro i
    obtain ⟨j,hj⟩ := (median_spec (by omega : 0 < D) (fun j : Fin D => hist H j.val i)).1
    change Sparse _ _ (median _)
    rw [← hj]; exact hh.bounded _ _
  | succ n ih =>
    let f := roundStep m K D l T n (hist H)
    let b := single solve m K D lab n (walk solve m K D lab T n) H
    have hs : StepOK L (2*volume T n+1) (1+Program.calls T n) b f := by
      intro r v hr hlim
      let p := propose solve m K D n H r
      let H' := fun j => if j = n then p else H j
      let x := walk solve m K D lab T n H' (.copy n r)
      have he : view p = Program.propose decode m (2*K) n (hist H) (Scores.weights v) :=
        propose_ok ho hr hn hh
      have eh : hist H' = Claim.put (hist H) n (view p) := overwrite _ _ _
      obtain ⟨_,h1,h2⟩ := step_price (by omega : n < D+1) hh hr.pos
      rw [← he,← eh] at h1
      rw [← he] at h2
      have u := ih (by omega) h1 (hr.copy n) (by rw [Script.size];omega)
      have hx : Simple m K (D+1) (view x.price) := u.price.symm ▸ u.short
      have hd := u.tracks.probe l n H p x.price hh.bounded h2
      have ep : view x.price = (ideal m K D l T n (hist H') ((Live.wire D n).copy v)).price := u.price
      rw [ep,eh,he] at hd
      rw [eh,he] at ep
      have hhx := u.short
      rw [eh,he] at hhx
      change Sim _ _ _ ⟨x.price,.probe n (notice (n+1) H p x.price (readAt false (save (lab x.price)))) x.delta,
        ⟨n,H,r,x.price⟩ :: x.events⟩ _
      rw [saved,hl _ hx]
      refine ⟨ep,?_,?_,hhx,?_,?_⟩
      · have eq : (f v).funds - v = (fun e =>
            Bids.pay decode l (n+1) (hist H)
              (Program.propose decode m (2*K) n (hist H) (Scores.weights v)) (f v).price e +
            (Live.wire D n).merge (ideal m K D l T n
              (Claim.put (hist H) n (Program.propose decode m (2*K) n (hist H) (Scores.weights v)))
              ((Live.wire D n).copy v)).funds e) := by
          funext e
          simp only [f,roundStep,Pi.sub_apply]
          ring
        simp only [eq,ep]
        exact hd
      · change 2*x.delta.size + 1 = _
        exact congrArg (fun k => 2*k+1) u.size
      · change x.events.length+1 = _
        rw [Nat.add_comm]; exact congrArg (1+·) u.count
      · intro e he'
        rcases List.mem_cons.mp he' with rfl|he'
        · exact ⟨hn,hh,⟨v,hr⟩,by change r.size ≤ L;omega,hx⟩
        exact u.visits e he'
    rw [volume] at hc ⊢
    rw [walk,Program.calls,ideal,fixedRun]
    exact finish_ok hs ha (by omega) (hT n).1 (hT n).2

def search (solve : Solver I) (J K : ℕ) (lab : Lab I) :=
  let n := Fintype.card I
  let D := Live.levels n
  walk solve (J+K) K D lab (Live.plan n (J+K) K) D (fun _ => 0) .zero

def size (n m K : ℕ) := 1 + volume (Live.plan n m K) (Live.levels n)
def count (n m K : ℕ) := Program.calls (Live.plan n m K) (Live.levels n)

theorem search_ok (ho : MarketOK solve) (J K : ℕ)
    (hl : Reflects (J+K) K (Live.levels (Fintype.card I)+1) lab l) :
    let n := Fintype.card I
    let D := Live.levels n
    let z := search solve J K lab
    Price.Meets (Sparse J K) l (view z.price) ∧ Simple (J+K) K (D+1) (view z.price) ∧
      z.events.length = count n (J+K) K ∧
      ∀ e ∈ z.events, Safe (J+K) K D (size n (J+K) K) e := by
  intro n D z
  have hh : Layer (J+K) K (D+1) D (hist (fun _ : ℕ => (0 : Vec I))) :=
    fun _ _ => by simpa [hist,view] using Sparse.zero (J+K) (Program.budget n (2*K) (D+1) D)
  have he := walk_ok (L:=size n (J+K) K) (T:=Live.plan n (J+K) K) ho hl
    (by unfold Live.levels;omega)
    (fun j => ⟨(by have := Live.plan_min n (J+K) K j;omega),Live.integral_plan _ _ _ _⟩)
    le_rfl hh initial le_rfl
  have eq : hist (fun _ : ℕ => (0 : Vec I)) = fun _ => (0 : I → ℝ) := by funext _ _;simp [hist,view]
  have h := he.price
  rw [eq] at h
  exact ⟨h.symm ▸ meets J K l,he.price.symm ▸ he.short,he.count,he.visits⟩

end PriceGames.Pivot
end

/- ThreeForms -/
section
namespace PriceGames.Pivot.Three
open Exec Layout Finset Bids
variable {I : Type*} {D m K J W : ℕ} {S : Finset Num}

abbrev Axis := Option Bool
abbrev Field := Axis × Bool

def pair : Axis → Forms
  | some b => (some b, none)
  | none => (some false, some true)

def route : Forms → Option (Bool × Axis)
  | (some b, none) => some (true, some b)
  | (none, some b) => some (false, some b)
  | (some false, some true) => some (true, none)
  | (some true, some false) => some (false, none)
  | _ => none

def expand (v : Vec Axis) (f : Forms) : Num :=
  match route f with
  | none => 0
  | some (o,i) => if o then v i else -v i

def project (a : Count.Score Lane Forms) : Count.Score Lane Axis :=
  fun x i => a x (pair i)

def refineCuts (S : Finset Num) := S ∪ S.image (fun t => 1-t)

theorem short (hs : ∀ t ∈ S, Sparse J W t.val) :
    ∀ t ∈ refineCuts S, Sparse J (W+1) t.val := by
  intro t ht
  rcases mem_union.mp ht with h|h
  · exact (hs t h).extend (Nat.le_succ W)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  rw [Num.sub_val, Num.one_val, Nat.add_comm W]
  exact (show Sparse J 1 1 by simpa using Sparse.power (Nat.zero_le J)).sub (hs x hx)

theorem cut_bound (S : Finset Num) : (refineCuts S).card ≤ 2*S.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem cells (S : Finset Num) :
    Fintype.card (Cell Axis (refineCuts S)) ≤ (2*S.card+1)^3 := by
  rw [samples,show Fintype.card Axis = 3 by simp [Axis]]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (cut_bound S) 1) _

theorem states (K H : ℕ) :
    Fintype.card (Count.State Lane Field K H) = (K+1)^6*(2*H+1)^6 := by
  rw [Count.states]
  simp [Lane,Choice,Field,Axis]

theorem integral {F : Type} (a : Count.Score Lane F) (x : Data m K) (i : F) :
    ∃ z : ℤ, Count.eval a x i = z := by
  refine ⟨∑ j : Fin m, (2:ℤ)^j.val * a (Count.emit x j) i, ?_⟩
  unfold Count.eval
  push_cast
  rfl

theorem flip (t : Num) {y : ℝ} (hy : ∃ z : ℤ, y = z) :
    t.val ≤ -y ↔ ¬ (1-t).val ≤ y := by
  obtain ⟨z,rfl⟩ := hy
  obtain ⟨k,hk⟩ := Num.integral t
  rw [Num.sub_val,Num.one_val,hk]
  norm_cast
  omega

theorem picked (a : Count.Score Lane Forms) (x : Data m K) (i : Axis) (t : Num)
    (ht : t ∈ refineCuts S) :
    t.val ≤ (point (locate (refineCuts S) (Count.eval (project a) x)) i).val ↔
    t.val ≤ Count.eval a x (pair i) :=
  (sample_ok _ t ht).trans (bucket_ok _ _ t ht).symm

theorem exact_comparisons (q : ℕ) (s : Shape I D) (x : Data m K) (S : Finset Num) :
    let a := formsOf q s
    let v := point (locate (refineCuts S) (Count.eval (project a) x))
    ∀ f t, t ∈ S → (t.val ≤ (expand v f).val ↔ t.val ≤ Count.eval a x f) := by
  intro a v f t ht
  have pos (i : Axis) : t.val ≤ (v i).val ↔ t.val ≤ Count.eval a x (pair i) :=
    picked a x i t (mem_union_left _ ht)
  have neg (i : Axis) : t.val ≤ (-(v i)).val ↔ t.val ≤ -Count.eval a x (pair i) := by
    rw [Num.neg_val, flip t (Num.integral _), flip t (integral _ _ _)]
    exact not_congr (picked a x i (1-t) (mem_union_right _ (mem_image_of_mem _ ht)))
  have rev (i : Axis) : t.val ≤ (-(v i)).val ↔ t.val ≤ Count.eval a x (pair i).swap := by
    rw [neg, show a = formsOf q s from rfl, form_eq, form_eq]
    simp only [Prod.fst_swap,Prod.snd_swap]
    rw [← mul_neg, neg_sub]
  have diag (b : Choice) : t.val ≤ (0:Num).val ↔ t.val ≤ Count.eval a x (b,b) := by
    simp [a,form_eq]
  rcases f with ⟨_|(_|_),_|(_|_)⟩
  · exact diag none
  · exact rev (some false)
  · exact rev (some true)
  · exact pos (some false)
  · exact diag (some false)
  · exact pos none
  · exact pos (some true)
  · exact rev none
  · exact diag (some true)

/-- Find the bin of a sparse sample without ever enumerating old cells. -/
def identify (S : Finset Num) (x : Num) : Bin S :=
  let T := S.filter (fun t => t ≤ x)
  if h : T.Nonempty then some ⟨T.max' h,(mem_filter.mp (max'_mem T h)).1⟩ else none

theorem identify_ok (S : Finset Num) (x : Num) : identify S x = bucket S x.val := by
  unfold identify bucket
  simp only [Num.le_iff]

def liftCell (r : Cell Axis (refineCuts S)) : Cell Forms S :=
  fun f => identify S (expand (point r) f)

theorem lift_ok (q : ℕ) (s : Shape I D) (x : Data m K) (S : Finset Num) :
    liftCell (locate (refineCuts S) (Count.eval (project (formsOf q s)) x)) =
      locate S (Count.eval (formsOf q s) x) := by
  funext f
  unfold liftCell
  rw [identify_ok]
  apply Exec.uniq
  intro t ht
  exact (bucket_ok _ _ _ ht).symm.trans
    ((exact_comparisons q s x S f t ht).trans (bucket_ok _ _ _ ht))

end PriceGames.Pivot.Three
end

/- ThreeMarket -/
section
namespace PriceGames.Pivot.Three
open Exec Layout Learn Ledger Binary Finset Scale Bids
variable {I : Type*} [Fintype I] [LinearOrder I] {m K D B j : ℕ}
    {a : Script I} {w : Wallet (Pool I m K (D+1))} {H : History I} {p : Vec I}

def tally {S : Finset Num} (m K J W q : ℕ) (s : Shape I (D+1))
    (r : Cell Axis S) :=
  Gap.count m K W (2*q) (Exec.score r (project (formsOf q s)))
    (fun z => (limit r z).word J W) (sense r)

omit [Fintype I] [LinearOrder I] in
theorem tally_eq {S : Finset Num} (m K J W q : ℕ) (s : Shape I (D+1))
    (r : Cell Axis S) :
    tally m K J W q s r = frequency m K J W (2*q) (project (formsOf q s)) r := by
  apply Gap.count_eq
  intro f
  simp [Exec.score,project,formsOf,letter,Gap.empty,Layout.signed,ite_self]

def dummy (m K : ℕ) :=
  Gap.count (F:=Empty) (L:=Bool) m K 0 0 (fun _ _ => 0) (fun _ => []) (fun _ => true)

theorem dummy_eq (m K : ℕ) : dummy m K = codes m K :=
  Gap.count_eq (a:=fun (_ : Count.Bits Bool) (_ : Empty) => 0) (fun _ => rfl) _ _ _ _ _ _

def share (m K : ℕ) (a : Script I) (n : ℕ) (H : History I) (p : Vec I)
    (B j : ℕ) (e : Fast.Index I B j) (s : Shape I (D+1))
    (r : Cell Forms (cuts a H p B j s)) : ℚ :=
  let N := Fintype.card I
  let v := point r
  (if key (factor N) s n H p (rangeSize N B j) (j-pad B) v = e then funds a s v else 0)
    / (if s.2.2.isSome then 1 else (dummy m K:ℚ))

theorem share_eq (m K : ℕ) (a : Script I) (n : ℕ) (H : History I) (p : Vec I)
    (B j : ℕ) (e : Fast.Index I B j) (s : Shape I (D+1)) :
    share m K a n H p B j e s = Pivot.amount m K a n H p B j e s := by
  funext r
  simp only [share,Pivot.amount,dummy_eq]

def sumCells {S : Finset Num} (m K J W q : ℕ) (s : Shape I (D+1))
    (g : Cell Forms S → ℚ) : ℚ :=
  ∑ r : Cell Axis (refineCuts S),
    (tally m K J (W+1) q s r : ℚ) * g (liftCell r)

omit [Fintype I] [LinearOrder I] in
theorem sumCells_eq {S : Finset Num} {J W : ℕ} (hs : ∀ t ∈ S, Sparse J W t.val)
    (m K q : ℕ) (s : Shape I (D+1)) (g : Cell Forms S → ℚ) :
    sumCells m K J W q s g =
    ∑ r : Cell Forms S, (frequency m K J W (2*q) (formsOf q s) r : ℚ) * g r := by
  have h : ∀ x i, |project (formsOf q s) x i| ≤ ((2*q:ℕ):ℤ) :=
    fun x i => forms_small _ _ x (pair i)
  apply Rat.cast_injective (α:=ℝ)
  simp only [sumCells,tally_eq]
  rw [aggregate (short hs) h m K (fun r => g (liftCell r)), aggregate hs (forms_small q s)]
  simp only [lift_ok]

def charges (m K D : ℕ) (a : Script I) (n : ℕ) (H : History I) (p : Vec I)
    (B j : ℕ) (e : Fast.Index I B j) : ℚ :=
  let N := Fintype.card I
  ∑ s : Shape I (D+1), sumCells m K (m+pad B) (cutTerms N B K (D+1)) (factor N) s
    (share m K a n H p B j e s)

theorem charges_eq (ha : Tracks a w) (hh : ∀ l, Simple m K (D+1) (hist H l))
    (hp : ∀ i, Sparse (m+pad B) (terms (Fintype.card I) B) (view p i))
    (hj : j ≤ m+pad B) (n : ℕ) (e : Fast.Index I B j) :
    charges m K D a n H p B j e = Pivot.charges m K D a n H p B j e := by
  simp only [charges,share_eq]
  exact sum_congr rfl (fun s _ => sumCells_eq (cut_short ha hh hp hj s) m K _ s
    (Pivot.amount m K a n H p B j e s))

theorem charges_ok (ha : Tracks a w) (hh : ∀ l, Simple m K (D+1) (hist H l))
    (hp : ∀ i, Sparse (m+pad B) (terms (Fintype.card I) B) (view p i))
    (hj : j ≤ m+pad B) (n : ℕ) (e : Fast.Index I B j) :
    (charges m K D a n H p B j e:ℝ) = coeff (Scores.weights w) n (hist H) (view p) B j e := by
  rw [charges_eq ha hh hp hj]
  exact Pivot.charges_ok ha hh hp hj n e

def request (solve : Solver I) (m K D n B : ℕ) (H : History I)
    (a : Script I) (p : Vec I) (j : ℕ) : Snapshot I ℤ :=
  let w := save (charges m K D a n H p B j)
  save (solve (rangeSize (Fintype.card I) B j) (readAt 0 w))

variable {solve : Solver I}

theorem request_ok (ho : MarketOK solve) (ha : Tracks a w)
    (hh : ∀ l, Simple m K (D+1) (hist H l))
    (hp : ∀ i, Sparse (m + pad B) (terms (Fintype.card I) B) (view p i))
    (hj : j ≤ m + pad B) (n : ℕ) (i : I) :
    ((readAt 0 (request solve m K D n B H a p j) i:ℤ):ℝ) =
      2 * Local.small (coeff (Scores.weights w) n (hist H) (view p) B j) i ∧
    |readAt 0 (request solve m K D n B H a p j) i| ≤ 2 * (rangeSize (Fintype.card I) B j:ℤ) := by
  simp only [request,saved]
  exact ho.eq (fun _ => Finset.sum_nonneg fun e _ => (ha.pos e).le)
    (charges_ok ha hh hp hj n) i

def prices (solve : Solver I) (m K D n B : ℕ) (H : History I) (a : Script I) : Snapshot I Num :=
  seekData (request solve m K D n B H a) B (width (m+pad B)) (Fintype.card I * B + 1) (save 0) (m+pad B)

def price (solve : Solver I) (m K D n B : ℕ) (H : History I) (a : Script I) : Vec I :=
  readAt 0 (prices solve m K D n B H a)

theorem price_eq (ho : MarketOK solve) (ha : Tracks a w)
    (hh : ∀ l, Simple m K (D+1) (hist H l)) (n B : ℕ) :
    view (price solve m K D n B H a) =
      Scale.solve (Local.probe (slots decode n (hist H)) (Scores.weights w) (offers decode n (hist H)) B) m B := by
  let U := fun z j => Local.small (coeff (Scores.weights w) n (hist H) z B j)
  exact seek_ok (spent:=0) (ask:=request solve m K D n B H a)
    (U:=U) (limit:=Fintype.card I*B+1) (p:=0)
    (fun _ hp _ hj => request_ok ho ha hh hp hj n) le_rfl
    (fun _ => grid_zero _) (fun _ => Sparse.zero _ _) (by omega) _

def produce (solve : Solver I) (m K D n : ℕ) (H : History I) (a : Script I) : Snapshot I Num :=
  let N := Fintype.card I
  let B := Program.budget N (2*K) (D+1) n
  let t := prices solve m K D (n+1) B H a
  save (fun i => (readAt 0 t i).shorten m (cap N K (D+1)))

def propose (solve : Solver I) (m K D n : ℕ) (H : History I) (a : Script I) : Vec I :=
  readAt 0 (produce solve m K D n H a)

theorem propose_same (ho : MarketOK solve) (ha : Tracks a w) {n : ℕ}
    (hh : Layer m K (D+1) (n+1) (hist H)) :
    propose solve m K D n H a = Pivot.propose solve m K D n H a := by
  let B := Program.budget (Fintype.card I) (2*K) (D+1) n
  have he : view (price solve m K D (n+1) B H a) =
      view (Pivot.price solve m K D (n+1) B H a) :=
    (price_eq ho ha hh.bounded _ _).trans (Pivot.price_eq ho ha hh.bounded _ _).symm
  funext i
  simp only [propose,produce,Pivot.propose,Pivot.produce,saved]
  exact congrArg (Num.shorten m (cap (Fintype.card I) K (D+1)))
    (Num.eq_of_val (congrFun he i))

end PriceGames.Pivot.Three
end

/- ThreeSolve -/
section
namespace PriceGames.Pivot.Three
open Exec Ledger Learn Binary Live.Fixed
variable {I : Type*} [Fintype I] [LinearOrder I] {m K D n L : ℕ}
  {T : ℕ → ℕ} {solve : Solver I} {lab : Lab I} {l : Price.Label I}
  {a : Script I} {w : Wallet (Pool I m K (D+1))} {H : History I}

def single (solve : Solver I) (m K D : ℕ) (lab : Lab I) (n : ℕ)
    (next : History I → Stage I) (H : History I) (a : Script I) : Output I :=
  let p := propose solve m K D n H a
  let child := next (fun j => if j = n then p else H j) (.copy n a)
  let flags := save (lab child.price)
  ⟨child.price,.probe n (notice (n+1) H p child.price (readAt false flags)) child.delta,
    ⟨n,H,a,child.price⟩ :: child.events⟩

def walk (solve : Solver I) (m K D : ℕ) (lab : Lab I) (T : ℕ → ℕ) :
    ℕ → History I → Stage I
  | 0,H,_ => ⟨Exec.vote (fun j : Fin D => H j.val),.zero,[]⟩
  | n+1,H,a => finish (single solve m K D lab n (walk solve m K D lab T n) H) (T n) a

def search (solve : Solver I) (J K : ℕ) (lab : Lab I) :=
  let n := Fintype.card I
  let D := Live.levels n
  walk solve (J+K) K D lab (Live.plan n (J+K) K) D (fun _ => 0) .zero

omit [LinearOrder I] in
theorem sweep_agree {f g : Stage I} (a : Script I) (k : ℕ)
    (good : ∀ e ∈ (sweep g a k).events, Safe m K D L e)
    (step : ∀ r, (∀ e ∈ (g r).events, Safe m K D L e) → f r = g r) :
    sweep f a k = sweep g a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sweep,List.mem_append] at good
    rw [sweep,sweep,ih (fun e he => good e (.inr he))]
    rw [step _ (fun e he => good e (.inl he))]

theorem walk_agree (ho : MarketOK solve)
    (good : ∀ e ∈ (Pivot.walk solve m K D lab T n H a).events, Safe m K D L e) :
    walk solve m K D lab T n H a = Pivot.walk solve m K D lab T n H a := by
  induction n generalizing a H with
  | zero => rfl
  | succ n ih =>
    rw [walk, Pivot.walk, finish, finish]
    rw [Pivot.walk,finish] at good
    refine congrArg (fun y : Partial I (T n) =>
      Output.mk (if h : 0 < T n then Exec.vote (duplicate y.answers h) else 0)
        (.clip (T n/128) y.delta) y.events) (sweep_agree _ _ good ?_)
    intro r hr
    let p := Pivot.propose solve m K D n H r
    let H' := fun j => if j = n then p else H j
    let v := Pivot.walk solve m K D lab T n H' (.copy n r)
    have h : Safe m K D L (I:=I) ⟨n,H,r,v.price⟩ := hr _ (List.mem_cons_self)
    obtain ⟨u,hu⟩ := h.account
    have e : propose solve m K D n H r = p := propose_same ho hu h.prices
    have hc : walk solve m K D lab T n H' (.copy n r) = v :=
      ih (fun t ht => hr t (List.mem_cons_of_mem _ ht))
    simp only [single,Pivot.single,e]
    unfold v H' at hc
    rw [hc]

theorem search_eq (ho : MarketOK solve) (J K : ℕ) (lab : Lab I) :
    search solve J K lab = Pivot.search solve J K lab := by
  have hi : Function.Injective (view (I:=I)) :=
    fun _ _ h => funext fun i => Num.eq_of_val (congrFun h i)
  let L' : Price.Label I := fun p => lab (Function.invFun view p)
  have hr : Reflects (J+K) K (Live.levels (Fintype.card I)+1) lab L' :=
    fun x _ => congrArg lab (Function.leftInverse_invFun hi x).symm
  exact walk_agree ho (Pivot.search_ok ho J K hr).2.2.2

end PriceGames.Pivot.Three
end
