import PriceGames.Prices.Recursion.AccountSize
import PriceGames.Counting.Cells

/-!
# Replaying the scores in Appendix B

Every recorded proposal fixes the comparisons between an expert's options.
If two experts make the same comparisons, including ties, and this stays
true under the level swaps, the replay assigns them the same scores.
-/
noncomputable section
namespace PriceGames.Live.Replay
open Learn Learn.Claim Bids Price
open Scores (weights)
open scoped Classical

variable {I A E : Type*} {D : ℕ}

structure Record (I : Type*) where
  level : ℕ
  history : History I
  price : I → ℝ

def amount (d : A → ℝ) (r : Record I) (e : Expert I A D) (i : Choice) :=
  offers d r.level r.history e i + (slots d r.level r.history e i).read r.price

def Agree (d : A → ℝ) (r : Record I) (e f : Expert I A D) : Prop :=
  slots d r.level r.history e = slots d r.level r.history f ∧
  ∀ i j, amount d r e i ≤ amount d r e j ↔ amount d r f i ≤ amount d r f j

private theorem active (d : A → ℝ) (r : Record I) (e : Expert I A D) (j : Choice) :
    Market.Active (slots d r.level r.history e) (offers d r.level r.history e) r.price j ↔
      ∀ i, amount d r e i ≤ amount d r e j := by
  change amount d r e j = topVal (amount d r e) ↔ _
  exact ⟨fun h i => (le_topVal _ i).trans_eq h.symm,
    fun h => le_antisymm (le_topVal _ _) (topVal_le h)⟩

theorem same_gain {d : A → ℝ} {r : Record I} {e f : Expert I A D}
    (h : Agree d r e f) (L : Label I) (x : I → ℝ) :
    Bids.pay d L r.level r.history r.price x e =
      Bids.pay d L r.level r.history r.price x f := by
  unfold Bids.pay Market.gain
  apply congrArg Neg.neg
  apply congrArg topVal
  funext j
  have ha := (active d r e j).trans ((forall_congr' (fun i => h.2 i j)).trans
    (active d r f j).symm)
  by_cases a : Market.Active (slots d r.level r.history e) (offers d r.level r.history e) r.price j
  · rw [if_pos a,if_pos (ha.mp a),h.1]
  · rw [if_neg a,if_neg (mt ha.mpr a)]

def Shared (R : E → E → Prop) (s : Wallet E) := ∀ e f, R e f → s e = s f

structure Stable (R : E → E → Prop) (l : Link E) : Prop where
  fresh : ∀ e f, R e f → (l.fresh e ↔ l.fresh f)
  swap : ∀ e f, R e f → R (l.swap e) (l.swap f)

private theorem copy {R : E → E → Prop} {l : Link E} (hl : Stable R l)
    {s : Wallet E} (h : Shared R s) : Shared R (l.copy s) := by
  intro e f hef
  apply h
  unfold Link.src
  rw [propext (hl.fresh e f hef)]
  split
  · exact hl.swap _ _ hef
  · exact hef

private theorem merge {R : E → E → Prop} {l : Link E} (hl : Stable R l)
    {b : Wallet E} (h : Shared R b) : Shared R (l.merge b) := by
  intro e f hef
  have h' := hl.swap _ _ hef
  unfold Link.merge
  rw [propext (hl.fresh _ _ hef),propext (hl.fresh _ _ h'),h _ _ hef,h _ _ h']

section Calls
variable [Fintype I] [LinearOrder I] [Fintype A]
variable (d : A → ℝ) (J K D : ℕ) (L : Label I) (T : ℕ → ℕ)

private def before (n : ℕ) (H : History I) (s : Wallet (Expert I A (D+1))) :=
  trajectory (Accounts.probe d J K D L T n H) s

/-- Record just the data needed for the comparisons. Feedback at a given
probe is common to all experts. -/
def records : ℕ → History I → Wallet (Expert I A (D+1)) → List (Record I)
  | 0,_,_ => []
  | n+1,H,s => (List.range (T n)).flatMap fun t =>
      let z := before d J K D L T n H s t
      let p := Program.propose d J K n H (weights z)
      ⟨n+1,H,p⟩ :: records n (put H n p) ((wire D n).copy z)

private theorem flat_length {X : Type*} (f : ℕ → List X) {k : ℕ} (h : ∀ t, (f t).length = k)
    (l : List ℕ) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons t l ih => simp only [List.flatMap_cons,List.length_append,h,ih,
      List.length_cons,Nat.succ_mul,add_comm]

theorem records_length (n : ℕ) (H : History I) (s : Wallet (Expert I A (D+1))) :
    (records d J K D L T n H s).length = Program.calls T n := by
  induction n generalizing H s with
  | zero => rfl
  | succ n ih =>
    rw [records,Program.calls]
    apply Eq.trans (flat_length _ (k:=1+Program.calls T n) ?_ _)
    · rw [List.length_range]
    · intro t
      simp only [List.length_cons,ih,add_comm]

variable (R : Expert I A (D+1) → Expert I A (D+1) → Prop)

variable (P : Record I → Prop)

/-- Only the completed probes before t and their descendants have to
satisfy P. In a child we may reuse the same relation as at the parent. -/
def Aligned : ℕ → History I → Wallet (Expert I A (D+1)) → Prop
  | 0,_,s => Shared R s
  | n+1,H,s =>
    let z := before d J K D L T n H s
    let p := fun t => Program.propose d J K n H (weights (z t))
    let H' := fun t => put H n (p t)
    let w := fun t => (wire D n).copy (z t)
    let past := fun t => ∀ a < t, P ⟨n+1,H,p a⟩ ∧
      ∀ r ∈ records d J K D L T n (H' a) (w a), P r
    (∀ t ≤ T n, past t → Shared R (z t)) ∧
    ∀ t < T n, past t → Aligned n (H' t) (w t)

/-- The tests can be refined at any time. A prefix only depends on its own
history. The common scores include every copy and every merged report. -/
theorem replay (stable : ∀ n, Stable R (wire D n))
    (equal : ∀ r, P r → ∀ e f, R e f → Agree d r e f)
    (n : ℕ) (H : History I) (s : Wallet (Expert I A (D+1))) (hs : Shared R s) :
    ((∀ r ∈ records d J K D L T n H s, P r) → Shared R (localRun d J K D L T n H s).funds) ∧
      Aligned d J K D L T R P n H s := by
  induction n generalizing H s with
  | zero => exact ⟨fun _ _ _ _ => rfl,hs⟩
  | succ n ih =>
    let z := before d J K D L T n H s
    let p := fun t => Program.propose d J K n H (weights (z t))
    let H' := fun t => put H n (p t)
    let w := fun t => (wire D n).copy (z t)
    let sub := fun t => localRun d J K D L T n (H' t) (w t)
    let past := fun (t : ℕ) => ∀ a < t, P ⟨n+1,H,p a⟩ ∧
      ∀ r ∈ records d J K D L T n (H' a) (w a), P r
    have child (t : ℕ) (hz : Shared R (z t)) :=
      ih (H' t) (w t) (copy (stable n) hz)
    have prefixes (t : ℕ) (ht : past t) : Shared R (z t) := by
      induction t with
      | zero => exact hs
      | succ t prev =>
        have hprev := prev (fun a ha => ht a (Nat.lt_succ_of_lt ha))
        obtain ⟨hp,hsub⟩ := ht t (Nat.lt_succ_self t)
        have b := merge (stable n) ((child t hprev).1 hsub)
        intro e f hef
        have g := same_gain (equal _ hp e f hef) L (sub t).price
        exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (hprev e f hef) g) (b e f hef)
    constructor
    · intro ok e f hef
      have done : past (T n) := by
        intro t ht
        have slice (r : Record I)
            (hr : r ∈ (⟨n+1,H,p t⟩ :: records d J K D L T n (H' t) (w t))) : P r := by
          apply ok r
          rw [records]
          exact List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,hr⟩
        exact ⟨slice _ (List.mem_cons_self ..),fun r hr => slice r (List.mem_cons_of_mem _ hr)⟩
      change max 0 (z (T n) e - s e - (T n:ℝ)/128) = max 0 (z (T n) f - s f - (T n:ℝ)/128)
      rw [prefixes _ done _ _ hef,hs e f hef]
    · rw [Aligned]
      exact ⟨fun t _ => prefixes t,fun t _ ht => (child t (prefixes t ht)).2⟩

end Calls

/-! ## The three coordinates used for grouping experts -/

section Cells
variable {B : Type*} {k : ℕ}

/-- Forget only the codes. In particular the pivot level remains part of
the layout until a copy operation moves it. -/
def layout (e : Expert I B k) : Expert I Unit k :=
  (e.1,fun b => ((e.2.1 b).1,()),e.2.2.map fun p => (p.1,p.2.1,()))

private def signed (h : Bool) (z : ℤ) := if h then z else -z

private def base (g : B → ℤ) (e : Expert I B k) : ℤ :=
  match e.2.2 with
  | none => 0
  | some (_,_,c) => signed e.1 (g c)

private def shift (g : B → ℤ) (e : Expert I B k) : Choice → ℤ
  | none => 0
  | some b => signed e.1 (g (e.2.1 b).2) - base g e

/-- The two option coordinates and their difference. -/
def axis (u : ℕ) (g : B → ℤ) (e : Expert I B k) : Choice → ℤ
  | some b => (u:ℤ) * shift g e (some b)
  | none => (u:ℤ) * (shift g e (some false) - shift g e (some true))

def point (u : ℕ) (g : B → ℤ) (e : Expert I B k) := fun a => (axis u g e a : ℝ)

def Group (u : ℕ) (g : B → ℤ) (S : Finset ℝ) (e f : Expert I B k) :=
  layout e = layout f ∧ Cells.Same S (point u g e) (point u g f)

private theorem moved (j l : Fin (D+1)) (e : Expert I B (D+1)) :
    layout (turn j l e) = turn j l (layout e) := by
  rcases e with ⟨h,p,_|⟨i,a⟩⟩ <;> rfl

private theorem unchanged (u : ℕ) (g : B → ℤ) (j l : Fin (D+1))
    (e : Expert I B (D+1)) : point u g (turn j l e) = point u g e := by
  rcases e with ⟨h,p,_|⟨i,a⟩⟩ <;> funext x <;> cases x <;> rfl

private theorem stable (u : ℕ) (g : B → ℤ) (S : Finset ℝ) (n : ℕ) :
    Stable (Group u g S) (wire (I:=I) D n) := by
  unfold wire
  split
  · constructor
    · rintro ⟨h,p,_|⟨j,a⟩⟩ ⟨h',p',_|⟨l,b⟩⟩ h
      all_goals
        have eq := h.1
        simp [layout] at eq ⊢
      exact eq.2.2.1 ▸ Iff.rfl
    · intro e f h
      change Group _ _ _ (turn _ _ e) (turn _ _ f)
      unfold Group
      rw [moved,moved,h.1,unchanged,unchanged]
      exact ⟨rfl,h.2⟩
  · exact ⟨fun _ _ _ => Iff.rfl,fun _ _ h => h⟩

private def plain (r : Record I) (l : Expert I Unit k) (i : Choice) :=
  amount (fun _ => 0) r l i

private def enabled (r : Record I) (l : Expert I Unit k) :=
  (priceOf (fun _ => 0) r.level r.history l).isSome

private theorem same_slots (g : B → ℤ) (r : Record I) (e : Expert I B k) :
    slots (fun a => (g a : ℝ)) r.level r.history e =
      slots (fun _ => 0) r.level r.history (layout e) := by
  funext i
  rcases e with ⟨h,p,_|⟨j,a,c⟩⟩ <;> cases i <;>
    simp [slots,priceOf,threshold,layout]

private theorem split_amount (g : B → ℤ) (r : Record I) (e : Expert I B k) (i : Choice) :
    amount (fun a => (g a : ℝ)) r e i = plain r (layout e) i +
      if enabled r (layout e) then (shift g e i : ℝ) else 0 := by
  unfold plain amount
  rw [same_slots]
  rcases e with ⟨h,p,_|⟨j,a,c⟩⟩ <;> cases i <;>
    simp [enabled,layout,offers,priceOf,threshold,shift,base,signed,bid,diff] <;>
    split_ifs <;> simp_all <;> ring

/-- A single pool of cuts for the whole record, including every possible
layout of a copied account. Extra cuts for the current proposal are allowed.
The ceiling leaves the integer thresholds in the paper unchanged. -/
private def cut (u : ℕ) (r : Record I) (l : Expert I Unit k) (i j : Choice) : ℤ :=
  ⌈(u:ℝ) * (plain r l i - plain r l j)⌉

def cuts [Fintype I] (D u : ℕ) (rs : List (Record I)) : Finset ℝ :=
  rs.toFinset.biUnion fun r =>
    (Finset.univ : Finset (Expert I Unit D × Choice × Choice)).biUnion fun z =>
      let t : ℝ := cut u r z.1 z.2.1 z.2.2
      {t,1-t}

private theorem reflected {S : Finset ℝ} {t : ℤ} {x y : Choice → ℤ}
    (h : Cells.Same S (fun b => (x b : ℝ)) (fun b => (y b : ℝ)))
    (ht : (t:ℝ) ∈ S) (hn : 1-(t:ℝ) ∈ S) (b : Choice) :
    (t ≤ x b ↔ t ≤ y b) ∧ (t ≤ -x b ↔ t ≤ -y b) := by
  dsimp only [Cells.Same] at h
  have a : t ≤ x b ↔ t ≤ y b := by exact_mod_cast h b _ ht
  have c : 1-t ≤ x b ↔ 1-t ≤ y b := by exact_mod_cast h b _ hn
  exact ⟨a,by omega⟩

private theorem pairs {u : ℕ} {g : B → ℤ} {S : Finset ℝ} {e f : Expert I B k}
    {t : ℤ} (ht : (t:ℝ) ∈ S) (hn : 1-(t:ℝ) ∈ S)
    (h : Cells.Same S (point u g e) (point u g f)) (i j : Choice) :
    (t ≤ (u:ℤ) * (shift g e j - shift g e i) ↔ t ≤ (u:ℤ) * (shift g f j - shift g f i)) := by
  have a := reflected (x:=axis u g e) (y:=axis u g f) h ht hn
  rcases i with _|(_|_) <;> rcases j with _|(_|_)
  · simp only [sub_self]
  · simpa only [axis,shift,sub_zero] using (a (some false)).1
  · simpa only [axis,shift,sub_zero] using (a (some true)).1
  · simpa only [axis,shift,zero_sub,mul_neg] using (a (some false)).2
  · simp only [sub_self]
  · simpa only [axis,← mul_neg,neg_sub] using (a none).2
  · simpa only [axis,shift,zero_sub,mul_neg] using (a (some true)).2
  · exact (a none).1
  · simp only [sub_self]

private theorem cut_iff {u : ℕ} (hu : 0 < u) (r : Record I) (l : Expert I Unit k)
    (i j : Choice) (x y : ℤ) :
    plain r l i + (x:ℝ) ≤ plain r l j + (y:ℝ) ↔ cut u r l i j ≤ (u:ℤ) * (y-x) := by
  rw [cut,Int.ceil_le]
  push_cast
  rw [mul_le_mul_left (by exact_mod_cast hu : (0:ℝ) < u)]
  constructor <;> intro h <;> linarith

private theorem covered [Fintype I] {u : ℕ} (hu : 0 < u) {g : B → ℤ}
    {rs : List (Record I)} {r : Record I} (hr : r ∈ rs)
    {S : Finset ℝ} (sub : cuts k u rs ⊆ S) {e f : Expert I B k} (h : Group u g S e f) :
    Agree (fun a => (g a : ℝ)) r e f := by
  constructor
  · rw [same_slots,same_slots,h.1]
  intro i j
  rw [split_amount,split_amount,split_amount,split_amount,h.1]
  by_cases a : enabled r (layout f)
  · simp only [a,if_true]
    rw [cut_iff hu,cut_iff hu]
    have both : ∀ t ∈ ({(cut u r (layout f) i j:ℝ),1-(cut u r (layout f) i j:ℝ)} : Finset ℝ),
        t ∈ S := by
      intro t ht
      apply sub
      exact Finset.mem_biUnion.mpr ⟨r,List.mem_toFinset.mpr hr,
        Finset.mem_biUnion.mpr ⟨(layout f,i,j),Finset.mem_univ _,ht⟩⟩
    exact pairs (both _ (Finset.mem_insert_self ..)) (both _ (by simp)) h.2 i j
  · simp [a]

/-- Integer value of a pair of binary masks. -/
def code {m K : ℕ} (c : Binary.Code m K) : ℤ :=
  (∑ i ∈ c.1.val, (2:ℤ)^i.val) - ∑ i ∈ c.2.val, (2:ℤ)^i.val

private theorem actual {m K : ℕ} :
    (fun a => (code a : ℝ)) = @Binary.decode m K := by
  ext
  simp [code,Binary.decode,Binary.value]

variable [Fintype I] [LinearOrder I]

/-- For the binary recursion, an expert is determined for scoring purposes
by its layout and the three bins. Every layout uses the same cuts, and
at each node only cuts from the preceding probes are needed. -/
theorem cell_replay (J K : ℕ) (L : Label I) {u : ℕ} (hu : 0 < u) (S : Finset ℝ) :
    let n := Fintype.card I
    let D := levels n
    let T := plan n (J+K) K
    let d := @Binary.decode (J+K) K
    let R := Group (I:=I) (k:=D+1) u (@code (J+K) K) S
    let P := fun r => cuts (D+1) u [r] ⊆ S
    Aligned d (J+K) (2*K) D L T R P D (fun _ => 0) 0 := by
  intro n D T d R P
  refine (replay d (J+K) (2*K) D L T R P (stable u _ S) ?_ D _ 0 (fun _ _ _ => rfl)).2
  intro r sub e f h
  have eq := covered hu (List.mem_singleton_self r) sub h
  rwa [actual] at eq

end Cells

end PriceGames.Live.Replay
