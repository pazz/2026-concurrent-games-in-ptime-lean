import PriceGames.Prices.Recursion.Witness
import PriceGames.Markets.MarketSafety
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
A concrete market with two bids of the same sign and at most one pivot.
The description of an expert has just three independent numerical fields.
-/

noncomputable section
open Finset
namespace PriceGames.Bids
open Market Price Learn Learn.Claim

abbrev Atom (I C : Type*) := I × C
abbrev Pivot (I C : Type*) (D : ℕ) := Option (Fin D × Atom I C)
abbrev Expert (I C : Type*) (D : ℕ) := Bool × (Bool → Atom I C) × Pivot I C D
abbrev Choice := Option Bool

variable {I C U : Type*} {D : ℕ}

def slope (h : Bool) (i : I) : Slot I := if h then .down i else .up i
def bid (h : Bool) (d : ℝ) := if h then d else -d

def threshold (d : C → ℝ) (k : ℕ) (H : History I) (h : Bool) :
    Pivot I C D → Option ℝ
  | none => some 0
  | some (j,i,c) => if k ≤ j.val then some (diff h (d c) (H j.val i)) else none

def priceOf (d : C → ℝ) (k : ℕ) (H : History I) (e : Expert I C D) :=
  threshold d k H e.1 e.2.2

def slots (d : C → ℝ) (k : ℕ) (H : History I) (e : Expert I C D) : Choice → Slot I
  | none => .cash
  | some o => if (priceOf d k H e).isSome then slope e.1 (e.2.1 o).1 else .cash

def offers (d : C → ℝ) (k : ℕ) (H : History I) (e : Expert I C D) : Choice → ℝ
  | none => 0
  | some o => match priceOf d k H e with
    | none => 0
    | some t => bid e.1 (d (e.2.1 o).2) - t

theorem read_bid (h : Bool) (d : ℝ) (i : I) (p : I → ℝ) :
    bid h d + (slope h i).read p = diff h d (p i) := by
  cases h <;> simp [diff,bid,slope,Slot.read] <;> ring

variable {d : C → ℝ} {k : ℕ} {H : History I} {e : Expert I C D} {t : ℝ}

theorem at_bid (he : priceOf d k H e = some t) (p : I → ℝ) (o : Bool) :
    offers d k H e (some o) + (slots d k H e (some o)).read p =
      diff e.1 (d (e.2.1 o).2) (p (e.2.1 o).1) - t := by
  simp only [slots,offers,he,Option.isSome_some,if_true]
  rw [← read_bid]
  ring

theorem at_cash (d : C → ℝ) (k : ℕ) (H : History I) (e : Expert I C D) (p : I → ℝ) :
    offers d k H e none + (slots d k H e none).read p = 0 := by
  simp [offers,slots,Slot.read]

theorem cash_le (d : C → ℝ) (k : ℕ) (H : History I) (e : Expert I C D) (p : I → ℝ) :
    0 ≤ utility (slots d k H e) (offers d k H e) p := by
  rw [← at_cash d k H e p]
  exact le_topVal (fun o => offers d k H e o + (slots d k H e o).read p) none

theorem bid_le (he : priceOf d k H e = some t) (p : I → ℝ) (o : Bool) :
    diff e.1 (d (e.2.1 o).2) (p (e.2.1 o).1) - t ≤
      utility (slots d k H e) (offers d k H e) p := by
  rw [← at_bid he]
  exact le_topVal (fun a => offers d k H e a + (slots d k H e a).read p) (some o)

def direction (L : Label I) (p x : I → ℝ) (i : I) :=
  if p i < x i then (1:ℝ) else if x i < p i then -1 else if L x i then 1 else -1

theorem unitDir (L : Label I) (p x : I → ℝ) : UnitDir (direction L p x) := by
  intro i
  unfold direction
  split_ifs <;> norm_num

def pay (d : C → ℝ) (L : Label I) (k : ℕ) (H : History I) (p x : I → ℝ)
    (e : Expert I C D) :=
  gain (slots d k H e) (offers d k H e) p (direction L p x)

theorem sleep (he : priceOf d k H e = none) (L : Label I) (p x : I → ℝ) :
    pay d L k H p x e = 0 := by
  obtain ⟨a,_,ha⟩ := gain_at (slots d k H e) (offers d k H e) p (unitDir L p x)
  unfold pay
  rw [ha]
  cases a <;> simp [slots,he,Slot.read]

section Market
variable [Fintype I] [LinearOrder I] [Fintype C]

abbrev Quotes (I C : Type*) (D : ℕ) := ℕ → History I → Wallet (Expert I C D) → I → ℝ

def Clears (d : C → ℝ) (q : Quotes I C D) : Prop :=
  ∀ k H w, Positive w → LexMin (fun _ => True)
    (cost (slots d k H) w (offers d k H)) (q k H w)

def market (L : Label I) {q : Quotes I C D} (hq : Clears d q) :
    Engine I (Expert I C D) where
  quote := q
  pay := pay d L
  range _ _ p x _ := gain_range _ _ p (unitDir L p x)
  fair k H w hw x := Market.fair (fun e => (hw e).le) (hq k H w hw) (unitDir L _ x)

end Market

/-- The only use of the sign oracle is at an exact coordinate tie. -/
def Valid (L : Label I) (A : Claim U I) : Prop :=
  ∀ x i, 0 ≤ A.gap x i → A.Fits x (A.gap x i) → L x (A.coord i) = A.sign

theorem correct_direction {L : Label I} {A : Claim U I} (h : Valid L A)
    {p x : I → ℝ} {u : ℝ} (hu : 0 ≤ u) (hx : A.Fits x u)
    (i : U) (hi : u ≤ A.gap p i) :
    -(slope A.sign (A.coord i)).read (direction L p x) = 1 := by
  have eq : p (A.coord i) = x (A.coord i) → L x (A.coord i) = A.sign := by
    intro he
    have e : A.gap p i = A.gap x i := by simp [Claim.gap,he]
    rw [e] at hi
    exact h x i (hu.trans hi) fun j => (hx j).trans hi
  have hl := (hx i).trans hi
  unfold Claim.gap diff at hl
  unfold slope direction
  cases hs : A.sign <;> simp only [hs,Bool.false_eq_true,if_false,if_true,Slot.read] at eq hl ⊢
  all_goals
    split_ifs with h1 h2
    · norm_num <;> linarith
    · norm_num <;> linarith
    · have he := eq (by linarith)
      simp_all
    · have he := eq (by linarith)
      simp_all

variable {L : Label I} {a : U → Atom I C} {h : Bool}

def claim (d : C → ℝ) (h : Bool) (a : U → Atom I C) : Claim U I :=
  ⟨fun i => (a i).1,fun i => d (a i).2,h⟩

def pick (i j : U) (o : Bool) := if o then i else j

def pair (h : Bool) (a : U → Atom I C) (r : Pivot I C D) : Pair U (Expert I C D) :=
  fun i j => (h,fun o => a (pick i j o),r)

theorem good_gain (hvalid : Valid L (claim d h a))
    {r : Pivot I C D} (hr : threshold d k H h r = some t) {p x : I → ℝ}
    {u : ℝ} (hu : 0 ≤ u) (hx : (claim d h a).Fits x u) (i j : U)
    (hs : u ≤ t + utility (slots d k H (pair h a r i j)) (offers d k H (pair h a r i j)) p) :
    pay d L k H p x (pair h a r i j) = 1 ∨
      (pay d L k H p x (pair h a r i j) = 0 ∧ u ≤ t) := by
  let e := pair h a r i j
  have he : priceOf d k H e = some t := hr
  obtain ⟨o,ho,eq⟩ := gain_at (slots d k H e) (offers d k H e) p (unitDir L p x)
  unfold Active at ho
  unfold pay
  change gain (slots d k H e) (offers d k H e) p _ = 1 ∨ gain _ _ _ _ = 0 ∧ _
  rw [eq]
  cases o with
  | none =>
    rw [at_cash] at ho
    right
    exact ⟨by simp [slots,Slot.read], by dsimp [e] at *; linarith only [ho,hs]⟩
  | some o =>
    rw [at_bid he] at ho
    simp only [slots,he,Option.isSome_some,if_true]
    left
    apply correct_direction hvalid (p:=p) hu hx (pick i j o)
    change u ≤ diff e.1 (d (e.2.1 o).2) (p (e.2.1 o).1)
    dsimp [e] at *
    linarith only [ho,hs]

def future (D : ℕ) (h : Bool) (a : U → Atom I C) : Future U (Expert I C D) :=
  fun n i => pair h a (if hn : n < D then some (⟨n,hn⟩,a i) else none)

def live (d : C → ℝ) (h : Bool) (a : U → Atom I C) (k : ℕ) (H : History I)
    (P : Pair U (Expert I C D)) (t : ℝ) : Prop :=
  ∃ r, P = pair h a r ∧ threshold d k H h r = some t

theorem stay {n : ℕ} {r : Pivot I C D} (hr : threshold d (n+1) H h r = some t)
    (p : I → ℝ) : threshold d n (put H n p) h r = some t := by
  rcases r with _ | ⟨j,i,c⟩
  · exact hr
  · simp only [threshold] at *
    split at hr
    · rename_i hj
      rw [if_pos (by omega : n ≤ j.val),put,if_neg (by omega : j.val ≠ n)]
      exact hr
    · contradiction

def witness [Fintype I] [LinearOrder I] [Fintype C] {q : Quotes I C D}
    (hq : Clears d q) (hv : Valid L (claim d h a)) :
    Witness (market L hq) (claim d h a) D where
  base := pair h a none
  future := future D h a
  live := live d h a
  root _ := ⟨none,rfl,rfl⟩
  stay n H P t p ht := by
    obtain ⟨r,rfl,hr⟩ := ht
    exact ⟨r,rfl,stay hr p⟩
  activate n hn H p i := by
    refine ⟨some (⟨n,hn⟩,a i),by simp [future,hn],?_⟩
    simp [threshold,put,claim,Claim.gap]
  inactive k H p x j hj hk i u v := by
    apply sleep (d:=d) (k:=k) (H:=H)
    have hj' : j < D := lt_of_lt_of_le hj hk
    simp [priceOf,future,hj',pair,threshold,not_le.mpr hj]
  light n H P t p x ht h0 hx i j := by
    obtain ⟨r,rfl,hr⟩ := ht
    have he := good_gain hv hr h0 hx i j (le_add_of_nonneg_right (cash_le _ _ _ _ p))
    change 0 ≤ pay d L n H p x (pair h a r i j)
    rcases he with e|⟨e,_⟩ <;> norm_num [e]
  hit n H P t p x u ht h0 hu hx i j hij := by
    obtain ⟨r,rfl,hr⟩ := ht
    have e : ∃ o, u ≤ (claim d h a).gap p (pick i j o) :=
      hij.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
    obtain ⟨o,ho⟩ := e
    have he := bid_le (d:=d) (k:=n) (H:=H) (e:=pair h a r i j) hr p o
    apply Or.resolve_right (good_gain hv hr (h0.trans hu.le) hx i j (p:=p) ?_)
    · exact fun h => (not_le.mpr hu) h.2
    · change (claim d h a).gap p (pick i j o) - t ≤ _ at he
      linarith only [ho,he]

end PriceGames.Bids
