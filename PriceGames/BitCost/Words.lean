import PriceGames.ArbitraryActions.Parameters
import PriceGames.Prices.Recursion.Replay
import PriceGames.Counting.GapTape
import PriceGames.Markets.Epigraph
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Sparse binary words, short linear tests and the representation of bids. -/

/- SmallSign -/
section
noncomputable section
namespace PriceGames.Sign
open Finset Ratios
variable {A B : Type*}

variable [Fintype A] [Fintype B]

def denom (A B : Type*) [Fintype A] [Fintype B] (k : ℕ) :=
  Fintype.card A * Fintype.card B * 64 * 2^k

end PriceGames.Sign
end
end

/- Schedule -/
section
namespace PriceGames.Program

def depth (n : ℕ) := 120*width n + 1

end PriceGames.Program
end

/- Layout -/
section
noncomputable section
namespace PriceGames.Layout
open Bids Binary Finset
abbrev Lane := Choice × Bool
abbrev Forms := Choice × Choice
abbrev Shape (I : Type*) (D : ℕ) := Bool × (Bool → I) × Option (Fin D × I)
abbrev Guesses (C : Type*) := (Bool → C) × C
abbrev Data (m K : ℕ) := Lane → Mask m K

variable {I C : Type*} {D m K : ℕ}

def expert (s : Shape I D) (x : Guesses C) : Expert I C D :=
  (s.1,fun o => (s.2.1 o,x.1 o),s.2.2.map fun ji => (ji.1,ji.2,x.2))

def code (x : Data m K) (o : Choice) : Code m K := (x (o,true),x (o,false))

def fields (m K : ℕ) : Data m K ≃ Guesses (Code m K) where
  toFun x := (fun o => code x (some o),code x none)
  invFun g := fun p =>
    let c := match p.1 with
      | none => g.2
      | some b => g.1 b
    if p.2 then c.1 else c.2
  left_inv := by
    intro x
    funext p
    rcases p with ⟨_|o,_|_⟩ <;> rfl
  right_inv := by intro g; rfl

def realize (s : Shape I D) (x : Data m K) : Expert I (Code m K) D := expert s (fields m K x)

def join (I C : Type*) : ((Bool → I) × (Bool → C)) ≃ (Bool → Atom I C) where
  toFun p b := (p.1 b,p.2 b)
  invFun f := (fun b => (f b).1,fun b => (f b).2)
  left_inv := by intro; rfl
  right_inv := by intro; rfl

variable [Fintype I] [Fintype C] [Nonempty C]

def mult (C : Type*) [Fintype C] (s : Shape I D) : ℝ :=
  if s.2.2.isSome then 1 else (Fintype.card C:ℝ)

theorem pivot_sum (f : Pivot I C D → ℝ) :
    (∑ r, f r) = ∑ a : Option (Fin D × I), ∑ c : C,
      f (a.map (fun v => (v.1,v.2,c))) / (if a.isSome then 1 else (Fintype.card C:ℝ)) := by
  have hp : (Fintype.card C:ℝ) ≠ 0 := by positivity
  rw [Fintype.sum_option,Fintype.sum_option]
  have e : (∑ _ : C, f none / (Fintype.card C:ℝ)) = f none := by
    rw [sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hp]
  simp only [Option.map_none,Option.isSome_none,Bool.false_eq_true,if_false,e,
    Option.isSome_some,if_true,Option.map_some,div_one]
  simp only [Atom,Option.map,Fintype.sum_prod_type,e]

theorem shape_sum (f : Expert I C D → ℝ) :
    ∑ e, f e = ∑ s : Shape I D, ∑ x : Guesses C, f (expert s x) / mult C s := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁:=Bool) (α₂:=(Bool → I) × Option (Fin D × I))]
  apply sum_congr rfl
  intro h _
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (α₁:=Bool → I)]
  rw [← Fintype.sum_equiv (join I C)
    (fun u => ∑ r, f (h,join I C u,r)) (fun v => ∑ r, f (h,v,r)) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2
    ext x
    rw [pivot_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [Fintype.sum_prod_type]
  rfl

theorem reindex (f : Expert I (Code m K) D → ℝ) :
    (∑ e, f e) = ∑ s : Shape I D, ∑ x : Data m K,
      f (realize s x) / mult (Code m K) s := by
  rw [shape_sum f]
  apply sum_congr rfl
  intro s _
  exact (Fintype.sum_equiv (fields m K) _ _ (fun _ => rfl)).symm

theorem forms : Fintype.card Forms = 9 := by simp [Forms,Choice]

end PriceGames.Layout
end
end

/- Forms -/
section
noncomputable section
namespace PriceGames.Layout
open Binary Bids Finset Count Market Learn Learn.Claim Price

variable {I : Type*} {D m K q : ℕ}

def activeAt (s : Shape I D) (k : ℕ) : Bool :=
  match s.2.2 with
  | none => true
  | some (j,_) => decide (k ≤ j.val)

def fixed (s : Shape I D) (H : History I) (p : I → ℝ) : Choice → ℝ
  | some o => p (s.2.1 o)
  | none => match s.2.2 with
    | none => 0
    | some (j,i) => H j.val i

def enabled (s : Shape I D) (o : Choice) := o.isSome || s.2.2.isSome

def amount (s : Shape I D) (x : Data m K) (o : Choice) : ℝ :=
  if enabled s o then decode (code x o) else 0

def letter (s : Shape I D) (u : Bits Lane) (o : Choice) : ℤ :=
  if enabled s o then ((u (o,true)).toNat : ℤ) - (u (o,false)).toNat else 0

def signed (h : Bool) (a : ℤ) : ℤ := if h then a else -a

def formsOf (q : ℕ) (s : Shape I D) : Score Lane Forms :=
  fun u f => (q:ℤ) * signed s.1 (letter s u f.1 - letter s u f.2)

theorem letter_small (s : Shape I D) (u : Bits Lane) (o : Choice) :
    |letter s u o| ≤ 1 := by
  unfold letter
  split
  · cases u (o,true) <;> cases u (o,false) <;> decide
  · decide

theorem forms_small (q : ℕ) (s : Shape I D) (u : Bits Lane) (f : Forms) :
    |formsOf q s u f| ≤ ((2*q:ℕ):ℤ) := by
  have he : |signed s.1 (letter s u f.1 - letter s u f.2)| ≤ 2 := by
    have h1 := abs_le.mp (letter_small s u f.1)
    have h2 := abs_le.mp (letter_small s u f.2)
    unfold signed
    rw [abs_le]
    split <;> constructor <;> omega
  rw [formsOf,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℤ))]
  push_cast
  rw [mul_comm (2:ℤ)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem value_bits (x : Data m K) (l : Lane) :
    value (x l).val =
      ∑ i : Fin m, (2:ℝ)^i.val * (((emit x i l).toNat:ℤ):ℝ) := by
  unfold value emit
  rw [← sum_filter_of_ne (p:=fun i => i ∈ (x l).val) (s:=univ)
      (f:=fun i => (2:ℝ)^i.val * (((decide (i ∈ (x l).val)).toNat:ℤ):ℝ)) (by
        intro i _ hi
        by_contra h
        simp [h] at hi)]
  rw [show univ.filter (fun i => i ∈ (x l).val) = (x l).val by ext; simp]
  exact sum_congr rfl fun i hi => by simp [hi]

theorem amount_eq (s : Shape I D) (x : Data m K) (o : Choice) :
    amount s x o = ∑ i : Fin m, (2:ℝ)^i.val * (letter s (emit x i) o:ℝ) := by
  by_cases he : enabled s o = true
  · simp only [amount,he,if_true,decode,code,value_bits,letter,Int.cast_sub,mul_sub,sum_sub_distrib]
  · simp [amount,letter,he]

theorem form_eq (q : ℕ) (s : Shape I D) (x : Data m K) (f : Forms) :
    Count.eval (formsOf q s) x f = (q:ℝ) *
      (bid s.1 (amount s x f.1) - bid s.1 (amount s x f.2)) := by
  unfold Count.eval formsOf
  rw [amount_eq,amount_eq]
  cases he : s.1 <;>
    simp only [signed,bid,he,if_true,Bool.false_eq_true,if_false,Int.cast_mul,
      Int.cast_neg,Int.cast_natCast,Int.cast_sub,← sum_neg_distrib,← sum_sub_distrib,mul_sum]
  all_goals
    exact sum_congr rfl fun i _ => by ring

variable {s : Shape I D} {k : ℕ}

theorem on_price (h : activeAt s k = true) (H : History I) (x : Data m K) :
    priceOf decode k H (realize s x) =
      some (diff s.1 (amount s x none) (fixed s H 0 none)) := by
  rcases s with ⟨h',i,_|⟨j,l⟩⟩
  · simp [priceOf,realize,expert,threshold,amount,enabled,fixed,diff]
  · have hk : k ≤ j.val := by simpa [activeAt] using h
    simp [priceOf,realize,expert,threshold,amount,enabled,fixed,fields,hk]

theorem off_price (h : activeAt s k = false) (H : History I) (x : Data m K) :
    priceOf decode k H (realize s x) = none := by
  rcases s with ⟨h',i,_|⟨j,l⟩⟩
  · simp [activeAt] at h
  · have hk : ¬ k ≤ j.val := by simpa [activeAt] using h
    simp [priceOf,realize,expert,threshold,hk]

def utilityAt (s : Shape I D) (k : ℕ) (H : History I) (p : I → ℝ)
    (x : Data m K) (o : Choice) :=
  offers decode k H (realize s x) o + (slots decode k H (realize s x) o).read p

theorem live (h : activeAt s k = true) (H : History I) (p : I → ℝ)
    (x : Data m K) (o : Choice) :
    utilityAt s k H p x o =
      diff s.1 (amount s x o) (fixed s H p o) -
        diff s.1 (amount s x none) (fixed s H 0 none) := by
  unfold utilityAt
  cases o with
  | none => rw [at_cash]; simp [fixed]
  | some o =>
    rw [at_bid (on_price h H x)]
    simp [amount,enabled,fixed,realize,expert,fields]

def cut (q : ℕ) (s : Shape I D) (H : History I) (p : I → ℝ) (f : Forms) (u : ℝ) :=
  (q:ℝ) * (bid s.1 (fixed s H p f.1) - bid s.1 (fixed s H p f.2)) + u

theorem comparison (h : activeAt s k = true) (H : History I) (p : I → ℝ)
    (x : Data m K) (f : Forms) (q : ℕ) (u : ℝ) :
    cut q s H p f u ≤ Count.eval (formsOf q s) x f ↔
      u ≤ (q:ℝ) * (utilityAt s k H p x f.1 - utilityAt s k H p x f.2) := by
  rw [form_eq,live h,live h,cut]
  cases he : s.1 <;> simp only [diff,bid,he,Bool.false_eq_true,if_true,if_false] <;>
    constructor <;> intro h' <;> linarith only [h']

end PriceGames.Layout
end
end

/- Agreement -/
section
noncomputable section
namespace PriceGames.Layout
open Binary Bids Finset Count Market Learn Learn.Claim Price Cells
variable {I : Type*} {D m K q k r l : ℕ}
  {s : Shape I D} {H : History I} {p : I → ℝ} {x y : Data m K}

def tests (q : ℕ) (s : Shape I D) (H : History I) (p : I → ℝ) (r l : ℕ) : Finset ℝ :=
  univ.image (fun z : Forms × Fin (2*r+1) => cut q s H p z.1 (z.2.val * Scale.rad l))

theorem is_winner (s : Shape I D) (k : ℕ) (H : History I) (p : I → ℝ)
    (x : Data m K) (i : Choice) :
    Active (slots decode k H (realize s x)) (offers decode k H (realize s x)) p i ↔
    ∀ j, utilityAt s k H p x j ≤ utilityAt s k H p x i := by
  change utilityAt s k H p x i = topVal (utilityAt s k H p x) ↔ _
  exact ⟨fun h j => (le_topVal _ j).trans_eq h.symm,
    fun h => le_antisymm (le_topVal _ _) (topVal_le h)⟩

theorem loss_test (s : Shape I D) (k : ℕ) (H : History I) (p : I → ℝ)
    (x : Data m K) (i : Choice) {h : ℝ} (hp : 0 < h) (hq : 0 < (q:ℝ))
    (he : (q:ℝ) * h = Scale.rad l) (u : Fin (2*r+1)) :
    u.val ≤ (Local.bin r h (loss (slots decode k H (realize s x))
        (offers decode k H (realize s x)) p i)).val ↔
    ∃ j, u.val * Scale.rad l ≤ (q:ℝ) * (utilityAt s k H p x j - utilityAt s k H p x i) := by
  let v := utilityAt s k H p x
  have hlo : 0 ≤ topVal v - v i := sub_nonneg.mpr (le_topVal v i)
  change u.val ≤ (Local.bin r h (topVal v - v i)).val ↔ _
  rw [Local.le_bin hp hlo]
  rw [← he,mul_left_comm (u.val:ℝ)]
  constructor
  · intro hu
    obtain ⟨j,hj⟩ := topVal_at v
    rw [← hj] at hu
    exact ⟨j,mul_le_mul_of_nonneg_left hu hq.le⟩
  · rintro ⟨j,hj⟩
    exact (le_of_mul_le_mul_left hj hq).trans (sub_le_sub_right (le_topVal v j) _)

end PriceGames.Layout
end
end

/- ShortTests -/
section
noncomputable section
namespace PriceGames
open Finset

theorem Sparse.mult {J B : ℕ} {x : ℝ} (h : Sparse J B x) (q : ℕ) :
    Sparse J (q*B) ((q:ℝ)*x) := by
  induction q with
  | zero => simpa using Sparse.zero J 0
  | succ q ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ih.add h

namespace Layout
open Learn Learn.Claim Bids Scale

variable {I : Type*} {J B D : ℕ} {H : History I} {p : I → ℝ}

def factor (n : ℕ) := 64*(n+1)
theorem factor_pos (n : ℕ) : 0 < (factor n:ℝ) := by unfold factor; positivity

theorem mesh_factor (n B j : ℕ) :
    (factor n:ℝ) * mesh n B j = rad (j - pad B) := by
  unfold mesh factor
  push_cast
  exact mul_div_cancel₀ _ (by positivity)

theorem fixed_short (s : Shape I D) (hh : ∀ j i, Sparse J B (H j i))
    (hp : ∀ i, Sparse J B (p i)) (o : Choice) : Sparse J B (fixed s H p o) := by
  cases o with
  | some i => exact hp _
  | none =>
    simp only [fixed]
    split
    · exact Sparse.zero _ _
    · exact hh _ _

theorem bid_short {x : ℝ} (h : Sparse J B x) (b : Bool) : Sparse J B (bid b x) := by
  cases b
  · exact h.neg
  · exact h

theorem tests_short (q r l : ℕ) (s : Shape I D) (hh : ∀ j i, Sparse J B (H j i))
    (hp : ∀ i, Sparse J B (p i)) (hl : l ≤ J) :
    ∀ t ∈ tests q s H p r l, Sparse J (q*(2*B)+2*r) t := by
  intro t ht
  obtain ⟨⟨f,i⟩,_,rfl⟩ := mem_image.mp ht
  have he := ((bid_short (fixed_short s hh hp f.1) s.1).sub
    (bid_short (fixed_short s hh hp f.2) s.1)).mult q
  rw [← two_mul] at he
  have hu := (Sparse.power hl).mult i.val
  rw [mul_one] at hu
  exact he.add (hu.extend (Nat.le_of_lt_succ i.isLt))

end Layout
end PriceGames
end
end

/- Centers -/
section
noncomputable section
namespace PriceGames.Scale
open Market
variable {I : Type*} {k j l B J : ℕ}

def widthStep (B : ℕ) := 2*(16*B+1)+1
def terms (n B : ℕ) := (n*B+1)*widthStep B

theorem grid_mono {x : ℝ} (h : Grid (rad k) x) (hl : l ≤ k) : Grid (rad l) x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨c,hc⟩ := (power_grid hl).1
  refine ⟨a*c,?_⟩
  rw [ha,Int.cast_mul,mul_assoc]
  unfold rad
  rw [hc]

theorem short_grid {x : ℝ} (h : Grid (rad l) x) (hl : l ≤ J)
    (hx : |x| ≤ B * rad l) : Sparse J B x := by
  obtain ⟨a,ha⟩ := h
  rw [ha,abs_mul,abs_of_pos (rad_pos l)] at hx
  have hh := le_of_mul_le_mul_right hx (rad_pos l)
  have hm : a.natAbs ≤ B := by
    rw [← Nat.cast_le (α:=ℝ),Int.cast_natAbs,Int.cast_abs]
    exact hh
  have hs := (Sparse.power hl).mult a.natAbs
  rw [mul_one,Int.cast_natAbs,Int.cast_abs] at hs
  rw [ha]
  rcases le_total 0 (a:ℝ) with hp|hp
  · rw [abs_of_nonneg hp] at hs
    exact hs.extend hm
  · rw [abs_of_nonpos hp,neg_mul] at hs
    simpa using hs.neg.extend hm

theorem rad_ratio (j B : ℕ) : rad j ≤ (widthStep B - (1:ℝ)) * rad (j-pad B) := by
  have he : rad j = rad (min j (pad B)) * rad (j-pad B) := by
    unfold rad
    rw [← pow_add,show min j (pad B)+(j-pad B)=j by omega]
  have h : 2^(min j (pad B)) ≤ 2*(16*B+1) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ (pad B))).trans (upper_width _)
  have h' : rad (min j (pad B)) ≤ (2:ℝ)*(16*B+1) := by unfold rad; exact_mod_cast h
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (rad_pos _).le
  unfold widthStep
  push_cast
  linarith

theorem increment {p z : ℝ} (hz : Grid (rad k) z) (h : |p-z| ≤ rad j)
    (hj : j ≤ k) (hk : k ≤ J) (B : ℕ) :
    Sparse J (widthStep B) (nearest (rad (j-pad B)) p - z) := by
  obtain ⟨hg,hd⟩ := nearest_spec (rad_pos (j-pad B)) p
  have hj' : j-pad B ≤ k := (Nat.sub_le _ _).trans hj
  apply short_grid (grid_sub hg (grid_mono hz hj')) (hj'.trans hk)
  linarith only [hd,h,rad_ratio j B,rad_pos (j-pad B),
    abs_sub_le (nearest (rad (j-pad B)) p) p z]

theorem bisect_inside (test : ℕ → Bool) (bits : ℕ) (hl : l ≤ k) :
    bisect test bits l k ≤ k := by
  induction bits generalizing l k with
  | zero => simp [bisect]
  | succ n ih =>
    rw [bisect]
    split
    · exact ih (by omega)
    · exact (ih (by omega)).trans (by omega)

theorem bisect_congr {a b : ℕ → Bool} (h : ∀ t ≤ k, a t = b t)
    (bits : ℕ) (hl : l ≤ k) : bisect a bits l k = bisect b bits l k := by
  induction bits generalizing l k with
  | zero => rfl
  | succ n ih =>
    rw [bisect,bisect,h _ (by omega)]
    split
    · exact ih h (by omega)
    · exact ih (fun t ht => h _ (by omega)) (by omega)
end PriceGames.Scale
end
end

/- Ledger -/
section
noncomputable section
namespace PriceGames.Ledger
open Learn Learn.Claim Price Binary Bids Layout Finset Cells Program

abbrev Pool (I : Type*) (m K D : ℕ) := Expert I (Code m K) D

variable {I : Type*} [Fintype I] {D n K m t u : ℕ}

def cap (n K D : ℕ) := budget n (2*K) D 0
def historyTerms (n K D : ℕ) := factor n * (2 * cap n K D)

theorem within (n K D j : ℕ) : budget n (2*K) D j ≤ cap n K D :=
  Nat.mul_le_mul_right _ (Nat.sub_le D j)

def Simple (m K D : ℕ) (x : I → ℝ) : Prop :=
  ∀ i, Sparse m (cap (Fintype.card I) K D) (x i)

def Layer (m K D n : ℕ) (H : History I) :=
  ∀ j i, Sparse m (budget (Fintype.card I) (2*K) D n) (H j i)

variable {w v : Wallet (Pool I m K D)} {H : History I}

theorem Layer.bounded (h : Layer m K D n H) : ∀ j, Simple m K D (H j) :=
  fun j i => (h j i).extend (within _ _ _ n)

variable [LinearOrder I]

theorem step_price (hn : n < D) (h : Layer m K D (n+1) H) (hw : Positive w) :
    let p := propose decode m (2*K) n H w
    p = quote decode (n+1) H w ∧ Layer m K D n (put H n p) ∧ Simple m K D p := by
  have hr : Ready m (2*K) D (n+1) H := fun j _ _ => h j
  let p := propose decode m (2*K) n H w
  obtain ⟨he,hv⟩ := proposal (@Binary.short m K) hn hr hw
  have hp (i : I) : Sparse m (budget (Fintype.card I) (2*K) D n) (p i) := by
    simpa [put,p] using hv n le_rfl hn i
  refine ⟨he,?_,fun i => (hp i).extend (within _ _ _ _)⟩
  intro j i
  unfold put
  split
  · exact hp i
  · exact (h j i).extend (by rw [budget_step _ _ hn]; omega)

end PriceGames.Ledger
end
end

/- Aggregate -/
section
noncomputable section
namespace PriceGames.Ledger
open Bids Binary Layout Learn Learn.Claim Scale Cells Finset
open scoped Classical

variable {I : Type*} [Fintype I] {m K D B t n j : ℕ}
  {w : Wallet (Pool I m K D)} {H : History I} {z : I → ℝ}

def ref (n B : ℕ) := 128*(n+1)*(16*B+1)
def cutTerms (n B K D : ℕ) := factor n * (2*(cap n K D + terms n B)) + 2*ref n B

variable [LinearOrder I]

def entry (w : Wallet (Pool I m K D)) (n : ℕ) (H : History I) (z : I → ℝ) (B j : ℕ)
    (a : Local.Key I Choice (rangeSize (Fintype.card I) B j)) (e : Pool I m K D) :=
  if Local.key (rangeSize (Fintype.card I) B j) (mesh (Fintype.card I) B j) z
     (slots decode n H e) (offers decode n H e) = a then w e else 0

def coeff (w : Wallet (Pool I m K D)) (n : ℕ) (H : History I) (z : I → ℝ) (B j : ℕ) :=
  Local.weights (slots decode n H) w (offers decode n H) z
    (rangeSize (Fintype.card I) B j) (mesh (Fintype.card I) B j)

end PriceGames.Ledger
end
end

/- Samples -/
section
noncomputable section
namespace PriceGames.Fast
open Bids Binary Market Layout Finset Learn Learn.Claim Price Cells
open scoped Classical

variable {S : Finset ℝ} {F I : Type*} {m K q k D r l : ℕ}
  {s : Shape I D} {H : History I} {p : I → ℝ} {x : Data m K} {v : Forms → ℝ}

def axis (s : Shape I D) (k : ℕ) : Choice → Slot I
  | none => .cash
  | some o => if activeAt s k then slope s.1 (s.2.1 o) else .cash

theorem axis_ok (s : Shape I D) (k : ℕ) (H : History I) (x : Data m K) :
    axis s k = slots decode k H (realize s x) := by
  funext i
  cases i with
  | none => rfl
  | some o =>
    cases h : activeAt s k
    · simp [axis,h,slots,off_price h]
    · simp only [axis,slots,on_price h,h,Option.isSome_some,if_true]; rfl

def Wins (q : ℕ) (s : Shape I D) (H : History I) (p : I → ℝ) (v : Forms → ℝ)
    (i : Choice) := ∀ j, cut q s H p (i,j) 0 ≤ v (i,j)

def reward (q : ℕ) (s : Shape I D) (k : ℕ) (H : History I) (p : I → ℝ)
    (L : Label I) (z : I → ℝ) (v : Forms → ℝ) :=
  if activeAt s k then -topVal (fun i => if Wins q s H p v i
    then (axis s k i).read (direction L p z) else -1) else 0

theorem wins (h : Same (tests q s H p 0 0) v (Count.eval (formsOf q s) x))
    (hq : 0 < (q:ℝ)) (ha : activeAt s k = true) (i : Choice) :
    Wins q s H p v i ↔
      Active (slots decode k H (realize s x)) (offers decode k H (realize s x)) p i := by
  rw [is_winner]
  apply forall_congr'
  intro j
  have ht : cut q s H p (i,j) 0 ∈ tests q s H p 0 0 := by
    exact mem_image.mpr ⟨((i,j),⟨0,by decide⟩),mem_univ _,by simp⟩
  rw [h _ _ ht,comparison ha,mul_nonneg_iff_of_pos_left hq,sub_nonneg]

theorem reward_ok (h : Same (tests q s H p 0 0) v (Count.eval (formsOf q s) x))
    (hq : 0 < (q:ℝ)) (k : ℕ) (L : Label I) (z : I → ℝ) :
    reward q s k H p L z v = pay decode L k H p z (realize s x) := by
  cases ha : activeAt s k with
  | false => rw [sleep (off_price ha _ _),reward,if_neg (by simp [ha])]
  | true =>
    rw [reward,if_pos ha,axis_ok s k H x]
    unfold pay gain
    apply congrArg Neg.neg
    apply congrArg topVal
    funext i
    simp only [wins h hq ha i]

def crossed (q : ℕ) (s : Shape I D) (H : History I) (z : I → ℝ)
    (r l : ℕ) (v : Forms → ℝ) (i : Choice) (u : Fin (2*r+1)) :=
  ∃ j, cut q s H z (j,i) (u.val * Scale.rad l) ≤ v (j,i)

def level (q : ℕ) (s : Shape I D) (H : History I) (z : I → ℝ)
    (r l : ℕ) (v : Forms → ℝ) (i : Choice) : Fin (2*r+1) :=
  let T := univ.filter (crossed q s H z r l v i)
  if h : T.Nonempty then T.max' h else ⟨0,Nat.succ_pos _⟩

theorem level_ok (a : Same (tests q s H p r l) v (Count.eval (formsOf q s) x))
    (ha : activeAt s k = true) {h : ℝ} (hp : 0 < h) (hq : 0 < (q:ℝ))
    (he : (q:ℝ)*h = Scale.rad l) (i : Choice) :
    level q s H p r l v i = Local.bin r h
      (loss (slots decode k H (realize s x)) (offers decode k H (realize s x)) p i) := by
  let b := Local.bin r h
    (loss (slots decode k H (realize s x)) (offers decode k H (realize s x)) p i)
  let T := univ.filter (crossed q s H p r l v i)
  have ht (u : Fin (2*r+1)) : u ∈ T ↔ u ≤ b := by
    simp only [T,mem_filter,mem_univ,true_and,crossed]
    rw [show u ≤ b ↔ u.val ≤ b.val from Iff.rfl,loss_test _ _ _ _ _ _ hp hq he]
    apply exists_congr
    intro j
    have hu : cut q s H p (j,i) (u.val * Scale.rad l) ∈ tests q s H p r l :=
      mem_image.mpr ⟨((j,i),u),mem_univ _,rfl⟩
    exact (a _ _ hu).trans (comparison ha H p x (j,i) q _)
  have hn : T.Nonempty := ⟨b,(ht b).mpr le_rfl⟩
  rw [level,dif_pos hn]
  exact le_antisymm ((ht _).mp (max'_mem T hn)) (le_max' T b ((ht b).mpr le_rfl))

def key (q : ℕ) (s : Shape I D) (k : ℕ) (H : History I) (p : I → ℝ) (r l : ℕ)
    (v : Forms → ℝ) : Local.Key I Choice r := fun i =>
  (Local.tag (axis s k i),if activeAt s k then level q s H p r l v i else ⟨0,Nat.succ_pos _⟩)

theorem key_ok (a : Same (tests q s H p r l) v (Count.eval (formsOf q s) x)) (k : ℕ)
    {h : ℝ} (hp : 0 < h) (hq : 0 < (q:ℝ)) (he : (q:ℝ)*h = Scale.rad l) :
    key q s k H p r l v =
      Local.key r h p (slots decode k H (realize s x)) (offers decode k H (realize s x)) := by
  funext i
  apply Prod.ext
  · simp only [key,Local.key,axis_ok s k H x]
  · simp only [key,Local.key]
    cases ha : activeAt s k with
    | true =>
      rw [if_pos rfl]
      exact level_ok a ha hp hq he i
    | false =>
      have hz (j : Choice) :
          offers decode k H (realize s x) j + (slots decode k H (realize s x) j).read p = 0 := by
        cases j <;> simp [offers,slots,Slot.read,off_price ha]
      have hu : utility (slots decode k H (realize s x)) (offers decode k H (realize s x)) p = 0 :=
        le_antisymm (topVal_le fun j => (hz j).le) (cash_le _ _ _ _ _)
      simp [loss,hz,hu,Local.bin]

end PriceGames.Fast
end
end

/- Tables -/
section
noncomputable section
namespace PriceGames.Fast
open Bids Binary Layout Finset Learn Learn.Claim Price Cells Ledger
open scoped Classical

variable {I : Type*} {D m K t : ℕ}

variable [Fintype I] {w v : Wallet (Pool I m K D)}

def frame (s : Shape I D) (x : Data m K) :=
  Count.eval (formsOf (factor (Fintype.card I)) s) x

end PriceGames.Fast
end
end

/- Weights -/
section
noncomputable section
namespace PriceGames.Fast
open Bids Binary Layout Finset Learn Learn.Claim Price Cells Ledger Scale
open scoped Classical

variable {I : Type*} [Fintype I] [LinearOrder I] {D m K t n B j : ℕ}
    {w : Wallet (Pool I m K D)} {H : History I} {z : I → ℝ}

abbrev Index (I : Type*) [Fintype I] (B j : ℕ) :=
  Local.Key I Choice (rangeSize (Fintype.card I) B j)

end PriceGames.Fast
end
end

/- Storage -/
section
noncomputable section
namespace PriceGames.Fast
open Bids Layout Learn Learn.Claim Price Cells Ledger Market
open scoped Classical
variable {I : Type*} {D m K t u : ℕ}

def Tri (x : ℝ) := x = -1 ∨ x = 0 ∨ x = 1

end PriceGames.Fast
end
end

/- Parity -/
section
noncomputable section
namespace PriceGames.Radix
variable {x y : ℝ} {J K B : ℕ}

structure Half (J K : ℕ) (x : ℝ) (q r : ℤ) (l : ℕ) : Prop where
  value : x = 2*(q:ℝ) + r
  unit : |r| ≤ 1
  cost : l + r.natAbs ≤ K
  short : Sparse J l (q:ℝ)

def HasHalf (J K : ℕ) (x : ℝ) := ∃ q r l, Half J K x q r l

theorem single (h : Digit (J+1) x) : HasHalf J 1 x := by
  rcases h with rfl|⟨k,hk,he⟩
  · exact ⟨0,0,0,by simp,by simp,by simp,by simpa using Sparse.zero J 0⟩
  cases k with
  | zero =>
    rw [pow_zero] at he
    rcases (abs_eq zero_le_one).mp he with rfl|rfl
    · exact ⟨0,1,0,by simp,by simp,by simp,by simpa using Sparse.zero J 0⟩
    · exact ⟨0,-1,0,by simp,by simp,by simp,by simpa using Sparse.zero J 0⟩
  | succ k =>
    have h := Sparse.power (show k ≤ J by omega)
    rcases (abs_eq (by positivity : (0:ℝ) ≤ 2^(k+1))).mp he with rfl|rfl
    · exact ⟨2^k,0,1,by push_cast; ring,by simp,by simp,by simpa⟩
    · exact ⟨-(2^k),0,1,by push_cast; ring,by simp,by simp,by simpa using h.neg⟩

theorem HasHalf.add (hx : HasHalf J K x) (hy : HasHalf J B y) :
    HasHalf J (K+B) (x+y) := by
  obtain ⟨q,r,l,eq,ur,cr,hq⟩ := hx
  obtain ⟨p,t,m,ep,ut,ct,hp⟩ := hy
  have h := hq.add hp
  have hs : Sparse J 1 1 := by simpa using Sparse.power (Nat.zero_le J)
  by_cases ha : |r+t| ≤ 1
  · exact ⟨q+p,r+t,l+m,by push_cast; linarith,ha,by omega,by simpa⟩
  simp only [abs_le] at ur ut ha
  have ht : r+t = 2 ∨ r+t = -2 := by omega
  rcases ht with ht|ht
  · refine ⟨q+p+1,0,l+m+1,?_,by simp,by omega,by simpa using h.add hs⟩
    have hh : (r:ℝ)+t = 2 := by exact_mod_cast ht
    push_cast; linarith
  · refine ⟨q+p-1,0,l+m+1,?_,by simp,by omega,by simpa using h.sub hs⟩
    have hh : (r:ℝ)+t = -2 := by exact_mod_cast ht
    push_cast; linarith

theorem halve (hx : Sparse (J+1) K x) : HasHalf J K x := by
  obtain ⟨l,rfl,rfl,hd⟩ := hx
  induction l with
  | nil => exact ⟨0,0,0,by simp,by simp,by simp,by simpa using Sparse.zero J 0⟩
  | cons a l ih =>
    rw [List.length_cons,List.sum_cons,add_comm a]
    exact (ih (fun i hi => hd i (List.mem_cons_of_mem a hi))).add (single (hd a (by simp)))

end PriceGames.Radix
end
end

/- Peel -/
section
noncomputable section
namespace PriceGames.Radix
variable {J K j : ℕ} {x q r : ℤ}

theorem positive (h : Sparse J K (x:ℝ)) (hx : 0 < x) : 0 < K := by
  by_contra! hn
  have ha := h.abs_bound
  rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_mul] at ha
  have ht : (0:ℝ) < x := by exact_mod_cast hx
  linarith [(le_abs_self (x:ℝ))]

theorem units (h : Sparse J K (x:ℝ)) (hl : 3 ≤ 4*x) (hu : 0 = J ∨ 2*x ≤ 3) :
    ∃ l < K, Sparse J l ((x:ℝ)-1) := by
  have hp : 0 < x := by omega
  have hc : x ≤ (K:ℤ) := by
    rcases hu with hJ|hJ
    · subst J
      have hh := (le_abs_self _).trans h.abs_bound
      rw [pow_zero,mul_one] at hh
      exact_mod_cast hh
    · have hk := positive h hp; omega
  have hs : Sparse J 1 1 := by simpa using Sparse.power (Nat.zero_le J)
  have he : (x:ℝ)-1 = (x-1).toNat := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
    push_cast; rfl
  exact ⟨(x-1).toNat,by omega,by rw [he]; simpa using hs.mult (x-1).toNat⟩

theorem next_bounds (hl : 3*2^(j+1) ≤ 4*x) (hu : j+1 = J+1 ∨ 2*x ≤ 3*2^(j+1))
    (e : x = 2*q+r) (hr : |r| ≤ 1) (hx : x ≠ 3) :
    3*2^j ≤ 4*q ∧ (j = J ∨ 2*q ≤ 3*2^j) := by
  rw [abs_le] at hr
  match j with
  | 0 | 1 => norm_num at hl hu ⊢; omega
  | k+2 =>
    simp only [pow_succ] at hl hu ⊢
    omega

theorem peel (hj : j ≤ J) (h : Sparse J K (x:ℝ)) (hl : 3*2^j ≤ 4*x)
    (hu : j = J ∨ 2*x ≤ 3*2^j) : ∃ l < K, Sparse J l ((x:ℝ)-2^j) := by
  induction j generalizing J K x with
  | zero =>
    simp only [pow_zero,mul_one] at hl hu ⊢
    exact units h hl hu
  | succ j ih =>
    cases J with
    | zero => omega
    | succ J =>
      obtain ⟨q,r,m,he,hr,hc,hq⟩ := halve h
      have hz : x = 2*q+r := by exact_mod_cast he
      by_cases ht : x = 3
      · have h0 := abs_le.mp hr
        have hp := positive hq (by omega : 0 < q)
        have hs : Sparse (J+1) 1 1 := by simpa using Sparse.power (Nat.zero_le (J+1))
        refine ⟨1,by omega,?_⟩
        have he : j = 0 ∨ j = 1 := by
          by_contra! hh
          have hb := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : 3 ≤ j+1)
          norm_num at hb; omega
        rcases he with rfl|rfl
        · norm_num [ht]; exact hs
        · norm_num [ht]; exact hs.neg
      obtain ⟨h1,h2⟩ := next_bounds hl hu hz hr ht
      obtain ⟨l,hh,hs⟩ := ih (by omega) hq h1 h2
      have hd : Sparse (J+1) r.natAbs (r:ℝ) := by
        have hu := abs_le.mp hr
        have : r = -1 ∨ r = 0 ∨ r = 1 := by omega
        have ho : Sparse (J+1) 1 1 := by simpa using Sparse.power (Nat.zero_le (J+1))
        rcases this with rfl|rfl|rfl
        · simpa using ho.neg
        · simpa using Sparse.zero (J+1) 0
        · simpa using ho
      refine ⟨l+r.natAbs,by omega,?_⟩
      rw [show (x:ℝ)-2^(j+1) = 2*((q:ℝ)-2^j) + r by rw [he]; ring]
      exact hs.twice.add hd

end PriceGames.Radix
end
end

/- Recode -/
section
namespace PriceGames.Radix

def ok (J : ℕ) (w : Word) (j : ℕ) :=
  decide (j ≤ J) && le [(j,true),(j+1,true)] (raise 2 w)

def nearest (J : ℕ) (w : Word) :=
  Scale.bisect (ok J w) (width (J+1)) 0 (J+1) - 1

theorem threshold {w : Word} {x : ℤ} (h : eval w = x) (J j : ℕ) :
    ok J w j = true ↔ j ≤ J ∧ 3*2^j ≤ 4*x := by
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,le_spec,step,positive_term,nil,add_zero,raised,h]
  have e : (2:ℝ)^j + 2^(j+1) = 3*2^j := by ring
  rw [e,show (2:ℝ)^2 = 4 by norm_num]
  norm_cast

theorem closest {w : Word} {x : ℤ} (h : eval w = x) (hp : 0 < x) (J : ℕ) :
    let j := nearest J w
    j ≤ J ∧ 3*2^j ≤ 4*x ∧ (j = J ∨ 2*x ≤ 3*2^j) := by
  have h0 : ok J w 0 = true := (threshold h _ _).mpr ⟨by omega,by norm_num; omega⟩
  have hu : ok J w (J+1) = false := by simp [← Bool.not_eq_true,threshold h]
  obtain ⟨h1,h2,h3,h4⟩ := Scale.bisect_ok _ _ _ _ (Nat.succ_pos J)
    (by simpa only [Nat.sub_zero] using (lt_width (J+1)).le) h0 hu
  let j := nearest J w
  obtain ⟨hj,hl⟩ := (threshold h _ _).mp h3
  refine ⟨hj,hl,?_⟩
  by_cases e : j = J
  · exact .inl e
  have hr : ok J w (j+1) = false := by unfold j nearest; rwa [Nat.sub_add_cancel h1]
  have hn : ¬ (j+1 ≤ J ∧ 3*2^(j+1) ≤ 4*x) := mt (threshold h _ _).mpr (by simp [hr])
  rw [pow_succ] at hn
  change j = J ∨ 2*x ≤ 3*2^j
  change j ≤ J at hj
  omega

def choice (J : ℕ) (w : Word) : Place := (nearest J (absolute w),nonneg w)

theorem save {J K : ℕ} {w : Word} (hs : Sparse J K (eval w)) (hn : eval w ≠ 0) :
    (choice J w).1 ≤ J ∧ ∃ l < K, Sparse J l (eval w - term (choice J w)) := by
  have he := abs_spec w
  obtain ⟨x,hx⟩ := as_int (absolute w)
  have hp : (0:ℝ) < x := hx ▸ he.symm ▸ abs_pos.mpr hn
  have h : Sparse J K (x:ℝ) := by
    rw [← hx,absolute]
    split
    · exact hs
    · rw [negate]; exact hs.neg
  obtain ⟨hj,hl,hu⟩ := closest hx (by exact_mod_cast hp) J
  obtain ⟨l,hk,hs'⟩ := peel hj h hl hu
  refine ⟨hj,l,hk,?_⟩
  rw [← hx,he] at hs'
  simp only [term,choice,nonneg_spec]
  split
  · rename_i ha
    rwa [abs_of_nonneg ha] at hs'
  · rename_i ha
    rw [abs_of_neg (not_le.mp ha)] at hs'
    simpa [sub_eq_add_neg,add_comm] using hs'.neg

def recode (J : ℕ) : ℕ → Word → Word
  | 0,_ => []
  | K+1,w =>
    if le (absolute w) [] then [] else
      let a := choice J w
      a :: recode J K (w ++ neg [a])

theorem correct {J K : ℕ} {w : Word} (h : Sparse J K (eval w)) :
    Fits J (recode J K w) ∧ (recode J K w).length ≤ K ∧
    eval (recode J K w) = eval w := by
  induction K generalizing w with
  | zero =>
    have h0 := h.abs_bound
    simp only [Nat.cast_zero,zero_mul,abs_nonpos_iff] at h0
    simp [recode,h0,Fits]
  | succ k ih =>
    rw [recode]
    split
    · rename_i hz
      simp only [le_spec,abs_spec,nil,abs_nonpos_iff] at hz
      simp [Fits,hz]
    · rename_i hn
      simp only [le_spec,abs_spec,nil,abs_nonpos_iff] at hn
      obtain ⟨hb,l,hl,hh⟩ := save h hn
      have h' : Sparse J k (eval (w ++ neg [choice J w])) := by
        simpa [sub_eq_add_neg] using hh.extend (Nat.le_of_lt_succ hl)
      obtain ⟨ha,ht,he⟩ := ih h'
      simp only [Fits,List.forall_mem_cons,List.length_cons,step,he,join,negate,nil,add_zero]
      exact ⟨⟨hb,ha⟩,Nat.succ_le_succ ht,by ring⟩

theorem output_bounds (J K : ℕ) (w : Word) :
    Fits J (recode J K w) ∧ (recode J K w).length ≤ K := by
  induction K generalizing w with
  | zero => simp [Fits,recode]
  | succ k ih =>
    rw [recode]
    split
    · simp [Fits]
    · rename_i hn
      simp only [le_spec,abs_spec,nil,abs_nonpos_iff] at hn
      have hx := abs_pos.mpr hn
      obtain ⟨x,h⟩ := as_int (absolute w)
      rw [← abs_spec,h] at hx
      have hb := (closest h (by exact_mod_cast hx) J).1
      obtain ⟨h1,h2⟩ := ih (w ++ neg [choice J w])
      exact ⟨by simp only [Fits,List.forall_mem_cons]; exact ⟨hb,h1⟩,Nat.succ_le_succ h2⟩

end PriceGames.Radix
end

/- Number -/
section
namespace PriceGames
open Radix
def agree : Setoid Word := ⟨fun a b => eval a = eval b,
  ⟨fun _ => rfl,fun h => Eq.symm h,fun h h' => Eq.trans h h'⟩⟩
def Num := Quotient agree

namespace Num

def ofWord (w : Word) : Num := Quotient.mk agree w
noncomputable def val (a : Num) := Quotient.liftOn a eval (fun _ _ h => h)

@[simp] theorem of_val (w : Word) : val (ofWord w) = eval w := rfl

theorem eq_of_val : Function.Injective val := by
  intro x y
  refine Quotient.inductionOn₂ x y ?_
  exact fun _ _ e => Quotient.sound e

def compareWord (a b : Num) : Bool :=
  Quotient.liftOn₂ a b Radix.le (by
    intro a b c d ha hb
    change eval a = eval c at ha
    change eval b = eval d at hb
    apply Bool.eq_iff_iff.mpr
    rw [le_spec,le_spec,ha,hb])

theorem le_test (a b : Num) : compareWord a b = true ↔ val a ≤ val b :=
  Quotient.inductionOn₂ a b le_spec

instance : LinearOrder Num where
  le a b := val a ≤ val b
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h k := eq_of_val (le_antisymm h k)
  le_total x y := le_total (val x) (val y)
  toDecidableLE a b := decidable_of_bool (compareWord a b) (le_test a b)

@[simp] theorem le_iff {a b : Num} : a ≤ b ↔ val a ≤ val b := Iff.rfl
@[simp] theorem lt_iff {a b : Num} : a < b ↔ val a < val b := lt_iff_le_not_le.symm

instance : Zero Num := ⟨ofWord []⟩
instance : One Num := ⟨ofWord [(0,true)]⟩
instance : Add Num where
  add := Quotient.map₂ (fun a b => a ++ b) (by
    intro a a' ha b b' hb
    change eval a = eval a' at ha
    change eval b = eval b' at hb
    change eval _ = eval _
    rw [join,join,ha,hb])

instance : Neg Num where
  neg := Quotient.map Radix.neg (by
    intro a b h
    change eval a = eval b at h
    change eval _ = eval _
    rw [negate,negate,h])

instance : Sub Num := ⟨fun x y => x + -y⟩

instance : Mul Num where
  mul := Quotient.map₂ Radix.mul (by
    intro a a' ha b b' hb
    change eval a = eval a' at ha
    change eval b = eval b' at hb
    change eval _ = eval _
    rw [product,product,ha,hb])

def fromNat (n : ℕ) := ofWord (Radix.nat n)
def fromInt (z : ℤ) := ofWord (Radix.int z)
def pow2 (n : ℕ) := ofWord [(n,true)]

@[simp] theorem zero_val : (0:Num).val = 0 := rfl
@[simp] theorem one_val : (1:Num).val = 1 := by change eval [(0,true)] = _; simp
@[simp] theorem nat_val (n : ℕ) : (fromNat n).val = n := nat_value n
@[simp] theorem int_val (z : ℤ) : (fromInt z).val = z := int_value z
@[simp] theorem pow2_val (n : ℕ) : (pow2 n).val = 2^n := by simp [pow2]
@[simp] theorem add_val (a b : Num) : (a+b).val = a.val + b.val := Quotient.inductionOn₂ a b join
@[simp] theorem neg_val (a : Num) : (-a).val = -a.val := Quotient.inductionOn a negate
@[simp] theorem sub_val (a b : Num) : (a-b).val = a.val - b.val := by
  change (a + -b).val = _
  rw [add_val,neg_val,sub_eq_add_neg]
@[simp] theorem mul_val (a b : Num) : (a*b).val = a.val * b.val :=
  Quotient.inductionOn₂ a b product

theorem integral (a : Num) : ∃ z : ℤ, a.val = z := Quotient.inductionOn a as_int

end Num
end PriceGames
end

/- Canonical -/
section
namespace PriceGames
open Radix

theorem Radix.choices {x y : Word} (h : eval x = eval y) (J : ℕ) :
    choice J x = choice J y := by
  have he : ok J (absolute x) = ok J (absolute y) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [ok,Bool.and_eq_true,le_spec,raised,abs_spec,h]
  have e : nonneg x = nonneg y := Bool.eq_iff_iff.mpr (by simp [h])
  simp only [choice,nearest,he,e]

theorem Radix.unique {x y : Word} (h : eval x = eval y) (J K : ℕ) :
    recode J K x = recode J K y := by
  induction K generalizing x y with
  | zero => rfl
  | succ k ih =>
    have he : le (absolute x) [] = le (absolute y) [] :=
      Bool.eq_iff_iff.mpr (by simp [h])
    rw [recode,recode,he,choices h]
    split
    · rfl
    · exact congrArg (_ :: ·) (ih (by rw [join,join,h]))

namespace Num
variable {x y : Num} {J K : ℕ}

def word (J K : ℕ) (x : Num) : Word :=
  Quotient.liftOn x (recode J K) (fun _ _ h => Radix.unique h J K)

def shorten (J K : ℕ) (x : Num) := ofWord (word J K x)

theorem word_size (x : Num) (J K : ℕ) :
    Fits J (word J K x) ∧ (word J K x).length ≤ K :=
  Quotient.inductionOn x (output_bounds J K)

theorem word_val (h : Sparse J K x.val) : eval (word J K x) = x.val := by
  revert h
  exact Quotient.inductionOn x fun _ h => (Radix.correct h).2.2

theorem shorten_ok (h : Sparse J K x.val) : shorten J K x = x := eq_of_val (word_val h)

def bound (Q : ℕ) (x : Num) : ℤ :=
  Quotient.liftOn x (clipped Q) (by
    intro v w h
    change eval v = eval w at h
    obtain ⟨z,hz⟩ := as_int w
    rw [clipped_ok _ (h.trans hz),clipped_ok _ hz])

theorem bound_val (Q : ℕ) (x : Num) (h : |x.val| ≤ Q) : (x.bound Q : ℝ) = x.val := by
  revert h
  refine Quotient.inductionOn x ?_
  intro w
  obtain ⟨z,hz⟩ := as_int w
  change |eval w| ≤ Q → ((clipped Q w : ℤ):ℝ) = eval w
  rw [clipped_ok _ hz,hz]
  intro h
  have ht : |z| ≤ (Q:ℤ) := by exact_mod_cast h
  have hp := abs_le.mp ht
  rw [show Count.clip Q z = z by unfold Count.clip; omega]

def ceiling (Q : ℕ) (x y : Num) : ℤ :=
  Quotient.liftOn₂ x y (Radix.ceil Q) (by
    intro a b c d ha hb
    change eval a = eval c at ha
    change eval b = eval d at hb
    have h : le b [] = le d [] := Bool.eq_iff_iff.mpr (by simp [hb])
    have ht : (fun i => le (mul (int i) b) (neg (mul (nat Q) a))) =
        (fun i => le (mul (int i) d) (neg (mul (nat Q) c))) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simp [ha,hb]
    simp only [Radix.ceil,h,ratio,ht])

theorem ceiling_ok (Q : ℕ) (hy : 0 ≤ y.val) (hu : |x.val / y.val| ≤ 1) :
    ceiling Q x y = ⌈(Q:ℝ)*(x.val / y.val)⌉ := by
  revert hy hu
  exact Quotient.inductionOn₂ x y fun _ _ => ceil_ok Q

end Num
end PriceGames
end

/- Intervals -/
section
namespace PriceGames.Exec
open Finset
variable {F : Type*} {S T : Finset Num}
abbrev Bin (S : Finset Num) := Option ↥S
abbrev Cell (F : Type*) (S : Finset Num) := F → Bin S
abbrev Vec (I : Type*) := I → Num
noncomputable def view {I : Type*} (x : Vec I) := fun i => (x i).val

def sample : Bin S → Num
  | some a => a.val
  | none => if h : S.Nonempty then S.min' h - 1 else 0

def point (r : Cell F S) : Vec F := fun f => sample (r f)

def seen (r : Bin S) (t : Num) := match r with
  | none => false
  | some a => decide (t ≤ a.val)

def upper (r : Bin S) : Bin S :=
  let T := S.filter (fun a => seen r a = false)
  if h : T.Nonempty then some ⟨T.min' h,(mem_filter.mp (min'_mem T h)).1⟩ else none

theorem sample_ok (r : Bin S) (t : Num) (ht : t ∈ S) :
    t.val ≤ (sample r).val ↔ seen r t = true := by
  cases r with
  | none =>
    have hh : S.Nonempty := ⟨t,ht⟩
    rw [sample,dif_pos hh,seen,Num.sub_val,Num.one_val]
    have h1 : (S.min' hh).val ≤ t.val := min'_le S t ht
    simp only [Bool.false_eq_true,iff_false]
    linarith
  | some a => simp [sample,seen]

open scoped Classical in
noncomputable def bucket (S : Finset Num) (x : ℝ) : Bin S :=
  let T := S.filter (fun a => a.val ≤ x)
  if h : T.Nonempty then some ⟨T.max' h,(mem_filter.mp (max'_mem T h)).1⟩ else none

theorem bucket_ok (S : Finset Num) (x : ℝ) (t : Num) (ht : t ∈ S) :
    t.val ≤ x ↔ seen (bucket S x) t = true := by
  unfold bucket
  dsimp only
  split
  · rename_i h
    simp only [seen,decide_eq_true_eq]
    exact ⟨fun hu => le_max' _ t (mem_filter.mpr ⟨ht,hu⟩),
      fun hl => le_trans (Num.le_iff.mp hl) (mem_filter.mp (max'_mem _ h)).2⟩
  · rename_i h
    simp only [seen,Bool.false_eq_true,iff_false]
    exact fun hu => h ⟨t,mem_filter.mpr ⟨ht,hu⟩⟩

theorem uniq {r s : Bin S} (h : ∀ t ∈ S, seen r t = true ↔ seen s t = true) : r = s := by
  cases r with
  | none =>
    cases s with
    | none => rfl
    | some j => simpa [seen] using (h j.val j.property)
  | some i =>
    cases s with
    | none => simpa [seen] using (h i.val i.property)
    | some j =>
      simp only [seen,decide_eq_true_eq] at h
      exact congrArg some (Subtype.ext (le_antisymm
        ((h i.val i.property).mp le_rfl) ((h j.val j.property).mpr le_rfl)))

def optional (r : Bin S) (x : ℝ) (d : Bool) : Prop :=
  match r with
  | none => True
  | some a => decide (a.val.val ≤ x) = d

theorem two (r : Bin S) (x : ℝ) :
    optional r x true ∧ optional (upper r) x false ↔ bucket S x = r := by
  have hlo : optional r x true ↔ ∀ t ∈ S, seen r t = true → t.val ≤ x := by
    cases r with
    | none => simp [optional,seen]
    | some i =>
      simp only [optional,decide_eq_true_eq,seen,Num.le_iff]
      exact ⟨fun h _ _ hh => hh.trans h,fun h => h _ i.property le_rfl⟩
  have hhi : optional (upper r) x false ↔ ∀ t ∈ S, seen r t = false → ¬t.val ≤ x := by
    unfold upper
    dsimp only
    split
    · rename_i h
      have ht := mem_filter.mp (min'_mem _ h)
      simp only [optional,decide_eq_false_iff_not]
      exact ⟨fun hm t ht h' hh =>
        hm ((Num.le_iff.mp (min'_le _ t (mem_filter.mpr ⟨ht,h'⟩))).trans hh),
        fun he => he _ ht.1 ht.2⟩
    · rename_i h
      exact ⟨fun _ t ht he => (h ⟨t,mem_filter.mpr ⟨ht,he⟩⟩).elim,fun _ => trivial⟩
  rw [hlo,hhi]
  constructor
  · rintro ⟨hl,hu⟩
    apply uniq
    intro t ht
    rw [← bucket_ok S x t ht]
    exact ⟨fun h => by_contra fun hn => hu t ht (Bool.eq_false_iff.mpr hn) h,hl t ht⟩
  · rintro rfl
    refine ⟨fun t ht => (bucket_ok S x t ht).mpr,fun t ht h hx => ?_⟩
    exact Bool.false_ne_true (h.symm.trans ((bucket_ok S x t ht).mp hx))

noncomputable def locate (S : Finset Num) (x : F → ℝ) : Cell F S := fun f => bucket S (x f)

theorem same (x : F → ℝ) (h : T ⊆ S) :
    Cells.Same (T.image Num.val) (view (point (locate S x))) x := by
  intro f t ht
  obtain ⟨a,ha,rfl⟩ := mem_image.mp ht
  exact (sample_ok _ _ (h ha)).trans (bucket_ok _ _ _ (h ha)).symm

end PriceGames.Exec
end

/- Frequency -/
section
namespace PriceGames.Exec
open Binary Finset
variable {L F : Type*} {S : Finset Num} {J W P m K : ℕ}

def boundary (r : Cell F S) (z : F × Bool) : Bin S :=
  if z.2 then r z.1 else upper (r z.1)

def limit (r : Cell F S) (z : F × Bool) : Num :=
  match boundary r z with
  | some a => -a.val
  | none => 0

def score (r : Cell F S) (a : Count.Score L F) : Count.Score L (F × Bool) :=
  fun x z => if (boundary r z).isSome then a x z.1 else 0

def sense (r : Cell F S) (z : F × Bool) :=
  if (boundary r z).isSome then z.2 else true

theorem permitted (r : Cell F S) (a : Count.Score L F) (x : L → Mask m K) :
    Count.allowed (score r a) (view (limit r)) (sense r) x ↔ locate S (Count.eval a x) = r := by
  have h (z : F × Bool) :
      (decide (0 ≤ (limit r z).val + Count.eval (score r a) x z) = sense r z) ↔
      optional (boundary r z) (Count.eval a x z.1) z.2 := by
    cases he : boundary r z with
    | none => simp [limit,score,sense,Count.eval,he,optional]
    | some b =>
      have hh : Count.eval (score r a) x z = Count.eval a x z.1 := by simp [Count.eval,score,he]
      rw [hh]
      simp [limit,sense,he,optional]
  simp only [Count.allowed,view,h,funext_iff,locate,← two]
  exact ⟨fun ht f => ⟨ht (f,true),ht (f,false)⟩,fun ht z => by
    rcases z with ⟨f,_|_⟩
    · exact (ht f).2
    · exact (ht f).1⟩

variable [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L] {a : Count.Score L F}

def frequency (m K J W P : ℕ) (a : Count.Score L F) (r : Cell F S) :=
  Radix.count m K W P (score r a) (fun z => (limit r z).word J W) (sense r)

theorem counts (hs : ∀ t ∈ S, Sparse J W t.val) (ha : ∀ x f, |a x f| ≤ (P:ℤ))
    (m K : ℕ) (r : Cell F S) :
    frequency m K J W P a r =
      ∑ x : L → Mask m K, if locate S (Count.eval a x) = r then 1 else 0 := by
  have he (z : F × Bool) : Sparse J W (limit r z).val := by
    unfold limit
    cases boundary r z with
    | none => exact Sparse.zero _ _
    | some t => rw [Num.neg_val]; exact (hs _ t.property).neg
  have he' : (fun z => Radix.eval ((limit r z).word J W)) = view (limit r) :=
    funext fun z => Num.word_val (he z)
  have hh (x f) : |score r a x f| ≤ (P:ℤ) := by
    unfold score
    split
    · exact ha _ _
    · simp
  rw [frequency,Radix.count_words (fun z => (Num.word_size (limit r z) J W).1)
    (fun z => (Num.word_size (limit r z) J W).2) hh,he']
  apply sum_congr rfl
  intro x _
  simp only [permitted]

theorem aggregate (hs : ∀ t ∈ S, Sparse J W t.val) (ha : ∀ x f, |a x f| ≤ (P:ℤ))
    (m K : ℕ) (g : Cell F S → ℚ) :
    ((∑ r, (frequency m K J W P a r:ℚ) * g r : ℚ):ℝ) =
      ∑ x : L → Mask m K, (g (locate S (Count.eval a x)):ℝ) := by
  simp only [counts hs ha,Rat.cast_sum,Rat.cast_mul,Rat.cast_natCast,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_eq_single (locate S (Count.eval a x)) (fun r h => by simp [Ne.symm h])]
  simp

theorem samples (F : Type*) [Fintype F] [DecidableEq F] (S : Finset Num) :
    Fintype.card (Cell F S) = (S.card+1)^Fintype.card F := by simp [Cell,Bin,Fintype.card_fun]

def codes (m K : ℕ) :=
  Radix.count (F:=Empty) (L:=Bool) m K 0 0 (fun _ _ => 0) (fun _ => []) (fun _ => true)

theorem codes_eq (m K : ℕ) : codes m K = Fintype.card (Code m K) := by
  rw [← Count.codeCount_ok]
  exact Radix.count_eq (J:=0) (w:=fun _ : Empty => []) (fun _ => by simp [Radix.Fits])
    (fun _ => by simp) (P:=0) (a:=fun (_ : Count.Bits Bool) (_ : Empty) => 0)
    (fun _ _ => by simp) m K _

end PriceGames.Exec
end

/- SparseBids -/
section
namespace PriceGames.Exec
open Layout Bids Finset Market
variable {I : Type*} {D m K n r l : ℕ}

abbrev History (I : Type*) := ℕ → Vec I
noncomputable def hist (H : History I) := fun k => view (H k)

def coord (s : Shape I D) (H : History I) (p : Vec I) : Choice → Num
  | some o => p (s.2.1 o)
  | none => match s.2.2 with
    | none => 0
    | some (j,i) => H j.val i

theorem coord_eq (s : Shape I D) (H : History I) (p : Vec I) (i : Choice) :
    (coord s H p i).val = fixed s (hist H) (view p) i := by
  cases i
  · cases h : s.2.2 <;> simp [coord,h,fixed,hist,view]
  · rfl

def offset (q : ℕ) (s : Shape I D) (H : History I) (p : Vec I) (f : Forms) (u l : ℕ) :=
  let x := coord s H p f.1 - coord s H p f.2
  Num.fromNat q * (if s.1 then x else -x) + Num.fromNat u * Num.pow2 l

theorem offset_eq (q : ℕ) (s : Shape I D) (H : History I) (p : Vec I) (f : Forms) (u l : ℕ) :
    (offset q s H p f u l).val =
      cut q s (hist H) (view p) f (u * Scale.rad l) := by
  cases he : s.1 <;> simp [offset,he,coord_eq,cut,bid,Scale.rad]
  left
  ring

def limits (q : ℕ) (s : Shape I D) (H : History I) (p : Vec I) (r l : ℕ) : Finset Num :=
  univ.image (fun z : Forms × Fin (2*r+1) => offset q s H p z.1 z.2.val l)

theorem limits_eq (q : ℕ) (s : Shape I D) (H : History I) (p : Vec I) (r l : ℕ) :
    (limits q s H p r l).image Num.val = tests q s (hist H) (view p) r l := by
  simp [limits,image_image,Function.comp_def,offset_eq,tests]

def bin (q : ℕ) (s : Shape I D) (H : History I) (p : Vec I) (r l : ℕ)
    (v : Vec Forms) (i : Choice) : Fin (2*r+1) :=
  let T := univ.filter (fun u : Fin (2*r+1) => ∃ j, offset q s H p (j,i) u.val l ≤ v (j,i))
  if h : T.Nonempty then T.max' h else ⟨0,Nat.succ_pos _⟩

def key (q : ℕ) (s : Shape I D) (k : ℕ) (H : History I) (p : Vec I) (r l : ℕ)
    (v : Vec Forms) : Local.Key I Choice r := fun i =>
  (Local.tag (Fast.axis s k i),if activeAt s k then bin q s H p r l v i else ⟨0,Nat.succ_pos _⟩)

theorem key_eq (q : ℕ) (s : Shape I D) (k : ℕ) (H : History I) (p : Vec I) (r l : ℕ)
    (v : Vec Forms) :
    key q s k H p r l v = Fast.key q s k (hist H) (view p) r l (view v) := by
  classical
  have e (i : Choice) : bin q s H p r l v i =
      Fast.level q s (hist H) (view p) r l (view v) i := by
    have et : univ.filter (fun u : Fin (2*r+1) => ∃ j, offset q s H p (j,i) u.val l ≤ v (j,i)) =
        univ.filter (Fast.crossed q s (hist H) (view p) r l (view v) i) := by
      ext
      simp [offset_eq,Fast.crossed,view]
    unfold bin Fast.level
    simp only [et]
  funext i
  simp only [key,Fast.key,e]

end PriceGames.Exec
end

/- Notice -/
section
namespace PriceGames.Exec
open Layout Bids Finset Market
variable {I : Type*} {D m K k : ℕ}

structure Notice (I : Type*) where
  atLevel : ℕ
  history : History I
  price : Vec I
  dir : I → Bool

def move (p x : Vec I) (l : I → Bool) (i : I) :=
  if p i < x i then true else if x i < p i then false else l i

def notice (k : ℕ) (H : History I) (p x : Vec I) (l : I → Bool) : Notice I :=
  ⟨k,H,p,move p x l⟩

def take (dir : I → Bool) : Slot I → ℤ
  | .cash => 0
  | .up i => Radix.sign (dir i)
  | .down i => -Radix.sign (dir i)

def item (q : ℕ) (s : Shape I D) (v : Vec Forms) (a : Notice I) (i : Choice) :=
  if ∀ j, offset q s a.history a.price (i,j) 0 0 ≤ v (i,j)
    then take a.dir (Fast.axis s a.atLevel i) else -1

def pay (q : ℕ) (s : Shape I D) (v : Vec Forms) (a : Notice I) :=
  if activeAt s a.atLevel then -(univ.sup' univ_nonempty (item q s v a)) else 0

theorem unit (q : ℕ) (s : Shape I D) (v : Vec Forms) (a : Notice I) :
    Fast.Tri (pay q s v a:ℝ) := by
  unfold pay
  split
  · obtain ⟨i,_,h⟩ := exists_mem_eq_sup' univ_nonempty (item q s v a)
    rw [h]
    unfold item
    split
    · cases Fast.axis s a.atLevel i <;> simp only [take,Radix.sign] <;>
        first | (split <;> norm_num [Fast.Tri]) | norm_num [Fast.Tri]
    · norm_num [Fast.Tri]
  · norm_num [Fast.Tri]

theorem peak {O : Type*} [Fintype O] [Nonempty O] (f : O → ℤ) :
    ((univ.sup' univ_nonempty f : ℤ):ℝ) = topVal (fun i => (f i:ℝ)) := by
  apply le_antisymm
  · obtain ⟨i,_,h⟩ := exists_mem_eq_sup' univ_nonempty f
    rw [h]
    exact le_topVal (fun j => (f j:ℝ)) i
  · exact topVal_le fun i => Int.cast_le.mpr (le_sup' f (mem_univ i))

theorem take_eq (L : Price.Label I) (p x : Vec I) (d : Slot I) :
    (take (move p x (L (view x))) d : ℝ) = d.read (direction L (view p) (view x)) := by
  cases d <;> simp only [take,Radix.sign,move,Num.lt_iff,Slot.read,direction,view,Int.cast_zero] <;>
    (split_ifs <;> simp_all)

theorem pay_eq (q : ℕ) (s : Shape I D) (k : ℕ) (H : History I) (p x : Vec I)
    (L : Price.Label I) (v : Vec Forms) :
    (pay q s v (notice k H p x (L (view x))):ℝ) =
      Fast.reward q s k (hist H) (view p) L (view x) (view v) := by
  classical
  simp only [pay,Fast.reward,notice]
  split
  · rw [Int.cast_neg,peak]
    apply congrArg Neg.neg
    apply congrArg topVal
    funext i
    have e : (∀ j, offset q s H p (i,j) 0 0 ≤ v (i,j)) ↔
        Fast.Wins q s (hist H) (view p) (view v) i := by
      simp [offset_eq,Fast.Wins,view]
    simp only [item,notice,e,apply_ite (Int.cast : ℤ → ℝ),take_eq,Int.cast_neg,Int.cast_one]
  · simp

variable [Fintype I]

def recorded (a : Notice I) (s : Shape I D) :=
  limits (factor (Fintype.card I)) s a.history a.price 0 0

theorem payment_ok (s : Shape I D) (k : ℕ) (H : History I) (p x : Vec I)
    (L : Price.Label I) (z : Data m K) (v : Vec Forms)
    (h : Cells.Same ((recorded (notice k H p x (L (view x))) s).image Num.val)
      (view v) (Fast.frame s z)) :
    (pay (factor (Fintype.card I)) s v (notice k H p x (L (view x))):ℝ) =
      Bids.pay Binary.decode L k (hist H) (view p) (view x) (realize s z) := by
  simp only [recorded,notice,limits_eq] at h
  rw [pay_eq]
  exact Fast.reward_ok h (factor_pos _) _ _ _

end PriceGames.Exec
end

/- Accounts -/
section
namespace PriceGames.Exec
open Layout Ledger Finset Binary Learn
variable {I : Type*} [Fintype I] {D m K : ℕ}

variable {w u y : Wallet (Pool I m K D)}

omit [Fintype I] in
theorem realizes (e : Pool I m K D) : ∃ s z, realize s z = e := by
  rcases e with ⟨d,b,_|⟨j,i,x⟩⟩
  · let dummy := Classical.arbitrary (Code m K)
    refine ⟨(d,fun o => (b o).1,none),
      (fields m K).symm (fun o => (b o).2,dummy),?_⟩
    rw [realize,Equiv.apply_symm_apply]; rfl
  · refine ⟨(d,fun o => (b o).1,some (j,i)),
      (fields m K).symm (fun o => (b o).2,x),?_⟩
    rw [realize,Equiv.apply_symm_apply]; rfl

end PriceGames.Exec
end

/- Oracle -/
section
namespace PriceGames.Exec
open Scale Ledger Learn

abbrev Key (I : Type*) (r : ℕ) := Local.Key I Bids.Choice r
abbrev Solver (I : Type*) := (r : ℕ) → (Key I r → ℚ) → I → ℤ

variable {I : Type*} [Fintype I] [LinearOrder I]

def MarketOK (solve : Solver I) :=
  ∀ (r : ℕ) (w : Key I r → ℚ), (∀ e, 0 ≤ w e) →
    ∃ u, Local.Optimum (fun e => (w e:ℝ)) (fun i => (solve r w i:ℝ)/2) u

theorem MarketOK.eq {solve : Solver I} (h : MarketOK solve)
    {r : ℕ} {w : Key I r → ℚ} {v : Key I r → ℝ}
    (hv : ∀ e, 0 ≤ v e) (he : ∀ e, (w e:ℝ) = v e) (i : I) :
    (solve r w i:ℝ) = 2 * Local.small v i ∧ |solve r w i| ≤ 2 * (r:ℤ) := by
  have hw (e) : 0 ≤ w e := by
    have h₁ := hv e
    rw [← he] at h₁
    exact_mod_cast h₁
  obtain ⟨u,hu⟩ := h r w hw
  rw [funext he] at hu
  have hi := congrFun (Local.optimum_price hv hu) i
  obtain ⟨z,hz,hs⟩ := Local.price_bits hv hu i
  have e : solve r w i = z := by
    exact_mod_cast (show (solve r w i:ℝ) = z by linarith)
  exact ⟨by linarith, by rw [e]; exact hs⟩
end PriceGames.Exec
end

/- Displace -/
section
namespace PriceGames.Exec
open Scale Layout
variable {I : Type*} {q : ℕ} {z : ℤ}

theorem ediv (x y : ℤ) (hy : 0 < y) : ⌊(x:ℝ) / y⌋ = x/y := by
  have h : (0:ℝ) < y := by exact_mod_cast hy
  rw [Int.floor_eq_iff,le_div_iff₀ h,div_lt_iff₀ h]
  exact ⟨by exact_mod_cast (Int.le_ediv_iff_mul_le hy).mp (le_refl (x/y)),
    by exact_mod_cast (Int.ediv_lt_iff_lt_mul hy).mp (show x/y < x/y+1 by omega)⟩

def bump (q : ℕ) (z : ℤ) := (z+(q:ℤ))/(2*q)
def moveBy (p : Num) (q j : ℕ) (z : ℤ) :=
  p + Num.fromInt (bump q z) * Num.pow2 j

theorem bumped (hq : 0 < (q:ℝ)) (z : ℤ) :
    ⌊(z:ℝ)/(2*q) + 1/2⌋ = bump q z := by
  have hh : 0 < q := by exact_mod_cast hq
  rw [bump,← ediv _ _ (by omega)]
  push_cast
  congr 1
  field_simp
  ring

theorem moveBy_eq {a : ℝ} {p : Num} {j : ℕ}
    (hp : Grid (rad j) p.val) (hq : 0 < (q:ℝ)) (hz : (z:ℝ) = 2*a) :
    (moveBy p q j z).val = nearest (rad j) (p.val + (rad j / q)*a) := by
  obtain ⟨k,he⟩ := hp
  have hr := rad_pos j
  have hh : (p.val + (rad j / q)*a)/rad j + 1/2 = (k:ℝ)+((z:ℝ)/(2*q)+1/2) := by
    rw [he,hz]
    field_simp
    ring
  rw [moveBy,Num.add_val,Num.mul_val,Num.int_val,Num.pow2_val,nearest,hh,
    Int.floor_intCast_add,bumped hq,Int.cast_add,he]
  unfold rad
  ring

variable [Fintype I]

def check [DecidableEq I] (B k : ℕ) (o : ℕ → Snapshot I ℤ) (j : ℕ) : Bool :=
  let t := o j
  decide (j < k ∧ ¬ ∀ i, |readAt 0 t i| ≤ (rangeSize (Fintype.card I) B j:ℤ))

def advance (p : Vec I) (B j : ℕ) (x : I → ℤ) : Vec I :=
  fun i => moveBy (p i) (factor (Fintype.card I)) (j-pad B) (x i)

variable {B j : ℕ} {p : Vec I} {x : I → ℤ} {v : I → ℝ}

theorem halfbox (h : ∀ i, (x i:ℝ) = 2*v i) :
    (∀ i, |x i| ≤ (rangeSize (Fintype.card I) B j:ℤ)) ↔
    Market.Box (view p) (rad j/2) (Local.lift (view p) (mesh (Fintype.card I) B j) v) := by
  apply forall_congr'
  intro i
  have hm := mesh_pos (Fintype.card I) B j
  simpa only [Local.lift,add_sub_cancel_left,abs_mul,abs_of_pos hm,← Int.cast_le (R:=ℝ),
    Int.cast_abs,h i,Int.cast_natCast] using
    (show |2*v i| ≤ (rangeSize (Fintype.card I) B j:ℝ) ↔
      mesh (Fintype.card I) B j * |v i| ≤ rad j / 2 by
        rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
          ← mul_le_mul_iff_of_pos_left hm]
        constructor <;> intro <;> linarith [range_eq (Fintype.card I) B j])

theorem advance_eq (hp : ∀ i, Grid (rad (j-pad B)) (view p i))
    (h : ∀ i, (x i:ℝ) = 2*v i) :
    view (advance p B j x) =
      fun i => nearest (rad (j-pad B))
        (Local.lift (view p) (mesh (Fintype.card I) B j) v i) := by
  unfold advance
  funext i
  have he : mesh (Fintype.card I) B j =
      rad (j-pad B) / (factor (Fintype.card I):ℝ) := by simp [mesh,factor]
  rw [he]
  exact moveBy_eq (hp i) (factor_pos _) (h i)

end PriceGames.Exec
end

/- Seek -/
section
namespace PriceGames.Exec
open Scale Ledger
variable {I : Type*} [Fintype I]

abbrev Ask (I : Type*) := Vec I → ℕ → Snapshot I ℤ

variable [DecidableEq I]

def seekData (ask : Ask I) (B bits : ℕ) : ℕ → Snapshot I Num → ℕ → Snapshot I Num
  | 0,t,_ => t
  | f+1,t,k =>
    let p := readAt 0 t
    let o := ask p
    if check B k o 0 then
      let j := bisect (check B k o) bits 0 k
      let z := o j
      let y := save (advance p B j (readAt 0 z))
      if j-pad B = 0 then y else seekData ask B bits f y (j-pad B)
    else t

def seek (ask : Ask I) (B bits f : ℕ) (p : Vec I) (k : ℕ) :=
  readAt 0 (seekData ask B bits f (save p) k)

theorem seek_step (ask : Ask I) (B bits f : ℕ) (p : Vec I) (k : ℕ) :
    seek ask B bits (f+1) p k =
      let o := ask p
      if check B k o 0 then
        let j := bisect (check B k o) bits 0 k
        let y := advance p B j (readAt 0 (o j))
        if j-pad B = 0 then y else seek ask B bits f y (j-pad B)
      else p := by
  simp only [seek,seekData,saved]
  split_ifs <;> simp

noncomputable def MatchesAt (B : ℕ) (ask : Ask I) (U : (I → ℝ) → ℕ → I → ℝ) (p : Vec I) (j : ℕ) :=
  ∀ i, (readAt (V:=ℤ) 0 (ask p j) i:ℝ) = 2*U (view p) j i ∧
    |readAt 0 (ask p j) i| ≤ 2*(rangeSize (Fintype.card I) B j:ℤ)

noncomputable def lift (B : ℕ) (U : (I → ℝ) → ℕ → I → ℝ) : Probe I :=
  fun z j => Local.lift z (mesh (Fintype.card I) B j) (U z j)

variable {B J k j : ℕ} {p : Vec I} {ask : Ask I} {U : (I → ℝ) → ℕ → I → ℝ}

theorem check_eq (h : MatchesAt B ask U p j) (k : ℕ) :
    check B k (ask p) j = test (lift B U) (view p) k j := by
  apply Bool.eq_iff_iff.mpr
  rw [check,test_true,decide_eq_true_eq,halfbox (p:=p) (fun i => (h i).1)]
  rfl

theorem within (h : MatchesAt B ask U p j) : Market.Box (view p) (rad j) (lift B U (view p) j) := by
  intro i
  have h0 := (h i).2
  rw [← Int.cast_le (R:=ℝ),Int.cast_abs,(h i).1,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h0
  push_cast at h0
  have ht : |U (view p) j i| ≤ (rangeSize (Fintype.card I) B j:ℝ) := by linarith
  simp only [lift,Local.lift,add_sub_cancel_left,abs_mul,abs_of_pos (mesh_pos _ _ _)]
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right ht (mesh_pos _ _ _).le).trans_eq (range_eq _ _ _)

theorem seek_ok {fuel spent limit : ℕ}
    (eq : ∀ z : Vec I, (∀ i, Sparse J (limit * widthStep B) (view z i)) →
      ∀ j ≤ J, MatchesAt B ask U z j)
    (hk : k ≤ J) (hg : ∀ i, Grid (rad k) (view p i))
    (hs : ∀ i, Sparse J (spent * widthStep B) (view p i))
    (hc : spent + fuel = limit) (bits : ℕ) :
    view (seek ask B bits fuel p k) = recover (lift B U) (pad B) bits fuel (view p) k := by
  induction fuel generalizing p k spent with
  | zero => simp [seek,seekData,recover]
  | succ f ih =>
    have ho := eq p (fun i => (hs i).extend (Nat.mul_le_mul_right _ (by omega)))
    have ht : ∀ j ≤ k, check B k (ask p) j = test (lift B U) (view p) k j :=
      fun j hj => check_eq (ho j (hj.trans hk)) k
    have hb := bisect_congr ht bits (Nat.zero_le k)
    simp only [seek_step,recover,ht 0 (Nat.zero_le k)]
    split
    · let j := bisect (check B k (ask p)) bits 0 k
      have hj : j ≤ k := bisect_inside _ _ (Nat.zero_le k)
      let y := advance p B j (readAt 0 (ask p j))
      have hm := ho j (hj.trans hk)
      have he : view y = fun i => nearest (rad (j-pad B)) (lift B U (view p) j i) :=
        advance_eq (fun i => grid_mono (hg i) (by omega)) (fun i => (hm i).1)
      rw [← hb]
      change view (if j-pad B = 0 then y else seek ask B bits f y (j-pad B)) =
        if j-pad B = 0 then _ else _
      split
      · exact he
      · rw [← he]
        apply ih (spent:=spent+1) (by omega) _ _ (by omega)
        · rw [he]
          exact fun i => (nearest_spec (rad_pos _) _).1
        · intro i
          have h := (hs i).add (increment (hg i) (within hm i) hj hk B)
          rw [Nat.succ_mul,he]
          simpa using h
    · rfl

end PriceGames.Exec
end

/- Proposal -/
section
namespace PriceGames.Exec
open Scale Learn Ledger Binary Bids
variable {I : Type*} [Fintype I] [LinearOrder I]
    {m K D B n : ℕ} {w : Wallet (Pool I m K D)}
    {H : History I} {solve : Solver I}

omit [Fintype I] [LinearOrder I] in
theorem overwrite (H : History I) (n : ℕ) (x : Vec I) :
    hist (fun i => if i = n then x else H i) = Claim.put (hist H) n (view x) := by
  funext i
  by_cases e : i = n <;> simp [Claim.put,hist,e]

end PriceGames.Exec
end

/- Median -/
section
namespace PriceGames.Exec
open Finset Learn
variable {I : Type*} {n : ℕ}

def ranks (f : Fin n → Num) (j : Fin n) :=
  (univ.filter (fun i => f i ≤ f j)).card

def middle (f : Fin n → Num) : Num :=
  let S := univ.filter (fun i => n ≤ 2*ranks f i)
  if h : S.Nonempty then S.inf' h f else 0

theorem enough {p : Fin n → Prop} [DecidablePred p] :
    n ≤ 2*(univ.filter p).card ↔ (n:ℝ)/2 ≤ ∑ i, mark (p i) := by
  have h : ((univ.filter p).card:ℝ) = ∑ i, mark (p i) := by
    rw [← sum_boole]
    simp only [mark]
    apply sum_congr rfl; intro i _; split <;> simp_all
  rw [← h,div_le_iff₀ (by norm_num : (0:ℝ)<2),mul_comm]
  norm_cast

theorem middle_ok (ho : n%2 = 1) (f : Fin n → Num) :
    (middle f).val = median (view f) := by
  let x := median (view f)
  obtain ⟨⟨k,hk⟩,lo,hi⟩ := median_spec (by omega : 0 < n) (view f)
  let S := univ.filter (fun i => n ≤ 2*ranks f i)
  have hk' : k ∈ S := by
    apply mem_filter.mpr
    refine ⟨mem_univ _,enough.mpr ?_⟩
    simpa only [Num.le_iff,← hk,view] using lo
  let T := univ.filter (fun i => x ≤ view f i)
  have ht : n ≤ 2*T.card := enough.mpr hi
  have hl (i : Fin n) (h : i ∈ S) : x ≤ (f i).val := by
    by_contra! hlt
    let U := univ.filter (fun j => f j ≤ f i)
    have hu : n ≤ 2*U.card := (mem_filter.mp h).2
    have hd : Disjoint T U := by
      apply disjoint_left.mpr
      intro j hj hj'
      exact (not_le.mpr hlt) ((mem_filter.mp hj).2.trans (Num.le_iff.mp (mem_filter.mp hj').2))
    have hc : T.card+U.card ≤ n := by
      rw [← card_union_of_disjoint hd]
      simpa using (card_le_univ (T ∪ U))
    omega
  have hn : S.Nonempty := ⟨k,hk'⟩
  rw [middle,dif_pos hn]
  apply le_antisymm
  · exact (Num.le_iff.mp (inf'_le f hk')).trans_eq hk
  · obtain ⟨i,hi,e⟩ := exists_mem_eq_inf' hn f
    rw [e]; exact hl i hi

def vote (p : Fin n → Vec I) :=
  fun i => middle (fun j => p j i)

theorem vote_ok (ho : n%2 = 1) (p : Fin n → Vec I) :
    view (vote p) = Learn.vote (fun j => view (p j)) := by
  exact funext fun i => middle_ok ho (fun j => p j i)

end PriceGames.Exec
end

/- SearchCode -/
section
namespace PriceGames.Exec
open Learn Ledger Binary
variable {I : Type*} [Fintype I] [LinearOrder I] {D m K n : ℕ}
    {H : History I} {T : ℕ → ℕ} {solve : Solver I}

abbrev Lab (I : Type*) := Vec I → I → Bool

def Reflects (m K D : ℕ) (lab : Lab I) (L : Price.Label I) :=
  ∀ z, Simple m K D (view z) → lab z = L (view z)

end PriceGames.Exec
end
