import PriceGames.BitCost.PriorityTime

/-!
# Ranking binary priorities and labels (Appendix C.1)

A signed integer is a difference of two binary naturals. A rational
label is a numerator and a positive denominator. The sorting code uses
only integers. Reals occur in the specification of the comparison.
-/

namespace PriceGames.Priority.Sorting
open Finset Filter

inductive Objective
  | parity | liminf | limsup
  deriving DecidableEq

abbrev Field := ℕ × ℕ

def priority (x : Field) : ℤ := (x.1 : ℤ) - x.2

def valid : Objective → Field → Prop
  | .parity, _ => True
  | _, x => 0 < x.2 ∧ x.1 ≤ x.2

def reward : Objective → Field → Field
  | .parity, x => (if priority x % 2 = 0 then 1 else 0,1)
  | _, x => x

def top : Objective → Field → ℤ
  | .parity, x => -priority x
  | .liminf, x => -(x.1 : ℤ)
  | .limsup, x => x.1

def bot : Objective → Field → ℕ
  | .parity, _ => 1
  | _, x => max 1 x.2

noncomputable def label (x : Field) := (x.1 : ℝ) / x.2

noncomputable def pay (o : Objective) (x : Field) := label (reward o x)

noncomputable def key (o : Objective) (x : Field) := (top o x : ℝ) / bot o x

def cross (o : Objective) (x y : Field) := top o x * (bot o y : ℤ)

variable {o : Objective} {x y : Field}

theorem bot_pos (o : Objective) (x : Field) : 0 < bot o x := by
  cases o <;> simp [bot]

theorem reward_valid (h : valid o x) :
    0 < (reward o x).2 ∧ (reward o x).1 ≤ (reward o x).2 := by
  cases o with
  | parity => simp [reward]; split <;> decide
  | liminf | limsup => exact h

theorem pay_unit (h : valid o x) : 0 ≤ pay o x ∧ pay o x ≤ 1 := by
  obtain ⟨hd,hn⟩ := reward_valid h
  exact ⟨div_nonneg (by positivity) (by positivity),
    div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)⟩

theorem pay_clear (h : valid o x) : ((reward o x).2 : ℝ) * pay o x = (reward o x).1 := by
  have hd := (reward_valid h).1
  exact mul_div_cancel₀ _ (by positivity)

theorem compares (o : Objective) (x y : Field) :
    cross o x y < cross o y x ↔ key o x < key o y := by
  have hx : (0:ℝ) < bot o x := by exact_mod_cast bot_pos o x
  have hy : (0:ℝ) < bot o y := by exact_mod_cast bot_pos o y
  rw [key,key,div_lt_div_iff₀ hx hy]
  unfold cross
  exact_mod_cast Iff.rfl

theorem ties (o : Objective) (x y : Field) :
    cross o x y = cross o y x ↔ key o x = key o y := by
  have hx : (0:ℝ) < bot o x := by exact_mod_cast bot_pos o x
  have hy : (0:ℝ) < bot o y := by exact_mod_cast bot_pos o y
  rw [key,key,div_eq_div_iff hx.ne' hy.ne']
  unfold cross
  exact_mod_cast Iff.rfl

variable {I : Type} {n : ℕ} (o : Objective) (f : I → Field) (idx : I ≃ Fin n)

/-- Compare the two signed products once, using the input position on ties. -/
def before (i j : I) : Bool :=
  let a := cross o (f i) (f j)
  let b := cross o (f j) (f i)
  decide (a < b ∨ (a = b ∧ idx i < idx j))

theorem before_iff (i j : I) :
    before o f idx i j = true ↔ key o (f i) < key o (f j) ∨
      (key o (f i) = key o (f j) ∧ idx i < idx j) := by
  simp only [before,decide_eq_true_eq,compares,ties]

theorem irreflexive (i : I) : before o f idx i i ≠ true := by simp [before_iff]

theorem trans {i j k : I} (h : before o f idx i j) (l : before o f idx j k) :
    before o f idx i k := by
  rw [before_iff] at h l ⊢
  rcases h with h | ⟨h,u⟩ <;> rcases l with l | ⟨l,v⟩
  · exact .inl (h.trans l)
  · exact .inl (h.trans_eq l)
  · exact .inl (h.trans_lt l)
  · exact .inr ⟨h.trans l,u.trans v⟩

theorem total {i j : I} (h : i ≠ j) :
    before o f idx i j ∨ before o f idx j i := by
  rw [before_iff,before_iff]
  rcases lt_trichotomy (key o (f i)) (key o (f j)) with a|a|a
  · exact .inl (.inl a)
  · rcases lt_or_gt_of_ne (idx.injective.ne h) with b|b
    · exact .inl (.inr ⟨a,b⟩)
    · exact .inr (.inr ⟨a.symm,b⟩)
  · exact .inr (.inl a)

variable [Fintype I]

def earlier (i : I) := univ.filter (fun j => before o f idx j i = true)

def rank (i : I) : Fin n :=
  ⟨(earlier o f idx i).card,by
    have hi : i ∉ earlier o f idx i := by simp [earlier,before_iff]
    have ht : earlier o f idx i ⊂ (univ : Finset I) :=
      ⟨subset_univ _,fun hh => hi (hh (mem_univ i))⟩
    simpa only [card_univ,Fintype.card_congr idx,Fintype.card_fin] using card_lt_card ht⟩

theorem strict {i j : I} (h : before o f idx i j) : rank o f idx i < rank o f idx j := by
  change (earlier o f idx i).card < (earlier o f idx j).card
  apply card_lt_card
  refine ⟨fun k hk => mem_filter.mpr ⟨mem_univ _,trans o f idx (mem_filter.mp hk).2 h⟩,?_⟩
  intro sub
  exact irreflexive o f idx i (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ i,h⟩))).2

theorem injective : Function.Injective (rank o f idx) := by
  intro i j h
  by_contra ne
  rcases total o f idx ne with h'|h'
  · exact (strict o f idx h').ne h
  · exact (strict o f idx h').ne h.symm

theorem bijective : Function.Bijective (rank o f idx) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨injective o f idx,Fintype.card_congr idx⟩

/-- Recover the unique original position at a rank by scanning the
rank vector. The fallback makes the expression total even at n = 0. -/
def position (j : Fin n) := ∑ i, if rank o f idx i = j then (idx i).val else 0

def atRank (j : Fin n) :=
  idx.symm (if h : position o f idx j < n then ⟨position o f idx j,h⟩ else j)

theorem at_rank (i : I) : atRank o f idx (rank o f idx i) = i := by
  have h : position o f idx (rank o f idx i) = (idx i).val := by
    unfold position
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      exact if_neg (fun e => hji (injective o f idx e))
    · simp
  simp [atRank,h]

def order : I ≃ Fin n where
  toFun := rank o f idx
  invFun := atRank o f idx
  left_inv := at_rank o f idx
  right_inv j := by
    obtain ⟨i,rfl⟩ := (bijective o f idx).2 j
    rw [at_rank]

theorem sorted : Monotone (key o ∘ f ∘ (order o f idx).symm) := by
  intro i j hij
  by_contra! h
  have lt := strict o f idx ((before_iff o f idx _ _).mpr (Or.inl h))
  change order o f idx ((order o f idx).symm j) < order o f idx ((order o f idx).symm i) at lt
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply] at lt
  exact (not_lt_of_ge hij) lt

/-- Equal values use their distinct input positions, even for fractions
that have different numerators and denominators. -/
theorem stable {i j : I} (h : key o (f i) = key o (f j)) (lt : idx i < idx j) :
    order o f idx i < order o f idx j :=
  strict o f idx ((before_iff o f idx _ _).mpr (.inr ⟨h,lt⟩))

/-- The actual rewards read in rank order. -/
noncomputable def rewards := pay o ∘ f ∘ (order o f idx).symm

theorem parity (s : ℕ → I) :
    Path.payoff (rewards .parity f idx) (order .parity f idx ∘ s) = 1 ↔
      ∃ q, IsLeast {k | Path.recurs (priority ∘ f ∘ s) k} q ∧ Even q := by
  let e := order .parity f idx
  let p := priority ∘ f ∘ e.symm
  have hp : Antitone p := by
    intro i j h
    have u := sorted .parity f idx h
    simp only [Function.comp_apply,key,top,bot,Nat.cast_one,div_one,Int.cast_neg,
      neg_le_neg_iff,Int.cast_le] at u
    exact u
  have hr : rewards .parity f idx = fun i => if Even (p i) then 1 else 0 := by
    funext i
    simp [rewards,p,e,pay,label,reward,Int.even_iff,apply_ite]
  rw [hr,Path.parity _ hp]
  have eq : p ∘ (order .parity f idx ∘ s) = priority ∘ f ∘ s := by
    funext i; simp [p,e]
  rw [eq]

theorem infimum (h : ∀ i, valid .liminf (f i)) (s : ℕ → I) :
    liminf (label ∘ f ∘ s) atTop =
      Path.payoff (rewards .liminf f idx) (order .liminf f idx ∘ s) := by
  have eq (i : I) : key .liminf (f i) = -label (f i) := by
    have hi : 1 ≤ (f i).2 := (show 0 < (f i).2 ∧ _ from h i).1
    simp [key,label,top,bot,max_eq_right hi,neg_div]
  have ha : Antitone (rewards .liminf f idx) := by
    intro i j hij
    have u := sorted .liminf f idx hij
    simp only [Function.comp_apply,eq,neg_le_neg_iff] at u
    exact u
  rw [← Path.liminf_eq _ ha]
  congr 1
  funext i
  simp [rewards,pay,reward]

theorem supremum (h : ∀ i, valid .limsup (f i)) (s : ℕ → I) :
    limsup (label ∘ f ∘ s) atTop =
      Path.payoff (rewards .limsup f idx) (order .limsup f idx ∘ s) := by
  have eq (i : I) : key .limsup (f i) = label (f i) := by
    have hi : 1 ≤ (f i).2 := (show 0 < (f i).2 ∧ _ from h i).1
    simp [key,label,top,bot,max_eq_right hi]
  have ha : Monotone (rewards .limsup f idx) := by
    intro i j hij
    have u := sorted .limsup f idx hij
    simp only [Function.comp_apply,eq] at u
    exact u
  rw [← Path.limsup_eq _ ha]
  congr 1
  funext i
  simp [rewards,pay,reward]

end PriceGames.Priority.Sorting
