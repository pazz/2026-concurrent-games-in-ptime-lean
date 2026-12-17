import PriceGames.Foundations.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A feasible system of linear inequalities with trivial lineality has a
solution determined by its tight inequalities. Move until one additional
inequality is tight. No simplex rule or basis-selection theorem is used.
-/
noncomputable section
namespace PriceGames.Patience
open Finset
variable {V C : Type*} [Fintype V] [Fintype C]

def dot (a x : V → ℝ) := ∑ i, a i * x i

def Feasible (A : C → V → ℝ) (b : C → ℝ) (x : V → ℝ) :=
  ∀ j, b j ≤ dot (A j) x

def TrivialKernel (A : C → V → ℝ) :=
  ∀ d : V → ℝ, (∀ j, dot (A j) d = 0) → d = 0

def loose (A : C → V → ℝ) (b : C → ℝ) (x : V → ℝ) :=
  univ.filter (fun j => b j < dot (A j) x)

variable {A : C → V → ℝ} {b : C → ℝ} {x d : V → ℝ}

theorem dot_move (a x d : V → ℝ) (t : ℝ) :
    dot a (fun i => x i+t*d i) = dot a x + t * dot a d := by
  unfold dot
  simp only [mul_sum,mul_add,sum_add_distrib,mul_left_comm (a _) t]

theorem step (hx : Feasible A b x) (hd : ∀ j, dot (A j) x = b j → dot (A j) d = 0)
    (hn : ∃ j, dot (A j) d < 0) :
    ∃ y, Feasible A b y ∧ (loose A b y).card < (loose A b x).card := by
  let S := univ.filter fun j => dot (A j) d < 0
  let ratio := fun j => (dot (A j) x - b j) / -dot (A j) d
  obtain ⟨i,hi⟩ := hn
  obtain ⟨k,hk,hm⟩ := exists_min_image S ratio ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hk' := (mem_filter.mp hk).2
  let t := ratio k
  let y := fun i => x i + t*d i
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hx k)) (neg_nonneg.mpr hk'.le)
  have eq (j) : dot (A j) y = dot (A j) x + t*dot (A j) d := dot_move _ _ _ _
  have killed : dot (A k) y = b k := by
    have hh : t*(-dot (A k) d) = dot (A k) x - b k :=
      div_mul_cancel₀ _ (neg_pos.mpr hk').ne'
    rw [eq]
    linarith
  refine ⟨y,?_,card_lt_card ⟨?_,?_⟩⟩
  · intro j
    rw [eq]
    rcases lt_or_ge (dot (A j) d) 0 with hl|hl
    · have h1 := (le_div_iff₀ (neg_pos.mpr hl)).mp (hm j (mem_filter.mpr ⟨mem_univ _,hl⟩))
      change t * _ ≤ _ at h1
      linarith only [h1]
    · exact (hx j).trans (le_add_of_nonneg_right (mul_nonneg ht hl))
  · intro j hj
    apply mem_filter.mpr
    refine ⟨mem_univ _,lt_of_le_of_ne (hx _) ?_⟩
    intro he
    have h := (mem_filter.mp hj).2
    rw [eq,hd _ he.symm,mul_zero,add_zero,he] at h
    exact (lt_irrefl _ h)
  · intro hs
    have h : k ∈ loose A b x := by
      apply mem_filter.mpr
      exact ⟨mem_univ _,lt_of_le_of_ne (hx _) (fun he => hk'.ne (hd _ he.symm))⟩
    exact (mem_filter.mp (hs h)).2.ne killed.symm

theorem rigid (ha : TrivialKernel A) (h : ∃ x, Feasible A b x) :
    ∃ x, Feasible A b x ∧
      ∀ d : V → ℝ, (∀ j, dot (A j) x = b j → dot (A j) d = 0) → d = 0 := by
  classical
  have ex : ∃ m : ℕ, ∃ x, Feasible A b x ∧ (loose A b x).card = m :=
    h.elim fun x hx => ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec ex
  have bad (d : V → ℝ) (hd : ∀ j, dot (A j) x = b j → dot (A j) d = 0) (i : C) :
      0 ≤ dot (A i) d := by
    by_contra! hn
    obtain ⟨y,hy,hlt⟩ := step hx hd ⟨i,hn⟩
    exact (not_le.mpr (hlt.trans_eq he)) (Nat.find_min' ex ⟨y,hy,rfl⟩)
  refine ⟨x,hx,fun d hd => ha d fun j => ?_⟩
  have neg (i) : dot (A i) (-d) = -dot (A i) d := by simp [dot,mul_neg,sum_neg_distrib]
  have hl := bad (-d) (fun i hi => by rw [neg,hd _ hi,neg_zero]) j
  rw [neg] at hl
  exact le_antisymm (neg_nonneg.mp hl) (bad d hd j)

end PriceGames.Patience
