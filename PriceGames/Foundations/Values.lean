import PriceGames.Foundations.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FinCases

/-!
Finite mixed strategies, max-min matrix values, and comparison of fixed points.
The lower value definition avoids importing a minimax theorem. Both inequalities
for a 2-by-2 game will be proved by explicit strategies.
-/

noncomputable section
open Finset
namespace PriceGames
variable {I A B : Type*}

structure Mix (I : Type*) [Fintype I] where
  prob : I → ℝ
  pos : ∀ i, 0 ≤ prob i
  mass : ∑ i, prob i = 1

namespace Mix
variable [Fintype I]

def avg (x : Mix I) (f : I → ℝ) := ∑ i, x.prob i * f i

def pure (i : I) : Mix I := by
  classical
  exact ⟨fun j => if j = i then 1 else 0, by intro j; dsimp; split <;> simp, by simp⟩

@[simp] theorem avg_pure (i : I) (f : I → ℝ) : (pure i).avg f = f i := by
  classical
  simp [pure, avg, ite_mul]

theorem mono (x : Mix I) {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : x.avg f ≤ x.avg g :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (x.pos i))

@[simp] theorem const (x : Mix I) (c : ℝ) : x.avg (fun _ => c) = c := by
  simp [avg, ← sum_mul, x.mass]

theorem upper (x : Mix I) {f : I → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : x.avg f ≤ c :=
  (x.mono h).trans_eq (x.const c)

theorem lower (x : Mix I) {f : I → ℝ} {c : ℝ} (h : ∀ i, c ≤ f i) : c ≤ x.avg f :=
  (x.const c).symm.trans_le (x.mono h)

theorem add (x : Mix I) (f g : I → ℝ) :
    x.avg (fun i => f i + g i) = x.avg f + x.avg g := by
  simp [avg, mul_add, sum_add_distrib]

theorem sub (x : Mix I) (f g : I → ℝ) :
    x.avg (fun i => f i - g i) = x.avg f - x.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

theorem scale (x : Mix I) (f : I → ℝ) (a : ℝ) :
    x.avg (fun i => a * f i) = a * x.avg f := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem affine (x : Mix I) (f : I → ℝ) (a c : ℝ) :
    x.avg (fun i => a * f i + c) = a * x.avg f + c := by
  rw [add, scale, const]

theorem shift (x : Mix I) (f : I → ℝ) (c : ℝ) :
    x.avg (fun i => f i + c) = x.avg f + c := by
  rw [add, const]

theorem sub_const (x : Mix I) (f : I → ℝ) (c : ℝ) :
    x.avg (fun i => f i - c) = x.avg f - c := by
  rw [sub, const]

theorem comm [Fintype B] (x : Mix I) (y : Mix B) (f : I → B → ℝ) :
    x.avg (fun i => y.avg (f i)) = y.avg (fun j => x.avg (fun i => f i j)) := by
  unfold avg
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ring

end Mix

namespace Matrix
variable [Fintype A] [Fintype B]

def guarantee (U : A → B → ℝ) : Set ℝ :=
  {v | ∃ x : Mix A, ∀ j, v ≤ x.avg (fun i => U i j)}

def val (U : A → B → ℝ) := sSup (guarantee U)

variable [Nonempty A] [Nonempty B]

theorem attainable (U : A → B → ℝ) : (guarantee U).Nonempty := by
  let i := Classical.arbitrary A
  refine ⟨-topVal (fun j => -U i j), Mix.pure i, fun j => ?_⟩
  rw [Mix.avg_pure]
  linarith [le_topVal (fun j => -U i j) j]

omit [Fintype B] in
theorem bounded (U : A → B → ℝ) : BddAbove (guarantee U) := by
  let j := Classical.arbitrary B
  refine ⟨topVal (fun i => U i j), ?_⟩
  rintro v ⟨x,h⟩
  exact (h j).trans (x.upper (fun i => le_topVal (fun a => U a j) i))

omit [Fintype B] in
theorem lower {U : A → B → ℝ} {v : ℝ} (x : Mix A)
    (h : ∀ j, v ≤ x.avg (fun i => U i j)) : v ≤ val U :=
  le_csSup (bounded U) (show v ∈ guarantee U from ⟨x,h⟩)

theorem upper {U : A → B → ℝ} {v : ℝ} (y : Mix B)
    (h : ∀ i, y.avg (U i) ≤ v) : val U ≤ v := by
  apply csSup_le (attainable U)
  rintro t ⟨x,hx⟩
  have a := y.lower hx
  rw [← Mix.comm x y U] at a
  exact a.trans (x.upper h)

theorem mono {U V : A → B → ℝ} (h : ∀ i j, U i j ≤ V i j) : val U ≤ val V := by
  apply csSup_le (attainable U)
  rintro t ⟨x,hx⟩
  exact lower x fun j => (hx j).trans (x.mono fun i => h i j)

theorem affine (U : A → B → ℝ) {a : ℝ} (ha : 0 < a) (c : ℝ) :
    val (fun i j => a * U i j + c) = a * val U + c := by
  let V := fun i j => a * U i j + c
  apply le_antisymm
  · apply csSup_le (attainable V)
    rintro t ⟨x,hx⟩
    have h : (t-c)/a ≤ val U := by
      apply lower x
      intro j
      have ht := hx j
      dsimp [V] at ht
      rw [Mix.affine] at ht
      rw [div_le_iff₀ ha]
      linarith
    rw [div_le_iff₀ ha] at h
    linarith
  · have h : val U ≤ (val V-c)/a := by
      apply csSup_le (attainable U)
      rintro t ⟨x,hx⟩
      have ht : a*t + c ≤ val V := by
        apply lower x
        intro j
        dsimp [V]
        rw [Mix.affine]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hx j) ha.le) _
      rw [le_div_iff₀ ha]
      linarith
    rw [le_div_iff₀ ha] at h
    change _ ≤ val V
    linarith

theorem shift (U : A → B → ℝ) (c : ℝ) :
    val (fun i j => U i j + c) = val U + c := by
  simpa using affine U one_pos c

theorem le_add {U V : A → B → ℝ} {c : ℝ} (h : ∀ i j, U i j ≤ V i j + c) :
    val U ≤ val V + c := (mono h).trans_eq (shift V c)

theorem close {U V : A → B → ℝ} {c : ℝ} (h : ∀ i j, |U i j - V i j| ≤ c) :
    |val U - val V| ≤ c := by
  have a : val U ≤ val V + c := le_add (fun i j => by linarith [(abs_le.mp (h i j)).2])
  have b : val V ≤ val U + c := le_add (fun i j => by linarith [(abs_le.mp (h i j)).1])
  rw [abs_le]
  constructor <;> linarith

end Matrix

/-- Monotonicity and nonexpansion expressed as a single inequality. -/
def Stable (S : (I → ℝ) → (I → ℝ)) : Prop :=
  ∀ x y c, 0 ≤ c → (∀ i, x i ≤ y i + c) → ∀ i, S x i ≤ S y i + c

theorem sandwich [Fintype I] [Nonempty I] {S : (I → ℝ) → I → ℝ}
    (stable : Stable S) {v l u : I → ℝ} (fix : ∀ i, S v i = v i)
    (lo : ∀ i, l i < S l i) (hi : ∀ i, S u i < u i) :
    ∀ i, l i ≤ v i ∧ v i ≤ u i := by
  have aux (x y : I → ℝ) (h : ∀ i, x i - y i < S x i - S y i) : ∀ i, x i ≤ y i := by
    obtain ⟨i,hi⟩ := topVal_at (fun j => x j - y j)
    let c := topVal (fun j => x j - y j)
    have ub : ∀ j, x j ≤ y j + c := fun j => by
      have e : x j - y j ≤ c := le_topVal (fun j => x j - y j) j
      linarith
    intro j
    by_contra! hh
    have hc : 0 ≤ c := by linarith [ub j]
    change x i - y i = c at hi
    linarith [h i,stable x y c hc ub i]
  intro i
  exact ⟨aux l v (fun j => by linarith [lo j,fix j]) i,
    aux v u (fun j => by linarith [hi j,fix j]) i⟩

structure Game (I A B : Type*) [Fintype I] where
  next : I → A → B → Mix I
  reward : I → A → B → ℝ
  range : ∀ i a b, 0 ≤ reward i a b ∧ reward i a b ≤ 1

namespace Game
variable [Fintype I] [Fintype A] [Fintype B]

def op (G : Game I A B) (lam : ℝ) (z : I → ℝ) (i : I) :=
  Matrix.val (fun a b => (1-lam) * (G.next i a b).avg z + lam * G.reward i a b)

end Game
end PriceGames
