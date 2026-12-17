import PriceGames.Main.Discounting.Tight
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Use the normal equations of all tight constraints. This avoids selecting
a square submatrix. Its determinant and the signed slacks after Cramer's
rule are the only polynomials whose signs must be preserved.
-/
noncomputable section
namespace PriceGames.Patience
open Finset

variable {V C : Type*} [Fintype V]

def normal (S : Finset C) (A : C → V → ℝ) (b : C → ℝ) (i : V) :=
  ∑ j ∈ S, A j i * b j

def gram (S : Finset C) (A : C → V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i l => ∑ j ∈ S, A j i * A j l

theorem normal_eq (S : Finset C) (A : C → V → ℝ) (x : V → ℝ) :
    (gram S A).mulVec x = normal S A (fun j => dot (A j) x) := by
  funext i
  simp only [gram, Matrix.mulVec,dotProduct,Matrix.of_apply,normal,dot,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem gram_kernel {S : Finset C} {A : C → V → ℝ} {x : V → ℝ}
    (h : (gram S A).mulVec x = 0) : ∀ j ∈ S, dot (A j) x = 0 := by
  rw [normal_eq] at h
  have he : (∑ j ∈ S, dot (A j) x * dot (A j) x) = 0 := by
    have hz : (∑ i, normal S A (fun j => dot (A j) x) i * x i) = 0 := by simp [h]
    simp only [normal,sum_mul] at hz
    rw [sum_comm] at hz
    refine Eq.trans ?_ hz
    apply sum_congr rfl
    intro j _
    conv_lhs => lhs; unfold dot
    rw [sum_mul]
    exact sum_congr rfl (fun i _ => by ring)
  intro j hj
  exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_self_nonneg (dot (A i) x))).mp he j hj)

variable [DecidableEq V]

theorem det_ne_zero {R : Matrix V V ℝ} (h : ∀ d, R.mulVec d = 0 → d = 0) :
    R.det ≠ 0 := by
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro x y he
  apply sub_eq_zero.mp
  apply h
  rw [Matrix.mulVec_sub,he,sub_self]

def det (S : Finset C) (A : C → V → ℝ) := (gram S A).det
def num (S : Finset C) (A : C → V → ℝ) (b : C → ℝ) :=
  (gram S A).cramer (normal S A b)

def slack (S : Finset C) (A : C → V → ℝ) (b : C → ℝ) (j : C) :=
  det S A * (dot (A j) (num S A b) - b j * det S A)

def candidate (S : Finset C) (A : C → V → ℝ) (b : C → ℝ) (i : V) :=
  num S A b i / det S A

theorem slack_exact (S : Finset C) (A : C → V → ℝ) (b : C → ℝ)
    (hd : det S A ≠ 0) (j : C) :
    slack S A b j = (dot (A j) (candidate S A b) - b j) * (det S A)^2 := by
  unfold slack dot candidate
  rw [show (∑ i, A j i * (num S A b i / det S A)) =
      (∑ i, A j i * num S A b i) / det S A by simp only [div_eq_mul_inv,sum_mul,mul_assoc]]
  field_simp
  ring

theorem valid_slacks {S : Finset C} {A : C → V → ℝ} {b : C → ℝ}
    (hd : det S A ≠ 0) (hs : ∀ j, 0 ≤ slack S A b j) :
    Feasible A b (candidate S A b) := by
  intro j
  have h := hs j
  rw [slack_exact _ _ _ hd,mul_nonneg_iff_of_pos_right (sq_pos_of_ne_zero hd),sub_nonneg] at h
  exact h

theorem witness [Fintype C] {A : C → V → ℝ} {b : C → ℝ}
    (ha : TrivialKernel A) (h : ∃ x, Feasible A b x) :
    ∃ S, det S A ≠ 0 ∧ ∀ j, 0 ≤ slack S A b j := by
  obtain ⟨x,hx,hr⟩ := rigid ha h
  let S := univ.filter (fun j => dot (A j) x = b j)
  have hd : det S A ≠ 0 := by
    apply det_ne_zero
    intro d he
    exact hr d fun j hj => gram_kernel he j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  have hg : (gram S A).mulVec x = normal S A b := by
    rw [normal_eq]
    funext i
    exact sum_congr rfl (fun j hj => by simp only [(mem_filter.mp hj).2])
  have he : num S A b = det S A • x := by
    have hii : Function.Injective (gram S A).mulVec := by
      rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
      exact hd
    apply hii
    rw [num,Matrix.mulVec_cramer,Matrix.mulVec_smul,hg]
    rfl
  have hv : candidate S A b = x := by
    funext i
    rw [candidate,he,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hd]
  refine ⟨S,hd,fun j => ?_⟩
  rw [slack_exact _ _ _ hd,hv]
  exact mul_nonneg (sub_nonneg.mpr (hx j)) (sq_nonneg _)

end PriceGames.Patience
