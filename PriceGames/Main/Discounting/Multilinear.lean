import PriceGames.Main.Discounting.Policy
import Mathlib.Data.Fintype.Pi

/-! The determinant is affine in one row at a time. Independent mixing
at all states therefore gives a combination of pure stationary profiles. -/
noncomputable section
namespace PriceGames.Patience
open Finset
variable {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]

def combine (x : Mix A) (P : A → Mix I) : Mix I where
  prob j := x.avg (fun a => (P a).prob j)
  pos j := x.lower (fun a => (P a).pos j)
  mass := by
    simp only [Mix.avg]
    rw [sum_comm]
    simp [← mul_sum,Mix.mass]

omit [DecidableEq I] in
theorem mixed_avg (x : Mix A) (P : A → Mix I) (v : I → ℝ) :
    (combine x P).avg v = x.avg (fun a => (P a).avg v) := by
  simp only [combine,Mix.avg,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

def weight (x : I → Mix A) (a : I → A) := ∏ i, (x i).prob (a i)

omit [DecidableEq I] in
theorem weight_nonneg (x : I → Mix A) (a : I → A) : 0 ≤ weight x a :=
  prod_nonneg fun i _ => (x i).pos _

theorem by_rows (R : Matrix I I ℝ) :
    R.det = ∑ σ : Equiv.Perm I, ((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ i, R i (σ i) := by
  conv_lhs => rw [← Matrix.det_transpose,Matrix.det_apply']
  rfl

theorem average_det (x : I → Mix A) (f : I → A → I → ℝ)
    (R : Matrix I I ℝ) (S : (I → A) → Matrix I I ℝ)
    (hr : ∀ i j, R i j = (x i).avg fun a => f i a j)
    (hs : ∀ a i j, S a i j = f i (a i) j) :
    R.det = ∑ a, weight x a * (S a).det := by
  simp only [by_rows,hr,hs,Mix.avg,mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun a σ =>
    weight x a * (((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ i, f i (a i) (σ i)))]
  apply sum_congr rfl
  intro σ _
  rw [Fintype.prod_sum (fun i a => (x i).prob a * f i a (σ i)),mul_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib]
  exact mul_left_comm _ _ _

def mixed (x : I → Mix A) (P : I → A → Mix I) := fun i => combine (x i) (P i)
def reward (x : I → Mix A) (r : I → A → ℝ) := fun i => (x i).avg (r i)

def pick {V : Type*} (f : I → A → V) (a : I → A) := fun i => f i (a i)

theorem score_mixed (N : ℕ) (x : I → Mix A) (P : I → A → Mix I) (r : I → A → ℝ)
    (k : I) (q : ℝ) (z : I → ℝ) :
    score N (mixed x P) (reward x r) k q z =
      ∑ a, weight x a * score N (pick P a) (pick r a) k q z := by
  let f := fun i a j => (if i = j then (N:ℝ) else 0) - (1-z i)*(N*(P i a).prob j)
  have hr (i j) : system N (mixed x P) z i j = (x i).avg fun a => f i a j := by
    simp only [system,Matrix.of_apply,mixed,combine,f,Mix.sub,Mix.const,Mix.scale]
  let R := system N (mixed x P) z
  let S := fun a => system N (pick P a) z
  have h1 := average_det x f R S hr (fun _ _ _ => rfl)
  let g := fun i a j => if j = k then z i*(N*r i a) else f i a j
  let R' := R.updateCol k (income N (reward x r) z)
  let S' := fun a => (S a).updateCol k (income N (pick r a) z)
  have h2 : R'.det = ∑ a, weight x a * (S' a).det := by
    apply average_det x g
    · intro i j
      by_cases he : j = k
      · simp only [R',Matrix.updateCol_apply,he,if_true,income,reward,g,Mix.scale]
      · simp only [R',Matrix.updateCol_apply,he,if_false,g]
        exact hr i j
    · intro a i j
      simp only [S',Matrix.updateCol_apply,g]
      rfl
  simp only [score,Matrix.cramer_apply,mul_sub,sum_sub_distrib]
  change R'.det - q*R.det = (∑ a, weight x a * (S' a).det) -
    (∑ a, weight x a * (q*(S a).det))
  rw [h1,h2,mul_sum]
  exact congrArg (_ - ·) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

end PriceGames.Patience
