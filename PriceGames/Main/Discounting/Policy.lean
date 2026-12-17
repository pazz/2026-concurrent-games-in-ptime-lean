import PriceGames.Main.Discounting.Gram
import PriceGames.Foundations.Separation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue

/-!
Cramer's rule for a stationary pair with state-dependent stopping.
Appendix A uses a constant vector and Appendix C uses the general form. Positivity follows from comparison
at the largest difference and continuity of the determinant. There is no
need to form the inverse transition matrix.
-/
noncomputable section
namespace PriceGames.Patience
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ} {z : I → ℝ}

def system (N : ℕ) (P : I → Mix I) (z : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun i j => (if i = j then (N:ℝ) else 0) - (1-z i)*(N*(P i).prob j)

def income (N : ℕ) (r : I → ℝ) (z : I → ℝ) (i : I) := z i*(N*r i)

theorem system_eq (N : ℕ) (P : I → Mix I) (z : I → ℝ) (v : I → ℝ) (i : I) :
    (system N P z).mulVec v i = N*(v i - (1-z i)*(P i).avg v) := by
  simp only [system, Matrix.mulVec, Matrix.of_apply,dotProduct,sub_mul,ite_mul,zero_mul,
    sum_sub_distrib,Fintype.sum_ite_eq,Mix.avg]
  simp only [mul_sub,mul_sum,mul_assoc,one_mul,mul_left_comm (N:ℝ) (z i)]

variable [Nonempty I]

theorem comparison (hN : 0 < N) (P : I → Mix I) (hz : ∀ i, 0 < z i) (hu : ∀ i, z i ≤ 1)
    {u v : I → ℝ} (h : ∀ i, (system N P z).mulVec u i ≤ (system N P z).mulVec v i) :
    ∀ i, u i ≤ v i := by
  obtain ⟨l,he⟩ := topVal_at fun i => u i-v i
  have hm (i) : u i-v i ≤ u l-v l := he ▸ le_topVal (fun i => u i-v i) i
  have h1 := (P l).upper hm
  rw [Mix.sub] at h1
  have h2 := h l
  rw [system_eq,system_eq] at h2
  have h3 := le_of_mul_le_mul_left h2 (Nat.cast_pos.mpr hN)
  intro i
  by_contra! hi
  have hp : 0 < u l-v l := lt_of_lt_of_le (sub_pos.mpr hi) (hm i)
  linarith only [h3,mul_pos (hz l) hp,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr (hu l))]

theorem positive_det (hN : 0 < N) (P : I → Mix I) (hz : ∀ i, 0 < z i) (hu : ∀ i, z i ≤ 1) :
    0 < (system N P z).det := by
  let path (t : ℝ) (i : I) := z i + t*(1-z i)
  let f := fun t => (system N P (path t)).det
  have hc : Continuous f := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [system,Matrix.of_apply,path]
    exact continuous_const.sub ((continuous_const.sub
      (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const)
  have he : system N P (path 1) = (N:ℝ) • (1 : Matrix I I ℝ) := by
    ext i j
    simp [system,Matrix.one_apply,path]
  have hp : 0 < f 1 := by unfold f; rw [he,Matrix.det_smul,Matrix.det_one]; positivity
  by_contra! hn
  have hz' : f 0 ≤ 0 := by simpa [f,path] using hn
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨hz',hp.le⟩)
  have h0 (i) : 0 < path t i :=
    add_pos_of_pos_of_nonneg (hz i) (mul_nonneg ht.1 (sub_nonneg.mpr (hu i)))
  have h1 (i) : path t i ≤ 1 := by
    unfold path
    linarith only [mul_le_of_le_one_left (sub_nonneg.mpr (hu i)) ht.2]
  apply (det_ne_zero (R:=system N P (path t)) _) ht'
  intro d hd
  have ha : (system N P (path t)).mulVec d = (system N P (path t)).mulVec 0 :=
    hd.trans (Matrix.mulVec_zero _).symm
  have h (u v) (e : (system N P (path t)).mulVec u = (system N P (path t)).mulVec v) :=
    comparison hN P h0 h1 (fun i => (congrFun e i).le)
  exact le_antisymm (h _ _ ha) (h _ _ ha.symm)

def score (N : ℕ) (P : I → Mix I) (r : I → ℝ) (k : I) (q : ℝ) (z : I → ℝ) :=
  let R := system N P z
  R.cramer (income N r z) k - q*R.det

theorem score_pos (hN : 0 < N) (P : I → Mix I) (r : I → ℝ) (hz : ∀ i, 0 < z i) (hu : ∀ i, z i ≤ 1)
    {v : I → ℝ} (h : ∀ i, v i ≤ (1-z i)*(P i).avg v + z i*r i)
    {k : I} {q : ℝ} (hk : q < v k) : 0 < score N P r k q z := by
  let R := system N P z
  let b := income N r z
  have hd := positive_det hN P hz hu
  have he : ∀ i, R.mulVec (R.det • v) i ≤ R.mulVec (R.cramer b) i := by
    intro i
    rw [Matrix.mulVec_cramer,Matrix.mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ hd.le
    rw [system_eq]
    dsimp [b,income]
    linarith only [mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg (α:=ℝ) N)]
  have hb := comparison hN P hz hu he k
  apply sub_pos.mpr
  rw [mul_comm]
  exact (mul_lt_mul_of_pos_left hk hd).trans_le hb

theorem score_neg (hN : 0 < N) (P : I → Mix I) (r : I → ℝ) (hz : ∀ i, 0 < z i) (hu : ∀ i, z i ≤ 1)
    {v : I → ℝ} (h : ∀ i, (1-z i)*(P i).avg v + z i*r i ≤ v i)
    {k : I} {q : ℝ} (hk : v k < q) : score N P r k q z < 0 := by
  let R := system N P z
  let b := income N r z
  have hd := positive_det hN P hz hu
  have he : ∀ i, R.mulVec (R.cramer b) i ≤ R.mulVec (R.det • v) i := by
    intro i
    rw [Matrix.mulVec_cramer,Matrix.mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ hd.le
    rw [system_eq]
    dsimp [b,income]
    linarith only [mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg (α:=ℝ) N)]
  have hb := comparison hN P hz hu he k
  apply sub_neg.mpr
  rw [mul_comm]
  exact lt_of_le_of_lt hb (mul_lt_mul_of_pos_left hk hd)

end PriceGames.Patience
