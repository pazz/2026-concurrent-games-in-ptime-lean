import PriceGames.Foundations.Horizon
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The two strict alternatives needed for a finite zero-sum matrix.
A closest-point proof avoids importing a minimax or LP-duality theorem. -/
noncomputable section
namespace PriceGames.Matrix
open Finset
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem strict_row {U : A → B → ℝ} (hp : 0 < val U) :
    ∃ x : A → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ j, 0 < ∑ i, x i * U i j := by
  obtain ⟨v,⟨x,hx⟩,hv⟩ := exists_lt_of_lt_csSup (attainable U) hp
  exact ⟨x.prob,x.pos,fun j => hv.trans_le (hx j)⟩

def penalty (x : ℝ) := max 0 (-x)

theorem penalty_sq (a b : ℝ) : penalty (a+b)^2 ≤ (penalty a - b)^2 := by
  unfold penalty
  rcases le_total 0 (-(a+b)) with h|h
  · rw [max_eq_right h]
    apply pow_le_pow_left₀ h
    linarith only [le_max_right (0:ℝ) (-a)]
  · rw [max_eq_left h,zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

theorem quadratic {a b : ℝ} (hb : 0 ≤ b)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 2*t*a ≤ t^2*b) : a ≤ 0 := by
  by_contra! ha
  let t := min 1 (a / (b+1))
  have ht : 0 < t := by unfold t; positivity
  have hl : t*(b+1) ≤ a := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  have hh := h t ht (min_le_left _ _)
  nlinarith only [hh,mul_le_mul_of_nonneg_left hl ht.le,mul_pos ht ha,sq_nonneg t]

omit [Nonempty B] in
theorem nearest (U : A → B → ℝ) :
    ∃ x : Mix A, ∀ z : Mix A,
      (∑ j, penalty (x.avg fun i => U i j)^2) ≤ ∑ j, penalty (z.avg fun i => U i j)^2 := by
  let X := Set.Icc (fun _ : A => (0:ℝ)) (fun _ => 1) ∩ {x | ∑ i, x i = 1}
  let f := fun x : A → ℝ => ∑ j, penalty (∑ i, x i * U i j)^2
  have hc : IsCompact X :=
    isCompact_Icc.inter_right (isClosed_eq
      (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)
  have hm (z : Mix A) : z.prob ∈ X := by
    refine ⟨⟨z.pos,?_⟩,z.mass⟩
    intro i
    exact (single_le_sum (fun a _ => z.pos a) (mem_univ i)).trans_eq z.mass
  have hf : Continuous f := by
    apply continuous_finset_sum
    intro j _
    exact (continuous_const.max
      (continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)).neg).pow _
  obtain ⟨x,hx,ho⟩ := hc.exists_isMinOn ⟨_,hm (Mix.pure (Classical.arbitrary A))⟩ hf.continuousOn
  exact ⟨⟨x,hx.1.1,hx.2⟩,fun z => isMinOn_iff.mp ho _ (hm z)⟩

omit [Nonempty A] [Nonempty B] in
theorem toward (x : Mix A) (a : A) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) :
    ∃ z : Mix A, ∀ v, z.avg v = x.avg v + t*(v a - x.avg v) := by
  let e := Mix.pure a
  let z : Mix A :=
    ⟨fun i => (1-t)*x.prob i + t*e.prob i,
      fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (x.pos i))
        (mul_nonneg ht.le (e.pos i)),by
      rw [sum_add_distrib,← mul_sum,← mul_sum,x.mass,e.mass]
      ring⟩
  refine ⟨z, ?_⟩
  intro v
  have he : z.avg v = (1-t)*x.avg v + t*e.avg v := by
    unfold Mix.avg
    rw [mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    dsimp [z]
    ring
  rw [he,show e.avg v = v a by simp [e]]
  ring

theorem strict_column {U : A → B → ℝ} (hn : val U < 0) :
    ∃ y : B → ℝ, (∀ j, 0 ≤ y j) ∧ ∀ i, (∑ j, y j * U i j) < 0 := by
  obtain ⟨x,hx⟩ := nearest U
  let v := fun j => x.avg fun i => U i j
  let y := fun j => penalty (v j)
  have neg : ∃ j, v j < 0 := by
    by_contra! h
    exact (not_le.mpr hn) (lower x h)
  have hy : 0 < ∑ j, y j ^ 2 := by
    obtain ⟨j,hj⟩ := neg
    exact sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j,mem_univ _,sq_pos_of_pos (lt_of_lt_of_le (neg_pos.mpr hj) (le_max_right _ _))⟩
  refine ⟨y,fun _ => le_max_left _ _,?_⟩
  intro i
  let d := fun j => U i j - v j
  have he : (∑ j, y j * d j) ≤ 0 := by
    apply quadratic (b:=∑ j, d j ^ 2) (sum_nonneg (fun _ _ => sq_nonneg _))
    intro t ht hu
    obtain ⟨z,hz⟩ := toward x i ht hu
    have hg : (∑ j, y j^2) ≤
        ∑ j, (y j^2 - 2*t*(y j*d j) + t^2*(d j)^2) := by
      apply (hx z).trans
      apply sum_le_sum
      intro j _
      rw [hz]
      change penalty (v j + t * d j)^2 ≤ _
      exact (penalty_sq (v j) (t * d j)).trans_eq (by dsimp [y]; ring)
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at hg
    linarith
  have eq (j : B) : y j * d j = y j * U i j + y j^2 := by
    dsimp [d,y,penalty]
    rcases le_total 0 (-(v j)) with h|h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring
  simp only [eq,sum_add_distrib] at he
  linarith

end PriceGames.Matrix
