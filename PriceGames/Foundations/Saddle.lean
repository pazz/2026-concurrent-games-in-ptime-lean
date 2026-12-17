import PriceGames.Foundations.Separation
import PriceGames.Markets.Compact

/-! Existence of optimal mixtures for both players. In particular the
discounted fixed point can be certified by local stationary mixtures. -/
noncomputable section
namespace PriceGames.Matrix
open Finset
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

theorem best (U : A → B → ℝ) :
    ∃ x : Mix A, ∀ y : Mix A,
      topVal (fun j => x.avg (fun i => U i j)) ≤ topVal (fun j => y.avg (fun i => U i j)) := by
  let X := Set.Icc (fun _ : A => (0:ℝ)) (fun _ => 1) ∩ {x | ∑ i, x i = 1}
  let f := fun x : A → ℝ => topVal (fun j => ∑ i, x i * U i j)
  have hc : IsCompact X :=
    isCompact_Icc.inter_right (isClosed_eq
      (continuous_finset_sum _ (fun i _ => continuous_apply i)) continuous_const)
  have hm (z : Mix A) : z.prob ∈ X := by
    refine ⟨⟨z.pos,?_⟩,z.mass⟩
    intro i
    exact (single_le_sum (fun a _ => z.pos a) (mem_univ i)).trans_eq z.mass
  have hf : Continuous f := Market.continuous_topVal _ (fun _ =>
    continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const)
  obtain ⟨x,hx,ho⟩ := hc.exists_isMinOn ⟨_,hm (Mix.pure (Classical.arbitrary A))⟩ hf.continuousOn
  exact ⟨⟨x,hx.1.1,hx.2⟩,fun z => isMinOn_iff.mp ho _ (hm z)⟩

theorem optimal_row (U : A → B → ℝ) :
    ∃ x : Mix A, ∀ j, val U ≤ x.avg (fun i => U i j) := by
  obtain ⟨x,hx⟩ := best (fun i j => -U i j)
  refine ⟨x,fun j => csSup_le (attainable U) ?_⟩
  rintro v ⟨y,hy⟩
  have he (a : Mix A) (k : B) :
      a.avg (fun i => -U i k) = -a.avg (fun i => U i k) := by simp [Mix.avg,mul_neg]
  have h1 := (le_topVal (fun k => x.avg (fun i => -U i k)) j).trans (hx y)
  have h2 : topVal (fun k => y.avg (fun i => -U i k)) ≤ -v :=
    topVal_le fun k => (he y k).trans_le (neg_le_neg (hy k))
  rw [he] at h1
  exact neg_le_neg_iff.mp (h1.trans h2)

theorem below {U : A → B → ℝ} {v : ℝ} (h : val U < v) :
    ∃ y : Mix B, ∀ i, y.avg (U i) ≤ v := by
  have e : val (fun i j => U i j + -v) < 0 := by rw [shift]; linarith
  obtain ⟨y,hy,he⟩ := strict_column e
  have hp : 0 < ∑ j, y j := by
    rcases lt_or_eq_of_le (sum_nonneg (s:=univ) fun j _ => hy j) with hp|hz
    · exact hp
    · have hz' (j) := (sum_eq_zero_iff_of_nonneg (fun j _ => hy j)).mp hz.symm j (mem_univ _)
      have h' := he (Classical.arbitrary A)
      simp [hz'] at h'
  let z := ∑ j, y j
  have hz : z ≠ 0 := hp.ne'
  let w : Mix B := ⟨fun j => z⁻¹*y j, fun j => mul_nonneg (inv_pos.mpr hp).le (hy j),
    by rw [← mul_sum]; exact inv_mul_cancel₀ hz⟩
  refine ⟨w,fun i => ?_⟩
  have hh : w.avg (fun j => U i j + -v) ≤ 0 := by
    change (∑ j, z⁻¹*y j * _) ≤ _
    simp only [mul_assoc,← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hp).le (he i).le
  rw [Mix.shift] at hh
  linarith

theorem optimal_column (U : A → B → ℝ) :
    ∃ y : Mix B, ∀ i, y.avg (U i) ≤ val U := by
  obtain ⟨y,hy⟩ := best (fun j i => U i j)
  refine ⟨y,fun i => ?_⟩
  by_contra! hn
  obtain ⟨v,hv,hv'⟩ := exists_between hn
  obtain ⟨z,hz⟩ := below hv
  exact (not_le.mpr hv') (((le_topVal (fun l => y.avg (U l)) i).trans (hy z)).trans (topVal_le hz))

theorem saddle (U : A → B → ℝ) : ∃ (x : Mix A) (y : Mix B),
    (∀ j, val U ≤ x.avg (fun i => U i j)) ∧ ∀ i, y.avg (U i) ≤ val U := by
  obtain ⟨x,hx⟩ := optimal_row U
  obtain ⟨y,hy⟩ := optimal_column U
  exact ⟨x,y,hx,hy⟩

end PriceGames.Matrix
