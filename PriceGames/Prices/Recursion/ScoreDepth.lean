import PriceGames.Prices.Schedule

/-! Doubling the weights of missed coordinates in the analysis gives
ten levels per bit of dimension. Only integer scores will be updated
in the search. -/
noncomputable section
namespace PriceGames.Scores
open Learn Learn.Claim Finset Real
open scoped Classical
variable {I E U : Type*} [Fintype U]

def factor (P : Prop) : ℝ := if P then 2 else 1

theorem double {μ : Mix U} {P : U → Prop} (h : mass μ P ≤ 19/60) :
    ∃ ν : Mix U, (∀ i, ν.prob i ≤ 2*μ.prob i) ∧
      ∀ i, 0 < μ.prob i → 0 < ν.prob i ∧
        log (μ.prob i) + log 2 * mark (P i) - log (79/60) ≤ log (ν.prob i) := by
  let z := μ.avg fun i => factor (P i)
  have hz : z = mass μ P + 1 := by
    unfold mass
    rw [← μ.const 1,← Mix.add]
    apply congrArg μ.avg
    funext i
    unfold factor mark
    split <;> norm_num
  have lo : 1 ≤ z := μ.lower fun i => by unfold factor; split <;> norm_num
  have hi : z ≤ 79/60 := by linarith
  have hpos : 0 < z := by linarith
  have hb (i : U) : 0 < factor (P i) ∧ factor (P i) ≤ 2 := by
    unfold factor; split <;> norm_num
  let ν : Mix U := ⟨fun i => z⁻¹*(μ.prob i * factor (P i)),
    fun i => mul_nonneg (inv_nonneg.mpr hpos.le) (mul_nonneg (μ.pos i) (hb i).1.le), by
      rw [← mul_sum]
      exact inv_mul_cancel₀ hpos.ne'⟩
  refine ⟨ν,?_,?_⟩
  · intro i
    change z⁻¹ * _ ≤ _
    rw [← div_eq_inv_mul,div_le_iff₀ hpos]
    linarith only [mul_le_mul_of_nonneg_left (hb i).2 (μ.pos i),
      mul_le_mul_of_nonneg_left lo (μ.pos i)]
  · intro i hp
    change 0 < z⁻¹ * _ ∧ _ ≤ log (z⁻¹ * _)
    have eq : log (factor (P i)) = log 2 * mark (P i) := by
      unfold factor mark; split <;> simp
    rw [log_mul (inv_pos.mpr hpos).ne' (mul_pos hp (hb i).1).ne',
      log_mul hp.ne' (hb i).1.ne',log_inv,eq]
    exact ⟨mul_pos (inv_pos.mpr hpos) (mul_pos hp (hb i).1),
      by linarith only [log_le_log hpos hi]⟩

structure Track (C : Claim U I) (D n : ℕ) (H : History I) (t : ℝ) (μ : Mix U) : Prop where
  nonneg : 0 ≤ t
  pos : ∀ i, 0 < μ.prob i
  score : ∀ i, -log (Fintype.card U) - ((D:ℝ)-n)*log (79/60) +
    log 2 * C.hits D n H t i ≤ log (μ.prob i)

theorem advance {C : Claim U I} {D n : ℕ} {H : History I}
    {p : I → ℝ} {t u : ℝ} {μ : Mix U} (h : Track C D (n+1) H t μ)
    (hn : n < D) (htu : t ≤ u) (htail : tail μ (C.gap p) u ≤ 19/60) :
    ∃ ν : Mix U, Track C D n (put H n p) u ν ∧ ∀ i, ν.prob i ≤ 2*μ.prob i := by
  obtain ⟨ν,dom,hv⟩ := double htail
  refine ⟨ν,⟨h.nonneg.trans htu,fun i => (hv i (h.pos i)).1,?_⟩,dom⟩
  intro i
  have hh := h.score i
  rw [Nat.cast_succ] at hh
  linarith only [hh,(hv i (h.pos i)).2,mul_le_mul_of_nonneg_left (C.hits_step hn H p htu i)
    (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem leaf_ok {C : Claim U I} {D : ℕ} {H : History I} {t : ℝ} {μ : Mix U}
    (h : Track C D 0 H t μ) (hD : 0 < D)
    (hd : 10 * log (Fintype.card U) < D * log 2) :
    C.Fits (vote fun j : Fin D => H j.val) t := by
  intro i
  by_contra! bad
  have hh : (D:ℝ)/2 ≤ C.hits D 0 H t i := by
    simpa only [hits,Nat.zero_le,true_and] using C.votes hD (fun j : Fin D => H j.val) bad
  have hm : μ.prob i ≤ 1 := by
    rw [← μ.mass]
    exact single_le_sum (fun j _ => μ.pos j) (mem_univ i)
  have he := log_le_log (h.pos i) hm
  rw [log_one] at he
  have hl := h.score i
  rw [Nat.cast_zero] at hl
  have hpow := log_le_log (by norm_num : (0:ℝ)<(79/60)^5)
    (by norm_num : (79/60:ℝ)^5 ≤ 2^2)
  rw [log_pow,log_pow] at hpow
  norm_num at hpow
  linarith only [he,hl,hd,mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg (α:=ℝ) D),
    mul_le_mul_of_nonneg_left hh (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

theorem beginTrack [Nonempty U] (C : Claim U I) (D : ℕ) (H : History I) :
    Track C D D H 0 (uniform U) := by
  refine ⟨le_rfl,by intro i; unfold uniform; dsimp; positivity,?_⟩
  intro i
  have h : C.hits D D H 0 i = 0 := by
    unfold hits
    apply sum_eq_zero
    exact fun j _ => mark_false fun h => (not_le.mpr j.isLt) h.1
  simp [h,uniform,one_div, log_inv]

end PriceGames.Scores
