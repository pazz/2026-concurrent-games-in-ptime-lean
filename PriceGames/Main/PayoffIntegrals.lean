import PriceGames.Foundations.Paths
import PriceGames.Main.Discounting.Shapley

/-! The three payoffs of Theorem 1.1, integrated on infinite plays.
At stage t the sampled prefix has t moves and the next move is ω t. -/
noncomputable section
namespace PriceGames.Plays
open Play MeasureTheory Filter
open scoped Topology

section DiscountAndHitting
variable {I A B : Type}

theorem length (i : I) (n : ℕ) (ω : ℕ → Move I A B) :
    (sample i n ω).len = n := by
  induction n with
  | zero => rfl
  | succ t ih => rw [sample_succ,Hist.len,ih]

def rewards (g : Signal I A B) (i : I) (ω : ℕ → Move I A B) (t : ℕ) :=
  g (sample i t ω) (ω t)

theorem total_eq (g : Signal I A B) (i : I) (ω : ℕ → Move I A B) (n : ℕ) :
    total g (sample i n ω) = ∑ t ∈ Finset.range n, rewards g i ω t := by
  induction n with
  | zero => simp [sample,hist,total]
  | succ t ih => rw [sample_succ,total,ih,Finset.sum_range_succ]; rfl

def weighted (g : Signal I A B) (d : ℝ) : Signal I A B :=
  fun h a => (1-d)^h.len * (d * g h a)

theorem unit_sum {g : Signal I A B} (hg : UnitPay g) {d : ℝ} (hd : 0 < d)
    (hu : d ≤ 1) (h : Hist I A B) :
    0 ≤ total (weighted g d) h ∧ total (weighted g d) h ≤ 1 - (1-d)^h.len := by
  induction h with
  | root => simp [total,Hist.len]
  | snoc h z ih =>
    have zero := pow_nonneg (sub_nonneg.mpr hu) h.len
    simp only [total,weighted,Hist.len,pow_succ]
    refine ⟨add_nonneg ih.1 (mul_nonneg zero (mul_nonneg hd.le (hg _ _).1)),?_⟩
    have e := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd.le (hg h z).2) zero
    linarith [ih.2]

def discountedSum (g : Signal I A B) (d : ℝ) (i : I) (ω : ℕ → Move I A B) :=
  ∑' t, (1-d)^t * (d * rewards g i ω t)

theorem discount_limit {g : Signal I A B} (hg : UnitPay g) {d : ℝ} (hd : 0 < d)
    (hu : d ≤ 1) (i : I) (ω : ℕ → Move I A B) :
    Tendsto (fun n => total (weighted g d) (sample i n ω)) atTop (𝓝 (discountedSum g d i ω)) := by
  have h : Summable (fun t => (1-d)^t * (d * rewards g i ω t)) := by
    refine Summable.of_nonneg_of_le ?_ ?_
      ((summable_geometric_of_lt_one (sub_nonneg.mpr hu) (sub_lt_self (1:ℝ) hd)).mul_right d)
    · exact fun t => mul_nonneg (pow_nonneg (sub_nonneg.mpr hu) _) (mul_nonneg hd.le (hg _ _).1)
    · exact fun t => mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd.le (hg _ _).2)
        (pow_nonneg (sub_nonneg.mpr hu) _)
  simp only [total_eq,rewards,weighted,length]
  exact h.hasSum.tendsto_sum_nat

variable [Fintype I]
  (G : Game I A B) (p : Policy I A B) (i : I)

theorem partial_discount (d : ℝ) (n : ℕ) :
    (law p i n).avg (total (weighted (gain G) d)) =
      ∑ t ∈ Finset.range n, Shapley.stage G p i d t := by
  induction n with
  | zero => simp [initial,total]
  | succ t ih =>
    rw [total_succ,ih,Finset.sum_range_succ]
    congr 1
    unfold Shapley.stage
    calc
      _ = (law p i t).avg (fun h => (1-d)^t * (d * (p h).avg (gain G h))) := by
        apply at_len p i t
        intro h hh
        change (p h).avg (fun a => (1-d)^h.len * (d * gain G h a)) = _
        rw [hh,Expect.scale,Expect.scale]
      _ = _ := by rw [Expect.scale,Expect.scale]

variable [Fintype A] [Fintype B]
  [DecidableEq I] [DecidableEq A] [DecidableEq B]
  [MeasurableSpace I] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass I] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [Nonempty A] [Nonempty B]

theorem discounted {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    HasExpectation (paths p i) (discountedSum (gain G) d i) (Shapley.expected G p i d) := by
  have b (h : Hist I A B) : ‖total (weighted (gain G) d) h‖ ≤ 1 := by
    obtain ⟨lo,hi⟩ := unit_sum (gain_unit G) hd hu h
    rw [Real.norm_eq_abs,abs_of_nonneg lo]
    exact hi.trans (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hu) _))
  refine of_limit (fun n => obs_meas i n (total (weighted (gain G) d)))
    (fun _ _ => b _) (discount_limit (gain_unit G) hd hu i) ?_
  have hl := bounded_limit p i (fun _ => total (weighted (gain G) d))
    _ 1 (fun _ => b) (discount_limit (gain_unit G) hd hu i)
  simp only [partial_discount] at hl
  exact tendsto_nhds_unique (Shapley.converges G p i hd hu).tendsto_sum_nat hl

def hit (G : Arena I A B) := {ω : ℕ → Move I A B | ∃ n, G.seen (sample i n ω) = true}

theorem hitting (G : Arena I A B) (σ : Play.Max I A B) (τ : Play.Min I A B) :
    G.probability σ τ i = (paths (play G.raw σ τ) i).real (hit i G) := by
  let q := play G.raw σ τ
  have b (h) : ‖G.indicator h‖ ≤ 1 := by
    unfold Arena.indicator
    split <;> simp
  have hm : MeasurableSet (hit i G) := by
    have eq : hit i G = ⋃ n : ℕ, {ω | G.indicator (sample i n ω) = 1} := by
      ext ω
      simp [hit,Arena.indicator]
    rw [eq]
    exact MeasurableSet.iUnion fun n => (obs_meas i n G.indicator) (measurableSet_singleton (1:ℝ))
  have hl (ω) : Tendsto (fun n => G.indicator (sample i n ω)) atTop
      (𝓝 ((hit i G).indicator (fun _ => (1:ℝ)) ω)) := by
    by_cases hw : ω ∈ hit i G
    · rw [Set.indicator_of_mem hw]
      obtain ⟨m,he⟩ := hw
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop m] with n hn
      have e : G.seen (sample i n ω) = true := by
        induction n,hn using Nat.le_induction with
        | base => exact he
        | succ n _ ih =>
          change G.seen ((sample i n ω).snoc (ω n)) = true
          simp [Arena.seen,ih]
      simp [Arena.indicator,e]
    · simp only [Set.indicator, if_neg hw]
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall fun n => by
        have hn : G.seen (sample i n ω) ≠ true := fun e => hw ⟨n,e⟩
        simp [Arena.indicator,hn]
  have he := bounded_limit q i (fun _ => G.indicator) _ 1 (fun _ => b) hl
  have step_le (h) (a : Move I A B) : G.indicator h ≤ G.indicator (h.snoc a) := by
    cases e : G.seen h <;> simp [Arena.indicator,Arena.seen,e]
    split <;> simp
  have mono : Monotone (fun n => (law q i n).avg G.indicator) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Play.next]
    exact (law q i n).mono fun h => (q h).lower (step_le h)
  have hb : BddAbove (Set.range (fun n => (law q i n).avg G.indicator)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (law q i n).upper fun h => (le_abs_self _).trans (b h)
  rw [integral_indicator hm,setIntegral_const] at he
  simpa only [smul_eq_mul,mul_one] using tendsto_nhds_unique (tendsto_atTop_ciSup mono hb) he

end DiscountAndHitting

/-! The finite minimum runs from stage m+1 through the current
horizon. First increase the horizon, then increase m. -/
section Averages
variable {I A B : Type} {g : Signal I A B}

private theorem previous (m : ℕ) (h : Hist I A B) (a : Move I A B) :
    minimum g m (h.snoc a) ≤ minimum g m h := by
  rw [minimum]
  split
  · exact min_le_left _ _
  · rename_i hlt
    cases h with
    | root => exact le_rfl
    | snoc h x =>
      rw [minimum,if_neg (by simp only [Hist.len] at hlt; omega)]

private theorem later (hg : UnitPay g) (h : Hist I A B) :
    Monotone (fun m => minimum g m h) := by
  intro m l ml
  induction h with
  | root => exact le_rfl
  | snoc h a ih =>
    by_cases hl : l ≤ h.len
    · simp only [minimum,if_pos hl,if_pos (ml.trans hl)]
      exact min_le_min ih le_rfl
    · exact (hg.minimum m _).2.trans_eq (by simp only [minimum,if_neg hl])

def infimum (g : Signal I A B) (i : I) (ω : ℕ → Move I A B) (m : ℕ) :=
  ⨅ n, minimum g m (sample i n ω)

private theorem min_limit (hg : UnitPay g) (i : I) (m : ℕ) (ω : ℕ → Move I A B) :
    Tendsto (fun n => minimum g m (sample i n ω)) atTop (𝓝 (infimum g i ω m)) := by
  apply tendsto_atTop_ciInf
  · exact antitone_nat_of_succ_le (fun n => previous m (sample i n ω) (ω n))
  · exact ⟨0,by rintro _ ⟨n,rfl⟩; exact (hg.minimum m _).1⟩

def meanPayoff (g : Signal I A B) (i : I) (ω : ℕ → Move I A B) :=
  liminf (fun n : ℕ => (∑ t ∈ Finset.range n, rewards g i ω t) / (n:ℝ)) atTop

theorem infimum_limit (hg : UnitPay g) (i : I) (ω : ℕ → Move I A B) :
    Tendsto (infimum g i ω) atTop (𝓝 (meanPayoff g i ω)) := by
  let f := fun n => average g (sample i n ω)
  have h₀ : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun n => (hg.avg _).1)⟩
  have h₁ : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (hg.avg _).2)
  have low (m) : BddBelow (Set.range (fun n => minimum g m (sample i n ω))) :=
    ⟨0,by rintro _ ⟨n,rfl⟩; exact (hg.minimum m _).1⟩
  have high : BddAbove (Set.range (infimum g i ω)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨m,rfl⟩
    exact (ciInf_le (low m) 0).trans (hg.minimum m _).2
  have mono : Monotone (infimum g i ω) := by
    intro m l ml
    exact le_ciInf fun n => (ciInf_le (low m) n).trans (later hg _ ml)
  have eq : meanPayoff g i ω = liminf f atTop := by
    simp only [meanPayoff,f,Play.average,total_eq,length]
  rw [eq]
  have target : liminf f atTop = ⨆ m, infimum g i ω m := by
    apply le_antisymm
    · apply liminf_le_of_le h₀
      intro b hb
      obtain ⟨m,hm⟩ := eventually_atTop.1 hb
      have one : b ≤ 1 := (hm m le_rfl).trans (hg.avg _).2
      refine le_trans ?_ (le_ciSup high m)
      apply le_ciInf
      intro n
      induction n with
      | zero => exact one
      | succ n ih =>
        rw [sample_succ,minimum,length]
        split
        · rename_i hn
          exact le_min ih (hm (n+1) (by omega))
        · exact one
    · refine ciSup_le fun m => le_liminf_of_le h₁.isCoboundedUnder_ge ?_
      filter_upwards [eventually_gt_atTop m] with n hn
      exact (ciInf_le (low m) n).trans (min_le_avg g (by rw [length]; exact hn))
  rw [target]
  exact tendsto_atTop_ciSup mono high

private theorem expected_min (hg : UnitPay g) (p : Policy I A B) (i : I) (m : ℕ) :
    Tendsto (fun n => (law p i n).avg (minimum g m)) atTop (𝓝 (tail p g i m)) := by
  apply tendsto_atTop_ciInf
  · apply antitone_nat_of_succ_le
    intro n
    rw [Play.next]
    exact (law p i n).mono fun h => (p h).upper (previous m h)
  · exact ⟨0,by rintro _ ⟨n,rfl⟩; exact (law p i n).lower fun h => (hg.minimum m h).1⟩

private theorem expected_tail (hg : UnitPay g) (p : Policy I A B) (i : I) :
    Tendsto (tail p g i) atTop (𝓝 (Play.lower p g i)) := by
  apply tendsto_atTop_ciSup
  · intro m l ml
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact (tail_le hg p i m n).trans ((law p i n).mono fun h => later hg h ml)
  · exact ⟨_,by rintro _ ⟨m,rfl⟩; exact tail_best hg p i m⟩

end Averages

variable {I A B : Type}
  [Fintype I] [Fintype A] [Fintype B]
  [DecidableEq I] [DecidableEq A] [DecidableEq B]
  [MeasurableSpace I] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass I] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [Nonempty A] [Nonempty B]
  (p : Policy I A B) (i : I)

/-- Expected liminf of path averages, with both limits inside the integral. -/
theorem mean {g : Signal I A B} (hg : UnitPay g) :
    HasExpectation (paths p i) (meanPayoff g i) (Play.lower p g i) := by
  have h := two_limits p i (fun m _ => minimum g m) (fun m ω => infimum g i ω m)
    (meanPayoff g i) 1 (fun m _ h => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hg.minimum m h).1]
      exact (hg.minimum m h).2) (min_limit hg i) (infimum_limit hg i)
  simpa only [fun m => (expected_min hg p i m).limUnder_eq,(expected_tail hg p i).limUnder_eq] using h

end PriceGames.Plays
