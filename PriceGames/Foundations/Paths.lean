import PriceGames.Foundations.Tree
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Infinite plays for finite history-dependent policies.
Reconstruct a probability mass function from the finite expectation
functional, then apply Ionescu–Tulcea. Kernel.traj reserves coordinate
zero for an initial condition. Drop it so that play t records the two
actions and successor at stage t, starting with t = 0. -/
open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal
noncomputable section
namespace PriceGames.Plays
open Play

section
variable {X : Type} [Fintype X] [DecidableEq X] (E : Expect X)

def wt (i : X) : ℝ := E.avg (fun j => if j = i then 1 else 0)

omit [Fintype X] in
theorem wt_pos (i : X) : 0 ≤ wt E i :=
  E.lower (fun j => by split <;> simp)

omit [Fintype X] in
theorem finite_sum (s : Finset X) (f : X → X → ℝ) :
    E.avg (fun j => ∑ i ∈ s, f i j) = ∑ i ∈ s, E.avg (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Expect.const]
  | @insert i s h ih => simp only [sum_insert h,Expect.add,ih]

theorem repr (f : X → ℝ) : E.avg f = ∑ i, wt E i * f i := by
  have eq := finite_sum E univ (fun i j => (if j = i then (1:ℝ) else 0) * f i)
  simp only [Expect.right] at eq
  simpa [wt,ite_mul] using eq

def pmf : PMF X :=
  PMF.ofFintype (fun i => ENNReal.ofReal (wt E i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => wt_pos E i)]
    have h := repr E (fun _ => 1)
    simp only [Expect.const,mul_one] at h
    rw [← h, ENNReal.ofReal_one])

theorem integral_pmf [MeasurableSpace X] [MeasurableSingletonClass X] (f : X → ℝ) :
    ∫ x, f x ∂(pmf E).toMeasure = E.avg f := by
  rw [PMF.integral_eq_sum,repr]
  simp [pmf,ENNReal.toReal_ofReal (wt_pos E _),smul_eq_mul]

end

variable {I A B : Type}
abbrev Prefix (X : Type) (t : ℕ) := ↥(Iic t) → X

def hist (i : I) : (t : ℕ) → Prefix (Move I A B) t → Hist I A B
  | 0,_ => .root i
  | t+1,u => .snoc (hist i t (fun j => u ⟨j.val,mem_Iic.mpr ((mem_Iic.mp j.property).trans t.le_succ)⟩))
    (u ⟨t+1,mem_Iic.mpr le_rfl⟩)

variable [Fintype I] [Fintype A] [Fintype B]
  [DecidableEq I] [DecidableEq A] [DecidableEq B]
  [MeasurableSpace I] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass I] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  (p : Policy I A B) (i : I)

def step (n : ℕ) : Kernel (Prefix (Move I A B) n) (Move I A B) where
  toFun u := (pmf (p (hist i n u))).toMeasure
  measurable' := measurable_of_countable _

instance step_prob (n : ℕ) : IsMarkovKernel (step p i n) :=
  ⟨fun u => by change IsProbabilityMeasure (pmf (p (hist i n u))).toMeasure; infer_instance⟩

def padded (z : Move I A B) : Measure (ℕ → Move I A B) :=
  Kernel.traj (X:=fun _ => Move I A B) (step p i) 0 (fun _ => z)

instance padded_prob (z : Move I A B) : IsProbabilityMeasure (padded p i z) := by
  unfold padded
  infer_instance

omit [Fintype I] [Fintype A] [Fintype B]
  [DecidableEq I] [DecidableEq A] [DecidableEq B]
  [MeasurableSingletonClass I] [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
theorem unpack (n : ℕ) (u : Prefix (Move I A B) n) (v : Move I A B) :
    hist i (n+1) (IicProdIoc (X:=fun _ => Move I A B) n (n+1)
      (u,MeasurableEquiv.piSingleton (X:=fun _ => Move I A B) n v)) =
      (hist i n u).snoc v := by
  rw [hist]
  congr 1
  · congr 1
    funext j
    simp [IicProdIoc,mem_Iic.mp j.property]
  · simp [IicProdIoc,MeasurableEquiv.piSingleton]

theorem partial_eq (z : Move I A B) (n : ℕ) (f : Hist I A B → ℝ) :
    (∫ u, f (hist i n u) ∂Kernel.partialTraj (X:=fun _ => Move I A B) (step p i) 0 n (fun _ => z)) =
      (law p i n).avg f := by
  induction n generalizing f with
  | zero =>
    rw [Kernel.partialTraj_self,Kernel.id_apply,integral_dirac]
    rfl
  | succ n ih =>
    haveI := Kernel.IsMarkovKernel.map (step p i n)
      (MeasurableEquiv.piSingleton (X:=fun _ => Move I A B) n).measurable
    rw [Kernel.partialTraj_succ_of_le (Nat.zero_le n),Kernel.map_apply _ (measurable_of_countable _),
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable,
      Kernel.integral_comp Integrable.of_finite, Play.next, ← ih]
    apply integral_congr_ae
    filter_upwards with u
    rw [Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable,
      Kernel.map_apply _ (measurable_of_countable _),
      integral_map (measurable_of_countable _).aemeasurable
        (measurable_of_countable _).aestronglyMeasurable]
    simp only [unpack]
    exact integral_pmf (p (hist i n u)) (fun x => f ((hist i n u).snoc x))

theorem padded_cylinder (z : Move I A B) (n : ℕ) (f : Hist I A B → ℝ) :
    (∫ ω, f (hist i n (frestrictLe (π:=fun _ => Move I A B) n ω)) ∂padded p i z) =
      (law p i n).avg f := by
  have t := integral_map (μ:=padded p i z) (measurable_frestrictLe n).aemeasurable
    (measurable_of_countable (fun u => f (hist i n u))).aestronglyMeasurable
  rw [← t,padded,Kernel.traj_map_frestrictLe_apply]
  exact partial_eq p i z n f

open Filter
open scoped Topology

def sample (n : ℕ) (ω : ℕ → Move I A B) :=
  hist i n (fun j => ω (j.val-1))

omit [Fintype I] [Fintype A] [Fintype B]
  [DecidableEq I] [DecidableEq A] [DecidableEq B]
  [MeasurableSpace I] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass I] [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
theorem sample_succ (n : ℕ) (ω : ℕ → Move I A B) :
    sample i (n+1) ω = (sample i n ω).snoc (ω n) := rfl

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
theorem obs_meas (n : ℕ) (f : Hist I A B → ℝ) :
    Measurable (fun ω => f (sample i n ω)) :=
  (measurable_of_countable (fun u => f (hist i n u))).comp
    (measurable_pi_lambda _ fun j => measurable_pi_apply (j.val-1))

def drop (ω : ℕ → Move I A B) := fun n => ω (n+1)

omit [Fintype I] [Fintype A] [Fintype B]
  [DecidableEq I] [DecidableEq A] [DecidableEq B]
  [MeasurableSpace I] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass I] [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
theorem sample_drop (n : ℕ) (ω : ℕ → Move I A B) :
    sample i n (drop ω) = hist i n (frestrictLe (π:=fun _ => Move I A B) n ω) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sample_succ,ih]; rfl

variable [Nonempty A] [Nonempty B]

def paths : Measure (ℕ → Move I A B) :=
  (padded p i (Classical.arbitrary A,Classical.arbitrary B,i)).map drop

instance paths_prob : IsProbabilityMeasure (paths p i) := by
  have hm : Measurable (drop (I:=I) (A:=A) (B:=B)) :=
    measurable_pi_lambda _ (fun t => measurable_pi_apply (t+1))
  unfold paths
  exact isProbabilityMeasure_map hm.aemeasurable

/-- Every finite-history observable has exactly its original expectation. -/
theorem cylinder (n : ℕ) (f : Hist I A B → ℝ) :
    (∫ ω, f (sample i n ω) ∂paths p i) = (law p i n).avg f := by
  have hm : Measurable (drop (I:=I) (A:=A) (B:=B)) :=
    measurable_pi_lambda _ (fun t => measurable_pi_apply (t+1))
  rw [paths,integral_map hm.aemeasurable (obs_meas i n f).aestronglyMeasurable]
  simp only [sample_drop,padded_cylinder]

/-- The value is an integral of an integrable, measurable path payoff. -/
structure HasExpectation {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ) (v : ℝ) : Prop where
  measurable : Measurable f
  integrable : Integrable f μ
  eq : v = ∫ ω, f ω ∂μ

theorem of_limit {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {C v : ℝ}
    (hm : ∀ n, Measurable (f n)) (hb : ∀ n ω, ‖f n ω‖ ≤ C)
    (hg : ∀ ω, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (eq : v = ∫ ω, g ω ∂μ) : HasExpectation μ g v := by
  have h := measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.mpr hg)
  refine ⟨h,(integrable_const C).mono' h.aestronglyMeasurable ?_,eq⟩
  exact Eventually.of_forall fun ω => le_of_tendsto (hg ω).norm
    (Eventually.of_forall fun n => hb n ω)

theorem bounded_limit (f : ℕ → Hist I A B → ℝ) (g : (ℕ → Move I A B) → ℝ)
    (C : ℝ) (hb : ∀ n h, ‖f n h‖ ≤ C)
    (hg : ∀ ω, Tendsto (fun n => f n (sample i n ω)) atTop (𝓝 (g ω))) :
    Tendsto (fun n => (law p i n).avg (f n)) atTop (𝓝 (∫ ω, g ω ∂paths p i)) := by
  have h := tendsto_integral_of_dominated_convergence (μ:=paths p i)
    (F:=fun n ω => f n (sample i n ω)) (f:=g) (fun _ => C)
    (fun n => (obs_meas i n (f n)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (fun ω => hb n (sample i n ω))) (Eventually.of_forall hg)
  simp only [cylinder] at h
  exact h

theorem two_limits (f : ℕ → ℕ → Hist I A B → ℝ)
    (g : ℕ → (ℕ → Move I A B) → ℝ) (r : (ℕ → Move I A B) → ℝ)
    (C : ℝ) (hb : ∀ m n h, ‖f m n h‖ ≤ C)
    (hg : ∀ m ω, Tendsto (fun n => f m n (sample i n ω)) atTop (𝓝 (g m ω)))
    (hr : ∀ ω, Tendsto (fun m => g m ω) atTop (𝓝 (r ω))) :
    HasExpectation (paths p i) r
      (limUnder atTop fun m => limUnder atTop fun n => (law p i n).avg (f m n)) := by
  have meas (m) : Measurable (g m) :=
    measurable_of_tendsto_metrizable (fun n => obs_meas i n (f m n))
      (tendsto_pi_nhds.mpr (hg m))
  have b (m ω) : ‖g m ω‖ ≤ C :=
    le_of_tendsto (hg m ω).norm (Eventually.of_forall fun n => hb m n _)
  refine of_limit meas b hr ?_
  have eq (m) := (bounded_limit p i (f m) (g m) C (hb m) (hg m)).limUnder_eq
  simp only [eq]
  exact (tendsto_integral_of_dominated_convergence (μ:=paths p i)
    (F:=g) (f:=r) (fun _ => C) (fun m => (meas m).aestronglyMeasurable)
    (integrable_const _) (fun m => Eventually.of_forall (b m)) (Eventually.of_forall hr)).limUnder_eq

end PriceGames.Plays
