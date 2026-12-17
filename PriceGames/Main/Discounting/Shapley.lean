import PriceGames.BitCost.Theorem
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace PriceGames.Shapley
open Play Filter Finset
open scoped Topology
variable {I A B : Type} [Fintype I]
    (G : Game I A B) {d : ℝ}

/-! Shapley's discounted game. The stage law includes all observed
actions and states. The strategic payoff is the convergent sum of
the expected discounted stage rewards. -/

def stage (p : Policy I A B) (i : I) (d : ℝ) (t : ℕ) : ℝ :=
  (1-d)^t * (d * (law p i t).avg (fun h => (p h).avg (gain G h)))

def expected (p : Policy I A B) (i : I) (d : ℝ) := ∑' t, stage G p i d t

theorem converges (p : Policy I A B) (i : I) (hd : 0 < d) (hu : d ≤ 1) :
    HasSum (stage G p i d) (expected G p i d) := by
  have h := summable_geometric_of_lt_one (sub_nonneg.mpr hu) (sub_lt_self (1:ℝ) hd)
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le ?_ ?_ (h.mul_right d)
  · intro t
    have h₀ : 0 ≤ (law p i t).avg (fun a => (p a).avg (gain G a)) :=
      (law p i t).lower fun a => (p a).lower fun z => (gain_unit G a z).1
    exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hu) _) (mul_nonneg hd.le h₀)
  · intro t
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hd.le
      ((law p i t).upper fun a => (p a).upper fun z => (gain_unit G a z).2))
        (pow_nonneg (sub_nonneg.mpr hu) _)

def withTail (p : Policy I A B) (i : I) (d : ℝ) (v : I → ℝ) (n : ℕ) :=
  (∑ t ∈ Finset.range n, stage G p i d t) + (1-d)^n * (law p i n).avg (v ∘ Hist.state)

theorem tail_vanishes (p : Policy I A B) (i : I) (hd : 0 < d) (hu : d ≤ 1)
    {v : I → ℝ} (hv : UnitVec v) :
    Tendsto (withTail G p i d v) atTop (𝓝 (expected G p i d)) := by
  have he : Tendsto (fun n => (1-d)^n * (law p i n).avg (v ∘ Hist.state)) atTop (𝓝 0) :=
    squeeze_zero (fun n => mul_nonneg (pow_nonneg (sub_nonneg.mpr hu) _)
      ((law p i n).lower fun a => (hv a.state).1))
      (fun n => mul_le_of_le_one_right (pow_nonneg (sub_nonneg.mpr hu) _)
        ((law p i n).upper fun a => (hv a.state).2))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hu) (sub_lt_self (1:ℝ) hd))
  simpa only [add_zero] using ((converges G p i hd hu).tendsto_sum_nat.add he)

def backup (p : Policy I A B) (d : ℝ) (v : I → ℝ) (h : Hist I A B) :=
  (p h).avg fun z => (1-d)*v z.2.2 + d * gain G h z

theorem advance (p : Policy I A B) (i : I) (d : ℝ) (v : I → ℝ) (n : ℕ) :
    withTail G p i d v (n+1) = (∑ t ∈ Finset.range n, stage G p i d t) +
      (1-d)^n * (law p i n).avg (backup G p d v) := by
  unfold withTail backup
  rw [sum_range_succ,Play.next,pow_succ]
  simp only [Function.comp_apply,Hist.state,Expect.add,Expect.scale,stage]
  ring

variable [Fintype A] [Fintype B]

theorem one_step (σ : Play.Max I A B) (τ : Play.Min I A B) (d : ℝ) (v : I → ℝ)
    (h : Hist I A B) : backup G (play G σ τ) d v h =
      (σ h).avg (fun a => (τ h).avg (Patience.localPay G d v h.state a)) := by
  simp only [backup,play_eq,gain,Mix.affine]
  rfl

def payoff (d : ℝ) (i : I) (σ : Play.Max I A B) (τ : Play.Min I A B) :=
  expected G (play G σ τ) i d

def lower (d : ℝ) (i : I) := sSup {v : ℝ | ∃ σ, ∀ τ, v ≤ payoff G d i σ τ}
def upper (d : ℝ) (i : I) := sInf {v : ℝ | ∃ τ, ∀ σ, payoff G d i σ τ ≤ v}

variable [Nonempty A] [Nonempty B]

/-- Both stationary policies work from all states against all
history-dependent strategies of the opponent. -/
theorem stationary (hd : 0 < d) (hu : d ≤ 1) :
    ∃ (x : I → Mix A) (y : I → Mix B),
      (∀ i τ, Patience.value G d i ≤ payoff G d i (x ∘ Hist.state) τ) ∧
      ∀ i σ, payoff G d i σ (y ∘ Hist.state) ≤ Patience.value G d i := by
  let v := Patience.value G d
  have hv : UnitVec v := limit_unit (G.op_unit hd.le hu)
  obtain ⟨x,y,hx,hy⟩ := Patience.local_pair G hd.le hu
  refine ⟨x,y,?_,?_⟩
  · intro i τ
    let p := play G (x ∘ Hist.state) τ
    have b (h) : v (Hist.state h) ≤ backup G p d v h := by
      unfold p
      rw [one_step,Mix.comm _ _ (Patience.localPay G d v h.state)]
      exact (τ h).lower (hx h.state)
    apply ge_of_tendsto (tail_vanishes G p i hd hu hv)
    apply Eventually.of_forall
    intro n
    induction n with
    | zero => simp [withTail,initial,v,Hist.state]
    | succ n ih =>
      rw [advance]
      exact ih.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((law p i n).mono b) (pow_nonneg (sub_nonneg.mpr hu) n)))
  · intro i σ
    let p := play G σ (y ∘ Hist.state)
    have b (h) : backup G p d v h ≤ v (Hist.state h) := by
      unfold p
      rw [one_step]
      exact (σ h).upper (hy h.state)
    apply le_of_tendsto (tail_vanishes G p i hd hu hv)
    apply Eventually.of_forall
    intro n
    induction n with
    | zero => simp [withTail,initial,v,Hist.state]
    | succ n ih =>
      rw [advance]
      exact (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left ((law p i n).mono b) (pow_nonneg (sub_nonneg.mpr hu) n))).trans ih

theorem identification (hd : 0 < d) (hu : d ≤ 1) (i : I) :
    lower G d i = limitValue (G.op d) i ∧ upper G d i = limitValue (G.op d) i := by
  obtain ⟨x,y,hx,hy⟩ := stationary G hd hu
  constructor
  · apply IsGreatest.csSup_eq
    refine ⟨⟨x ∘ Hist.state,hx i⟩,?_⟩
    rintro t ⟨σ,hσ⟩
    exact (hσ _).trans (hy i σ)
  · apply IsLeast.csInf_eq
    refine ⟨⟨y ∘ Hist.state,hy i⟩,?_⟩
    rintro t ⟨τ,hτ⟩
    exact (hx i τ).trans (hτ _)

end PriceGames.Shapley

namespace PriceGames.RationalInput

theorem discounted_value (p : Request) {G : Game p.1.I p.1.A p.1.B}
    (hg : Represents p.2 G) :
    Solves p .discounted (Shapley.lower G (Discount.bits p.1.exponent)) := by
  have hu : Discount.bits p.1.exponent ≤ 1 :=
    (Discount.bits_mono (Nat.zero_le _)).trans (by simp [Discount.bits])
  rw [show Shapley.lower G (Discount.bits p.1.exponent) = _ from
    funext fun i => (Shapley.identification G (Discount.bits_pos _) hu i).1]
  exact discounted p hg

end PriceGames.RationalInput
