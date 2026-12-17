import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
Appendix C.2, the scalar step. For a monotone non-expansive self-map f of
[0,1] the fixed points form the interval [lo f, hi f]. The solution of
t = ε c + (1-ε) f t tends, as ε ↓ 0, to the fixed point nearest to c.
-/
noncomputable section
namespace PriceGames.Nearest
open Set Filter Topology

structure Good (f : ℝ → ℝ) : Prop where
  mono : ∀ s t, s ≤ t → f s ≤ f t
  lip : ∀ s t, s ≤ t → f t - f s ≤ t - s
  unit : ∀ t, 0 ≤ t → t ≤ 1 → 0 ≤ f t ∧ f t ≤ 1

def below (f : ℝ → ℝ) : Set ℝ := {t | 0 ≤ t ∧ t ≤ 1 ∧ f t ≤ t}
def above (f : ℝ → ℝ) : Set ℝ := {t | 0 ≤ t ∧ t ≤ 1 ∧ t ≤ f t}
def lo (f : ℝ → ℝ) : ℝ := sInf (below f)
def hi (f : ℝ → ℝ) : ℝ := sSup (above f)
def nearest (f : ℝ → ℝ) (c : ℝ) : ℝ := max (lo f) (min (hi f) c)

variable {f : ℝ → ℝ} {c ε : ℝ}

theorem one_mem (hf : Good f) : (1:ℝ) ∈ below f :=
  ⟨zero_le_one, le_rfl, (hf.unit 1 zero_le_one le_rfl).2⟩

theorem zero_mem (hf : Good f) : (0:ℝ) ∈ above f :=
  ⟨le_rfl, zero_le_one, (hf.unit 0 le_rfl zero_le_one).1⟩

theorem lo_le (_hf : Good f) {t : ℝ} (ht : t ∈ below f) : lo f ≤ t :=
  csInf_le ⟨0, fun _ h => h.1⟩ ht

theorem le_hi (_hf : Good f) {t : ℝ} (ht : t ∈ above f) : t ≤ hi f :=
  le_csSup ⟨1, fun _ h => h.2.1⟩ ht

theorem lo_range (hf : Good f) : 0 ≤ lo f ∧ lo f ≤ 1 :=
  ⟨le_csInf ⟨1, one_mem hf⟩ (fun _ h => h.1), lo_le hf (one_mem hf)⟩

theorem hi_range (hf : Good f) : 0 ≤ hi f ∧ hi f ≤ 1 :=
  ⟨le_hi hf (zero_mem hf), csSup_le ⟨0, zero_mem hf⟩ (fun _ h => h.2.1)⟩

theorem lo_fixed (hf : Good f) : f (lo f) = lo f := by
  obtain ⟨h0, h1⟩ := lo_range hf
  have le : f (lo f) ≤ lo f :=
    le_csInf ⟨1, one_mem hf⟩ (fun t ht => (hf.mono _ _ (lo_le hf ht)).trans ht.2.2)
  have mem : f (lo f) ∈ below f :=
    ⟨(hf.unit _ h0 h1).1, (hf.unit _ h0 h1).2, hf.mono _ _ le⟩
  exact le_antisymm le (lo_le hf mem)

theorem hi_fixed (hf : Good f) : f (hi f) = hi f := by
  obtain ⟨h0, h1⟩ := hi_range hf
  have le : hi f ≤ f (hi f) :=
    csSup_le ⟨0, zero_mem hf⟩ (fun t ht => ht.2.2.trans (hf.mono _ _ (le_hi hf ht)))
  have mem : f (hi f) ∈ above f :=
    ⟨(hf.unit _ h0 h1).1, (hf.unit _ h0 h1).2, hf.mono _ _ le⟩
  exact le_antisymm (le_hi hf mem) le

/-- The gap f t - t does not increase. -/
theorem gap_anti (hf : Good f) {s t : ℝ} (h : s ≤ t) : f t - t ≤ f s - s := by
  linarith [hf.lip s t h]

theorem abs_lip (hf : Good f) (s t : ℝ) : |f s - f t| ≤ |s - t| := by
  rcases le_total s t with h | h
  · rw [abs_of_nonpos (by linarith [hf.mono s t h]), abs_of_nonpos (by linarith)]
    linarith [hf.lip s t h]
  · rw [abs_of_nonneg (by linarith [hf.mono t s h]), abs_of_nonneg (by linarith)]
    linarith [hf.lip t s h]

theorem lo_le_hi (hf : Good f) : lo f ≤ hi f := by
  obtain ⟨h0, h1⟩ := lo_range hf
  exact le_hi hf ⟨h0, h1, (lo_fixed hf).ge⟩

theorem fixed_between (hf : Good f) {t : ℝ} (h1 : lo f ≤ t) (h2 : t ≤ hi f) : f t = t := by
  have a := gap_anti hf h1
  have b := gap_anti hf h2
  rw [lo_fixed hf] at a
  rw [hi_fixed hf] at b
  linarith

theorem nearest_fixed (hf : Good f) : f (nearest f c) = nearest f c := by
  apply fixed_between hf (le_max_left _ _)
  exact max_le (lo_le_hi hf) (min_le_left _ _)

/-- The map t ↦ ε c + (1-ε) f t. -/
def mix (f : ℝ → ℝ) (c ε : ℝ) : ℝ → ℝ := fun t => ε * c + (1 - ε) * f t

theorem good_mix (hf : Good f) (hc : 0 ≤ c ∧ c ≤ 1) (hε : 0 ≤ ε ∧ ε ≤ 1) :
    Good (mix f c ε) where
  mono s t h := by
    unfold mix; nlinarith [hf.mono s t h]
  lip s t h := by
    unfold mix
    have := hf.lip s t h
    have := hf.mono s t h
    nlinarith
  unit t h0 h1 := by
    unfold mix
    obtain ⟨a, b⟩ := hf.unit t h0 h1
    constructor <;> nlinarith

/-- The unique solution in [0,1] of t = ε c + (1-ε) f t. -/
def sol (f : ℝ → ℝ) (c ε : ℝ) : ℝ := lo (mix f c ε)

theorem sol_unique (hf : Good f) (hε : 0 < ε ∧ ε ≤ 1) {s t : ℝ}
    (hs : s = mix f c ε s) (ht : t = mix f c ε t) : s = t := by
  have e : s - t = (1 - ε) * (f s - f t) := by
    unfold mix at hs ht; linarith
  have h := abs_lip hf s t
  have h2 : |s - t| = (1 - ε) * |f s - f t| := by
    rw [e, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - ε)]
  have h3 : |s - t| ≤ (1 - ε) * |s - t| :=
    calc |s - t| = (1 - ε) * |f s - f t| := h2
      _ ≤ (1 - ε) * |s - t| := mul_le_mul_of_nonneg_left h (by linarith)
  have h4 : |s - t| = 0 := le_antisymm (by nlinarith [abs_nonneg (s - t)]) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp h4)

theorem sol_spec (hf : Good f) (hc : 0 ≤ c ∧ c ≤ 1) (hε : 0 ≤ ε ∧ ε ≤ 1) :
    sol f c ε = mix f c ε (sol f c ε) ∧ 0 ≤ sol f c ε ∧ sol f c ε ≤ 1 := by
  have g := good_mix hf hc hε
  exact ⟨(lo_fixed g).symm, lo_range g⟩

theorem sol_eq (hf : Good f) (hc : 0 ≤ c ∧ c ≤ 1) (hε : 0 < ε ∧ ε ≤ 1) {t : ℝ}
    (ht : t = mix f c ε t) : sol f c ε = t :=
  sol_unique hf hε (sol_spec hf hc ⟨hε.1.le, hε.2⟩).1 ht

/-- One vanishing stopping probability selects the nearest fixed point. -/
theorem sol_tendsto (hf : Good f) (hc : 0 ≤ c ∧ c ≤ 1) :
    Tendsto (fun ε => sol f c ε) (𝓝[>] 0) (𝓝 (nearest f c)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  rcases lt_or_le c (lo f) with hlo | hlo
  · -- c below every fixed point: the solution climbs to lo f
    have hp : nearest f c = lo f := by
      unfold nearest; rw [max_eq_left]; exact (min_le_right _ _).trans hlo.le
    rw [hp]
    by_cases hq : lo f - δ < c
    · refine ⟨1, one_pos, fun {ε} hε hd => ?_⟩
      have hε' : 0 < ε ∧ ε ≤ 1 := ⟨hε, by rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hd; linarith⟩
      obtain ⟨e, s0, s1⟩ := sol_spec hf hc ⟨hε'.1.le, hε'.2⟩
      set s := sol f c ε
      have upper : s ≤ lo f := by
        have g := good_mix hf hc ⟨hε'.1.le, hε'.2⟩
        apply lo_le g
        obtain ⟨l0, l1⟩ := lo_range hf
        refine ⟨l0, l1, ?_⟩
        unfold mix; rw [lo_fixed hf]; nlinarith
      have lower : c ≤ s := by
        have := gap_anti hf upper
        rw [lo_fixed hf, sub_self] at this
        unfold mix at e
        nlinarith
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · push_neg at hq
      set q := lo f - δ with hqd
      have q0 : 0 ≤ q := hc.1.trans hq
      have q1 : q ≤ 1 := by rw [hqd]; linarith [(lo_range hf).2]
      have hm : 0 < f q - q := by
        by_contra h0
        have h' : f q ≤ q := by linarith [not_lt.mp h0]
        have := lo_le hf ⟨q0, q1, h'⟩
        linarith [hqd]
      set m := f q - q with hmd
      refine ⟨min (1/2) (m/2), by positivity, fun {ε} hε hd => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hd
      have hε1 : ε < 1/2 := lt_of_lt_of_le hd (min_le_left _ _)
      have hε2 : ε < m/2 := lt_of_lt_of_le hd (min_le_right _ _)
      have hε' : 0 < ε ∧ ε ≤ 1 := ⟨hε, by linarith⟩
      obtain ⟨e, s0, s1⟩ := sol_spec hf hc ⟨hε'.1.le, hε'.2⟩
      set s := sol f c ε
      have upper : s ≤ lo f := by
        have g := good_mix hf hc ⟨hε'.1.le, hε'.2⟩
        apply lo_le g
        obtain ⟨l0, l1⟩ := lo_range hf
        refine ⟨l0, l1, ?_⟩
        unfold mix; rw [lo_fixed hf]; nlinarith
      have above_q : q < s := by
        by_contra h0
        have h : s ≤ q := not_lt.mp h0
        have g1 := gap_anti hf h
        unfold mix at e
        -- ε (s - c) = (1-ε) (f s - s) ≥ (1-ε) m
        have : (1 - ε) * m ≤ ε * 1 := by nlinarith [hc.1, s1]
        nlinarith
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hqd]
  · rcases le_or_lt c (hi f) with hhi | hhi
    · -- c is itself a fixed point
      have hp : nearest f c = c := by
        unfold nearest; rw [min_eq_right hhi, max_eq_right hlo]
      have fc : f c = c := fixed_between hf hlo hhi
      refine ⟨1, one_pos, fun {ε} hε hd => ?_⟩
      have hε' : 0 < ε ∧ ε ≤ 1 := ⟨hε, by rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hd; linarith⟩
      rw [hp, sol_eq hf hc hε' (t := c) (by unfold mix; rw [fc]; ring), dist_self]
      exact hδ
    · -- c above every fixed point: the solution descends to hi f
      have hp : nearest f c = hi f := by
        unfold nearest; rw [min_eq_left hhi.le, max_eq_right (lo_le_hi hf)]
      rw [hp]
      have key : ∀ ε, 0 < ε → ε ≤ 1 → hi f ≤ sol f c ε ∧ sol f c ε ≤ c := by
        intro ε h0 h1
        have g := good_mix hf hc ⟨h0.le, h1⟩
        have e2 : sol f c ε = hi (mix f c ε) :=
          sol_unique hf ⟨h0, h1⟩ (sol_spec hf hc ⟨h0.le, h1⟩).1 (hi_fixed g).symm
        obtain ⟨e, s0, s1⟩ := sol_spec hf hc ⟨h0.le, h1⟩
        have lower : hi f ≤ sol f c ε := by
          rw [e2]
          apply le_hi g
          obtain ⟨l0, l1⟩ := hi_range hf
          refine ⟨l0, l1, ?_⟩
          unfold mix; rw [hi_fixed hf]; nlinarith
        refine ⟨lower, ?_⟩
        have := gap_anti hf lower
        rw [hi_fixed hf, sub_self] at this
        unfold mix at e
        nlinarith
      by_cases hq : c < hi f + δ
      · refine ⟨1, one_pos, fun {ε} hε hd => ?_⟩
        have h1 : ε ≤ 1 := by rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hd; linarith
        obtain ⟨a, b⟩ := key ε hε h1
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      · push_neg at hq
        set q := hi f + δ with hqd
        have q1 : q ≤ 1 := hq.trans hc.2
        have q0 : 0 ≤ q := by rw [hqd]; linarith [(hi_range hf).1]
        have hm : 0 < q - f q := by
          by_contra h0
          have h' : q ≤ f q := by linarith [not_lt.mp h0]
          have := le_hi hf ⟨q0, q1, h'⟩
          linarith [hqd]
        set m := q - f q with hmd
        refine ⟨min (1/2) (m/2), by positivity, fun {ε} hε hd => ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hd
        have hε1 : ε < 1/2 := lt_of_lt_of_le hd (min_le_left _ _)
        have hε2 : ε < m/2 := lt_of_lt_of_le hd (min_le_right _ _)
        obtain ⟨a, b⟩ := key ε hε (by linarith)
        obtain ⟨e, s0, s1⟩ := sol_spec hf hc ⟨hε.le, by linarith⟩
        set s := sol f c ε
        have below_q : s < q := by
          by_contra h0
          have h : q ≤ s := not_lt.mp h0
          have g1 := gap_anti hf h
          unfold mix at e
          have : (1 - ε) * m ≤ ε * 1 := by nlinarith [hc.2, s0]
          nlinarith
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hqd]

end PriceGames.Nearest
