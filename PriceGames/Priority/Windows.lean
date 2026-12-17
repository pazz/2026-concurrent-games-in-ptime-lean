import PriceGames.Foundations.Tree
import PriceGames.Priority.Path
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Expected priority payoffs from finite histories

For an increasing nonnegative label, take the maximum over a finite
window, first let its end tend to infinity, then let its start tend to
infinity. Both limits of expectations are bounded and monotone. General
rewards in [0,1] are the difference of two such labels, rank plus reward
and rank. This is the finite-distribution convention of Foundations.Payoff.
-/
noncomputable section
namespace PriceGames.Priority.Window
open Play Filter Topology

variable {I A B X : Type*}

/-- Conditional averaging over a finite set preserves pointwise limits. -/
theorem average_limit [Fintype X] (E : Expect X) {f : ℕ → X → ℝ} {g : X → ℝ}
    (h : ∀ i, Tendsto (fun m => f m i) atTop (𝓝 (g i))) :
    Tendsto (fun m => E.avg (f m)) atTop (𝓝 (E.avg g)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have each (i : X) : ∀ᶠ m in atTop, dist (f m i) (g i) < ε/2 :=
    (Metric.tendsto_nhds.mp (h i)) _ (half_pos he)
  filter_upwards [eventually_all.mpr each] with m hm
  simp only [Real.dist_eq,abs_lt] at hm
  have a : E.avg g - ε/2 ≤ E.avg (f m) := by
    rw [← show E.avg (fun i => g i - ε/2) = E.avg g - ε/2 by
      rw [E.sub g (fun _ => ε/2),E.const]]
    exact E.mono fun i => by linarith [(hm i).1]
  have b : E.avg (f m) ≤ E.avg g + ε/2 := by
    rw [← show E.avg (fun i => g i + ε/2) = E.avg g + ε/2 by
      rw [E.add g (fun _ => ε/2),E.const]]
    exact E.mono fun i => by linarith [(hm i).2]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

abbrev Process (I A B : Type*) := Hist I A B → ℝ

variable (p : Policy I A B)

def next (f : Process I A B) (h : Hist I A B) :=
  (p h).avg fun z => f (h.snoc z)

def Fair (f : Process I A B) := ∀ h, f h = next p f h
def Sub (f : Process I A B) := ∀ h, f h ≤ next p f h

/-- Look a specified number of moves ahead from the current history. -/
def forecast (f : Process I A B) : ℕ → Process I A B
  | 0 => f
  | m+1 => next p (forecast f m)

def Bounded (f : Process I A B) (b : ℝ) := ∀ h, 0 ≤ f h ∧ f h ≤ b
def Rising (f : Process I A B) := ∀ h z, f h ≤ f (h.snoc z)

variable {f g : Process I A B} {b : ℝ}

theorem forecast_mono (le : ∀ h, f h ≤ g h) (m : ℕ) (h : Hist I A B) :
    forecast p f m h ≤ forecast p g m h := by
  induction m generalizing h with
  | zero => exact le h
  | succ m ih => exact (p h).mono fun _ => ih _

theorem forecast_bound (hf : Bounded f b) (m : ℕ) : Bounded (forecast p f m) b := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    intro h
    exact ⟨(p h).lower fun z => (ih (h.snoc z)).1,(p h).upper fun z => (ih (h.snoc z)).2⟩

theorem forecast_up (hup : Rising f) (h : Hist I A B) :
    Monotone (fun m => forecast p f m h) := by
  apply monotone_nat_of_le_succ
  intro m
  induction m generalizing h with
  | zero => exact (p h).lower (hup h)
  | succ m ih => exact (p h).mono fun _ => ih _

def future (f : Process I A B) : Process I A B :=
  fun h => ⨆ m : ℕ, forecast p f m h

theorem le_future (hf : Bounded f b) (m : ℕ) (h : Hist I A B) :
    forecast p f m h ≤ future p f h :=
  le_ciSup (show BddAbove (Set.range fun j => forecast p f j h) from
    ⟨b,by rintro _ ⟨j,rfl⟩; exact (forecast_bound p hf j h).2⟩) m

theorem future_bound (hf : Bounded f b) : Bounded (future p f) b := fun h =>
  ⟨(hf h).1.trans (le_future p hf 0 h),ciSup_le fun m => (forecast_bound p hf m h).2⟩

theorem future_mono (hg : Bounded g b) (le : ∀ h, f h ≤ g h) (h : Hist I A B) :
    future p f h ≤ future p g h :=
  ciSup_le fun m => (forecast_mono p le m h).trans (le_future p hg m h)

section Limits
variable [Fintype I] [Fintype A] [Fintype B]

theorem next_limit {u : ℕ → Process I A B}
    (hu : ∀ h, Tendsto (fun m => u m h) atTop (𝓝 (f h))) (h : Hist I A B) :
    Tendsto (fun m => next p (u m) h) atTop (𝓝 (next p f h)) :=
  average_limit (p h) (f:=fun m z => u m (h.snoc z)) fun z => hu (h.snoc z)

theorem future_fair (hf : Bounded f b) (hup : Rising f) : Fair p (future p f) := by
  have lim (h : Hist I A B) : Tendsto (fun m => forecast p f m h) atTop (𝓝 (future p f h)) :=
    tendsto_atTop_ciSup (forecast_up p hup h)
      ⟨b,by rintro _ ⟨j,rfl⟩; exact (forecast_bound p hf j h).2⟩
  intro h
  exact tendsto_nhds_unique ((lim h).comp (tendsto_add_atTop_nat 1)) (next_limit p lim h)

end Limits

/-- Fix the observable at its value at depth T. -/
def freeze (f : Process I A B) (T : ℕ) : Process I A B
  | .root i => f (.root i)
  | .snoc h z => if h.len < T then f (h.snoc z) else freeze f T h

theorem before {T : ℕ} (h : Hist I A B) (ht : h.len ≤ T) : freeze f T h = f h := by
  cases h with
  | root => rfl
  | snoc h z =>
    rw [freeze,if_pos]
    exact ht

/-- The finite conditional expectation at a fixed absolute depth. This
continues to report the realised value after the end of the window. -/
def fixed (f : Process I A B) (T : ℕ) (h : Hist I A B) :=
  forecast p (freeze f T) (T - h.len) h

theorem after {T : ℕ} (h : Hist I A B) (ht : T ≤ h.len) :
    fixed p f T h = freeze f T h := by
  simp only [fixed,Nat.sub_eq_zero_of_le ht,forecast]

theorem fixed_fair (f : Process I A B) (T : ℕ) : Fair p (fixed p f T) := by
  intro h
  rcases lt_or_ge h.len T with lt | ge
  · have eq : T-h.len = T-(h.len+1)+1 := by omega
    unfold fixed
    rw [eq,forecast]
    rfl
  · rw [after p h ge,next]
    simp only [show ∀ z, fixed p f T (h.snoc z) = freeze f T h from fun z => by
      rw [after p _ (show T ≤ (h.snoc z).len from Nat.le_succ_of_le ge),freeze,
        if_neg (not_lt_of_ge ge)],Expect.const]

theorem fixed_le (hb : Bounded f b) (hr : Rising f) (T : ℕ) (h : Hist I A B) :
    fixed p f T h ≤ future p f h := by
  have le (a : Hist I A B) : freeze f T a ≤ f a := by
    induction a with
    | root => exact le_rfl
    | snoc a z ih =>
      rw [freeze]
      split
      · exact le_rfl
      · exact ih.trans (hr a z)
  exact (forecast_mono p le _ _).trans (le_future p hb _ _)

theorem fixed_root (f : Process I A B) (T : ℕ) (i : I) :
    fixed p f T (.root i) = forecast p f T (.root i) := by
  have e (m : ℕ) (h : Hist I A B) (hm : m+h.len ≤ T) :
      forecast p (freeze f T) m h = forecast p f m h := by
    induction m generalizing h with
    | zero => exact before h (by omega)
    | succ m ih =>
      rw [forecast,forecast,next,next]
      congr 1
      funext z
      exact ih _ (by rw [Hist.len]; omega)
  exact e T _ le_rfl

/-- Maximum label seen from time m up to the current history. -/
def high (v : I → ℝ) (m : ℕ) : Process I A B
  | .root i => if m = 0 then v i else 0
  | .snoc h z =>
    if m ≤ h.len + 1 then max (high v m h) (v z.2.2) else high v m h

theorem high_up (v : I → ℝ) (m : ℕ) : Rising (high (A:=A) (B:=B) v m) := by
  intro h z
  rw [high]
  split
  · exact le_max_left _ _
  · exact le_rfl

variable {v : I → ℝ}

theorem high_bound (hv : ∀ i, 0 ≤ v i ∧ v i ≤ b) (m : ℕ) :
    Bounded (high (A:=A) (B:=B) v m) b := by
  intro h
  induction h with
  | root i =>
    rw [high]
    split
    · exact hv i
    · exact ⟨le_rfl,(hv i).1.trans (hv i).2⟩
  | snoc h z ih =>
    rw [high]
    split
    · exact ⟨ih.1.trans (le_max_left _ _),max_le ih.2 (hv _).2⟩
    · exact ih

theorem high_anti (hv : ∀ i, 0 ≤ v i ∧ v i ≤ b) {m l : ℕ} (hml : m ≤ l)
    (h : Hist I A B) : high v l h ≤ high v m h := by
  induction h with
  | root i =>
    simp only [high]
    split_ifs <;> first | exact le_rfl | exact (hv i).1 | omega
  | snoc h z ih =>
    simp only [high]
    split_ifs <;> first | exact max_le_max ih le_rfl | exact ih |
      exact ih.trans (le_max_left _ _) | omega

/-- The two bounded monotone limits for an increasing label. -/
def value (v : I → ℝ) : Process I A B := fun h => ⨅ m : ℕ, future p (high v m) h

theorem value_le (hv : ∀ i, 0 ≤ v i ∧ v i ≤ b) (m : ℕ) (h : Hist I A B) :
    value p v h ≤ future p (high v m) h :=
  ciInf_le (show BddBelow (Set.range fun j => future p (high v j) h) from
    ⟨0,by rintro _ ⟨j,rfl⟩; exact (future_bound p (high_bound hv j) h).1⟩) m

theorem value_bound (hv : ∀ i, 0 ≤ v i ∧ v i ≤ b) : Bounded (value p v) b := fun h =>
  ⟨le_ciInf fun j => (future_bound p (high_bound hv j) h).1,
    (value_le p hv 0 h).trans (future_bound p (high_bound hv 0) h).2⟩

theorem value_limit (hv : ∀ i, 0 ≤ v i ∧ v i ≤ b) (h : Hist I A B) :
    Tendsto (fun m => future p (high v m) h) atTop (𝓝 (value p v h)) :=
  tendsto_atTop_ciInf (fun _ _ le => future_mono p (high_bound hv _) (high_anti hv le) h)
    ⟨0,by rintro _ ⟨j,rfl⟩; exact (future_bound p (high_bound hv j) h).1⟩

section Values
variable [Fintype I] [Fintype A] [Fintype B]

theorem value_fair (hv : ∀ i, 0 ≤ v i ∧ v i ≤ b) : Fair p (value p v) := by
  intro h
  have eq : (fun m => next p (future p (high v m)) h) =
      fun m => future p (high v m) h :=
    funext fun m => (future_fair p (high_bound hv m) (high_up _ _) h).symm
  have tn := next_limit p (u:=fun m => future p (high v m)) (value_limit p hv) h
  rw [eq] at tn
  exact tendsto_nhds_unique (value_limit p hv h) tn

end Values

/-! A single process that can use a finite window at every possible
starting time. Charge the expected loss of truncating each window, with
a summable total cost at the root. -/

private theorem fixed_nonneg (hf : Bounded f b) (T : ℕ) (h : Hist I A B) :
    0 ≤ fixed p f T h := by
  have hb : Bounded (freeze f T) b := by
    intro a
    induction a with
    | root i => exact hf _
    | snoc a z ih =>
      rw [freeze]
      split
      · exact hf _
      · exact ih
  exact (forecast_bound p hb _ _).1

private def charge (v : I → ℝ) (T : ℕ → ℕ) (m : ℕ) (h : Hist I A B) :=
  future p (high v m) h - fixed p (high v m) (T m) h

private def net (v : I → ℝ) (T : ℕ → ℕ) : ℕ → Process I A B
  | 0 => value p v
  | m+1 => fun h => max 0 (net v T m h - charge p v T m h)

private theorem net_nonneg (hv : ∀ i, 0 ≤ v i ∧ v i ≤ b) (T : ℕ → ℕ)
    (h : Hist I A B) (m : ℕ) : 0 ≤ net p v T m h := by
  cases m with
  | zero => exact (value_bound p hv h).1
  | succ m => exact le_max_left _ _

private theorem net_anti (hv : ∀ i, 0 ≤ v i ∧ v i ≤ b) (T : ℕ → ℕ)
    (h : Hist I A B) : Antitone (fun m => net p v T m h) := by
  apply antitone_nat_of_succ_le
  intro m
  exact max_le (net_nonneg p hv T h m) (sub_le_self _ (sub_nonneg.mpr
    (fixed_le p (high_bound hv m) (high_up _ _) (T m) h)))

variable [Fintype I] [Fintype A] [Fintype B]

private theorem net_sub (hv : ∀ i, 0 ≤ v i ∧ v i ≤ b) (T : ℕ → ℕ) (m : ℕ) :
    Sub p (net p v T m) := by
  induction m with
  | zero => exact fun h => (value_fair p hv h).le
  | succ m ih =>
    intro h
    refine max_le ((p h).lower fun z => net_nonneg p hv T (h.snoc z) (m+1)) ?_
    have fair : Fair p (charge p v T m) := by
      intro a
      let u := future p (high v m)
      let w := fixed p (high v m) (T m)
      change u a - w a = (p a).avg fun z => u (a.snoc z) - w (a.snoc z)
      rw [Expect.sub]
      exact congrArg₂ (· - ·) (future_fair p (high_bound hv m) (high_up _ _) a)
        (fixed_fair p (high v m) (T m) a)
    change net p v T m h - charge p v T m h ≤ _
    rw [fair h]
    refine (sub_le_sub (ih h) (le_refl (next p (charge p v T m) h))).trans ?_
    unfold next
    rw [← Expect.sub]
    exact (p h).mono fun _ => le_max_right _ _

/-- The initial loss can be made arbitrarily small. After any chosen
cutoff m the process is bounded by a finite-window conditional expectation. -/
theorem lower_windows (hv : ∀ i, 0 ≤ v i ∧ v i ≤ b) (i : I) {ε : ℝ} (he : 0 < ε) :
    ∃ X : Process I A B, Sub p X ∧ value p v (.root i) ≤ X (.root i) + ε ∧
      ∀ m, ∃ T, ∀ h, X h ≤ fixed p (high v m) T h := by
  let d (m : ℕ) := ε / 2^m
  have pos (m : ℕ) : 0 < d m := by unfold d; positivity
  have close (m : ℕ) : ∃ N, future p (high v m) (.root i) -
      fixed p (high v m) N (.root i) ≤ d (m+1) := by
    have lt : future p (high v m) (.root i) - d (m+1) < future p (high v m) (.root i) :=
      sub_lt_self _ (pos _)
    obtain ⟨_,⟨N,rfl⟩,hn⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) lt
    refine ⟨N,?_⟩
    rw [fixed_root]
    linarith
  choose T ht using close
  let X : Process I A B := fun h => ⨅ m, net p v T m h
  have bd (h : Hist I A B) : BddBelow (Set.range fun m => net p v T m h) :=
    ⟨0,by rintro _ ⟨m,rfl⟩; exact net_nonneg p hv T h m⟩
  have lim (h : Hist I A B) : Tendsto (fun m => net p v T m h) atTop (𝓝 (X h)) :=
    tendsto_atTop_ciInf (net_anti p hv T h) (bd h)
  refine ⟨X,?_,?_,?_⟩
  · intro h
    exact le_of_tendsto_of_tendsto (lim h) (next_limit p lim h)
      (Eventually.of_forall fun m => net_sub p hv T m h)
  · have le (m : ℕ) : value p v (.root i) ≤ net p v T m (.root i) + ε - d m := by
      induction m with
      | zero => simp [net,d]
      | succ m ih =>
        have eq : d m = 2*d (m+1) := by unfold d; rw [pow_succ]; ring
        have cost : charge p v T m (.root i) ≤ d (m+1) := ht m
        have st : net p v T m (.root i) - charge p v T m (.root i) ≤
            net p v T (m+1) (.root i) := le_max_right _ _
        linarith only [ih,cost,st,eq]
    apply sub_le_iff_le_add.mp
    exact le_ciInf fun m => by linarith [pos m,le m]
  · intro m
    refine ⟨T m,fun h => (ciInf_le (bd h) (m+1)).trans ?_⟩
    apply max_le (fixed_nonneg p (high_bound hv m) (T m) h)
    have le : net p v T m h ≤ value p v h := net_anti p hv T h (Nat.zero_le m)
    unfold charge
    linarith [value_le p hv m h]

end PriceGames.Priority.Window
