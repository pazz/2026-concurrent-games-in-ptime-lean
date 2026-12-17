import PriceGames.Priority.Windows

/-!
# Comparing a strategy certificate with the expected payoff

If the promised amount is a submartingale and every path has arbitrarily
late dates at which the promise is no more than the payoff, then the
initial promise is a lower bound on the expectation. The proof uses only
finite conditional expectations and the two bounded limits in Windows.
-/
noncomputable section
namespace PriceGames.Priority
open Play Window

variable {I A B : Type*}

structure Branch (A B : Type*) (i : I) where
  hist : ℕ → Hist I A B
  start : hist 0 = .root i
  step : ∀ t, ∃ z, hist (t+1) = (hist t).snoc z

namespace Branch
variable {i : I} (a : Branch A B i)

def state (t : ℕ) := (a.hist t).state

theorem len (t : ℕ) : (a.hist t).len = t := by
  induction t with
  | zero => rw [a.start]; rfl
  | succ t ih =>
    obtain ⟨_,eq⟩ := a.step t
    rw [eq,Hist.len,ih]

theorem high_mono (v : I → ℝ) (m : ℕ) :
    Monotone fun t => high v m (a.hist t) := by
  apply monotone_nat_of_le_succ
  intro t
  obtain ⟨z,eq⟩ := a.step t
  rw [eq]
  exact high_up v m _ z

theorem high_at (v : I → ℝ) {m t : ℕ} (ht : m ≤ t) :
    v (a.state t) ≤ high v m (a.hist t) := by
  cases t with
  | zero => simp [state,a.start,high,Nat.eq_zero_of_le_zero ht,Hist.state]
  | succ t =>
    obtain ⟨z,eq⟩ := a.step t
    rw [state,eq,high,if_pos (by rw [a.len]; exact ht)]
    exact le_max_right _ _

theorem high_le {v : I → ℝ} {m : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (hv : ∀ t ≥ m, v (a.state t) ≤ b) (t : ℕ) : high v m (a.hist t) ≤ b := by
  induction t with
  | zero =>
    have h := hv 0
    simp only [state,a.start,Hist.state] at h
    rw [a.start,high]
    split
    · exact h (by omega)
    · exact hb
  | succ t ih =>
    obtain ⟨z,eq⟩ := a.step t
    rw [eq,high,a.len]
    split
    · rename_i ge
      have u := hv (t+1) ge
      rw [state,eq,Hist.state] at u
      exact max_le ih u
    · exact ih

theorem freeze_le {f : Process I A B} {b : ℝ} (le : ∀ t, f (a.hist t) ≤ b) (T t : ℕ) :
    freeze f T (a.hist t) ≤ b := by
  induction t with
  | zero => rw [before _ (by rw [a.len]; omega)]; exact le 0
  | succ t ih =>
    by_cases e : t+1 ≤ T
    · rw [before _ (by rw [a.len]; exact e)]; exact le _
    · obtain ⟨z,eq⟩ := a.step t
      rw [eq,freeze,if_neg (by rw [a.len]; omega)]
      exact ih

end Branch

section Comparison
variable (p : Policy I A B) [Fintype I] [Fintype A] [Fintype B]
variable [Nonempty A] [Nonempty B]

/-- A single branch on which the difference of the three processes stays
above its initial level. No assumption on the probability of this branch. -/
private theorem select (i : I) {X L U : Process I A B}
    (hx : Window.Sub p X) (hl : Window.Sub p L) (hu : Fair p U) :
    ∃ a : Branch A B i, ∀ t, X (.root i) + L (.root i) - U (.root i) ≤
      X (a.hist t) + L (a.hist t) - U (a.hist t) := by
  letI : Nonempty I := ⟨i⟩
  let Z := fun h => X h + L h - U h
  have sub : Window.Sub p Z := by
    intro h
    unfold Z Window.next
    rw [Expect.sub,Expect.add]
    exact sub_le_sub (add_le_add (hx h) (hl h)) (hu h).ge
  have improve (h : Hist I A B) : ∃ z, Z h ≤ Z (h.snoc z) := by
    obtain ⟨z,hz⟩ := topVal_at fun z => Z (h.snoc z)
    exact ⟨z,(sub h).trans ((p h).upper fun u => (le_topVal _ u).trans_eq hz.symm)⟩
  choose z hz using improve
  let h : ℕ → Hist I A B := Nat.rec (.root i) fun _ a => a.snoc (z a)
  refine ⟨⟨h,rfl,fun t => ⟨z (h t),rfl⟩⟩,?_⟩
  intro t
  change Z (.root i) ≤ Z (h t)
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact ih.trans (hz (h t))

variable [LinearOrder I]

/-- The two monotone labels represent any bounded reward on finitely
many ranks. The constant handles the complementary guarantee for Min. -/
theorem compare (i : I) {u v : I → ℝ} {b c d : ℝ}
    (hu : ∀ j, 0 ≤ u j ∧ u j ≤ b) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ c)
    (up : Monotone v) {X : Process I A B}
    (hx : Window.Sub p X)
    (sound : ∀ a : Branch A B i, ∀ m, ∃ t ≥ m,
      X (a.hist t) ≤ d + u (Path.last a.state) - v (Path.last a.state)) :
    X (.root i) ≤ d + Window.value p u (.root i) - Window.value p v (.root i) := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨L,sl,cl,windows⟩ := lower_windows p hv i (half_pos he)
  have lt : Window.value p u (.root i) < Window.value p u (.root i) + ε/2 :=
    lt_add_of_pos_right _ (half_pos he)
  obtain ⟨_,⟨m,rfl⟩,bound⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) lt
  let U := future p (high u m)
  obtain ⟨a,maintain⟩ := select p i hx sl (future_fair p (high_bound hu m) (high_up _ _))
  let j := Path.last a.state
  have last := Path.last_spec a.state
  obtain ⟨l,tail⟩ := Path.tail a.state
  obtain ⟨T,small⟩ := windows l
  obtain ⟨s,sm,hj⟩ := last.1 m
  obtain ⟨t,ht,good⟩ := sound a (max T s)
  have upper : u j ≤ U (a.hist t) := by
    have le := a.high_at u sm
    rw [hj] at le
    exact (le.trans (a.high_mono u m ((le_max_right _ _).trans ht))).trans
      (le_future p (high_bound hu m) 0 _)
  have lower : L (a.hist t) ≤ v j := by
    have le := small (a.hist t)
    rw [after p _ (by rw [a.len]; exact (le_max_left _ _).trans ht)] at le
    exact le.trans (a.freeze_le
      (a.high_le (v:=v) (m:=l) (hv j).1 (fun n hn => up (last.2 (tail n hn)))) T t)
  have ub : U (.root i) < Window.value p u (.root i) + ε/2 := bound
  have pay : X (a.hist t) ≤ d + u j - v j := good
  have mon : X (.root i) + L (.root i) - U (.root i) ≤
      X (a.hist t) + L (a.hist t) - U (a.hist t) := maintain t
  linarith only [mon,pay,ub,lower,upper,cl]

end Comparison

section Payoffs
open Filter Topology
variable {n : ℕ} (p : Policy (Fin n) A B) (r : Fin n → ℝ)

def rank (i : Fin n) : ℝ := i.val
def label (i : Fin n) : ℝ := rank i + r i

theorem rank_bounds (i : Fin n) : 0 ≤ rank i ∧ rank i ≤ n :=
  ⟨Nat.cast_nonneg _,Nat.cast_le.mpr i.isLt.le⟩

theorem label_bounds (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (i : Fin n) :
    0 ≤ label r i ∧ label r i ≤ (n:ℝ)+1 :=
  ⟨add_nonneg (rank_bounds i).1 (hr i).1,add_le_add (rank_bounds i).2 (hr i).2⟩

theorem rank_mono : Monotone (@rank n) := fun _ _ h => Nat.cast_le.mpr h

theorem label_mono (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) : Monotone (label r) := by
  intro i j le
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  have a : rank i + 1 ≤ rank j := by
    change (i.val:ℝ)+1 ≤ j.val
    exact_mod_cast (show i.val + 1 ≤ j.val from lt)
  unfold label
  linarith [hr i,hr j]

/-- Expected priority payoff, as a difference of two bounded monotone
limits. The corresponding pathwise identity is below. -/
def expected (i : Fin n) : ℝ :=
  Window.value p (label r) (.root i) - Window.value p rank (.root i)

theorem decomposition (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (s : ℕ → Fin n) :
    Path.payoff r s = limsup (label r ∘ s) atTop - limsup (rank ∘ s) atTop := by
  rw [Path.limsup_eq s (label_mono r hr),Path.limsup_eq s rank_mono]
  simp only [Path.payoff,label]
  ring

private theorem forecast_law (i : Fin n) (f : Process (Fin n) A B) (m l : ℕ) :
    (law p i m).avg (forecast p f l) = forecast p f (m+l) (.root i) := by
  induction m generalizing l with
  | zero => rw [Nat.zero_add,Play.initial]
  | succ m ih =>
    rw [show m+1+l = m+(l+1) by omega]
    exact ih (l+1)

private theorem limit_high (i : Fin n) {v : Fin n → ℝ} {b : ℝ}
    (hv : ∀ j, 0 ≤ v j ∧ v j ≤ b) (m : ℕ) :
    Tendsto (fun t => (law p i t).avg (high v m)) atTop (𝓝 (future p (high v m) (.root i))) := by
  have e (t : ℕ) : (law p i t).avg (high v m) = forecast p (high v m) t (.root i) :=
    forecast_law p i _ t 0
  simp only [e]
  exact tendsto_atTop_ciSup (forecast_up p (high_up v m) _)
    ⟨b,by rintro _ ⟨t,rfl⟩; exact (forecast_bound p (high_bound hv m) t _).2⟩

/-- In each finite window, both maxima can be taken at its highest
rank. Their difference is its reward. An empty window pays zero. -/
def amount (m : ℕ) : Process (Fin n) A B :=
  fun h => high (label r) m h - high rank m h

theorem limits (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (i : Fin n) :
    ∃ u : ℕ → ℝ, (∀ m, Tendsto (fun t => (law p i t).avg (amount r m)) atTop (𝓝 (u m))) ∧
      Tendsto u atTop (𝓝 (expected p r i)) := by
  let h := label_bounds r hr
  refine ⟨_,?_,(value_limit p h (.root i)).sub (value_limit p rank_bounds (.root i))⟩
  intro m
  have eq (t : ℕ) : (law p i t).avg (amount r m) =
      (law p i t).avg (high (label r) m) - (law p i t).avg (high rank m) :=
    (law p i t).sub (high (label r) m) (high rank m)
  simp only [eq]
  exact (limit_high p i h m).sub (limit_high p i rank_bounds m)

/-- The finite-window observables stabilise pathwise in the same order
of limits as the finite-tree expectations. -/
theorem realised (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) {i : Fin n} (a : Branch A B i) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ t : ℕ in atTop,
      amount r m (a.hist t) = Path.payoff r a.state := by
  obtain ⟨l,tail⟩ := Path.tail a.state
  let j := Path.last a.state
  have last := Path.last_spec a.state
  filter_upwards [eventually_ge_atTop l] with m hm
  obtain ⟨s,sm,hj⟩ := last.1 m
  filter_upwards [eventually_ge_atTop s] with t ht
  have exactAt (v : Fin n → ℝ) (up : Monotone v) (u : 0 ≤ v j) :
      high v m (a.hist t) = v j := by
    apply le_antisymm (a.high_le u (fun b hb => up (last.2 (tail b (hm.trans hb)))) t)
    have h := a.high_at v sm
    rw [hj] at h
    exact h.trans (a.high_mono v m ht)
  rw [amount,exactAt _ (label_mono r hr) (label_bounds r hr j).1,
    exactAt _ rank_mono (rank_bounds j).1]
  change rank j + r j - rank j = r j
  ring

end Payoffs

end PriceGames.Priority
