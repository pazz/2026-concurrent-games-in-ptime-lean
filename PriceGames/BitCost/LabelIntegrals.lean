import PriceGames.Foundations.Paths
import PriceGames.BitCost.StateNames

/-! Integrals of recurring labels. Each window maximum grows with the
horizon. Their difference need not grow, so take its limit only after
checking the two maxima separately. -/
noncomputable section
namespace PriceGames.Plays
open Play MeasureTheory Filter
open scoped Topology
open Priority

variable {I A B : Type}

def branch (i : I) (ω : ℕ → Move I A B) : Branch A B i where
  hist t := sample i t ω
  start := rfl
  step t := ⟨ω t,rfl⟩

theorem branch_step (i : I) (ω : ℕ → Move I A B) (t : ℕ) :
    ((branch i ω).step t).choose = ω t :=
  (Hist.snoc.inj ((branch i ω).step t).choose_spec).2.symm

/-- A uniform bound and convergence at each fixed starting date. -/
def Regular (i : I) (f : ℕ → Hist I A B → ℝ) : Prop :=
  (∃ C : ℝ, ∀ m h, ‖f m h‖ ≤ C) ∧
  ∀ m (ω : ℕ → Move I A B), ∃ x, Tendsto (fun t => f m (sample i t ω)) atTop (𝓝 x)

namespace Regular
variable {i : I} {f g : ℕ → Hist I A B → ℝ}

theorem rising {C : ℝ} (b : ∀ m h, 0 ≤ f m h ∧ f m h ≤ C)
    (mono : ∀ m (ω : ℕ → Move I A B), Monotone fun t => f m (sample i t ω)) :
    Regular i f := by
  refine ⟨⟨C,fun m h => ?_⟩,fun m ω => ⟨_,tendsto_atTop_ciSup (mono m ω) ?_⟩⟩
  · rw [Real.norm_eq_abs,abs_of_nonneg (b m h).1]
    exact (b m h).2
  · exact ⟨C,by rintro _ ⟨t,rfl⟩; exact (b m _).2⟩

theorem sub (hf : Regular i f) (hg : Regular i g) :
    Regular i (fun m h => f m h - g m h) := by
  obtain ⟨⟨C,b⟩,l⟩ := hf
  obtain ⟨⟨D,c⟩,r⟩ := hg
  refine ⟨⟨C+D,fun m h => (norm_sub_le _ _).trans (add_le_add (b m h) (c m h))⟩,?_⟩
  intro m ω
  obtain ⟨_,hl⟩ := l m ω
  obtain ⟨_,hr⟩ := r m ω
  exact ⟨_,hl.sub hr⟩

theorem undo (hf : Regular i f) (L : ℕ) :
    Regular i (fun m h => Signed.undo L (f m h)) := by
  obtain ⟨⟨C,b⟩,l⟩ := hf
  refine ⟨⟨‖(2:ℝ)^(L+1)‖*C + ‖(2:ℝ)^L‖,?_⟩,?_⟩
  · intro m h
    unfold Signed.undo
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (b m h) (norm_nonneg _)
  · intro m ω
    obtain ⟨x,hx⟩ := l m ω
    exact ⟨_,((Signed.undo_cont L).tendsto x).comp hx⟩

theorem state {n : ℕ} (r : Fin n → ℝ) (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 1)
    (W : Hist I A B → Hist (Fin n) A B)
    (hw : ∀ ω : ℕ → Move I A B, ∃ j : Fin n, ∃ s : Branch A B j,
      ∀ t, W (sample i t ω) = s.hist t) :
    Regular i (fun m h => amount r m (W h)) := by
  have reg (v : Fin n → ℝ) {C : ℝ} (b : ∀ j, 0 ≤ v j ∧ v j ≤ C) :
      Regular i (fun m h => Window.high v m (W h)) := by
    refine rising (fun m h => Window.high_bound b m (W h)) ?_
    intro m ω
    obtain ⟨j,s,hs⟩ := hw ω
    simp only [hs]
    exact s.high_mono v m
  exact (reg _ (label_bounds r hr)).sub (reg _ rank_bounds)

theorem edge [Fintype I] {n : ℕ} (L : Transfer.Labels I A B n) :
    Regular i (Transfer.amount L) := by
  have reg (v : Transfer.State I n → ℝ) {C : ℝ} (b : ∀ j, 0 ≤ v j ∧ v j ≤ C) :
      Regular i (Transfer.high L v) := by
    have hc := (b (Transfer.old L i)).1.trans (b (Transfer.old L i)).2
    apply rising (C:=C)
    · intro m h
      induction h with
      | root => exact ⟨le_rfl,hc⟩
      | snoc h z ih =>
        obtain ⟨a,d,j⟩ := z
        rw [Transfer.high]
        split
        · exact ⟨ih.1.trans (le_max_left _ _),max_le ih.2 (b _).2⟩
        · exact ih
    · intro m ω
      apply monotone_nat_of_le_succ
      intro t
      rw [sample_succ]
      obtain ⟨a,d,j⟩ := ω t
      rw [Transfer.high]
      split
      · exact le_max_left _ _
      · exact le_rfl
  exact (reg _ (label_bounds _ (Transfer.prizes_unit L))).sub (reg _ rank_bounds)

end Regular

section Limits
variable [Fintype I] [Fintype A] [Fintype B]
  [DecidableEq I] [DecidableEq A] [DecidableEq B]
  [MeasurableSpace I] [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass I] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [Nonempty A] [Nonempty B]
  (p : Policy I A B) (i : I)

theorem window_integral {f : ℕ → Hist I A B → ℝ} (hf : Regular i f)
    (r : (ℕ → Move I A B) → ℝ)
    (h : ∀ ω, ∀ᶠ m in atTop, ∀ᶠ t in atTop, f m (sample i t ω) = r ω) :
    HasExpectation (paths p i) r
      (limUnder atTop fun m => limUnder atTop fun t => (law p i t).avg (f m)) := by
  obtain ⟨⟨C,b⟩,l⟩ := hf
  choose g hg using l
  apply two_limits p i (fun m _ => f m) g r C (fun m _ => b m) hg
  intro ω
  apply tendsto_const_nhds.congr'
  filter_upwards [h ω] with m hm
  exact (tendsto_nhds_unique (hg m ω) (tendsto_const_nhds.congr' (hm.mono fun _ ht => ht.symm))).symm

end Limits

section Ranked
variable {A B : Type} [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B]
  [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSingletonClass A] [MeasurableSingletonClass B]
  [Nonempty A] [Nonempty B] {n : ℕ}

theorem ranked (p : Policy (Fin n) A B) (r : Fin n → ℝ)
    (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 1) (i : Fin n) :
    HasExpectation (paths p i) (fun ω => Path.payoff r (branch i ω).state)
      (Priority.expected p r i) := by
  obtain ⟨u,hu,he⟩ := Priority.limits p r hr i
  have hf : Regular i (amount (A:=A) (B:=B) r) :=
    Regular.state r hr id (fun ω => ⟨i,branch i ω,fun _ => rfl⟩)
  have e := window_integral p i hf (fun ω => Path.payoff r (branch i ω).state)
    (fun ω => Priority.realised r hr (branch i ω))
  simpa only [fun m => (hu m).limUnder_eq,he.limUnder_eq] using e

end Ranked

open Unranked

open Classical in
/-- Apply the objective to the original unsorted sequence of fields. -/
def result (o : Sorting.Objective) (s : ℕ → Sorting.Field) : ℝ :=
  match o with
  | .parity => if ∃ q, IsLeast {k | Path.recurs (Sorting.priority ∘ s) k} q ∧ Even q then 1 else 0
  | .liminf => liminf (Sorting.label ∘ s) atTop
  | .limsup => limsup (Sorting.label ∘ s) atTop

def wins {Ω : Type} (s : Ω → ℕ → Sorting.Field) :=
  {ω | ∃ q, IsLeast {k | Path.recurs (Sorting.priority ∘ s ω) k} q ∧ Even q}

/-- For either source of priorities, expectation is the probability
that the least infinitely recurring priority is even. -/
theorem parity {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s : Ω → ℕ → Sorting.Field} {x : ℝ}
    (h : HasExpectation μ (fun ω => result .parity (s ω)) x) :
    MeasurableSet (wins s) ∧ x = μ.real (wins s) := by
  classical
  have hm : MeasurableSet (wins s) := by
    have e : wins s = {ω | result .parity (s ω) = 1} := by
      ext ω
      simp [wins,result]
    rw [e]
    exact h.measurable (measurableSet_singleton (1:ℝ))
  have e : (fun ω => result .parity (s ω)) = (wins s).indicator (fun _ => (1:ℝ)) := by
    funext ω
    simp only [result,Set.indicator,wins,Set.mem_setOf_eq]
  refine ⟨hm,?_⟩
  rw [h.eq,e,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]

theorem spec_eq {o : Sorting.Objective} {s : ℕ → Sorting.Field} {z : ℝ}
    (hs : o.Spec s z) : z = result o s := by
  cases o with
  | parity =>
    rw [result]
    split
    · exact hs.2.mpr (by assumption)
    · rename_i h
      exact hs.1.resolve_right (fun e => h (hs.2.mp e))
  | liminf => exact Eq.symm hs
  | limsup => exact Eq.symm hs

def arcs (i : I) (ω : ℕ → Move I A B) (t : ℕ) : Transfer.Edge I A B :=
  ((sample i t ω).state,ω t)

variable {o : Sorting.Objective} {q : Packet}
  {P : Game q.1.1.I q.1.1.A q.1.1.B} (h : Valid o q P)
  (i : q.1.1.I) (σ : Play.Max q.1.1.I q.1.1.A q.1.1.B) (τ : Play.Min q.1.1.I q.1.1.A q.1.1.B)

theorem state_regular : Regular i (Rename.window h) :=
  Regular.state (stateGame h).pay (stateGame h).range (Rename.history (stateOrder o q))
    (fun ω => ⟨_,Rename.branch (stateOrder o q) (branch i ω),fun _ => rfl⟩)

theorem state : HasExpectation (paths (play P σ τ) i)
    (fun ω => result o (stateField q ∘ (branch i ω).state)) (Rename.original h i σ τ) := by
  apply window_integral (play P σ τ) i (state_regular h i)
  intro ω
  exact (Rename.realised h (branch i ω)).mono fun _ hm => hm.mono fun _ ht => spec_eq ht

theorem edge : HasExpectation (paths (play P σ τ) i)
    (fun ω => result o (arcField q ∘ arcs i ω)) (Transfer.payoff (labels h) P i σ τ) := by
  apply window_integral (play P σ τ) i (Regular.edge (labels h))
  intro ω
  have hr := Transfer.realised (labels h) (branch i ω)
  have e : Transfer.ranks (labels h) (branch i ω) = (labels h).order ∘ arcs i ω := by
    funext t
    simp only [Transfer.ranks,branch_step]
    rfl
  rw [e] at hr
  exact hr.mono fun _ hm => hm.mono fun _ ht => ht.trans (spec_eq (edge_paths h (arcs i ω)))

section SignedLabels
variable (k : Signed.Kind) (a : Signed.Admissible q P)

theorem signed_state : HasExpectation (paths (play P σ τ) i)
    (fun ω => Signed.limit k (Signed.value ∘ stateField q ∘ (branch i ω).state))
    (Signed.score (Unranked.length q) P
      (Rename.window (q:=Signed.normalize q) (Signed.normalized k a)) i σ τ) := by
  apply window_integral (play P σ τ) i
    ((state_regular (q:=Signed.normalize q) (Signed.normalized k a) i).undo (Unranked.length q))
  exact fun ω => Rename.signed_realised k a (branch i ω)

theorem signed_edge : HasExpectation (paths (play P σ τ) i)
    (fun ω => Signed.limit k (Signed.value ∘ arcField q ∘ arcs i ω))
    (Signed.score (Unranked.length q) P
      (Transfer.amount (labels (q:=Signed.normalize q) (Signed.normalized k a))) i σ τ) := by
  apply window_integral (play P σ τ) i
    ((Regular.edge (labels (q:=Signed.normalize q) (Signed.normalized k a))).undo (Unranked.length q))
  intro ω
  have he := Signed.edge_realised k a (branch i ω)
  simp only [branch_step] at he
  exact he

end SignedLabels
end PriceGames.Plays
