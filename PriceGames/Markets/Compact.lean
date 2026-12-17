import PriceGames.Markets.Market
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Existence and uniqueness of the lexicographic LP answer, as a real vector. -/
noncomputable section
open Finset
namespace PriceGames.Market
variable {I E O : Type*}

theorem continuous_read (s : Slot I) : Continuous (fun p => s.read p) := by
  cases s with
  | cash => exact continuous_const
  | up i => exact continuous_apply i
  | down i => exact (continuous_apply i).neg

theorem continuous_topVal {X : Type*} [TopologicalSpace X] [Fintype O] [Nonempty O]
    (f : O → X → ℝ) (hf : ∀ o, Continuous (f o)) :
    Continuous (fun p => topVal (fun o => f o p)) := by
  classical
  suffices h : ∀ (S : Finset O) (hs : S.Nonempty),
      Continuous (fun p => S.sup' hs (fun o => f o p)) from h univ univ_nonempty
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert o S ho ih =>
    intro h
    by_cases hn : S.Nonempty
    · simp only [sup'_insert hn]
      exact (hf o).max (ih hn)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hn
      simpa using hf o

theorem continuous_cost [Fintype E] [Fintype O] [Nonempty O]
    (s : E → O → Slot I) (w : E → ℝ) (b : E → O → ℝ) : Continuous (cost s w b) := by
  apply continuous_finset_sum
  intro e _
  exact continuous_const.mul (continuous_topVal (fun o p => b e o + (s e o).read p)
    (fun o => continuous_const.add (continuous_read _)))

variable [LinearOrder I]

theorem compact_first (S : Finset I) {X : Set (I → ℝ)}
    (hc : IsCompact X) (hn : X.Nonempty) :
    ∃ p ∈ X, ∀ x ∈ X, ∀ i ∈ S, (∀ j, j < i → x j = p j) → p i ≤ x i := by
  induction S using Finset.strongInductionOn generalizing X with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let i := S.min' h
      obtain ⟨q,hq,hopt⟩ := hc.exists_isMinOn hn (continuous_apply i).continuousOn
      let Y := X ∩ {x | x i = q i}
      have hy : IsCompact Y := hc.inter_right (isClosed_eq (continuous_apply i) continuous_const)
      obtain ⟨p,hp,he⟩ := ih _ (erase_ssubset (min'_mem _ h)) hy ⟨q,hq,rfl⟩
      refine ⟨p,hp.1,?_⟩
      intro x hx j hj hl
      have hpi : p i = q i := hp.2
      rcases (min'_le S j hj).eq_or_lt with e | ht
      · change i = j at e
        subst j
        rw [hpi]
        exact isMinOn_iff.mp hopt x hx
      · exact he x ⟨hx,(hl i ht).trans hpi⟩ j (mem_erase.mpr ⟨ne_of_gt ht,hj⟩) hl
    · obtain ⟨p,hp⟩ := hn
      exact ⟨p,hp,fun _ _ i hi => (h ⟨i,hi⟩).elim⟩

variable [Fintype I]

theorem compact_lex {B : (I → ℝ) → Prop} {F : (I → ℝ) → ℝ}
    (hc : IsCompact {p | B p}) (hn : ∃ p, B p) (hf : Continuous F) :
    ∃ p, LexMin B F p := by
  obtain ⟨q,hq,hopt⟩ := hc.exists_isMinOn hn hf.continuousOn
  obtain ⟨p,hp,h⟩ := compact_first univ
    (hc.inter_right (isClosed_le hf (continuous_const (y:=F q)))) ⟨q,hq,le_refl (F q)⟩
  have hle : F p ≤ F q := hp.2
  exact ⟨p,hp.1,fun x hx => hle.trans (isMinOn_iff.mp hopt x hx),
    fun x hx he i => h x ⟨hx,he.trans hle⟩ i (mem_univ i)⟩

theorem LexMin.unique {B : (I → ℝ) → Prop} {F : (I → ℝ) → ℝ} {p q : I → ℝ}
    (hp : LexMin B F p) (hq : LexMin B F q) : p = q := by
  have h := no_move (v:=q-p) hp hq (by simpa using hq.mem)
    (by simpa using hp.mem) (by simp [add_comm])
  exact sub_eq_zero.mp (funext h : q - p = 0) |>.symm

/-- A compact initial sublevel set suffices even on the entire space. -/
theorem global_lex {F : (I → ℝ) → ℝ} (hf : Continuous F)
    (bound : ∃ L U : I → ℝ, ∀ p, F p ≤ F 0 → p ∈ Set.Icc L U) :
    ∃ p, LexMin (fun _ => True) F p := by
  obtain ⟨L,U,hb⟩ := bound
  have hc := (isCompact_Icc (a:=L) (b:=U)).of_isClosed_subset
    (isClosed_le hf (continuous_const (y:=F 0))) (fun p h => hb p h)
  obtain ⟨p,hp⟩ := compact_lex hc ⟨0,le_rfl⟩ hf
  have h0 : F p ≤ F 0 := hp.mem
  refine ⟨p,trivial,?_,fun x _ hx => hp.lex x (hx.trans h0) hx⟩
  intro x _
  rcases le_total (F x) (F 0) with h|h
  · exact hp.opt x h
  · exact h0.trans h

end PriceGames.Market
