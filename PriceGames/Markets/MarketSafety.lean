import PriceGames.Markets.Market
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A finite-gap argument gives the market's budget inequality and also
the only vertex fact needed for sparse exact reconstruction.
-/

noncomputable section
open Finset
namespace PriceGames.Market
variable {I E O : Type*} [Fintype O] [Nonempty O]

def Active (s : O → Slot I) (b : O → ℝ) (p : I → ℝ) (o : O) : Prop :=
  b o + (s o).read p = utility s b p

instance (s : O → Slot I) (b : O → ℝ) (p : I → ℝ) (o : O) :
    Decidable (Active s b p o) := by unfold Active; infer_instance

theorem active_exists (s : O → Slot I) (b : O → ℝ) (p : I → ℝ) :
    ∃ o, Active s b p o := topVal_at (fun o => b o + (s o).read p)

def UnitDir (v : I → ℝ) : Prop := ∀ i, |v i| ≤ 1

theorem read_unit {v : I → ℝ} (hv : UnitDir v) (s : Slot I) : |s.read v| ≤ 1 := by
  cases s with
  | cash => simp [Slot.read]
  | up i => exact hv i
  | down i => simpa [Slot.read] using hv i

/-- Gain is the least favorable payment among all maximizing options. -/
def gain (s : O → Slot I) (b : O → ℝ) (p v : I → ℝ) :=
  -topVal (fun o => if Active s b p o then (s o).read v else -1)

theorem gain_le {s : O → Slot I} {b : O → ℝ} {p : I → ℝ} (v : I → ℝ)
    {o : O} (ho : Active s b p o) : (s o).read v ≤ -gain s b p v := by
  have h := le_topVal (fun j => if Active s b p j then (s j).read v else -1) o
  simpa only [gain,neg_neg,if_pos ho] using h

theorem gain_at (s : O → Slot I) (b : O → ℝ) (p : I → ℝ) {v : I → ℝ} (hv : UnitDir v) :
    ∃ o, Active s b p o ∧ gain s b p v = -(s o).read v := by
  obtain ⟨o,ho⟩ := topVal_at (fun j => if Active s b p j then (s j).read v else -1)
  change ∃ o, _ ∧ -topVal _ = _
  by_cases ha : Active s b p o
  · exact ⟨o,ha,by rw [← ho, if_pos ha]⟩
  · obtain ⟨i,hi⟩ := active_exists s b p
    have ht := gain_le v hi
    unfold gain at ht
    rw [neg_neg,← ho,if_neg ha] at ht
    exact ⟨i,hi,by rw [← ho, if_neg ha, le_antisymm ht (abs_le.mp (read_unit hv _)).1]⟩

theorem gain_range (s : O → Slot I) (b : O → ℝ) (p : I → ℝ) {v : I → ℝ} (hv : UnitDir v) :
    -1 ≤ gain s b p v ∧ gain s b p v ≤ 1 := by
  obtain ⟨o,_,he⟩ := gain_at s b p hv
  rw [← abs_le,he,abs_neg]
  exact read_unit hv _

variable [Fintype E]

/-- One positive step works simultaneously for all directions in the cube. -/
theorem choose_step (s : E → O → Slot I) (b : E → O → ℝ) (p : I → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e o, ¬ Active (s e) (b e) p o →
      b e o + (s e o).read p + 2*δ ≤ utility (s e) (b e) p := by
  let gap := fun a : E × O =>
    if Active (s a.1) (b a.1) p a.2 then (1:ℝ)
    else (utility (s a.1) (b a.1) p - (b a.1 a.2 + (s a.1 a.2).read p))/2
  have pos (a : E × O) : 0 < gap a := by
    dsimp [gap]
    split
    · exact one_pos
    · rename_i h
      have hl := lt_of_le_of_ne
        (le_topVal (fun j => b a.1 j + (s a.1 j).read p) a.2) h
      exact div_pos (sub_pos.mpr hl) (by norm_num)
  by_cases h : (univ : Finset (E × O)).Nonempty
  · obtain ⟨a,_,ha⟩ := exists_min_image univ gap h
    refine ⟨gap a,pos a,?_⟩
    intro e o ho
    have ht := ha (e,o) (mem_univ _)
    change gap a ≤ if Active (s e) (b e) p o then _ else _ at ht
    rw [if_neg ho] at ht
    linarith
  · exact ⟨1,one_pos,fun e o => (h ⟨(e,o),mem_univ _⟩).elim⟩

theorem utility_move {s : O → Slot I} {b : O → ℝ} {p v : I → ℝ} (hv : UnitDir v)
    {δ : ℝ} (hd : 0 < δ) (hstep : ∀ o, ¬ Active s b p o →
      b o + (s o).read p + 2*δ ≤ utility s b p) :
    utility s b (p + (fun i => δ * v i)) ≤ utility s b p + δ * (-gain s b p v) := by
  apply topVal_le
  intro o
  have h : (s o).read (fun i => δ * v i) = δ * (s o).read v := by
    cases s o <;> simp [Slot.read]
  rw [read_add,h]
  by_cases ho : Active s b p o
  · unfold Active at ho
    linarith only [ho,mul_le_mul_of_nonneg_left (gain_le v ho) hd.le]
  · linarith only [hstep o ho,
      mul_le_mul_of_nonneg_left (abs_le.mp (read_unit hv (s o))).2 hd.le,
      mul_le_mul_of_nonneg_left (gain_range s b p hv).2 hd.le]

theorem step_cost
    {s : E → O → Slot I} {b : E → O → ℝ} {w : E → ℝ}
    (hw : ∀ e, 0 ≤ w e) {p v : I → ℝ} (hv : UnitDir v)
    (ht : ∀ e i j, Active (s e) (b e) p i → Active (s e) (b e) p j →
      (s e i).read v = (s e j).read v) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      let u := fun i => δ * v i
      cost s w b (p+u) + cost s w b (p-u) ≤ cost s w b p + cost s w b p := by
  obtain ⟨a,ha,hs⟩ := choose_step s b p
  let δ := min 1 a
  have hd : 0 < δ := lt_min one_pos ha
  let u := fun i => δ * v i
  have hg e o (h : ¬Active (s e) (b e) p o) :
      b e o + (s e o).read p + 2*δ ≤ utility (s e) (b e) p := by
    linarith only [hs e o h,show δ ≤ a from min_le_right _ _]
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  have hn : UnitDir (-v) := fun i => by simpa using hv i
  have he : (fun i => δ * (-v) i) = -u := by funext i; simp [u]
  change cost s w b (p+u) + cost s w b (p-u) ≤ _
  unfold cost
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw e)
  have hl := utility_move hv hd (hg e)
  have hr := utility_move hn hd (hg e)
  obtain ⟨i,hi,ei⟩ := gain_at (s e) (b e) p hv
  obtain ⟨j,hj,ej⟩ := gain_at (s e) (b e) p hn
  have hj' : (s e j).read (-v) = -(s e j).read v := by cases s e j <;> simp [Slot.read]
  rw [he,← sub_eq_add_neg,ej,hj',← ht e i j hi hj] at hr
  rw [ei] at hl
  dsimp [u] at *
  linarith only [hl,hr]

variable [LinearOrder I]
variable {s : E → O → Slot I} {w : E → ℝ} {b : E → O → ℝ} {p v : I → ℝ}

theorem fair (hw : ∀ e, 0 ≤ w e) (hp : LexMin (fun _ => True) (cost s w b) p)
    (hv : UnitDir v) : (∑ e, w e * gain (s e) (b e) p v) ≤ 0 := by
  obtain ⟨δ,hd,hs⟩ := choose_step s b p
  have h := hp.opt (p + fun i => δ * v i) trivial
  have hi : cost s w b (p + fun i => δ * v i) ≤
      ∑ e, (w e * utility (s e) (b e) p - δ * (w e * gain (s e) (b e) p v)) := by
    apply sum_le_sum
    intro e _
    linarith only [mul_le_mul_of_nonneg_left (utility_move hv hd (hs e)) (hw e)]
  rw [sum_sub_distrib,← mul_sum] at hi
  have hh := h.trans hi
  unfold cost at hh
  apply le_of_mul_le_mul_left _ hd
  linarith only [hh]

/-- A line preserving every active tie would contradict the lexicographic choice. -/
theorem flat [Fintype I] (hw : ∀ e, 0 ≤ w e)
    (hp : LexMin (fun _ => True) (cost s w b) p) (hv : UnitDir v)
    (ht : ∀ e i j, Active (s e) (b e) p i → Active (s e) (b e) p j →
      (s e i).read v = (s e j).read v) : ∀ i, v i = 0 := by
  obtain ⟨δ,hd,_,hi⟩ := step_cost hw hv ht
  intro i
  exact (mul_eq_zero.mp (no_move hp hp trivial trivial hi i)).resolve_left hd.ne'

end PriceGames.Market
