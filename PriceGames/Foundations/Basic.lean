import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
Finite maxima and exact order conventions used throughout the proofs.
All prices and payments have real semantics. Running-time claims are stated separately.
-/

noncomputable section
open Finset
namespace PriceGames

variable {I : Type*} [Fintype I] [Nonempty I]

def topVal (v : I → ℝ) : ℝ := univ.sup' univ_nonempty v

theorem le_topVal (v : I → ℝ) (i : I) : v i ≤ topVal v :=
  Finset.le_sup' v (mem_univ i)

theorem topVal_le {v : I → ℝ} {c : ℝ} (h : ∀ i, v i ≤ c) : topVal v ≤ c :=
  Finset.sup'_le _ _ fun i _ => h i

theorem topVal_at (v : I → ℝ) : ∃ i, v i = topVal v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' univ_nonempty v
  exact ⟨i, hi.symm⟩

theorem topVal_mono {u v : I → ℝ} (h : ∀ i, u i ≤ v i) : topVal u ≤ topVal v :=
  topVal_le fun i => (h i).trans (le_topVal v i)

theorem topVal_shift (u : I → ℝ) (c : ℝ) :
    topVal (fun i => u i + c) = topVal u + c := by
  obtain ⟨i, hi⟩ := topVal_at u
  apply le_antisymm
  · exact topVal_le fun j => add_le_add_right (le_topVal u j) _
  · rw [← hi]
    exact le_topVal (fun j => u j + c) i

end PriceGames
