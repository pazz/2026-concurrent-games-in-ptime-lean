import PriceGames.Markets.BoxVertex

/-!
An explicit LP for the grouped market. The formulation uses one epigraph
variable per key, all constraints have integer right hand side and signed
unit coefficients, and only the objective depends on the accounts.
-/
noncomputable section
namespace PriceGames.Local
open Market Finset

variable {I O : Type*} {r : ℕ}

structure Feasible (x : I → ℝ) (u : Key I O r → ℝ) : Prop where
  bounds : ∀ i, -(r:ℝ) ≤ x i ∧ x i ≤ r
  epi : ∀ e o, constant e o + (plane e o).read x ≤ u e

theorem Feasible.in_box {x : I → ℝ} {u : Key I O r → ℝ} (h : Feasible x u) :
    Box 0 r x := fun i => by simpa [abs_le] using h.bounds i

variable [Fintype O] [Nonempty O]

def exactGraph (r : ℕ) (x : I → ℝ) (e : Key I O r) :=
  utility (plane e) (constant e) x

theorem graph {x : I → ℝ} (h : Box 0 r x) : Feasible x (exactGraph (O:=O) r x) := by
  refine ⟨fun i => by simpa [abs_le] using h i,fun e o => ?_⟩
  exact le_topVal (fun j => constant e j + (plane e j).read x) o

variable [Fintype I] [LinearOrder I] [DecidableEq O]

def obj (w u : Key I O r → ℝ) := ∑ e, w e * u e

structure Optimum (w : Key I O r → ℝ) (x : I → ℝ) (u : Key I O r → ℝ) : Prop where
  feasible : Feasible x u
  minimum : ∀ y v, Feasible y v → obj w u ≤ obj w v
  lex : ∀ y v, Feasible y v → obj w v ≤ obj w u → ∀ i, (∀ j, j < i → y j = x j) → x i ≤ y i

omit [LinearOrder I] in
theorem dominates {w : Key I O r → ℝ} (hw : ∀ e, 0 ≤ w e)
    {x : I → ℝ} {u : Key I O r → ℝ} (h : Feasible x u) :
    cost plane w constant x ≤ obj w u :=
  sum_le_sum (fun e _ => mul_le_mul_of_nonneg_left (topVal_le (h.epi e)) (hw e))

theorem small_opt {w : Key I O r → ℝ} (hw : ∀ e, 0 ≤ w e) :
    Optimum w (small w) (exactGraph r (small w)) := by
  have h := small_spec w
  refine ⟨graph h.mem,fun y v hy => (h.opt _ hy.in_box).trans (dominates hw hy),?_⟩
  exact fun y v hy hv => h.lex _ hy.in_box ((dominates hw hy).trans hv)

theorem optimum_price {w : Key I O r → ℝ} (hw : ∀ e, 0 ≤ w e)
    {x : I → ℝ} {u : Key I O r → ℝ} (h : Optimum w x u) :
    x = small w := by
  have hs : LexMin (Box 0 r) (cost plane w constant) x := by
    refine ⟨h.feasible.in_box,?_,?_⟩
    · exact fun y hy => (dominates hw h.feasible).trans (h.minimum _ _ (graph hy))
    · intro y hy hc
      exact h.lex y _ (graph hy) (hc.trans (dominates hw h.feasible))
  exact hs.unique (small_spec w)

theorem price_bits {w : Key I O r → ℝ} (hw : ∀ e, 0 ≤ w e)
    {x : I → ℝ} {u : Key I O r → ℝ} (h : Optimum w x u) (i : I) :
    ∃ z : ℤ, 2*x i = (z:ℝ) ∧ |z| ≤ 2*(r:ℤ) := by
  rw [optimum_price hw h]
  exact half_integral hw i

end PriceGames.Local
