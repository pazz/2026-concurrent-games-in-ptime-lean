import PriceGames.Priority.Polynomials
import PriceGames.Main.Discounting.RowWins
import PriceGames.Main.Discounting.Multilinear

/-! The tight inequalities in Appendix C.3. Expanding the determinant
of the Gram matrix of all tight rows selects a square invertible subsystem.
The smaller determinant gives the degree and norm used in the paper. -/
noncomputable section
namespace PriceGames.Priority
open Finset
open Patience (dot Feasible TrivialKernel gram RowWins coeff rhs detBits)

namespace Basis
variable {V C : Type*} [Fintype V] [DecidableEq V]

def rows (A : C → V → ℝ) (t : V → C) : Matrix V V ℝ := Matrix.of (fun i => A (t i))

theorem select [Fintype C] {A : C → V → ℝ} {b : C → ℝ}
    (ha : TrivialKernel A) (h : ∃ u, Feasible A b u) :
    ∃ t : V → C, (rows A t).det ≠ 0 ∧
      ∃ u, Feasible A b u ∧ (rows A t).mulVec u = b ∘ t := by
  classical
  obtain ⟨u,hu,hr⟩ := Patience.rigid ha h
  let S := univ.filter (fun j => dot (A j) u = b j)
  have hd : (gram S A).det ≠ 0 := by
    apply Patience.det_ne_zero
    intro d he
    exact hr d fun j hj => Patience.gram_kernel he j (mem_filter.mpr ⟨mem_univ _,hj⟩)
  let pick (a : V → S) := fun i => (a i).val
  have e (i j : V) : gram S A i j = ∑ k : S, A k.val i * A k.val j := by
    simp [gram]
    exact (sum_attach S (fun k => A k i * A k j)).symm
  have expand : (gram S A).det =
      ∑ a : V → S, (∏ i, A (a i).val i) * (rows A (pick a)).det := by
    simp only [Patience.by_rows, e, mul_sum]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun a σ =>
      (∏ i, A (a i).val i) * (((Equiv.Perm.sign σ:ℤ):ℝ) *
        ∏ i, rows A (pick a) i (σ i)))]
    apply sum_congr rfl
    intro σ _
    rw [Fintype.prod_sum (fun i (k : S) => A k.val i * A k.val (σ i)), mul_sum]
    apply sum_congr rfl
    intro a _
    rw [prod_mul_distrib]
    exact mul_left_comm _ _ _
  have nz : ∃ a : V → S, (rows A (pick a)).det ≠ 0 := by
    apply Classical.byContradiction
    intro hn
    apply hd
    rw [expand]
    apply sum_eq_zero
    intro a _
    have hz : (rows A (pick a)).det = 0 := not_ne_iff.mp (fun hz => hn ⟨a,hz⟩)
    rw [hz, mul_zero]
  obtain ⟨a,ha⟩ := nz
  refine ⟨pick a,ha,u,hu,?_⟩
  funext i
  exact (mem_filter.mp (a i).property).2

def num (A : C → V → ℝ) (b : C → ℝ) (t : V → C) :=
  (rows A t).cramer (b ∘ t)

def slack (A : C → V → ℝ) (b : C → ℝ) (t : V → C) (j : C) :=
  dot (A j) (num A b t) - b j * (rows A t).det

theorem identity {A : C → V → ℝ} (b : C → ℝ) {t : V → C}
    (hd : (rows A t).det ≠ 0) (j : C) :
    slack A b t j / (rows A t).det =
      dot (A j) (fun i => num A b t i / (rows A t).det) - b j := by
  rw [slack, sub_div, mul_div_cancel_right₀ _ hd]
  simp only [dot, div_eq_mul_inv, sum_mul, mul_assoc]

theorem obtain_slacks [Fintype C] {A : C → V → ℝ} {b : C → ℝ}
    (ha : TrivialKernel A) (h : ∃ u, Feasible A b u) :
    ∃ t : V → C, (rows A t).det ≠ 0 ∧
      ∀ j, 0 ≤ slack A b t j / (rows A t).det := by
  obtain ⟨t,hd,u,hu,he⟩ := select ha h
  have hi : Function.Injective (rows A t).mulVec := by
    rw [Matrix.mulVec_injective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact hd
  have hn : num A b t = (rows A t).det • u := by
    apply hi
    rw [num,Matrix.mulVec_cramer,Matrix.mulVec_smul,he]
  have eq : (fun i => num A b t i / (rows A t).det) = u := by
    funext i
    rw [hn,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ hd]
  refine ⟨t,hd,fun j => ?_⟩
  rw [identity b hd,eq,sub_nonneg]
  exact hu j

variable {n d U : ℕ} {A : (Fin n → ℝ) → C → V → ℝ} {b : C → ℝ}

theorem den_bound (ha : ∀ j i, Bounded d U (fun z => A z j i)) (t : V → C) :
    Bounded (d*Fintype.card V) (detBits (Fintype.card V) U)
      (fun z => (rows (A z) t).det) :=
  Bounded.det (fun i j => ha (t i) j)

theorem num_bound (ha : ∀ j i, Bounded d U (fun z => A z j i))
    (hb : ∀ j, Bounded (n:=n) d U (fun _ => b j)) (t : V → C) (i : V) :
    Bounded (d*Fintype.card V) (detBits (Fintype.card V) U)
      (fun z => num (A z) b t i) := by
  simp only [num, Matrix.cramer_apply]
  apply Bounded.det
  intro k l
  by_cases e : l = i
  · simp only [Matrix.updateCol_apply,e,if_true]
    exact hb (t k)
  · simp only [Matrix.updateCol_apply,e,if_false]
    exact ha (t k) l

theorem slack_bound (ha : ∀ j i, Bounded d U (fun z => A z j i))
    (hb : ∀ j, Bounded (n:=n) d U (fun _ => b j)) (t : V → C) (j : C) :
    Bounded (d + d*Fintype.card V)
      (width (Fintype.card V) + (U + detBits (Fintype.card V) U) + 1)
      (fun z => slack (A z) b t j) := by
  have h1 := Bounded.total (f:=fun z i => A z j i * num (A z) b t i)
    (fun i => (ha j i).mul (num_bound ha hb t i))
  exact h1.sub (((hb j).mul (den_bound ha t)).up le_rfl (Nat.le_add_left _ _))

/-- The degree and coefficient budget in Appendix C.3. -/
def cutoff (R U : ℕ) := detBits R U + U + width (R+1) + 2

theorem transport [Fintype C] (ha : ∀ j i, Bounded d U (fun z => A z j i))
    (hb : ∀ j, Bounded (n:=n) d U (fun _ => b j)) {x y : Fin n → ℝ}
    (hx : Region (d*(Fintype.card V+1)) (cutoff (Fintype.card V) U) 0 x)
    (hy : Region (d*(Fintype.card V+1)) (cutoff (Fintype.card V) U) 0 y)
    (hr : TrivialKernel (A x)) (hex : ∃ u, Feasible (A x) b u) :
    ∃ u, Feasible (A y) b u := by
  let R := Fintype.card V
  obtain ⟨t,hne,hs⟩ := obtain_slacks hr hex
  have hD : d*R ≤ d*(R+1) := Nat.mul_le_mul_left _ (Nat.le_succ R)
  have hB : detBits R U + 1 ≤ cutoff R U := by unfold cutoff; omega
  have hd := den_bound ha t
  have hY := hd.nonzero hD hB hx hy hne
  refine ⟨fun i => num (A y) b t i / (rows (A y) t).det,fun j => ?_⟩
  rw [← sub_nonneg, ← identity b hY j]
  have hW : width R ≤ width (R+1) := by
    by_cases hr : R = 0
    · rw [hr]; simp [width]
    · exact Nat.succ_le_of_lt ((Nat.log2_lt hr).mpr
        ((Nat.le_succ R).trans_lt (lt_width (R+1))))
  have hD' : d+d*R ≤ d*(R+1) := by rw [Nat.mul_succ,add_comm]
  have hB' : width R+(U+detBits R U)+1+1 ≤ cutoff R U := by unfold cutoff; omega
  have hS := slack_bound ha hb t j
  have ns := hS.nonneg hD' hB' hx hy
  have nd := hd.nonneg hD hB hx hy
  have ps := not_congr (hS.same hD' hB' hx hy)
  have pd := not_congr (hd.same hD hB hx hy)
  simp only [not_lt] at ps pd
  rw [div_nonneg_iff, ← ns, ← nd, ← ps, ← pd, ← div_nonneg_iff]
  exact hs j

/-- A strictly winning row mixture at one point gives a strictly winning
mixture at every point of the same region. -/
theorem propagate {A B : Type*} [Fintype A] [Fintype B] [Nonempty B]
    {W : (Fin n → ℝ) → A → B → ℝ}
    (h : ∀ i j, Bounded d U (fun z => W z i j)) {x y : Fin n → ℝ}
    (hx : Region (d*(Fintype.card A+1)) (cutoff (Fintype.card A) U) 0 x)
    (hy : Region (d*(Fintype.card A+1)) (cutoff (Fintype.card A) U) 0 y)
    (hw : RowWins (W x)) : RowWins (W y) := by
  classical
  have ha (j : A ⊕ B) (i : A) : Bounded d U (fun z => coeff (W z) j i) := by
    cases j with
    | inl a =>
      by_cases e : i = a
      · simpa [coeff,e] using Bounded.one (n:=n) d U
      · simpa [coeff,e] using Bounded.zero (n:=n) d U
    | inr b => exact h i b
  have hb (j : A ⊕ B) : Bounded (n:=n) d U (fun _ => rhs j) := by
    cases j
    · exact Bounded.zero _ _
    · exact Bounded.one _ _
  exact Patience.row_iff.mpr (transport (A:=fun z => coeff (W z)) ha hb hx hy
    (Patience.pointed _) (Patience.row_iff.mp hw))

end Basis
end PriceGames.Priority
