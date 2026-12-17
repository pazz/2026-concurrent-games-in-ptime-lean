import PriceGames.BitCost.Sorting

/-! Bit costs of constructing the forward and inverse rank tables.
The charge is for two scans, signed products, comparison, tie breaking,
counting and copying. All arithmetic is charged at cubic cost. -/
namespace PriceGames.Priority.Sorting
open Finset Filter

def digits (x : Field) := width x.1 + width x.2

theorem reward_size (o : Objective) (x : Field) : digits (reward o x) ≤ digits x := by
  cases o with
  | parity =>
    simp only [reward,digits]
    split <;> simp [width, show Nat.log2 1 = 0 from Nat.log2_two_pow (n:=0)] <;> omega
  | liminf | limsup => exact le_rfl

theorem top_size (o : Objective) (x : Field) :
    width (top o x).natAbs ≤ digits x + 2 := by
  have h : (top o x).natAbs ≤ x.1 + x.2 := by
    cases o with
    | parity => simpa only [top,priority,Int.natAbs_neg,Int.natAbs_natCast] using Int.natAbs_sub_le (x.1:ℤ) x.2
    | liminf | limsup => simp [top]
  exact (Count.width_mono h).trans
    (((Patience.Fits.direct x.1).add (Patience.Fits.direct x.2)).bound)

theorem bot_size (o : Objective) (x : Field) : width (bot o x) ≤ digits x := by
  have h : bot o x ≤ max 1 x.2 := by cases o <;> simp [bot]
  refine (Count.width_mono h).trans ?_
  rcases le_total 1 x.2 with h'|h'
  · rw [max_eq_right h']; exact Nat.le_add_left _ _
  · rw [max_eq_left h']; simp [digits,width,show Nat.log2 1 = 0 from Nat.log2_two_pow (n:=0)]; omega

theorem product_size (o : Objective) (x y : Field) :
    width (cross o x y).natAbs ≤ digits x + digits y + 3 := by
  rw [cross,Int.natAbs_mul,Int.natAbs_natCast]
  have ht := top_size o x
  have hb := bot_size o y
  have hu := ((Patience.Fits.direct (top o x).natAbs).mul (Patience.Fits.direct (bot o y))).bound
  omega

variable {I : Type} {n : ℕ} (o : Objective) (f : I → Field) (idx : I ≃ Fin n) (L : ℕ)

/-- L includes the entire input. The extra digits allow for the two
signed products. The same allowance covers the inverse lookup scan. -/
def pairCost (x y : Field) := 32 * (L + digits x + digits y + 4)^3

def comparison (i j : I) : ℕ × ℕ :=
  (if before o f idx j i then 1 else 0, pairCost L (f j) (f i))

variable [Fintype I]

def billed (i : I) : ℕ × ℕ :=
  (∑ j, (comparison o f idx L i j).1,∑ j, (comparison o f idx L i j).2)
def charge := ∑ i, (billed o f idx L i).2

theorem billed_eq (i : I) :
    billed o f idx L i =
      ((order o f idx i).val,∑ j, pairCost L (f j) (f i)) := by
  apply Prod.ext
  · change (∑ j, if before o f idx j i then (1:ℕ) else 0) = (earlier o f idx i).card
    simp [earlier]
  · rfl

theorem bit_time (hn : n ≤ L) (hf : ∀ i, digits (f i) ≤ L) :
    charge o f idx L ≤ Binary.sortBudget L := by
  let C := 32 * (4*(L+2))^3
  have hp (i j : I) : pairCost L (f j) (f i) ≤ C := by
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    have := hf i
    have := hf j
    omega
  have hc : Fintype.card I = n := (Fintype.card_congr idx).trans (Fintype.card_fin _)
  have h (i : I) : (billed o f idx L i).2 ≤ n*C := by
    rw [billed_eq]
    exact (sum_le_sum (s:=univ) (fun j _ => hp i j)).trans_eq
      (by rw [sum_const,card_univ,hc,smul_eq_mul])
  calc
    charge o f idx L ≤ ∑ _ : I, n*C := sum_le_sum (fun i _ => h i)
    _ = n*(n*C) := by rw [sum_const,card_univ,hc,smul_eq_mul]
    _ ≤ (L+2)*((L+2)*C) := by gcongr <;> omega
    _ = Binary.sortBudget L := by unfold C Binary.sortBudget; ring


/-- The objective on the original play. The parity convention uses
the least priority recurring infinitely often. -/
def Objective.Spec (o : Objective) (s : ℕ → Field) (z : ℝ) : Prop :=
  match o with
  | .parity => (z = 0 ∨ z = 1) ∧ (z = 1 ↔
      ∃ q, IsLeast {k | Path.recurs (priority ∘ s) k} q ∧ Even q)
  | .liminf => Filter.liminf (label ∘ s) atTop = z
  | .limsup => Filter.limsup (label ∘ s) atTop = z

theorem objective (h : ∀ i, valid o (f i)) (s : ℕ → I) :
    o.Spec (f ∘ s) (Path.payoff (rewards o f idx) (order o f idx ∘ s)) := by
  cases o with
  | parity =>
    refine ⟨?_,parity f idx s⟩
    simp only [Path.payoff,rewards,Function.comp_apply,pay,label,reward]
    split <;> simp
  | liminf => exact infimum f idx h s
  | limsup => exact supremum f idx h s

end PriceGames.Priority.Sorting
