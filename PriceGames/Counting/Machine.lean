import PriceGames.Foundations.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
A deterministic partial automaton. The input word is counted, the control
tape is fixed. Products of integer transition matrices count all words,
including those with repeated or zero columns.
-/
namespace PriceGames.Count
open Finset
variable {Q C X : Type*} {n : ℕ}

abbrev Machine (Q C X : Type*) := C → Q → X → Option Q
abbrev Kernel (Q : Type*) := Q → Q → ℕ

def follow (δ : Machine Q C X) :
    {n : ℕ} → (Fin n → C) → Q → (Fin n → X) → Option Q
  | 0, _, q, _ => some q
  | _+1, c, q, x => (δ (c 0) q (x 0)).bind fun u =>
      follow δ (fun i => c i.succ) u (fun i => x i.succ)

variable [Fintype Q] [DecidableEq Q]

def ident (Q : Type*) [DecidableEq Q] : Kernel Q := fun i j => if i = j then 1 else 0

def mul (a b : Kernel Q) : Kernel Q := fun i j => ∑ u, a i u * b u j

omit [DecidableEq Q] in
theorem mul_assocK (a b c : Kernel Q) : mul (mul a b) c = mul a (mul b c) := by
  funext i j
  simp only [mul,sum_mul,mul_sum,Nat.mul_assoc]
  rw [sum_comm]

theorem ident_left (a : Kernel Q) : mul (ident Q) a = a := by
  funext i j
  simp [mul,ident,ite_mul]

theorem ident_right (a : Kernel Q) : mul a (ident Q) = a := by
  funext i j
  simp [mul,ident,mul_ite]

variable [Fintype X]

def edge (δ : Machine Q C X) (c : C) : Kernel Q :=
  fun i j => ∑ x, if δ c i x = some j then 1 else 0

def product (δ : Machine Q C X) : List C → Kernel Q
  | [] => ident Q
  | c::cs => mul (edge δ c) (product δ cs)

theorem product_append (δ : Machine Q C X) (a b : List C) :
    product δ (a++b) = mul (product δ a) (product δ b) := by
  induction a with
  | nil => simp [product,ident_left]
  | cons _ _ ih => simp [product,ih,mul_assocK]

omit [Fintype Q] [DecidableEq Q] in
theorem head_sum (f : (Fin (n+1) → X) → ℕ) :
    ∑ x, f x = ∑ a, ∑ y : Fin n → X, f (Fin.cons a y) := by
  let e := Fin.consEquiv (n:=n) (fun _ => X)
  rw [← Fintype.sum_prod_type (fun a : X × (Fin n → X) => f (Fin.cons a.1 a.2))]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

theorem product_eq (δ : Machine Q C X) (c : Fin n → C) (i j : Q) :
    product δ (List.ofFn c) i j =
      ∑ x : Fin n → X, if follow δ c i x = some j then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [product,ident,follow]
  | succ n ih =>
    rw [List.ofFn_succ,product,head_sum]
    simp only [mul,edge,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    cases he : δ (c 0) i a with
    | none => simp [he,follow]
    | some b => simp [he,follow,ite_mul,ih]

def total (δ : Machine Q C X) (cs : List C) (i : Q) (ok : Q → Bool) : ℕ :=
  ∑ j, product δ cs i j * (if ok j then 1 else 0)

theorem total_eq (δ : Machine Q C X) (c : Fin n → C) (i : Q) (ok : Q → Bool) :
    total δ (List.ofFn c) i ok =
      ∑ x : Fin n → X, if (follow δ c i x).any ok then 1 else 0 := by
  unfold total
  simp only [product_eq,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  cases he : follow δ c i x with
  | none => simp
  | some j =>
    simp only [Option.some.injEq,Option.any_some]
    rw [Fintype.sum_eq_single j (fun a h => by simp [Ne.symm h])]
    simp

end PriceGames.Count
