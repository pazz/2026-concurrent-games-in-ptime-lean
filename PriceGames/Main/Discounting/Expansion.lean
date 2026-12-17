import PriceGames.MeanPayoff.Discount.Precision
import PriceGames.Markets.Resolve
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.GroupTheory.Perm.Fin

/-!
A univariate polynomial needs only a bound on the sum of the absolute
values of its integer coefficients. Keep repetitions. Even an exponential
number of summands is harmless in this analysis. The algorithm does not
form these determinants.
-/
noncomputable section
namespace PriceGames.Patience
open Finset

def Expansion (M : ℕ) (f : ℝ → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℤ) (e : I → ℕ),
    (∑ i, (a i).natAbs) ≤ M ∧ ∀ x, f x = ∑ i, (a i:ℝ)*x^(e i)

variable {M N m n : ℕ} {f g : ℝ → ℝ}

theorem Expansion.enlarge (h : Expansion M f) (hm : M ≤ N) : Expansion N f := by
  obtain ⟨I,u,a,e,h1,h2⟩ := h
  exact ⟨I,u,a,e,h1.trans hm,h2⟩

theorem Expansion.nat (m : ℕ) : Expansion m (fun _ => (m:ℝ)) :=
  ⟨Unit,inferInstance,fun _ => (m:ℤ),fun _ => 0,by simp,by simp⟩

theorem Expansion.indeterminate : Expansion 1 (fun x => x) :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => 1,by simp,by simp⟩

theorem Expansion.add (h : Expansion M f) (k : Expansion N g) :
    Expansion (M+N) (fun x => f x + g x) := by
  obtain ⟨I,u,a,e,h1,h2⟩ := h
  obtain ⟨J,v,b,d,k1,k2⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim e d,?_,?_⟩
  · rw [Fintype.sum_sum_type]
    exact Nat.add_le_add h1 k1
  · intro x
    simp [Fintype.sum_sum_type,h2,k2]

theorem Expansion.neg (h : Expansion M f) : Expansion M (fun x => -f x) := by
  obtain ⟨I,u,a,e,h1,h2⟩ := h
  exact ⟨I,u,-a,e,by simpa,by intro x; simp [h2,neg_mul,sum_neg_distrib]⟩

theorem Expansion.mul (h : Expansion M f) (k : Expansion N g) :
    Expansion (M*N) (fun x => f x * g x) := by
  obtain ⟨I,u,a,e,h1,h2⟩ := h
  obtain ⟨J,v,b,d,k1,k2⟩ := k
  refine ⟨I × J,inferInstance,fun p => a p.1*b p.2,fun p => e p.1+d p.2,?_,?_⟩
  · simpa only [Fintype.sum_prod_type,sum_mul_sum,Int.natAbs_mul] using Nat.mul_le_mul h1 k1
  · intro x
    simp only [Fintype.sum_prod_type,h2,k2,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul,pow_add]; ring

theorem Expansion.sum {I : Type*} (s : Finset I) {f : ℝ → I → ℝ}
    (h : ∀ i, Expansion M (fun x => f x i)) :
    Expansion (s.card*M) (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Expansion.nat 0
  | @insert i s hi ih =>
    simp only [card_insert_of_not_mem hi,Nat.succ_mul,sum_insert hi]
    rw [Nat.add_comm]
    exact (h i).add ih

theorem Expansion.prod {I : Type*} (s : Finset I) {f : ℝ → I → ℝ}
    (h : ∀ i, Expansion M (fun x => f x i)) :
    Expansion (M^s.card) (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Expansion.nat 1
  | @insert i s hi ih =>
    simp only [card_insert_of_not_mem hi,pow_succ,prod_insert hi]
    rw [Nat.mul_comm]
    exact (h i).mul ih

def Bounded (m : ℕ) (f : ℝ → ℝ) := Expansion (2^m) f

theorem Bounded.up (h : Bounded m f) (hle : m ≤ n) : Bounded n f :=
  Expansion.enlarge h (Nat.pow_le_pow_right (by decide) hle)

theorem Bounded.nat (h : M ≤ 2^m) : Bounded m (fun _ => (M:ℝ)) :=
  (Expansion.nat _).enlarge h

theorem Bounded.zero (m : ℕ) : Bounded m (fun _ => 0) := by
  simpa using Bounded.nat (Nat.zero_le (2^m))

theorem Bounded.one (m : ℕ) : Bounded m (fun _ => 1) := by
  simpa using Bounded.nat (show 1 ≤ 2^m from Nat.succ_le_of_lt (by positivity))

theorem Bounded.neg (h : Bounded m f) : Bounded m (fun x => -f x) := Expansion.neg h

theorem Bounded.add (h : Bounded m f) (k : Bounded m g) :
    Bounded (m+1) (fun x => f x + g x) := by
  unfold Bounded
  rw [pow_succ,mul_two]
  exact Expansion.add h k

theorem Bounded.sub (h : Bounded m f) (k : Bounded m g) :
    Bounded (m+1) (fun x => f x - g x) := h.add k.neg

theorem Bounded.mul (h : Bounded m f) (k : Bounded n g) :
    Bounded (m+n) (fun x => f x * g x) := by
  unfold Bounded
  rw [pow_add]
  exact Expansion.mul h k

theorem Bounded.signed (h : Bounded m f) (u : ℤˣ) :
    Bounded m (fun x => ((u:ℤ):ℝ) * f x) := by
  rcases Int.units_eq_one_or u with rfl|rfl
  · simpa
  · simpa using h.neg

variable {I : Type*} [Fintype I]

theorem Bounded.total {f : ℝ → I → ℝ} (h : ∀ i, Bounded m (fun x => f x i)) :
    Bounded (width (Fintype.card I)+m) (fun x => ∑ i, f x i) := by
  unfold Bounded
  rw [pow_add]
  apply (Expansion.sum (M:=2^m) _ h).enlarge
  rw [card_univ]
  exact Nat.mul_le_mul_right _ (lt_width _).le

def detBits (n m : ℕ) := width n*n + m*n

theorem Bounded.det [DecidableEq I] {A : ℝ → Matrix I I ℝ}
    (h : ∀ i j, Bounded m (fun x => A x i j)) :
    Bounded (detBits (Fintype.card I) m) (fun x => (A x).det) := by
  let n := Fintype.card I
  have hm (σ : Equiv.Perm I) : Bounded (m*n)
      (fun x => ((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ i, A x (σ i) i) := by
    apply Bounded.signed
    unfold Bounded
    rw [pow_mul,show n = (univ : Finset I).card from card_univ.symm]
    exact Expansion.prod _ (fun i => h (σ i) i)
  simp only [Matrix.det_apply']
  unfold Bounded detBits
  rw [pow_add,pow_mul]
  apply (Expansion.sum (M:=2^(m*n)) _ hm).enlarge
  rw [card_univ,Fintype.card_perm]
  exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans
    (Nat.pow_le_pow_left (lt_width n).le _))

end PriceGames.Patience
