import PriceGames.Counting.SparseWords.Round

/-! Actual digit columns and the high part above a given binary cut. -/
namespace PriceGames.Radix

def sign (d : Bool) : ℤ := if d then 1 else -1

def column (k : ℕ) : Word → ℤ
  | [] => 0
  | a::w => (if k = a.1 then sign a.2 else 0) + column k w

def upper (n : ℕ) : Word → Word
  | [] => []
  | a::w => if a.1 < n then upper n w else (a.1-n,a.2) :: upper n w

noncomputable def large (n : ℕ) : Word → ℤ
  | [] => 0
  | a::w => (if a.1 < n then 0 else (2:ℤ)^(a.1-n)*sign a.2) + large n w

@[simp] theorem upper_eval (n : ℕ) (w : Word) : eval (upper n w) = large n w := by
  induction w with
  | nil => simp [upper,large]
  | cons a w ih =>
    cases a with | mk i d =>
      rw [upper,large]
      split <;> cases d <;> simp [ih,sign]

theorem upper_length (n : ℕ) (w : Word) : (upper n w).length ≤ w.length := by
  induction w with
  | nil => simp [upper]
  | cons a w ih => rw [upper]; split <;> simp only [List.length_cons] <;> omega

theorem Fits.upper {J : ℕ} {w : Word} (h : Fits J w) (n : ℕ) : Fits J (Radix.upper n w) := by
  induction w with
  | nil => simp [Radix.upper,Fits]
  | cons a w ih =>
    have hl := h a (by simp)
    have ht := ih fun i hi => h _ (by simp [hi])
    rw [Radix.upper]
    split
    · exact ht
    · simp only [Fits,List.forall_mem_cons]
      exact ⟨by omega,ht⟩

theorem absent {k : ℕ} {w : Word} (h : ∀ i ∈ w, i.1 ≠ k) : column k w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [column,if_neg (Ne.symm (h a (by simp))),ih (fun i hi => h i (by simp [hi])),zero_add]

theorem part {J : ℕ} (a : Place) (ha : a.1 ≤ J) (n : ℕ) :
    Count.Split J 1 (term a)
      (fun i : Fin n => if i.val = a.1 then sign a.2 else 0)
      (if a.1 < n then 0 else (2:ℤ)^(a.1-n)*sign a.2) := by
  rcases a with ⟨j,d⟩
  simp only at ha ⊢
  have ht : Count.Split J 1 (2^j) (fun i : Fin n => if i.val = j then 1 else 0)
      (if j < n then 0 else (2:ℤ)^(j-n)) := by
    by_cases h : j < n
    · let k : Fin n := ⟨j,h⟩
      rw [if_pos h]
      have eq : (fun i : Fin n => if i.val = j then (1:ℤ) else 0) =
          (fun i : Fin n => if i = k then 1 else 0) := by
        funext i
        simp [Fin.ext_iff,k]
      rw [eq]
      refine ⟨?_,?_,by simpa using Sparse.zero J 1,by simp⟩
      · simp [mul_ite,k]
      · simp [apply_ite Int.natAbs]
    · have e (i : Fin n) : i.val ≠ j := by omega
      simp only [e,if_false,h]
      refine ⟨?_,by simp,?_,fun hn => by omega⟩
      · simp [← pow_add,Nat.add_sub_of_le (not_lt.mp h)]
      · simpa using Sparse.power (J:=J) (j:=j-n) (by omega)
  cases d
  · have eq : -(fun i : Fin n => if i.val = j then (1:ℤ) else 0) =
        (fun i : Fin n => if i.val = j then -1 else 0) := by funext i; simp [apply_ite Neg.neg]
    simpa [eq,sign,apply_ite Neg.neg] using ht.neg
  · simpa [sign]

theorem split {J : ℕ} {w : Word} (h : Fits J w) (n : ℕ) :
    Count.Split J w.length (eval w) (fun i : Fin n => column i.val w) (large n w) := by
  induction w with
  | nil => exact Count.split_zero J 0 n
  | cons a w ih =>
    rw [List.length_cons,Nat.add_comm,step,large]
    exact (part a (h a (by simp)) n).add (ih (fun i hi => h _ (by simp [hi])))

end PriceGames.Radix
