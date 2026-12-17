import PriceGames.Counting.Machine
import PriceGames.Markets.Resolve

/-! Jump over long constant segments using binary powering. The list of
control symbols in the statement of correctness is a specification only. -/
namespace PriceGames.Count
open Finset
variable {Q C X : Type*}

abbrev Runs (C : Type*) := List (ℕ × C)

def expand : Runs C → List C
  | [] => []
  | (n,c)::rs => List.replicate n c ++ expand rs

/-- Specification of the runs obtained from a sparse tape by sorting
positions and taking successive differences. -/
def pack [DecidableEq C] (base : C) : ℕ → List C → Runs C
  | n, [] => [(n,base)]
  | n, c::cs => if c = base then pack base (n+1) cs
    else (n,base)::(1,c)::pack base 0 cs

theorem unpack [DecidableEq C] (base : C) (n : ℕ) (cs : List C) :
    expand (pack base n cs) = List.replicate n base ++ cs := by
  induction cs generalizing n with
  | nil => simp [pack,expand]
  | cons c cs ih =>
    rw [pack]
    split
    · subst c
      rw [ih,List.replicate_add]
      simp
    · rw [expand,expand,ih]
      simp

def changes [DecidableEq C] (base : C) (cs : List C) := cs.countP (· != base)

theorem pack_size [DecidableEq C] (base : C) (n : ℕ) (cs : List C) :
    (pack base n cs).length = 2 * changes base cs + 1 := by
  unfold changes
  induction cs generalizing n with
  | nil => simp [pack]
  | cons c cs ih =>
    by_cases he : c = base
    · simp [pack,he,ih]
    · simp [pack,he,ih]
      omega

theorem changes_ofFn [DecidableEq C] (base : C) {n : ℕ} (c : Fin n → C) :
    changes base (List.ofFn c) = ∑ i, if c i = base then 0 else 1 := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,← ih]
    unfold changes
    by_cases h : c 0 = base <;> simp [h,Nat.add_comm]

variable [Fintype Q] [DecidableEq Q]

def powFast (a : Kernel Q) : ℕ → ℕ → Kernel Q
  | 0, _ => ident Q
  | m+1, n =>
    let b := powFast a m (n/2)
    let c := mul b b
    if n%2 = 0 then c else mul a c

variable [Fintype X] (δ : Machine Q C X)

theorem powFast_eq (c : C) {m n : ℕ} (h : n < 2^m) :
    powFast (edge δ c) m n = product δ (List.replicate n c) := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [powFast,hn,product]
  | succ m ih =>
    rw [pow_succ] at h
    have hn : n/2 < 2^m := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h
    simp only [powFast,ih hn,← product_append,List.replicate_append_replicate]
    split
    · rw [show n/2+n/2=n by omega]
    · conv => rhs; rw [show n = n/2+n/2+1 by omega]
      rw [List.replicate_succ,product]

def binaryProduct (δ : Machine Q C X) : Runs C → Kernel Q
  | [] => ident Q
  | (n,c)::rs => mul (powFast (edge δ c) (width n) n) (binaryProduct δ rs)

theorem runs_correct (rs : Runs C) :
    binaryProduct δ rs = product δ (expand rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨n,c⟩ := r
    rw [binaryProduct,powFast_eq _ _ (lt_width n),ih,expand,product_append]

def execute (δ : Machine Q C X) (rs : Runs C) (i : Q) (ok : Q → Bool) :=
  ∑ j, binaryProduct δ rs i j * (if ok j then 1 else 0)

theorem execute_correct {n : ℕ} {cs : Fin n → C} {rs : Runs C}
    (h : expand rs = List.ofFn cs) (i : Q) (ok : Q → Bool) :
    execute δ rs i ok =
      ∑ x : Fin n → X, if (follow δ cs i x).any ok then 1 else 0 := by
  simp only [execute,runs_correct,h]
  exact total_eq δ cs i ok

/-- Count matrix multiplications, with one copy of a square's input. -/
def work : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => work k (n/2) + (if n%2=0 then 1 else 2)

theorem work_le (k n : ℕ) : work k n ≤ 2*k := by
  induction k generalizing n with
  | zero => simp [work]
  | succ k ih =>
    rw [work]
    specialize ih (n/2)
    split <;> omega

def cost : Runs C → ℕ
  | [] => 0
  | (n,_)::rs => 1 + work (width n) n + cost rs

theorem width_mono {a b : ℕ} (h : a ≤ b) : width a ≤ width b := by
  by_cases ha : a = 0
  · simp [ha,width]
  have he := (Nat.log2_lt ha).mpr (lt_of_le_of_lt h (lt_width b))
  exact he

theorem cost_le (rs : Runs C) : cost rs ≤ rs.length * (1+2*width (expand rs).length) := by
  induction rs with
  | nil => simp [cost]
  | cons r rs ih =>
    obtain ⟨n,c⟩ := r
    rw [cost,List.length_cons,expand,List.length_append,List.length_replicate,Nat.succ_mul]
    have h := width_mono (Nat.le_add_right n (expand rs).length)
    have h' := width_mono (Nat.le_add_left (expand rs).length n)
    have hh := Nat.mul_le_mul_left rs.length (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h') 1)
    have hm := work_le (width n) n
    omega

end PriceGames.Count
