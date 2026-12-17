import PriceGames.Counting.Machine
import PriceGames.Counting.Runs

/-! Materialization is explicit here. No lookup calls the function that
computed the table entries. A sequential search is sufficient. -/
namespace PriceGames.Count
open Finset
variable {Q C X : Type*} [Fintype Q] [DecidableEq Q]

abbrev Table (Q : Type*) := Finset ((Q × Q) × ℕ)

def graph (M : Kernel Q) : Q × Q ↪ (Q × Q) × ℕ :=
  ⟨fun p => (p,M p.1 p.2),fun _ _ h => congrArg Prod.fst h⟩

omit [DecidableEq Q] in
def save (M : Kernel Q) : Table Q := univ.map (graph M)

def read (T : Table Q) : Kernel Q :=
  fun i j => ∑ t ∈ T, if t.1 = (i,j) then t.2 else 0

@[simp] theorem read_save (M : Kernel Q) : read (save M) = M := by
  funext i j
  simp [read,save,sum_map,graph]

omit [DecidableEq Q] in
theorem save_size (M : Kernel Q) : (save M).card = Fintype.card Q * Fintype.card Q := by
  simp [save,Fintype.card_prod]

def compose (A B : Table Q) : Table Q := save (mul (read A) (read B))

def power (A : Table Q) : ℕ → ℕ → Table Q × ℕ
  | 0,_ => (save (ident Q),0)
  | m+1,n =>
    let (T,k) := power A m (n/2)
    let S := compose T T
    if n%2=0 then (S,k+1) else (compose A S,k+2)

theorem power_value (A : Table Q) (m n : ℕ) :
    power A m n = (save (powFast (read A) m n),work m n) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [power,ih]
    simp only [powFast,work,compose,read_save]
    split <;> simp

variable [Fintype X] (δ : Machine Q C X)

def process (δ : Machine Q C X) : Runs C → Table Q × ℕ
  | [] => (save (ident Q),0)
  | (n,c)::rs =>
    let (T,k) := power (save (edge δ c)) (width n) n
    let (U,l) := process δ rs
    (compose T U,1+k+l)

theorem process_ok (rs : Runs C) :
    process δ rs = (save (product δ (expand rs)),cost rs) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    obtain ⟨n,c⟩ := a
    rw [process,power_value,ih]
    simp only [compose,read_save,powFast_eq δ c (lt_width n),expand,product_append,cost]

def executeStored (δ : Machine Q C X) (rs : Runs C) (i : Q) (ok : Q → Bool) : ℕ :=
  let T := (process δ rs).1
  ∑ j, read T i j * (if ok j then 1 else 0)

theorem stored (rs : Runs C) (i : Q) (ok : Q → Bool) :
    executeStored δ rs i ok = execute δ rs i ok := by
  simp only [executeStored,process_ok,read_save,execute,runs_correct]

end PriceGames.Count
