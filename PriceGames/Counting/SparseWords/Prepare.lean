import PriceGames.Counting.SparseWords.Events

/-! From sparse input words to the comparison machine. This removes
the choice of controls from the counting primitive. -/
namespace PriceGames.Radix
open Finset Binary
variable {F L : Type*} {J B n K P : ℕ} {w : F → Word}

theorem split_le {v : Word} (hp : Fits J v) (hb : v.length ≤ B) (n : ℕ) :
    Count.Split J B (eval v) (fun i : Fin n => column i.val v) (large n v) := by
  have h := split hp n
  exact ⟨h.exact,h.small.trans hb,h.short.extend hb,h.vanishes⟩

variable [Fintype F]

def prepare (n B P : ℕ) (w : F → Word) : Count.Input F :=
  ⟨runs n w,fun f => clipped (B+P) (upper n (w f))⟩

theorem prepares (hp : ∀ f, Fits J (w f)) (hb : ∀ f, (w f).length ≤ B) (n P : ℕ) :
    Count.Represents n J B P (fun f => eval (w f)) (prepare n B P w) :=
  ⟨fun i => signs w i.val,fun f => large n (w f),fun f => split_le (hp f) (hb f) n,
    expands n w,count_runs hb n,funext fun f => clipped_ok _ (upper_eval n (w f))⟩

variable [DecidableEq F] [Fintype L] [DecidableEq L] {a : Count.Score L F}

/-- Evaluation with matrix products as finite-table operations. -/
def solve (n K B P : ℕ) (a : Count.Score L F) (w : F → Word) (s : F → Bool) :=
  let t := prepare n B P w
  Count.execute (Count.reader K (B+P) a) t.runs (Count.start L F K (B+P))
    (Count.accept K (B+P) t.final s)

theorem solve_ok (hp : ∀ f, Fits J (w f)) (hb : ∀ f, (w f).length ≤ B)
    (ha : ∀ x f, |a x f| ≤ (P:ℤ)) (n K : ℕ) (s : F → Bool) :
    solve n K B P a w s = Count.compute n K J B P a (fun f => eval (w f)) s := by
  rw [Count.compute_eq ha (fun f => (hp f).sparse.extend (hb f))]
  exact (prepares hp hb n P).correct ha K s

theorem histogram {S : Finset ℝ} (r : Cells.Cell F S) (ha : ∀ x f, |a x f| ≤ (P:ℤ))
    {v : F × Bool → Word} (hv : ∀ z, Fits J (v z)) (hb : ∀ z, (v z).length ≤ B)
    (he : ∀ z, eval (v z) = Cells.threshold r z) (n K : ℕ) :
    solve n K B P (Cells.compare r a) v (Cells.sense r) = Count.histogram n K J B P a r := by
  rw [solve_ok hv hb (Cells.bounded r ha),show (fun f => eval (v f)) = Cells.threshold r from funext he]
  rfl

end PriceGames.Radix
