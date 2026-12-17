import PriceGames.Counting.Cache
import PriceGames.Counting.SparseWords.Prepare

/-! A runnable counter from word data, with the matrix multiplication
budget attached to the exact control tape that is used. -/
namespace PriceGames.Radix
open Finset Binary
variable {F L : Type*} [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L]
    {J B P n : ℕ} {w : F → Word} {a : Count.Score L F}

def count (n K B P : ℕ) (a : Count.Score L F) (w : F → Word) (s : F → Bool) :=
  let t := prepare n B P w
  Count.executeStored (Count.reader K (B+P) a) t.runs (Count.start L F K (B+P))
    (Count.accept K (B+P) t.final s)

theorem count_eq (hp : ∀ f, Fits J (w f)) (hb : ∀ f, (w f).length ≤ B)
    (ha : ∀ x f, |a x f| ≤ (P:ℤ)) (n K : ℕ) (s : F → Bool) :
    count n K B P a w s = Count.compute n K J B P a (fun f => eval (w f)) s := by
  simpa only [count,Count.stored,solve] using solve_ok hp hb ha n K s

open scoped Classical in
theorem count_words (hp : ∀ f, Fits J (w f)) (hb : ∀ f, (w f).length ≤ B)
    (ha : ∀ x f, |a x f| ≤ (P:ℤ)) (n K : ℕ) (s : F → Bool) :
    count n K B P a w s = ∑ x : L → Mask n K,
      if Count.allowed a (fun f => eval (w f)) s x then 1 else 0 := by
  rw [count_eq hp hb ha,Count.compute_eq ha (fun f => (hp f).sparse.extend (hb f))]

theorem matrix_budget (hp : ∀ f, Fits J (w f)) (hb : ∀ f, (w f).length ≤ B)
    (a : Count.Score L F) (n K P : ℕ) :
    let result := Count.process (Count.reader K (B+P) a) (prepare n B P w).runs
    result.1.card = ((K+1)^Fintype.card L * (2*(B+P)+1)^Fintype.card F)^2 ∧
    result.2 ≤ (2 * (Fintype.card F * B) + 1) * (1+2*width n) ∧
    ∀ p ∈ result.1, p.2 ≤ 2^(width n * K * Fintype.card L) := by
  obtain ⟨_,he,_,hh⟩ := (prepares hp hb n P).size
  dsimp only
  rw [Count.process_ok]
  refine ⟨by simp only [Count.save_size,Count.states,sq],hh,?_⟩
  intro p h
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_map.mp h
  simpa only [he] using
    Count.product_bits a (Count.expand (prepare n B P w).runs) i j

end PriceGames.Radix
