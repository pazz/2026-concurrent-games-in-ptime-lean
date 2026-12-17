import PriceGames.Counting.SparseWords.Columns
import Mathlib.Data.Finset.Sort

/-!
Construct the compressed control tape by sorting just the mentioned
positions and inserting the intervening runs of zeros.
-/
namespace PriceGames.Radix
open Count (Runs expand)
variable {C : Type*} [Zero C] {n i : ℕ}

def tape (c : ℕ → C) (i n : ℕ) : List C :=
  List.ofFn (fun j : Fin (n-i) => c (i+j.val))

def blocks (n : ℕ) (c : ℕ → C) : ℕ → List ℕ → Runs C
  | i,[] => [(n-i,0)]
  | i,j::l => (j-i,0) :: (1,c j) :: blocks n c (j+1) l

theorem blocks_length (n : ℕ) (c : ℕ → C) (i : ℕ) (l : List ℕ) :
    (blocks n c i l).length = 2*l.length+1 := by
  induction l generalizing i with
  | nil => simp [blocks]
  | cons j l ih => rw [blocks,List.length_cons,List.length_cons,ih,List.length_cons]; omega

theorem tape_zero {c : ℕ → C} (h : ∀ j, i ≤ j → j < n → c j = 0) :
    tape c i n = List.replicate (n-i) 0 := by
  rw [tape,← List.ofFn_const]
  exact congrArg List.ofFn (funext fun j => h _ (by omega) (by omega))

omit [Zero C] in
theorem tape_cons (c : ℕ → C) {j : ℕ} (hi : i ≤ j) (hj : j < n) :
    tape c i n = tape c i j ++ c j :: tape c (j+1) n := by
  unfold tape
  rw [show n-i = j-i + (n-(j+1)+1) by omega,List.ofFn_add,List.ofFn_succ]
  congr 1
  · congr 1
    · simp; congr 1; omega
    · apply congrArg List.ofFn
      funext k
      simp; congr 1; omega

theorem blocks_ok (c : ℕ → C) (l : List ℕ) (hs : l.Sorted (· < ·))
    (hb : ∀ j ∈ l, i ≤ j ∧ j < n)
    (he : ∀ j, i ≤ j → j < n → j ∉ l → c j = 0) :
    expand (blocks n c i l) = tape c i n := by
  induction l generalizing i with
  | nil =>
    rw [blocks,tape_zero (fun j hj hj' => he j hj hj' (by simp))]
    simp [expand]
  | cons j l ih =>
    obtain ⟨h1,h2⟩ := List.sorted_cons.mp hs
    obtain ⟨hj,hn⟩ := hb j (by simp)
    have hz : tape c i j = List.replicate (j-i) 0 := by
      apply tape_zero
      intro k hk hl
      apply he k hk (by omega)
      rw [List.mem_cons]
      exact not_or.mpr ⟨by omega,fun h => (h1 k h).asymm hl⟩
    have ht := ih (i:=j+1) h2 (fun k hk => ⟨h1 k hk,(hb k (by simp [hk])).2⟩)
      (fun k hk hu hl => he k (by omega) hu (by simp [hl,show k ≠ j by omega]))
    rw [blocks,expand,expand,ht,tape_cons c hj hn,hz]
    simp

open Finset
variable {F : Type*} [Fintype F]

def events (w : F → Word) (n : ℕ) :=
  (univ.biUnion fun f => ((w f).map Prod.fst).toFinset).filter (· < n)

def signs (w : F → Word) (i : ℕ) : F → ℤ := fun f => column i (w f)

def runs (n : ℕ) (w : F → Word) := blocks n (signs w) 0 ((events w n).sort (· ≤ ·))

theorem expands (n : ℕ) (w : F → Word) :
    expand (runs n w) = List.ofFn (fun i : Fin n => signs w i.val) := by
  have he : tape (signs w) 0 n = List.ofFn (fun i : Fin n => signs w i.val) := by simp [tape]
  rw [← he]
  apply blocks_ok _ _ (sort_sorted_lt _)
  · intro j hj
    exact ⟨Nat.zero_le _,(mem_filter.mp (mem_sort _ |>.mp hj)).2⟩
  · intro j _ hu hh
    funext f
    apply absent
    intro a ha h
    exact hh ((mem_sort _).mpr (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨f,mem_univ _,List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,h⟩)⟩,hu⟩))

theorem count_runs {B : ℕ} {w : F → Word} (h : ∀ f, (w f).length ≤ B) (n : ℕ) :
    (runs n w).length ≤ 2*(Fintype.card F * B)+1 := by
  rw [runs,blocks_length,length_sort]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  unfold events
  refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
  have hh := sum_le_sum (s:=univ) fun f _ =>
    (List.toFinset_card_le ((w f).map Prod.fst)).trans (by simpa using h f : _ ≤ B)
  simpa using hh

end PriceGames.Radix
