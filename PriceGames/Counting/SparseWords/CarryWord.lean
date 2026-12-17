import PriceGames.Counting.SparseWords.Signed

/-!
Carry or cancel collisions in increasing order. Each recursive call
consumes one list node. No empty interval between exponents is visited.
-/
namespace PriceGames.Radix

def put : Place → Word → Word
  | a,[] => [a]
  | a,b::w =>
    if a.1 < b.1 then a::b::w
    else if b.1 < a.1 then b::put a w
    else if a.2 = b.2 then put (a.1+1,a.2) w else w

def tidy : Word → Word
  | [] => []
  | a::w => put a (tidy w)

def Ordered (w : Word) := w.Pairwise (fun a b => a.1 < b.1)
def Above (k : ℕ) (w : Word) := ∀ b ∈ w, k < b.1

variable {a b : Place} {w : Word} {k J : ℕ}

theorem step_order : Ordered (a::w) ↔ Above a.1 w ∧ Ordered w := List.pairwise_cons

theorem step_bound : Above k (a::w) ↔ k < a.1 ∧ Above k w := by simp [Above]

theorem put_above (h : Above k w) (ha : k < a.1) : Above k (put a w) := by
  induction w generalizing a with
  | nil => simpa [put,Above]
  | cons b w ih =>
    obtain ⟨hb,hw⟩ := step_bound.mp h
    rw [put]
    split_ifs
    · exact step_bound.mpr ⟨ha,h⟩
    · exact step_bound.mpr ⟨hb,ih hw ha⟩
    · exact ih hw (Nat.lt.step ha)
    · exact hw

theorem put_ordered (h : Ordered w) (a : Place) : Ordered (put a w) := by
  induction w generalizing a with
  | nil => simp [put,Ordered]
  | cons b w ih =>
    obtain ⟨hb,hw⟩ := step_order.mp h
    rw [put]
    split_ifs with h1 h2
    · exact step_order.mpr ⟨step_bound.mpr ⟨h1,fun c hc => h1.trans (hb c hc)⟩,h⟩
    · exact step_order.mpr ⟨put_above hb h2,ih hw a⟩
    · exact ih hw _
    · exact hw

theorem put_eval (a : Place) (w : Word) : eval (put a w) = term a + eval w := by
  induction w generalizing a with
  | nil => simp [put]
  | cons b w ih =>
    rw [put]
    split
    · rfl
    rename_i h1
    split
    · simp only [step,ih]; ring
    rename_i h2
    have e : b.1 = a.1 := by omega
    rw [step]
    split
    · rename_i hs
      rw [ih]
      simp only [term,e,hs,pow_succ]
      split <;> ring
    · rename_i hs
      cases a with | mk i u =>
        cases b with | mk j v =>
          cases u <;> cases v <;> simp_all only [Bool.false_eq_true,not_true_eq_false,
            Bool.true_eq_false,positive_term,negative_term] <;> ring

theorem put_len (a : Place) (w : Word) : (put a w).length ≤ w.length+1 := by
  induction w generalizing a with
  | nil => simp [put]
  | cons b w ih =>
    rw [put]
    split_ifs <;> simp only [List.length_cons] <;> first
      | exact Nat.succ_le_succ (ih _)
      | exact (ih _).trans (Nat.le_succ _)
      | omega

theorem putFits (hw : Fits J w) (ha : a.1 ≤ J) : Fits (J+1) (put a w) := by
  induction w generalizing a with
  | nil => simp [put,Fits]; omega
  | cons b w ih =>
    have hb := hw b (by simp)
    have ht : Fits J w := fun c hc => hw _ (by simp [hc])
    rw [put]
    split_ifs with h1 h2 h3
    · simp only [Fits,List.forall_mem_cons]; exact ⟨by omega,by omega,ht.up (Nat.le_succ _)⟩
    · simp only [Fits,List.forall_mem_cons]; exact ⟨by omega,ih ht ha⟩
    · by_cases h : a.1 = J
      · -- The carry starts at J+1. Without order information it skips the full tail.
        have pass (w : Word) (h : Fits J w) (d : Bool) : Fits (J+1) (put (J+1,d) w) := by
          induction w with
          | nil => simp [put,Fits]
          | cons c w hw' =>
            have e := h c (by simp)
            rw [put,if_neg (by dsimp; omega),if_pos (by dsimp; omega)]
            exact fun u hu => (List.mem_cons.mp hu).elim
              (fun eq => eq.symm ▸ Nat.le_succ_of_le e)
              (hw' (fun u hu => h u (by simp [hu])) u)
        rw [h]
        exact pass _ ht _
      · exact ih ht (by dsimp; omega)
    · exact ht.up (Nat.le_succ _)

theorem tidy_spec (w : Word) :
    Ordered (tidy w) ∧ eval (tidy w) = eval w ∧ (tidy w).length ≤ w.length := by
  induction w with
  | nil => simp [tidy,Ordered]
  | cons a w ih =>
    rw [tidy]
    exact ⟨put_ordered ih.1 _,by rw [put_eval,ih.2.1,step],
      (put_len _ _).trans (Nat.succ_le_succ ih.2.2)⟩

theorem tidy_fits (h : Fits J w) : Fits (J+w.length) (tidy w) := by
  induction w with
  | nil => simp [tidy,Fits]
  | cons a w ih =>
    rw [tidy,List.length_cons,← Nat.add_assoc]
    exact putFits (ih (fun i hi => h _ (by simp [hi])))
      ((h a (by simp)).trans (Nat.le_add_right _ _))

end PriceGames.Radix
