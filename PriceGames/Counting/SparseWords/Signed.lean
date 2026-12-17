import PriceGames.Counting.SparseWords.Sums

/-!
Executable sparse signed words. Only their mathematical interpretation
writes a power to an unbounded exponent. The routines operate on pairs
of an exponent and a sign, with true denoting positive.
-/
namespace PriceGames.Radix

abbrev Place := ℕ × Bool
abbrev Word := List Place

noncomputable def term (a : Place) : ℝ := if a.2 then 2^a.1 else -(2^a.1)
noncomputable def eval (w : Word) := (w.map term).sum

@[simp] theorem nil : eval [] = 0 := rfl
@[simp] theorem step (a : Place) (w : Word) : eval (a::w) = term a + eval w := by simp [eval]
@[simp] theorem join (w v : Word) : eval (w++v) = eval w + eval v := by simp [eval]
@[simp] theorem positive_term (i : ℕ) : term (i,true) = 2^i := rfl
@[simp] theorem negative_term (i : ℕ) : term (i,false) = -(2^i) := rfl

theorem magnitude (a : Place) : |term a| = 2^a.1 := by
  obtain ⟨i,d⟩ := a
  cases d <;> simp [abs_of_pos]

def Fits (J : ℕ) (w : Word) := ∀ a ∈ w, a.1 ≤ J

variable {a b : Place} {w v : Word} {i J K : ℕ}

theorem Fits.sparse (h : Fits J w) : Sparse J w.length (eval w) := by
  refine ⟨w.map term,by simp,rfl,?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
  exact .inr ⟨u.1,h u hu,magnitude u⟩

theorem as_int (w : Word) : ∃ z : ℤ, eval w = z := by
  have h : Fits (w.map Prod.fst).sum w := by
    intro a ha
    exact List.single_le_sum (by intros; omega) _ (List.mem_map_of_mem ha)
  exact h.sparse.integer

def neg (w : Word) : Word := w.map (fun a => (a.1,!a.2))

@[simp] theorem negate (w : Word) : eval (neg w) = -eval w := by
  induction w with
  | nil => simp [neg]
  | cons a w ih =>
    change eval ((a.1,!a.2) :: neg w) = _
    cases a with | mk j s => cases s <;> simp [ih] <;> ring

@[simp] theorem len_neg (w : Word) : (neg w).length = w.length := by simp [neg]

theorem Fits.negate (h : Fits J w) : Fits J (neg w) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact h b hb

def raise (k : ℕ) (w : Word) : Word := w.map (fun a => (k+a.1,a.2))

@[simp] theorem raised (k : ℕ) (w : Word) : eval (raise k w) = 2^k * eval w := by
  induction w with
  | nil => simp [raise]
  | cons a w ih =>
    change eval ((k+a.1,a.2) :: raise k w) = _
    cases a with | mk j s => cases s <;> simp [ih,pow_add] <;> ring

@[simp] theorem len_raise (k : ℕ) (w : Word) : (raise k w).length = w.length := by simp [raise]

theorem Fits.raised (h : Fits J w) (k : ℕ) : Fits (k+J) (raise k w) := by
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact Nat.add_le_add_left (h b hb) _

def mul (w v : Word) : Word :=
  w.flatMap (fun a => raise a.1 (if a.2 then v else neg v))

@[simp] theorem product (w v : Word) : eval (mul w v) = eval w * eval v := by
  induction w with
  | nil => simp [mul]
  | cons a w ih =>
    change eval (raise a.1 (if a.2 then v else neg v) ++ mul w v) = _
    cases a with | mk j s => cases s <;> simp [ih] <;> ring

@[simp] theorem len_mul (w v : Word) : (mul w v).length = w.length*v.length := by
  induction w with
  | nil => simp [mul]
  | cons a w ih =>
    change (raise a.1 (if a.2 then v else neg v) ++ mul w v).length = _
    cases a with | mk j s => cases s <;> simp [ih,Nat.succ_mul,add_comm]

theorem Fits.product (hw : Fits J w) (hv : Fits K v) : Fits (J+K) (mul w v) := by
  intro a ha
  obtain ⟨b,hb,ha'⟩ := List.mem_flatMap.mp ha
  have h : Fits K (if b.2 then v else neg v) := by split <;> first | exact hv | exact hv.negate
  exact (h.raised b.1 a ha').trans (Nat.add_le_add_right (hw b hb) _)

theorem Fits.append (hw : Fits J w) (hv : Fits J v) : Fits J (w++v) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hw a) (hv a)

theorem Fits.up (hw : Fits J w) (hl : J ≤ K) : Fits K w := fun a ha => (hw a ha).trans hl

end PriceGames.Radix
