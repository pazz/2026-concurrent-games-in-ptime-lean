import PriceGames.Counting.GapReader

/-! Backward vector propagation through the actual sparse event list.
A whole gap needs at most (width H + 1) * (#lanes * K + 1) transitions.
No state-by-state matrix is constructed. -/
namespace PriceGames.Gap
open Finset Count
variable {L F : Type*} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
    {K H : ℕ} {a : Score L F}

def propagate (a : Score L F) (cs : List (F → ℤ)) (v : V (State L F K H)) :
    V (State L F K H) := cs.foldr (step a) v

theorem propagate_eq (a : Score L F) (cs : List (F → ℤ)) (v : V (State L F K H))
    (q : State L F K H) :
    propagate a cs v q = ∑ j, (product (reader K H a) cs q j : ℤ) * v j := by
  induction cs generalizing q with
  | nil => simp [propagate,product,ident,ite_mul]
  | cons c cs ih =>
    change step a c (propagate a cs v) q = _
    rw [product]
    simp only [Count.mul,edge,Nat.cast_sum,Nat.cast_mul,sum_mul]
    conv => rhs; arg 2; ext j; rw [sum_comm]
    rw [sum_comm]
    unfold step
    apply sum_congr rfl
    intro x _
    by_cases h : Advance q x
    · simp [reader,h,ite_mul,ih]
    · simp [reader,h]

omit [Fintype F] [DecidableEq F] in
theorem skipped (a : Score L F) (n : ℕ) (r : List (F → ℤ)) (v : V (State L F K H)) :
    propagate a (List.replicate n 0 ++ r) v = times (step a 0) n (propagate a r v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append,succ,← ih];rfl

def scan (a : Score L F) (n : ℕ) (c : ℕ → F → ℤ) (v : Table (State L F K H)) :
    ℕ → List ℕ → Table (State L F K H)
  | i, [] => jump (step a 0) (width H) (Fintype.card L*K+1) (n-i) v
  | i, j::js =>
    let rest := scan a n c v (j+1) js
    let t := Exec.save (step a (c j) (get rest))
    jump (step a 0) (width H) (Fintype.card L*K+1) (j-i) t

theorem scan_eq (ha : ∀ f, a (empty L) f = 0)
    (n : ℕ) (c : ℕ → F → ℤ) (v : Table (State L F K H)) (i : ℕ) (js : List ℕ) :
    get (scan a n c v i js) =
      propagate a (expand (Radix.blocks n c i js)) (get v) := by
  have hj (m : ℕ) (t : Table (State L F K H)) :=
    jump_ok (linear a 0) (width H) (Fintype.card L*K+1) m t (nilpotent ha (get t))
  induction js generalizing i with
  | nil =>
    rw [scan,hj,Radix.blocks,expand,skipped]
    rfl
  | cons j js ih =>
    rw [scan,Radix.blocks,expand,skipped,expand]
    simp only [hj,show ∀ f : V (State L F K H), get (Exec.save f) = f from Exec.saved 0,ih]
    rfl

def count (n K W P : ℕ) (a : Score L F) (w : F → Radix.Word) (s : F → Bool) :=
  let H := W+P
  let ok := accept K H (Radix.prepare n W P w).final s
  let v := Exec.save (fun q => if ok q then (1:ℤ) else 0)
  let t := scan a n (Radix.signs w) v 0 ((Radix.events w n).sort (· ≤ ·))
  (get t (start L F K H)).toNat

theorem count_eq (ha : ∀ f, a (empty L) f = 0) (n K W P : ℕ)
    (w : F → Radix.Word) (s : F → Bool) :
    count n K W P a w s = Radix.count n K W P a w s := by
  unfold count Radix.count
  dsimp only
  rw [scan_eq ha,propagate_eq,stored,execute,runs_correct]
  let q := start L F K (W+P)
  let ok := accept (L:=L) K (W+P) (Radix.prepare n W P w).final s
  let cs := expand (Radix.runs n w)
  have e : get (Exec.save (fun x => if ok x then (1:ℤ) else 0)) =
      fun x => if ok x then (1:ℤ) else 0 := Exec.saved 0 _
  change (∑ j, (product (reader K (W+P) a) cs q j : ℤ) *
    get (Exec.save (fun x => if ok x then (1:ℤ) else 0)) j).toNat = _
  rw [e]
  let u := ∑ j, product (reader K (W+P) a) cs q j * (if ok j then 1 else 0)
  have hu : (∑ j, (product (reader K (W+P) a) cs q j : ℤ) *
      (if ok j then 1 else 0)) = (u:ℤ) := by simp [u]
  rw [hu,Int.toNat_natCast]
  rfl

open scoped Classical in
/-- The accelerated counter counts exactly the admissible tuples of masks.
The comparison with the dense counter is internal to this proof. -/
theorem count_masks {J W P : ℕ} {w : F → Radix.Word}
    (hz : ∀ f, a (empty L) f = 0) (hp : ∀ f, Radix.Fits J (w f))
    (hb : ∀ f, (w f).length ≤ W) (ha : ∀ x f, |a x f| ≤ (P:ℤ))
    (n K : ℕ) (s : F → Bool) :
    count n K W P a w s = ∑ x : L → Binary.Mask n K,
      if Count.allowed a (fun f => Radix.eval (w f)) s x then 1 else 0 := by
  rw [count_eq hz, Radix.count_words hp hb ha]

variable {S : Finset ℝ} {m J W P : ℕ}

/-- Taking both endpoint tests for each axis turns the accelerated mask
counter into the multiplicity of that cell. Missing endpoints impose no test. -/
theorem cell_count (r : Cells.Cell F S) {w : F × Bool → Radix.Word}
    (hz : ∀ f, a (empty L) f = 0) (ha : ∀ x f, |a x f| ≤ (P:ℤ))
    (hw : ∀ f, Radix.eval (w f) = Cells.threshold r f)
    (hp : ∀ f, Radix.Fits J (w f)) (hb : ∀ f, (w f).length ≤ W) (m K : ℕ) :
    count m K W P (Cells.compare r a) w (Cells.sense r) = Cells.count m K a r := by
  classical
  have zero (f) : Cells.compare r a (empty L) f = 0 := by simp [Cells.compare,hz]
  rw [count_masks zero hp hb (Cells.bounded r ha),Cells.count,card_filter]
  apply sum_congr rfl
  intro x _
  rw [show (fun f => Radix.eval (w f)) = Cells.threshold r from funext hw]
  simp only [Cells.tests]

/-- One table entry per cell suffices to sum any quantity constant on
the cells. In particular one may use the weight assigned to a local type. -/
theorem weighted (v : (L → Binary.Mask m K) → ℝ)
    (same : ∀ x y, Cells.Same S (Count.eval a x) (Count.eval a y) → v x = v y)
    {w : Cells.Cell F S → F × Bool → Radix.Word}
    (hz : ∀ f, a (empty L) f = 0) (ha : ∀ x f, |a x f| ≤ (P:ℤ))
    (hw : ∀ r f, Radix.eval (w r f) = Cells.threshold r f)
    (hp : ∀ r f, Radix.Fits J (w r f)) (hb : ∀ r f, (w r f).length ≤ W) :
    ∃ b : Cells.Cell F S → ℝ, (∀ x, b (Cells.locate S (Count.eval a x)) = v x) ∧
      (∑ x, v x) = ∑ r, (count m K W P (Cells.compare r a) (w r) (Cells.sense r) : ℝ) * b r := by
  classical
  obtain ⟨b,hs,hv⟩ := Cells.table_sum a v same
  refine ⟨b,hs,hv.trans ?_⟩
  apply sum_congr rfl
  intro r _
  rw [cell_count r hz ha (hw r) (hp r) (hb r)]

end PriceGames.Gap
