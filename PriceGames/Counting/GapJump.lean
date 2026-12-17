import PriceGames.Prices.Evaluation.Snapshot
import Mathlib.Data.Nat.Choose.Basic

/-! A vector-only jump for a nilpotent forward difference after a short
warm-up. Binomial coefficients use a short falling product, never Pascal
recursion on the (binary, potentially enormous) first argument. -/
namespace PriceGames.Gap
variable {Q : Type*}
abbrev V (Q : Type*) := Q → ℤ
abbrev Op (Q : Type*) := V Q → V Q

def times (A : Op Q) : ℕ → Op Q
  | 0 => id
  | n+1 => fun f => A (times A n f)

theorem succ (A : Op Q) (n : ℕ) (f : V Q) : times A (n+1) f = A (times A n f) := by rfl

def Linear (A : Op Q) := ∀ f g, A (f-g) = A f - A g

theorem times_add (A : Op Q) (m n : ℕ) (f : V Q) :
    times A (m+n) f = times A m (times A n f) := by
  induction m with
  | zero => rw [zero_add]; rfl
  | succ m ih => rw [Nat.succ_add,succ,ih,succ]

theorem commute (A : Op Q) (n : ℕ) (f : V Q) :
    times A n (A f) = A (times A n f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ,ih,succ]

variable {A : Op Q}

theorem linear_times (h : Linear A) (n : ℕ) : Linear (times A n) := by
  intro f g
  induction n with
  | zero => rfl
  | succ n ih => simp only [times,ih,h _ _]

def diff (A : Op Q) : Op Q := fun f => A f - f

theorem commute_diff (h : Linear A) (n d : ℕ) (f : V Q) :
    times A n (times (diff A) d f) = times (diff A) d (times A n f) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [succ (diff A),succ (diff A),← ih]
    change times A n (A _ - _) = A _ - _
    rw [linear_times h n _ _,commute]

/-- At rank below k the coefficient vector already vanishes. The next
difference kills rank k after another b ordinary steps. -/
theorem vanish (h : Linear A) (rank : Q → ℕ) (b d : ℕ)
    (bound : ∀ q, rank q < d)
    (settles : ∀ (k : ℕ) (f : V Q), (∀ q, rank q < k → f q = 0) →
      ∀ q, rank q ≤ k → times A (b+1) f q = times A b f q)
    (f : V Q) : times (diff A) d (times A (b*d) f) = 0 := by
  have aux (k : ℕ) : ∀ q, rank q < k →
      times A (b*k) (times (diff A) k f) q = 0 := by
    induction k with
    | zero => intro q hq; omega
    | succ k ih =>
      intro q hq
      rw [Nat.mul_succ, Nat.add_comm, times_add, succ (diff A) k]
      let g := times (diff A) k f
      change times A b (times A (b*k) (A g - g)) q = 0
      rw [linear_times h _ _ _,commute,linear_times h _ _ _,commute,Pi.sub_apply,sub_eq_zero]
      exact settles k _ ih q (Nat.le_of_lt_succ hq)
  rw [← commute_diff h]
  exact funext fun q => aux d q (bound q)

def bin (n k : ℕ) := n.descFactorial k / k.factorial

theorem bin_ok (n k : ℕ) : bin n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

def poly (A : Op Q) (n : ℕ) : ℕ → ℕ → V Q → V Q
  | 0, _, _ => 0
  | d+1, j, f => fun q => (bin n j : ℤ) * f q + poly A n d (j+1) (diff A f) q

theorem pascal (A : Op Q) (n d j : ℕ) (f : V Q) :
    poly A (n+1) d (j+1) f = poly A n d j f + poly A n d (j+1) f := by
  induction d generalizing j f with
  | zero => simp [poly]
  | succ d ih =>
    funext q
    simp only [Pi.add_apply,poly,bin_ok,Nat.choose_succ_succ',Nat.cast_add,ih]
    ring

theorem origin (A : Op Q) (d j : ℕ) (f : V Q) : poly A 0 d (j+1) f = 0 := by
  induction d generalizing j f with
  | zero => rfl
  | succ d ih => funext q; simp [poly,bin_ok,ih]

theorem poly_eq (h : Linear A) (n d : ℕ) (f : V Q)
    (hf : times (diff A) d f = 0) : poly A n d 0 f = times A n f := by
  have z (n : ℕ) : times A n 0 = 0 := by
    simpa using linear_times h n (0:V Q) 0
  induction n generalizing d f with
  | zero =>
    cases d with
    | zero => exact hf.symm
    | succ d => funext q; simp [poly,bin_ok,origin,times]
  | succ n ih =>
    cases d with
    | zero =>
      change f = 0 at hf
      rw [hf,z]; rfl
    | succ d =>
      have hg : times (diff A) d (diff A f) = 0 := (commute _ _ _).trans hf
      calc
        _ = poly A n (d+1) 0 f + poly A n d 0 (diff A f) := by
          funext q
          simp only [Pi.add_apply,poly,bin_ok,pascal A n d 0]
          rw [show (n+1).choose 0 = 1 by simp,show n.choose 0 = 1 by simp]
          ring
        _ = _ := by
          rw [ih _ _ hf, ih _ _ hg, diff,linear_times h n _ _,commute,succ]
          rw [add_comm,sub_add_cancel]

/-- The executable uses first-order tables even between recursive steps. -/
abbrev Table (Q : Type*) := Exec.Snapshot Q ℤ
variable [Fintype Q] [DecidableEq Q]

def get (t : Table Q) := Exec.readAt 0 t

def warm (A : Op Q) (f : Table Q) : ℕ → Table Q
  | 0 => f
  | n+1 => Exec.save (A (get (warm A f n)))

def series (A : Op Q) (n : ℕ) : ℕ → ℕ → Table Q → Table Q
  | 0, _, _ => Exec.save 0
  | d+1, j, f =>
    let next := Exec.save (diff A (get f))
    let tail := series A n d (j+1) next
    let c := bin n j
    Exec.save (fun q => (c : ℤ)*get f q + get tail q)

theorem warm_ok (A : Op Q) (f : Table Q) (n : ℕ) :
    get (warm A f n) = times A n (get f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [warm,show ∀ v : V Q, get (Exec.save v) = v from Exec.saved 0,ih]; rfl

theorem series_ok (A : Op Q) (n d j : ℕ) (f : Table Q) :
    get (series A n d j f) = poly A n d j (get f) := by
  have s : ∀ v : V Q, get (Exec.save v) = v := Exec.saved 0
  induction d generalizing j f with
  | zero => exact s 0
  | succ d ih => simp only [series,s,ih,poly]

def jump (A : Op Q) (b d n : ℕ) (f : Table Q) : Table Q :=
  if n ≤ b*d then warm A f n else series A (n-b*d) d 0 (warm A f (b*d))

theorem jump_ok (h : Linear A) (b d n : ℕ) (f : Table Q)
    (hf : times (diff A) d (times A (b*d) (get f)) = 0) :
    get (jump A b d n f) = times A n (get f) := by
  unfold jump
  split
  · exact warm_ok _ _ _
  · rename_i hn
    rw [series_ok,warm_ok,poly_eq h _ _ _ hf, ← times_add,Nat.sub_add_cancel (by omega)]

end PriceGames.Gap
