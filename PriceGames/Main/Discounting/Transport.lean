import PriceGames.Main.Discounting.Gram
import PriceGames.Main.Discounting.Leading

/-! Transport feasibility of a parameterized LP to any sufficiently small
positive parameter. This argument is used only to bound convergence. -/
noncomputable section
namespace PriceGames.Patience
open Finset
open Discount (bits)
variable {V C : Type*} [Fintype C] {m : ℕ}

theorem Bounded.subset_sum {f : ℝ → C → ℝ} (h : ∀ i, Bounded m (fun x => f x i)) (S : Finset C) :
    Bounded (width (Fintype.card C)+m) (fun x => ∑ i ∈ S, f x i) := by
  unfold Bounded
  rw [pow_add]
  apply (Expansion.sum (M:=2^m) _ h).enlarge
  exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (lt_width _).le)

variable {A : ℝ → C → V → ℝ} {b : ℝ → C → ℝ}

def normalBits (c m : ℕ) := width c + (m+m)
def squareBits (v c m : ℕ) := detBits v (normalBits c m)
def constraints (v c m : ℕ) :=
  let d := squareBits v c m
  d+(width v + (m+d)+1)

theorem gram_bound (ha : ∀ j i, Bounded m (fun z => A z j i)) (S : Finset C) (i l : V) :
    Bounded (normalBits (Fintype.card C) m) (fun z => gram S (A z) i l) :=
  Bounded.subset_sum (f:=fun z j => A z j i * A z j l) (fun j => (ha j i).mul (ha j l)) S

theorem normal_bound (ha : ∀ j i, Bounded m (fun z => A z j i))
    (hb : ∀ j, Bounded m (fun z => b z j)) (S : Finset C) (i : V) :
    Bounded (normalBits (Fintype.card C) m) (fun z => normal S (A z) (b z) i) :=
  Bounded.subset_sum (f:=fun z j => A z j i * b z j) (fun j => (ha j i).mul (hb j)) S

variable [Fintype V] [DecidableEq V]

theorem det_bound (ha : ∀ j i, Bounded m (fun z => A z j i)) (S : Finset C) :
    Bounded (squareBits (Fintype.card V) (Fintype.card C) m) (fun z => det S (A z)) :=
  Bounded.det (gram_bound ha S)

theorem num_bound (ha : ∀ j i, Bounded m (fun z => A z j i))
    (hb : ∀ j, Bounded m (fun z => b z j)) (S : Finset C) (i : V) :
    Bounded (squareBits (Fintype.card V) (Fintype.card C) m) (fun z => num S (A z) (b z) i) := by
  simp only [num,Matrix.cramer_apply]
  apply Bounded.det
  intro k l
  by_cases he : l = i
  · simp only [Matrix.updateCol_apply,he,if_true]
    exact normal_bound ha hb S k
  · simp only [Matrix.updateCol_apply,he,if_false]
    exact gram_bound ha S k l

theorem slack_bound (ha : ∀ j i, Bounded m (fun z => A z j i))
    (hb : ∀ j, Bounded m (fun z => b z j)) (S : Finset C) (j : C) :
    Bounded (constraints (Fintype.card V) (Fintype.card C) m)
      (fun z => slack S (A z) (b z) j) := by
  let d := squareBits (Fintype.card V) (Fintype.card C) m
  have h1 : Bounded (width (Fintype.card V) + (m+d)) (fun z => dot (A z j) (num S (A z) (b z))) :=
    Bounded.total (f:=fun z i => A z j i * num S (A z) (b z) i)
      (fun i => (ha j i).mul (num_bound ha hb S i))
  have hd := det_bound ha S
  exact hd.mul (h1.sub (((hb j).mul hd).up (Nat.le_add_left _ _)))

theorem transport (ha : ∀ j i, Bounded m (fun z => A z j i))
    (hb : ∀ j, Bounded m (fun z => b z j)) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≤ bits (constraints (Fintype.card V) (Fintype.card C) m + 1))
    (hy' : y ≤ bits (constraints (Fintype.card V) (Fintype.card C) m + 1))
    (hr : TrivialKernel (A x)) (hex : ∃ u, Feasible (A x) (b x) u) :
    ∃ v, Feasible (A y) (b y) v := by
  obtain ⟨S,hd,hs⟩ := witness hr hex
  have xs := small_of_bits hx hx'
  have ys := small_of_bits hy hy'
  have hl : Bounded (constraints (Fintype.card V) (Fintype.card C) m) (fun z => det S (A z)) :=
    (det_bound ha S).up (Nat.le_add_right _ _)
  have hd' := Expansion.nonzero hl xs ys hd
  exact ⟨_,valid_slacks hd' fun j =>
    (Expansion.nonneg (slack_bound ha hb S j) xs ys).mp (hs j)⟩

end PriceGames.Patience
