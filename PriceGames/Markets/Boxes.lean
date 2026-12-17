import PriceGames.Markets.Market
import Mathlib.Data.Real.Archimedean

/-!
**An ordinary LP at one scale.** Only the rounded and capped gaps are needed
to compute the boxed price. The conceptual uncapped market is used in the proof.
-/

noncomputable section
open Finset
namespace PriceGames.Market
variable {I E O : Type*}

def Box (z : I → ℝ) (R : ℝ) (p : I → ℝ) : Prop := ∀ i, |p i - z i| ≤ R

theorem box_interp (z : I → ℝ) (R : ℝ) : IsBox (Box z R) := by
  intro p q hp hq x hx i
  have ep := abs_le.mp (hp i)
  have eq := abs_le.mp (hq i)
  rw [abs_le]
  rcases hx i with h|h <;> constructor <;> linarith

theorem box_slot {z x : I → ℝ} {R : ℝ} (hr : 0 ≤ R) (h : Box z R x) (s : Slot I) :
    |s.read x - s.read z| ≤ R := by
  cases s with
  | cash => simpa [Slot.read]
  | up i => exact h i
  | down i => simpa only [Slot.read, neg_sub_neg, abs_sub_comm (z i) (x i)] using h i

variable [Fintype O] [Nonempty O]

def loss (s : O → Slot I) (b : O → ℝ) (z : I → ℝ) (o : O) : ℝ :=
  utility s b z - (b o + (s o).read z)

def floorGap (h a : ℝ) := (⌊a / h⌋ : ℝ) * h

theorem floorGap_bounds {h : ℝ} (hh : 0 < h) (a : ℝ) :
    floorGap h a ≤ a ∧ a < floorGap h a + h := by
  unfold floorGap
  constructor
  · exact (le_div_iff₀ hh).mp (Int.floor_le _)
  · have hi := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (a / h))
    linarith

def rounded (s : O → Slot I) (b : O → ℝ) (z : I → ℝ) (h : ℝ) (o : O) :=
  utility s b z - (s o).read z - floorGap h (loss s b z o)

theorem rounded_bound (s : O → Slot I) (b : O → ℝ) (z : I → ℝ) {h : ℝ}
    (hh : 0 < h) (o : O) : |rounded s b z h o - b o| ≤ h := by
  have hb := floorGap_bounds hh (loss s b z o)
  unfold rounded
  unfold loss at *
  rw [abs_le]
  constructor <;> linarith

def localValue (s : O → Slot I) (b : O → ℝ) (z : I → ℝ) (R h : ℝ) (x : I → ℝ) :=
  topVal fun o => (s o).read (x - z) - min (2*R) (floorGap h (loss s b z o))

/-- The clipped local objective differs from the full rounded utility by a
constant throughout the box. The omitted constant can be very large. -/
theorem local_eq (s : O → Slot I) (b : O → ℝ) {x z : I → ℝ} {R h : ℝ}
    (hr : 0 ≤ R) (hx : Box z R x) :
    localValue s b z R h x + utility s b z = utility s (rounded s b z h) x := by
  have aux (o : O) : rounded s b z h o + (s o).read x ≤ utility s (rounded s b z h) x :=
    le_topVal (fun k => rounded s b z h k + (s k).read x) o
  have low : utility s b z - R ≤ utility s (rounded s b z h) x := by
    obtain ⟨j, hj⟩ := topVal_at (fun o => b o + (s o).read z)
    have hj' : loss s b z j = 0 := sub_eq_zero.mpr hj.symm
    have h1 := aux j
    simp only [rounded, hj', floorGap, zero_div, Int.floor_zero, Int.cast_zero,
      zero_mul, sub_zero] at h1
    linarith [(abs_le.mp (box_slot hr hx (s j))).1]
  unfold localValue
  rw [← topVal_shift]
  apply le_antisymm
  · apply topVal_le
    intro o
    rw [read_sub]
    rcases le_total (2*R) (floorGap h (loss s b z o)) with hl|hl
    · rw [min_eq_left hl]
      linarith [(abs_le.mp (box_slot hr hx (s o))).2]
    · rw [min_eq_right hl]
      have h1 := aux o
      unfold rounded at h1 ⊢
      linarith
  · unfold utility
    apply topVal_mono
    intro o
    rw [read_sub]
    unfold rounded utility
    linarith only [min_le_right (2*R) (floorGap h (loss s b z o))]

variable [Fintype E] [LinearOrder I]

def localCost (s : E → O → Slot I) (w : E → ℝ) (b : E → O → ℝ) (z : I → ℝ) (R h : ℝ)
    (x : I → ℝ) :=
  ∑ e, w e * localValue (s e) (b e) z R h x

theorem local_min {s : E → O → Slot I} {w : E → ℝ} {b : E → O → ℝ}
    {z q : I → ℝ} {R h : ℝ} (hr : 0 ≤ R)
    (hq : LexMin (Box z R) (localCost s w b z R h) q) :
    LexMin (Box z R) (cost s w (fun e => rounded (s e) (b e) z h)) q := by
  have eqn (x : I → ℝ) (hx : Box z R x) :
      cost s w (fun e => rounded (s e) (b e) z h) x =
      localCost s w b z R h x + cost s w b z := by
    unfold localCost cost
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [← mul_add, local_eq _ _ hr hx]
  refine ⟨hq.mem, ?_, ?_⟩
  · intro x hx
    rw [eqn q hq.mem, eqn x hx]
    exact add_le_add_right (hq.opt x hx) _
  · intro x hx hle
    rw [eqn q hq.mem, eqn x hx] at hle
    exact hq.lex x hx (le_of_add_le_add_right hle)

/-- If either the global optimizer is in the search box, or the local
optimizer is safely interior, the two prices are close. -/
theorem boxed_error [Fintype I] {s : E → O → Slot I} {w : E → ℝ} {b : E → O → ℝ}
    {z p q : I → ℝ} {R h : ℝ} (hw : ∀ e, 0 ≤ w e) (hh : 0 < h) (hr : 2*h ≤ R)
    (hp : LexMin (fun _ => True) (cost s w b) p)
    (hq : LexMin (Box z R) (localCost s w b z R h) q)
    (hin : Box z R p ∨ Box z (R/2) q) :
    Box p (Fintype.card I * (4*h)) q := by
  apply stability_of_moves hw hp (local_min (by linarith) hq) hh
    (fun e => rounded_bound (s e) (b e) z hh)
  intro t ht hg
  refine ⟨trivial, ?_⟩
  rcases hin with h1|h1
  · exact box_interp z R _ _ h1 hq.mem _ (fun i => (jump_between ht hh hg i).2)
  · intro i
    have hi := abs_le.mp (h1 i)
    simp only [Pi.sub_apply, jump, step, abs_le]
    split_ifs <;> constructor <;> linarith

end PriceGames.Market
