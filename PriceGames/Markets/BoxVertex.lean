import PriceGames.Markets.MarketSafety
import PriceGames.Markets.Bins

/-!
The normalized LP has half-integral prices, independently of the weights.
A periodic odd direction preserves every active tie. It also fixes both
walls of each integer interval. The lexicographic choice makes it zero.
-/
noncomputable section
namespace PriceGames.Local
open Finset Market
variable {I E O : Type*}

def wave (x : ℝ) :=
  min (Int.fract x) (Int.fract (-x)) * (Int.fract x - Int.fract (-x))

theorem wave_neg (x : ℝ) : wave (-x) = -wave x := by
  unfold wave
  rw [neg_neg,min_comm]
  ring

theorem wave_shift (x : ℝ) (i : ℤ) : wave (x+i) = wave x := by
  simp only [wave,Int.fract_add_intCast,neg_add_rev,add_comm (-(i:ℝ)),
    ← sub_eq_add_neg,Int.fract_sub_intCast]

theorem wave_zero {x : ℝ} (h : wave x = 0) : ∃ z : ℤ, 2*x = (z:ℝ) := by
  have he : Int.fract x = Int.fract (-x) := by
    rcases mul_eq_zero.mp h with h|h
    · rcases le_total (Int.fract x) (Int.fract (-x)) with e|e
      · rw [min_eq_left e] at h
        exact h.trans (Int.fract_neg_eq_zero.mpr h).symm
      · rw [min_eq_right e] at h
        exact (Int.fract_neg_eq_zero.mp h).trans h.symm
    · exact sub_eq_zero.mp h
  refine ⟨⌊x⌋ - ⌊-x⌋,?_⟩
  rw [Int.cast_sub]
  linarith only [he,Int.fract_add_floor x,Int.fract_add_floor (-x)]

theorem wave_bound (x : ℝ) : |wave x| ≤ min (Int.fract x) (Int.fract (-x)) := by
  have h1 := Int.fract_nonneg x
  have h2 := Int.fract_nonneg (-x)
  unfold wave
  rw [abs_mul,abs_of_nonneg (le_min h1 h2)]
  apply mul_le_of_le_one_right (le_min h1 h2)
  rw [abs_le]
  constructor <;> linarith [Int.fract_lt_one x,Int.fract_lt_one (-x)]

theorem wave_unit (p : I → ℝ) : UnitDir (fun i => wave (p i)) :=
  fun i => (wave_bound (p i)).trans ((min_le_left _ _).trans (Int.fract_lt_one _).le)

theorem read_wave (p : I → ℝ) (s : Slot I) :
    s.read (fun i => wave (p i)) = wave (s.read p) := by
  cases s with
  | cash => simp [Slot.read,wave]
  | up => rfl
  | down => exact (wave_neg _).symm

theorem slack {x : ℝ} {r : ℕ} (hx : |x| ≤ r) : |x| + |wave x| ≤ r := by
  have h1 : ∀ y : ℝ, 0 ≤ y → Int.fract y ≤ y := fun y h =>
    sub_le_self _ (Int.cast_nonneg.mpr (Int.floor_nonneg.mpr h))
  have hi := h1 (x+r) (by linarith [(abs_le.mp hx).1])
  have lo := h1 (-x+r) (by linarith [(abs_le.mp hx).2])
  rw [Int.fract_add_natCast] at hi lo
  have hh := le_min_iff.mp (wave_bound x)
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_nonpos h]; linarith

variable [Fintype I] [LinearOrder I] [Fintype O] [Nonempty O] [DecidableEq O] {r : ℕ}

theorem half_integral {w : Key I O r → ℝ} (hw : ∀ e, 0 ≤ w e) (i : I) :
    ∃ z : ℤ, 2*small w i = (z:ℝ) ∧ |z| ≤ 2*(r:ℤ) := by
  let p := small w
  let v := fun i => wave (p i)
  have hp := small_spec w
  have ht (e : Key I O r) (a b : O) (ha : Active (plane e) (constant e) p a)
      (hb : Active (plane e) (constant e) p b) : (plane e a).read v = (plane e b).read v := by
    have he := ha.trans hb.symm
    let m : ℤ := (e a).2.val - (e b).2.val
    have heq : (plane e a).read p = (plane e b).read p + (m:ℝ) := by
      unfold m
      push_cast
      unfold constant at he
      linarith only [he]
    exact (read_wave p _).trans ((congrArg wave heq).trans
      ((wave_shift _ _).trans (read_wave p _).symm))
  obtain ⟨δ,hd,hu,hc⟩ := step_cost hw (wave_unit p) ht
  let u := fun i => δ*v i
  have hpos (j : I) : |p j| ≤ (r:ℝ) := by simpa [p] using hp.mem j
  have hsize (j : I) : |p j| + |u j| ≤ (r:ℝ) := by
    unfold u v
    rw [abs_mul,abs_of_pos hd]
    exact (add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) hu) _).trans
      (slack (hpos j))
  have ha : Box 0 (r:ℝ) (p+u) := fun j => by
    simpa using (abs_add_le _ _).trans (hsize j)
  have hb : Box 0 (r:ℝ) (p-u) := fun j => by
    simpa [sub_eq_add_neg] using (abs_add_le (p j) (-(u j))).trans (by
      rw [abs_neg]; exact hsize j)
  have he : δ * wave (p i) = 0 := no_move hp hp ha hb hc i
  obtain ⟨z,hz⟩ := wave_zero ((mul_eq_zero.mp he).resolve_left hd.ne')
  refine ⟨z,hz,?_⟩
  rw [← Int.cast_le (R:=ℝ),Int.cast_abs,← hz,abs_mul]
  push_cast
  norm_num
  linarith [hpos i]

end PriceGames.Local
