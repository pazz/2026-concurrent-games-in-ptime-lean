import PriceGames.ArbitraryActions.SignedThreshold
import PriceGames.ArbitraryActions.Columns.MatrixSearch
import PriceGames.Foundations.Saddle
import PriceGames.Prices.Recursion.LiveBound

/-!
Section 5. The unit-margin variant of the signed test
needs only an upper bound on the magnitudes. No lower bound on nonzero
entries, integrality, or determinant estimate is used in these proofs.
-/
noncomputable section
namespace PriceGames.Sign.Threshold
open Finset Ratios Price
open scoped Classical

/-- The column label of the inner search in Section 5. -/
def label {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (U : A → B → ℝ) (k : ℕ) : Label B :=
  fun p j => decide (Pass (round k (scaled U (fun l => scale (p l)))) j)

end PriceGames.Sign.Threshold

namespace PriceGames.Sign.Threshold.UnitMargin
open Finset Ratios Price
open scoped Classical
variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {W : A → B → ℝ} {E k D : ℕ} {x : B → ℝ}

theorem positive (he : ∀ i j, |W i j| ≤ 2^E)
    (hd : E + width (Fintype.card B) + 1 < 2^D)
    (hout : Meets (Sparse D D) (Threshold.label W k) x)
    (h : 1 ≤ Matrix.val (lower W k)) : ∀ j, 0 < x j := by
  obtain ⟨z,hz⟩ := Matrix.optimal_row (lower W k)
  have gain (j : B) : 1 + tiny k * volume W z.prob j ≤ ∑ i, z.prob i * W i j := by
    have hh := h.trans (hz j)
    unfold lower at hh
    rw [Mix.sub,Mix.scale] at hh
    exact le_sub_iff_add_le.mp hh
  have lo (j : B) : 1 ≤ volume W z.prob j := by
    have hv : 0 ≤ volume W z.prob j := sum_nonneg fun i _ =>
      mul_nonneg (z.pos i) (abs_nonneg _)
    exact (le_add_of_nonneg_right (mul_nonneg (tiny_pos k).le hv)).trans
      ((gain j).trans (sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (le_abs_self _) (z.pos i)))
  have hi (j : B) : volume W z.prob j ≤ 2^(E+width (Fintype.card B)) :=
    (z.upper (f:=fun i => |W i j|) (fun i => he i j)).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  choose m hm using fun j => order_exists
    (show 1 ≤ 1 * volume W z.prob j by rw [one_mul]; exact lo j)
    (by rw [one_mul]; exact hi j : 1 * volume W z.prob j ≤ 2^(E+width (Fintype.card B)))
  have con : Consistent univ true (fun j => m j) (Threshold.label W k) := by
    intro p j _ _ hmax
    apply decide_eq_true
    exact force_plus (fun l => scale_pos _) z.pos
      (fun l => (le_add_of_nonneg_left zero_le_one).trans (gain l))
      (zero_lt_one.trans_le (lo j))
      (fun l => top_row (hm l) (hm j) (by norm_num) (hmax l (mem_univ _)))
  intro j
  have hh := hout univ true (fun l => m l) (fun l _ => (hm l).short hd) con j (mem_univ _)
  exact lt_of_lt_of_le (Nat.cast_pos.mpr (hm j).pos) (sub_nonpos.mp hh)

/-- Adding one to every weight costs at most q·2^E in any row. -/
theorem full_support (he : ∀ i j, |W i j| ≤ 2^E)
    (h : Matrix.val (upper W k) ≤ -1) :
    ∃ w : B → ℝ, (∀ j, 1 ≤ w j ∧ w j ≤ 2^(E+width (Fintype.card B))) ∧
      ∀ i, (∑ j, w j * W i j) ≤ 0 := by
  obtain ⟨y,hy⟩ := Matrix.optimal_column (upper W k)
  let q := Fintype.card B
  let C := (q:ℝ)*2^E
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨fun j => C*y.prob j + 1,?_,?_⟩
  · intro j
    refine ⟨le_add_of_nonneg_left (mul_nonneg hc (y.pos j)),?_⟩
    have hj : y.prob j ≤ 1 := (single_le_sum (s:=univ)
      (fun i _ => y.pos i) (mem_univ j)).trans_eq y.mass
    have hq : (q:ℝ)+1 ≤ 2^width q := by exact_mod_cast Nat.succ_le_of_lt (lt_width q)
    calc
      _ ≤ C + 1 := add_le_add (mul_le_of_le_one_right hc hj) le_rfl
      _ ≤ ((q:ℝ)+1)*2^E := by
        unfold C
        rw [add_mul,one_mul]
        exact add_le_add le_rfl (one_le_pow₀ (by norm_num))
      _ ≤ _ := by rw [pow_add,mul_comm ((2:ℝ)^E)]; exact mul_le_mul_of_nonneg_right hq (by positivity)
  · intro i
    have hneg : y.avg (W i) ≤ -1 :=
      (y.mono (g:=upper W k i) (fun j =>
        le_add_of_nonneg_right (mul_nonneg (tiny_pos k).le (abs_nonneg _)))).trans ((hy i).trans h)
    have hsum : (∑ j, W i j) ≤ C := by
      simpa only [C,q,sum_const,card_univ,nsmul_eq_mul] using
        (sum_le_sum (s:=univ) fun j _ => (le_abs_self _).trans (he i j))
    simp only [add_mul,one_mul,mul_assoc,← mul_sum,sum_add_distrib]
    unfold Mix.avg at hneg
    linarith only [hsum,mul_le_mul_of_nonneg_left hneg hc]

theorem negative (he : ∀ i j, |W i j| ≤ 2^E)
    (hd : E + width (Fintype.card B) + 1 < 2^D)
    (hout : Meets (Sparse D D) (Threshold.label W k) x)
    (h : Matrix.val (upper W k) ≤ -1) : ∀ j, x j < 0 := by
  obtain ⟨w,hw,hneg⟩ := full_support he h
  have hp (j : B) := zero_lt_one.trans_le (hw j).1
  choose m hm using fun j => order_exists
    (show 1 ≤ 1 * w j by rw [one_mul]; exact (hw j).1)
    (by rw [one_mul]; exact (hw j).2 : 1 * w j ≤ 2^(E+width (Fintype.card B)))
  have con : Consistent univ false (fun j => -(m j:ℝ)) (Threshold.label W k) := by
    intro p j _ _ hmax
    apply decide_eq_false
    exact force_minus (fun l => scale_pos _) (fun l => (hp l).le) hneg (hp j)
      (fun l => top_column (hm l) (hm j) (by norm_num) (hmax l (mem_univ _)))
  intro j
  have hh := hout univ false (fun l => -(m l:ℝ)) (fun l _ => ((hm l).short hd).neg)
    con j (mem_univ _)
  exact lt_of_le_of_lt (sub_nonpos.mp hh) (neg_neg_of_pos (Nat.cast_pos.mpr (hm j).pos))

variable [LinearOrder B]

/-- Any designated column, in particular the first one, suffices. -/
def test (first : B) (E : ℕ) (W : A → B → ℝ) (k : ℕ) :=
  let D := width (E + width (Fintype.card B) + 1)
  decide (0 < Live.output D D (Threshold.label W k) first)

theorem test_spec (first : B) (he : ∀ i j, |W i j| ≤ 2^E) (k : ℕ) :
    (1 ≤ Matrix.val (lower W k) → test first E W k = true) ∧
    (Matrix.val (upper W k) ≤ -1 → test first E W k = false) := by
  let D := width (E + width (Fintype.card B) + 1)
  have out := Live.extremal D D (Threshold.label W k)
  exact ⟨fun h => decide_eq_true (positive he (lt_width _) out h first),
    fun h => decide_eq_false (not_lt.mpr (negative he (lt_width _) out h first).le)⟩

end PriceGames.Sign.Threshold.UnitMargin
