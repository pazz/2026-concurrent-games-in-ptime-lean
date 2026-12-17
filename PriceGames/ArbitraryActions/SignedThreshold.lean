import PriceGames.ArbitraryActions.Columns.Orders
import PriceGames.Foundations.Horizon
import PriceGames.Counting.SparseWords.Round

/-! Section 5. A single signed integer matrix is shared by all the feasibility queries. -/
noncomputable section
namespace PriceGames.Sign.Threshold
open Price Ratios Finset
open scoped Classical
variable {A B : Type*} [Fintype A] [Fintype B]

def grid (A B : Type*) [Fintype A] [Fintype B] (k : ℕ) : ℕ :=
  8 * Fintype.card A * Fintype.card B * 2^k

def threshold (A B : Type*) [Fintype A] [Fintype B] : ℕ :=
  4 * Fintype.card A * Fintype.card B

def round (k : ℕ) (V : A → B → ℝ) (i : A) (l : B) : ℤ :=
  ⌈(grid A B k:ℝ) * V i l⌉

def score (C : A → B → ℤ) (u : A → ℝ) (j : B) := ∑ i, u i * (C i j:ℝ)

def Pass (C : A → B → ℤ) (j : B) :=
  ∃ u : A → ℝ, UnitVec u ∧ (∀ l, 0 ≤ score C u l) ∧
    (threshold A B:ℝ) ≤ score C u j

theorem bounds (k : ℕ) (V : A → B → ℝ) (i : A) (l : B) :
    (grid A B k:ℝ)*V i l ≤ (round k V i l:ℝ) ∧
    (round k V i l:ℝ) ≤ (grid A B k:ℝ)*V i l + 1 :=
  ⟨Int.le_ceil _,(Int.ceil_lt_add_one _).le⟩

variable [Nonempty A] [Nonempty B] {j : B}

omit [Nonempty A] in
theorem short (k : ℕ) (U : A → B → ℝ) (t : B → ℝ) (ht : ∀ l, 0 < t l)
    (i : A) (l : B) : |round k (scaled U t) i l| ≤ (grid A B k:ℤ) :=
  up_bits (scaled_le U ht i l)

omit [Nonempty A] in
/-- The sparse comparison procedure computes the exact signed LP entry.
Here w encodes the column-scaled numerator and d the row maximum.
A zero maximum gives zero on both sides. -/
theorem rounded_entry (k : ℕ) (U : A → B → ℝ) (t : B → ℝ) (ht : ∀ l, 0 < t l)
    (i : A) (l : B) {w d : Radix.Word}
    (hw : Radix.eval w = U i l * t l) (hd : Radix.eval d = factor U t i) :
    Radix.ceil (grid A B k) w d = round k (scaled U t) i l ∧
    |Radix.ceil (grid A B k) w d| ≤ (grid A B k : ℤ) := by
  have h := scaled_le U ht i l
  have hu : |Radix.eval w / Radix.eval d| ≤ 1 := by rw [hw,hd]; exact h
  rw [Radix.ceil_ok _ (hd.symm ▸ factor_pos U ht i) hu,hw,hd]
  exact ⟨rfl,short k U t ht i l⟩

theorem excluded {C : A → B → ℤ} {v : B → ℝ} (hv : ∀ l, 0 ≤ v l)
    (hp : 0 < v j) (hd : ∀ i, (∑ l, v l * (C i l:ℝ)) ≤ 2*Fintype.card B*v j) :
    ¬ Pass C j := by
  rintro ⟨u,hu,hn,hj⟩
  have bound : v j * (threshold A B:ℝ) ≤ Fintype.card A * (2*Fintype.card B*v j) := by
    calc
      _ ≤ v j * score C u j := mul_le_mul_of_nonneg_left hj hp.le
      _ ≤ ∑ l, v l * score C u l :=
        single_le_sum (fun l _ => mul_nonneg (hv l) (hn l)) (mem_univ j)
      _ = ∑ i, u i * ∑ l, v l * (C i l:ℝ) := by
        simp only [score,mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => mul_left_comm _ _ _
      _ ≤ ∑ _i : A, 2*Fintype.card B*v j := sum_le_sum fun i _ =>
        (mul_le_mul_of_nonneg_left (hd i) (hu i).1).trans
          (mul_le_of_le_one_left (by positivity) (hu i).2)
      _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]
  unfold threshold at bound
  push_cast at bound
  have p : 0 < (Fintype.card A:ℝ)*Fintype.card B*v j := by positivity
  linarith only [p,bound]

variable {U : A → B → ℝ} {t : B → ℝ} {k : ℕ}

omit [Nonempty A] in
theorem force_plus {x : A → ℝ}
    (ht : ∀ j, 0 < t j) (hx : ∀ i, 0 ≤ x i)
    (h : ∀ l, tiny k * volume U x l ≤ ∑ i, x i * U i l)
    (hp : 0 < volume U x j) (hm : ∀ l, t l * volume U x l ≤ 2 * (t j * volume U x j)) :
    Pass (round k (scaled U t)) j := by
  let M := 2 * (t j * volume U x j)
  have hM : 0 < M := mul_pos (by norm_num) (mul_pos (ht j) hp)
  let w := fun i => x i * factor U t i / M
  have hw : UnitVec w := by
    intro i
    refine ⟨div_nonneg (mul_nonneg (hx i) (factor_pos U ht i)) hM.le,?_⟩
    apply div_le_one_of_le₀ _ hM.le
    obtain ⟨l,hl⟩ := topVal_at (fun l => |U i l| * t l)
    unfold factor
    rw [← hl]
    have hs : x i * |U i l| ≤ volume U x l := single_le_sum
      (fun a _ => mul_nonneg (hx a) (abs_nonneg (U a l))) (mem_univ i)
    change _ ≤ 2 * _
    linarith only [mul_le_mul_of_nonneg_left hs (ht l).le,hm l]
  have he (i : A) (l : B) :
      w i * scaled U t i l = (t l/M)*(x i * U i l) := by
    dsimp [w]
    rw [div_mul_eq_mul_div,mul_assoc,undo U ht]
    ring
  have hb (l : B) : (grid A B k:ℝ)*((t l/M)*(tiny k * volume U x l)) ≤
      score (round k (scaled U t)) w l := by
    calc
      _ ≤ (grid A B k:ℝ) * ∑ i, w i * scaled U t i l := by
        simp only [he,← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h l) (div_nonneg (ht l).le hM.le)) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [score,mul_sum]
        apply sum_le_sum
        intro i _
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (bounds _ _ _ _).1 (hw i).1
  refine ⟨w,hw,?_,?_⟩
  · intro l
    apply le_trans _ (hb l)
    have hvol : 0 ≤ volume U x l := sum_nonneg fun i _ => mul_nonneg (hx i) (abs_nonneg _)
    have := tiny_pos k
    have := ht l
    positivity
  · apply le_trans _ (hb j)
    apply le_of_eq
    unfold M grid tiny threshold
    push_cast
    have := ht j
    field_simp; ring

theorem force_minus {y : B → ℝ}
    (ht : ∀ l, 0 < t l) (hy : ∀ l, 0 ≤ y l)
    (h : ∀ i, (∑ l, y l * U i l) ≤ 0)
    (hp : 0 < y j) (hm : ∀ l, y l / t l ≤ 2 * (y j / t j)) :
    ¬ Pass (round k (scaled U t)) j := by
  let v := fun l => y l / t l
  have hv (l : B) : 0 ≤ v l := div_nonneg (hy _) (ht _).le
  apply excluded hv (div_pos hp (ht j))
  intro i
  have hn : (∑ l, v l * scaled U t i l) ≤ 0 := by
    have he (l : B) : v l * scaled U t i l = (factor U t i)⁻¹ * (y l * U i l) := by
      simp only [v,scaled,div_eq_mul_inv]
      calc
        _ = t l * (t l)⁻¹ * ((factor U t i)⁻¹ * (y l * U i l)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (ht l).ne',one_mul]
    simp only [he,← mul_sum]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (factor_pos U ht i)) (h i)
  calc
    _ ≤ ∑ l, ((grid A B k:ℝ)*(v l * scaled U t i l) + 2*v j) := by
      apply sum_le_sum
      intro l _
      apply le_trans (mul_le_mul_of_nonneg_left (bounds _ _ _ _).2 (hv l))
      rw [mul_add,mul_left_comm (v l),mul_one]
      exact add_le_add le_rfl (hm l)
    _ ≤ ∑ _l : B, 2*v j := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hn)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

end PriceGames.Sign.Threshold
