import PriceGames.Main.ClosedInterval

/-!
# The exact two-by-two sign test in Section 5

At most one product comparison is needed. The test first handles
pure rows and columns. In the remaining cases it compares the two
diagonal products, accepting equality.
-/
namespace PriceGames.Rises.Minor

/-- First check for a pure row or column. Otherwise use the two diagonals. -/
def check {X : Type*} [Zero X] [Mul X] [LE X] [DecidableLE X] (a b c d : X) : Bool :=
  if 0 ≤ a ∧ 0 ≤ b then true
  else if 0 ≤ c ∧ 0 ≤ d then true
  else if ¬ 0 ≤ a ∧ ¬ 0 ≤ c then false
  else if ¬ 0 ≤ b ∧ ¬ 0 ≤ d then false
  else if 0 ≤ a then decide (b*c ≤ a*d) else decide (a*d ≤ b*c)

def passes (a b c d : ℝ) :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ c+t*(a-c) ∧ 0 ≤ d+t*(b-d)

variable {a b c d : ℝ}

theorem swap : passes a b c d ↔ passes b a d c := by
  constructor <;> rintro ⟨t,ht,hu,h,k⟩ <;> exact ⟨t,ht,hu,k,h⟩

theorem negative (ha : a < 0) (hc : c < 0) : ¬ passes a b c d := by
  rintro ⟨t,ht,hu,h,_⟩
  rcases ht.eq_or_lt with h0 | hp
  · rw [← h0] at h
    linarith
  · linarith only [h, mul_neg_of_pos_of_neg hp ha,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu) hc.le]

/-- The two feasible intervals have a common endpoint exactly at a tie. -/
theorem mixed (ha : 0 ≤ a) (hb : b < 0) (hc : c < 0) (hd : 0 ≤ d) :
    passes a b c d ↔ b*c ≤ a*d := by
  have hp : 0 < a-c := by linarith
  have hn : b-d < 0 := by linarith
  have cmp := Interval.cross hp hn
  have lower (t : ℝ) : -c/(a-c) ≤ t ↔ 0 ≤ c+t*(a-c) := by
    rw [div_le_iff₀ hp]
    constructor <;> intro <;> linarith
  have upper (t : ℝ) : t ≤ -d/(b-d) ↔ 0 ≤ d+t*(b-d) := by
    rw [le_div_iff_of_neg hn]
    constructor <;> intro <;> linarith
  constructor
  · rintro ⟨t,_,_,h,k⟩
    exact sub_nonneg.mp (cmp.mp (((lower t).mpr h).trans ((upper t).mpr k)))
  · intro h
    exact ⟨_, div_nonneg (neg_nonneg.mpr hc.le) hp.le, (div_le_iff₀ hp).mpr (by linarith),
      (lower _).mp le_rfl, (upper _).mp (cmp.mpr (sub_nonneg.mpr h))⟩

theorem check_iff (a b c d : ℝ) : check a b c d = true ↔ passes a b c d := by
  unfold check
  split
  · next h => exact iff_of_true rfl ⟨1,by norm_num,le_rfl,by linarith [h.1],by linarith [h.2]⟩
  next h1 =>
    split
    · next h => exact iff_of_true rfl ⟨0,le_rfl,by norm_num,by simpa using h.1,by simpa using h.2⟩
    next h2 =>
      split
      · next h => exact iff_of_false (by decide) (negative (lt_of_not_ge h.1) (lt_of_not_ge h.2))
      next h3 =>
        split
        · next h =>
          exact iff_of_false (by decide) (fun h' => negative (lt_of_not_ge h.1) (lt_of_not_ge h.2) (swap.mp h'))
        next h4 =>
          split
          · next ha =>
            have hb : ¬ 0 ≤ b := fun hb => h1 ⟨ha,hb⟩
            have hd : 0 ≤ d := by by_contra hh; exact h4 ⟨hb,hh⟩
            have hc : ¬ 0 ≤ c := fun hc => h2 ⟨hc,hd⟩
            rw [decide_eq_true_eq, mixed ha (lt_of_not_ge hb) (lt_of_not_ge hc) hd]
          · next ha =>
            have hc : 0 ≤ c := by by_contra hh; exact h3 ⟨ha,hh⟩
            have hd : ¬ 0 ≤ d := fun hd => h2 ⟨hc,hd⟩
            have hb : 0 ≤ b := by by_contra hh; exact h4 ⟨hh,hd⟩
            rw [decide_eq_true_eq, swap, mixed hb (lt_of_not_ge ha) (lt_of_not_ge hd) hc]

noncomputable def test (U : Bool → Bool → ℝ) :=
  check (U true true) (U true false) (U false true) (U false false)

theorem exact (U : Bool → Bool → ℝ) : test U = true ↔ 0 ≤ Matrix.val U := by
  rw [← Interval.exact_sign,Interval.test,Interval.scan_iff,test,check_iff]
  simp only [Finset.mem_toList,Finset.mem_univ,forall_true_left]
  constructor
  · rintro ⟨t,hl,hr,h,k⟩
    exact ⟨t,hl,hr,fun j => by cases j <;> assumption⟩
  · rintro ⟨t,hl,hr,h⟩
    exact ⟨t,hl,hr,h true,h false⟩

/-- Compare integer products directly, without constructing a mixed strategy. -/
theorem integer_sign (W : Bool → Bool → ℤ) :
    check (W true true) (W true false) (W false true) (W false false) = true ↔
      0 ≤ Matrix.val (fun i j => (W i j : ℝ)) := by
  rw [← exact]
  simp only [test, check, Int.cast_nonneg, ← Int.cast_mul, Int.cast_le]
end PriceGames.Rises.Minor
