import PriceGames.Counting.SparseWords.Mantissa
import PriceGames.Counting.Controls
import PriceGames.Counting.SparseWords.Compare

/-!
Round a ratio of signed words using O(width Q) comparisons. The result
is clipped to [-Q-1,Q], the interval used by the carry automaton.
-/
namespace PriceGames.Radix
open Count (clip)

def below (Q : ℕ) (test : ℤ → Bool) (k : ℕ) :=
  decide (k = 0) || (decide (k < 2*Q+2) && test ((k:ℤ)-Q-1))

def search (Q : ℕ) (test : ℤ → Bool) : ℤ :=
  (Scale.bisect (below Q test) (width (2*Q+2)) 0 (2*Q+2) : ℤ) - Q - 2

theorem search_ok {test : ℤ → Bool} {z : ℤ} (ht : ∀ i, test i = true ↔ i ≤ z) (Q : ℕ) :
    search Q test = clip Q z := by
  have h0 : below Q test 0 = true := by simp [below]
  have hu : below Q test (2*Q+2) = false := by simp [below]
  obtain ⟨h1,h2,h3,h4⟩ := Scale.bisect_ok _ _ _ _ (by omega : 0 < 2*Q+2)
    (by simpa only [Nat.sub_zero] using (lt_width (2*Q+2)).le) h0 hu
  simp only [below,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ht] at h3
  rw [← Bool.not_eq_true] at h4
  simp only [below,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,ht] at h4
  unfold search clip
  omega

def ratio (Q : ℕ) (w v : Word) :=
  search Q (fun i => le (mul (int i) v) w)

theorem ratio_ok (Q : ℕ) (w v : Word) (hv : 0 < eval v) :
    ratio Q w v = clip Q ⌊eval w / eval v⌋ := by
  apply search_ok
  intro i
  rw [le_spec,product,int_value,Int.le_floor,le_div_iff₀ hv]

def clipped (Q : ℕ) (w : Word) := search Q (fun i => le (int i) w)

theorem clipped_ok (Q : ℕ) {w : Word} {z : ℤ} (h : eval w = z) :
    clipped Q w = clip Q z := by
  apply search_ok
  intro i
  rw [le_spec,int_value,h,Int.cast_le]

def ceil (Q : ℕ) (w v : Word) :=
  if le v [] then 0 else -ratio Q (neg (mul (nat Q) w)) v

theorem ceil_ok {w v : Word} (Q : ℕ) (hv : 0 ≤ eval v) (hu : |eval w / eval v| ≤ 1) :
    ceil Q w v = ⌈(Q:ℝ) * (eval w / eval v)⌉ := by
  unfold ceil
  split
  · rename_i h
    rw [le_spec,nil] at h
    simp [le_antisymm h hv]
  · rename_i h
    rw [le_spec,nil] at h
    rw [ratio_ok _ _ _ (not_le.mp h),negate,product,nat_value,neg_div,
      mul_div_assoc,Int.floor_neg]
    have hb := abs_le.mp (Sign.up_bits (Q:=Q) hu)
    unfold clip
    omega

end PriceGames.Radix
