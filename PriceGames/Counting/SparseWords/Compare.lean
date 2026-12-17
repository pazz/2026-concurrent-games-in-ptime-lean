import PriceGames.Counting.SparseWords.CarryWord

/-! Exact comparison without expanding long strings of binary zeros. -/
namespace PriceGames.Radix

def high : Place → Word → Bool
  | a,[] => a.2
  | _,b::w => high b w

theorem high_bound (a : Place) (w : Word) (hw : Ordered (a::w)) :
    (high a w = true → 2^a.1 ≤ eval (a::w)) ∧
    (high a w = false → eval (a::w) ≤ -(2^a.1)) := by
  induction w generalizing a with
  | nil => cases a with | mk i d => cases d <;> simp [high]
  | cons b w ih =>
    have h := step_order.mp hw
    have hab := (step_bound.mp h.1).1
    have h1 := ih b h.2
    have hle : (2:ℝ)^(a.1+1) ≤ 2^b.1 :=
      pow_le_pow_right₀ (by norm_num) hab
    have e := abs_le.mp (magnitude a).le
    rw [pow_succ] at hle
    rw [high,step]
    exact ⟨fun t => by linarith only [h1.1 t,hle,e.1],
      fun t => by linarith only [h1.2 t,hle,e.2]⟩

def nonneg (w : Word) : Bool :=
  match tidy w with
  | [] => true
  | a::v => high a v

@[simp] theorem nonneg_spec (w : Word) : nonneg w = true ↔ 0 ≤ eval w := by
  have hw := (tidy_spec w).1
  rw [← (tidy_spec w).2.1,nonneg]
  cases h : tidy w with
  | nil => simp
  | cons a t =>
    rw [h] at hw
    change high a t = true ↔ _
    have hh := high_bound a t hw
    cases e : high a t
    · have hlt := (hh.2 e).trans_lt (by exact neg_neg_of_pos (by positivity))
      simp only [not_le.mpr hlt,Bool.false_eq_true]
    · exact iff_of_true rfl (le_trans (by positivity : (0:ℝ) ≤ 2^a.1) (hh.1 e))

def le (w v : Word) : Bool := nonneg (v ++ neg w)
def lt (w v : Word) : Bool := !le v w
def absolute (w : Word) : Word := if nonneg w then w else neg w

@[simp] theorem le_spec (w v : Word) : le w v = true ↔ eval w ≤ eval v := by
  simp [le,← sub_eq_add_neg]
@[simp] theorem lt_spec (w v : Word) : lt w v = true ↔ eval w < eval v := by
  simp [lt,← Bool.not_eq_true]
@[simp] theorem abs_spec (w : Word) : eval (absolute w) = |eval w| := by
  unfold absolute; split
  · rename_i h; exact (abs_of_nonneg ((nonneg_spec _).mp h)).symm
  · rename_i h; rw [nonneg_spec] at h; rw [negate,abs_of_neg (not_le.mp h)]

theorem abs_len (w : Word) : (absolute w).length = w.length := by
  unfold absolute; split <;> simp

theorem Fits.absWord {J : ℕ} {w : Word} (hw : Fits J w) : Fits J (absolute w) := by
  unfold absolute; split
  · exact hw
  · exact hw.negate

end PriceGames.Radix
