import PriceGames.Foundations.Account

/-!
The true value process takes only finitely many values. When it changes,
the potential must make a jump. Squaring a nonnegative translate of this
potential bounds the expected sum of the sizes of all value changes.
-/
noncomputable section
namespace PriceGames.Play
variable {I A B : Type*} {p : Policy I A B} {g : Signal I A B} {u : I → ℝ} {e : ℝ}

def after (m : ℕ) (g : Signal I A B) : Signal I A B :=
  fun h z => if m ≤ h.len then g h z else 0

def anchor (m : ℕ) (u : I → ℝ) : Hist I A B → ℝ
  | .root i => u i
  | .snoc h z => if m ≤ h.len then anchor m u h else u (h.snoc z).state

theorem after_zero {m : ℕ} (g : Signal I A B) {h : Hist I A B} (hh : h.len ≤ m) :
    total (after m g) h = 0 := by
  induction h with
  | root _ => rfl
  | snoc h z ih =>
    change h.len+1 ≤ m at hh
    rw [total,ih (by omega),after,if_neg (by omega),add_zero]

theorem after_eq (p : Policy I A B) (g : Signal I A B) (i : I) {m n : ℕ} (h : m ≤ n) :
    (law p i n).avg (total (after m g)) =
      (law p i n).avg (total g) - (law p i m).avg (total g) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [sub_self,← (law p i m).const 0]
    exact at_len p i m fun _ hh => after_zero g hh.le
  | succ n hm ih =>
    have he : (law p i n).avg (fun h => (p h).avg (after m g h)) =
        (law p i n).avg (fun h => (p h).avg (g h)) := by
      apply at_len
      intro h hh
      exact congrArg (p h).avg (funext fun z => if_pos (hh.symm ▸ hm))
    rw [total_succ,total_succ,he,ih]
    ring

theorem anchor_eq (p : Policy I A B) (u : I → ℝ) (i : I) {m n : ℕ} (h : m ≤ n) :
    (law p i n).avg (anchor m u) = (law p i m).avg (fun h => u h.state) := by
  induction n, h using Nat.le_induction with
  | base =>
    apply at_len
    rintro (_|⟨h,z⟩) hh
    · rfl
    · rw [anchor,if_neg (by simp [Hist.len] at hh; omega)]
  | succ n hm ih =>
    rw [next,← ih]
    apply at_len
    intro h hh
    simp only [anchor,hh,if_pos hm,Expect.const]

namespace Account
variable (H : Account p g u e)
include H

def square (H : Account p g u e) (h : Hist I A B) := (H.Z h + 1)^2

theorem jump (h : Hist I A B) (z : Move I A B) :
    e^2 * inc u h z ≤ (H.Z (h.snoc z) - H.Z h)^2 := by
  let i := h.state
  let j := (h.snoc z).state
  change e^2 * |u j - u i| ≤ _
  by_cases he : u j = u i
  · simp [he,sq_nonneg]
  have hu : |u j - u i| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [H.unit i,H.unit j]
  have h1 : |H.Z (h.snoc z)-u j| ≤ 4*e := H.price _
  have h2 : |H.Z h-u i| ≤ 4*e := H.price _
  have h3 := H.apart j i he
  have h4 : e ≤ |H.Z (h.snoc z)-H.Z h| := by
    linarith only [h3,h1,h2,H.ep,abs_sub_le (u j) (H.Z (h.snoc z)) (u i),
      abs_sub_le (H.Z (h.snoc z)) (H.Z h) (u i),abs_sub_comm (u j) (H.Z (h.snoc z))]
  apply (mul_le_of_le_one_right (sq_nonneg e) hu).trans
  simpa using pow_le_pow_left₀ H.ep.le h4 2

theorem square_drift (h : Hist I A B) :
    H.square h + e^2 * (p h).avg (inc u h) ≤ (p h).avg (fun z => H.square (h.snoc z)) := by
  have per (z : Move I A B) :
      H.square h + e^2 * inc u h z ≤
        H.square (h.snoc z) + 2*(H.Z h + 1)*(H.Z h - H.Z (h.snoc z)) := by
    unfold square
    linarith only [H.jump h z]
  have hh := (p h).mono per
  simp only [Expect.add,Expect.scale,Expect.sub,Expect.const] at hh
  apply hh.trans
  apply add_le_of_nonpos_right
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith [(H.Z_bounds h).1]) (sub_nonpos.mpr (H.next_Z h))

theorem variation (i : I) (n : ℕ) :
    (law p i n).avg (total (inc u)) ≤ 9/e^2 := by
  have he : 0 < e := H.ep
  rw [le_div_iff₀ (by positivity)]
  have hh : (law p i n).avg H.square ≤ 9 := by
    apply Expect.upper
    intro h
    have hl : -1 ≤ H.Z h ∧ H.Z h ≤ 2 := H.Z_bounds h
    unfold square
    nlinarith
  have hp : 0 ≤ H.square (.root i) := sq_nonneg _
  linarith only [hh,hp,telescope H.square_drift i n]

theorem late (i : I) : ∃ m : ℕ, ∀ n ≥ m,
    (law p i n).avg (total (after m (inc u))) ≤ e := by
  let f := fun n => (law p i n).avg (total (inc u))
  have hb : BddAbove (Set.range f) := by
    refine ⟨9/e^2,?_⟩
    rintro _ ⟨n,rfl⟩
    exact H.variation i n
  obtain ⟨_,⟨m,rfl⟩,hm⟩ := exists_lt_of_lt_csSup (Set.range_nonempty f)
    (sub_lt_self (sSup (Set.range f)) H.ep)
  refine ⟨m,fun n hn => ?_⟩
  rw [after_eq p _ i hn]
  change f n - f m ≤ _
  linarith only [hm,le_csSup hb (Set.mem_range_self n)]

end Account
end PriceGames.Play
