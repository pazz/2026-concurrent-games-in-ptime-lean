import PriceGames.ArbitraryActions.Parameters
import PriceGames.Priority.Ordered

/-!
Appendix C.4. Stopping probabilities that depend on the state reduce to a
single discount. State i of the stopping game jumps with probability
jump i to an absorbing copy of itself, which pays pay i. Under the uniform
discount lam the original states then stop with the effective probability
lam + (1-lam)·jump i, so the solver of Theorem 1.1(1) applies unchanged.
-/
noncomputable section
namespace PriceGames.Priority
open Finset

structure Stopping (I A B : Type*) [Fintype I] where
  next : I → A → B → Mix I
  pay : I → ℝ
  range : ∀ i, 0 ≤ pay i ∧ pay i ≤ 1
  jump : I → ℝ
  jump_range : ∀ i, 0 ≤ jump i ∧ jump i ≤ 1

namespace Stopping
variable {I A B : Type*} [Fintype I] [DecidableEq I] (S : Stopping I A B)

def step (i : I) (x : Mix I) : Mix (I ⊕ I) where
  prob
    | .inl j => (1 - S.jump i) * x.prob j
    | .inr j => if j = i then S.jump i else 0
  pos := by
    rintro (j|j)
    · exact mul_nonneg (by linarith [(S.jump_range i).2]) (x.pos j)
    · dsimp only; split <;> linarith [(S.jump_range i).1]
  mass := by
    rw [Fintype.sum_sum_type]
    simp [← mul_sum, x.mass]

theorem step_avg (i : I) (x : Mix I) (f : I ⊕ I → ℝ) :
    (S.step i x).avg f = (1 - S.jump i) * x.avg (fun j => f (.inl j)) + S.jump i * f (.inr i) := by
  simp only [Mix.avg, Fintype.sum_sum_type, step, ite_mul, zero_mul, mul_sum, mul_assoc]
  simp

variable [Fintype A] [Fintype B]

def game : Game (I ⊕ I) A B where
  next
    | .inl i, a, b => S.step i (S.next i a b)
    | .inr i, _, _ => Mix.pure (.inr i)
  reward
    | .inl i, _, _ => S.pay i
    | .inr i, _, _ => S.pay i
  range := by rintro (i|i) a b <;> exact S.range i

/-- The values of the stopping game, read off at the original states. -/
def value (lam : ℝ) (i : I) : ℝ := limitValue (S.game.op lam) (.inl i)

/-- The effective stopping probability of state i. -/
def stop (lam : ℝ) (i : I) : ℝ := lam + (1 - lam) * S.jump i

variable [Nonempty A] [Nonempty B]

/-- One move with continuation values w. -/
def F (w : I → ℝ) (i : I) : ℝ := Matrix.val (fun a b => (S.next i a b).avg w)

variable {lam : ℝ}

theorem copy (hl : 0 < lam) (hu : lam ≤ 1) (i : I) :
    limitValue (S.game.op lam) (.inr i) = S.pay i := by
  have hh := limit_fixed (S.game.op_stable hl.le hu) (S.game.op_unit hl.le hu) (Sum.inr i)
  have hn : ∀ a b, S.game.next (.inr i) a b = Mix.pure (.inr i) := fun _ _ => rfl
  have hr : ∀ a b, S.game.reward (.inr i) a b = S.pay i := fun _ _ => rfl
  simp only [Game.op, hn, hr, Mix.avg_pure, Matrix.constant] at hh
  apply mul_left_cancel₀ hl.ne'
  linarith only [hh]

theorem equation (hl : 0 < lam) (hu : lam ≤ 1) (i : I) :
    S.value lam i = S.stop lam i * S.pay i + (1 - S.stop lam i) * S.F (S.value lam) i := by
  have hh := limit_fixed (S.game.op_stable hl.le hu) (S.game.op_unit hl.le hu) (Sum.inl i)
  have hn : ∀ a b, S.game.next (.inl i) a b = S.step i (S.next i a b) := fun _ _ => rfl
  have hr : ∀ a b, S.game.reward (.inl i) a b = S.pay i := fun _ _ => rfl
  simp only [Game.op, hn, hr, step_avg, S.copy hl hu] at hh
  set c := (1 - lam) * (1 - S.jump i)
  have hc : 0 ≤ c := mul_nonneg (by linarith) (by linarith [(S.jump_range i).2])
  have e : (fun a b => (1 - lam) * ((1 - S.jump i) * (S.next i a b).avg (S.value lam) +
      S.jump i * S.pay i) + lam * S.pay i) =
      fun a b => c * (S.next i a b).avg (S.value lam) + S.stop lam i * S.pay i := by
    funext a b; simp only [c, stop]; ring
  have e1 : 1 - S.stop lam i = c := by simp only [c, stop]; ring
  change Matrix.val (fun a b => (1 - lam) * ((1 - S.jump i) * (S.next i a b).avg (S.value lam) +
      S.jump i * S.pay i) + lam * S.pay i) = S.value lam i at hh
  rw [e] at hh
  rw [e1, F]
  rcases hc.lt_or_eq with hc | hc
  · rw [Matrix.affine _ hc] at hh; linarith only [hh]
  · rw [← hc] at hh ⊢
    simp only [zero_mul, zero_add, Matrix.constant] at hh
    linarith only [hh]

omit [DecidableEq I] in
theorem F_close (u w : I → ℝ) {c : ℝ} (h : ∀ j, |u j - w j| ≤ c) (i : I) :
    |S.F u i - S.F w i| ≤ c := by
  apply Matrix.close
  intro a b
  rw [← Mix.sub]
  rw [abs_le]
  constructor
  · have := (S.next i a b).lower (f := fun j => u j - w j) (c := -c) (fun j => (abs_le.mp (h j)).1)
    linarith
  · exact (S.next i a b).upper (fun j => (abs_le.mp (h j)).2)

/-- The equation of Appendix C.2 has only one solution. -/
theorem unique [Nonempty I] (hl : 0 < lam) (hu : lam ≤ 1) {u : I → ℝ}
    (h : ∀ i, u i = S.stop lam i * S.pay i + (1 - S.stop lam i) * S.F u i) :
    u = S.value lam := by
  let d := topVal (fun j => |u j - S.value lam j|)
  have hd : ∀ j, |u j - S.value lam j| ≤ d := le_topVal _
  have step : ∀ i, |u i - S.value lam i| ≤ (1 - lam) * d := by
    intro i
    have e : u i - S.value lam i = (1 - S.stop lam i) * (S.F u i - S.F (S.value lam) i) := by
      rw [h i, S.equation hl hu i]; ring
    have hs : 0 ≤ 1 - S.stop lam i ∧ 1 - S.stop lam i ≤ 1 - lam := by
      unfold stop
      constructor <;> nlinarith [(S.jump_range i).1, (S.jump_range i).2]
    rw [e, abs_mul, abs_of_nonneg hs.1]
    have hdn : 0 ≤ d := (abs_nonneg _).trans (hd i)
    calc (1 - S.stop lam i) * |S.F u i - S.F (S.value lam) i|
        ≤ (1 - S.stop lam i) * d := mul_le_mul_of_nonneg_left (S.F_close _ _ hd i) hs.1
      _ ≤ (1 - lam) * d := mul_le_mul_of_nonneg_right hs.2 hdn
  have hd0 : d ≤ 0 := by
    have := topVal_le (fun j => step j)
    nlinarith
  funext i
  have := (hd i).trans hd0
  have := abs_nonneg (u i - S.value lam i)
  have : |u i - S.value lam i| = 0 := by linarith
  linarith [abs_eq_zero.mp this]

/-- The solver of Theorem 1.1(1), applied to the doubled game, approximates
the values of the stopping game. -/
theorem solve [LinearOrder (I ⊕ I)] [LinearOrder B] (first : B) {D : ℕ} (hd : 0 < D)
    (M a : ℕ) (i : I) :
    |(Rises.Unit.answer first S.game D M a (.inl i) : ℝ) * Discount.bits (a+3) -
      S.value (Discount.bits M) i| ≤ Discount.bits (a+1) :=
  Rises.Unit.discounted first S.game hd M a (.inl i)

section Ordered
/-! The stopping game on states Fin n is an instance of Appendix C.2: its values
are the starting point W 0 of the iterated limit in Ordered.step. -/
variable {n : ℕ} (T : Stopping (Fin n) A B)

/-- The one-move map, with arguments clamped to [0,1] so that it is bounded everywhere. -/
def Fc (w : Fin n → ℝ) : Fin n → ℝ := T.F (fun j => max 0 (min 1 (w j)))

omit [Nonempty A] [Nonempty B] in
theorem clamp_stable {J : Type*} : Stable (fun (x : J → ℝ) j => max 0 (min 1 (x j))) := by
  intro x y c hc h j
  apply max_le (by linarith [le_max_left 0 (min 1 (y j))])
  rcases le_total (y j) 1 with h1 | h1
  · have e : min 1 (y j) = y j := min_eq_right h1
    linarith [min_le_right 1 (x j), le_max_right 0 (min 1 (y j)), h j]
  · have e : min 1 (y j) = 1 := min_eq_left h1
    linarith [min_le_left 1 (x j), le_max_right 0 (min 1 (y j))]

theorem F_stable : Stable T.F := by
  intro x y c hc h i
  apply Matrix.le_add
  intro a b
  rw [← Mix.shift]
  exact Mix.mono _ (fun j => h j)

theorem F_unit {w : Fin n → ℝ} (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) (i : Fin n) :
    0 ≤ T.F w i ∧ T.F w i ≤ 1 := by
  constructor
  · have := Matrix.mono (U := fun _ _ => (0:ℝ)) (V := fun a b => (T.next i a b).avg w)
      (fun a b => Mix.lower _ (fun j => (hw j).1))
    simpa [Matrix.constant] using this
  · have := Matrix.mono (V := fun _ _ => (1:ℝ)) (U := fun a b => (T.next i a b).avg w)
      (fun a b => Mix.upper _ (fun j => (hw j).2))
    simpa [Matrix.constant] using this

theorem hyp : Ordered.Hyp T.Fc T.pay where
  stable := Ordered.stable_comp (S := T.F) T.F_stable clamp_stable
  unit _ i := T.F_unit (fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩) i
  range := T.range

/-- Before the limits of Appendix C.2 are taken, W 0 is the vector of values of the
stopping game with the effective stopping probabilities. -/
theorem W_zero_eq [NeZero n] {lam : ℝ} (hl : 0 < lam) (hu : lam ≤ 1) :
    Ordered.W T.Fc T.pay 0 (T.stop lam) = T.value lam := by
  have hs : ∀ j, 0 < T.stop lam j ∧ T.stop lam j ≤ 1 := fun j => by
    unfold stop
    constructor <;> nlinarith [(T.jump_range j).1, (T.jump_range j).2]
  set w := Ordered.W T.Fc T.pay 0 (T.stop lam)
  have eq := Ordered.W_zero T.hyp hs
  have hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1 := fun j => by
    have e := eq j
    have u := T.hyp.unit w j
    have p := T.range j
    have s := hs j
    constructor <;> nlinarith
  have cl : (fun j => max 0 (min 1 (w j))) = w := funext fun j => by
    rw [min_eq_right (hw j).2, max_eq_right (hw j).1]
  apply T.unique hl hu
  intro i
  have := eq i
  rw [Fc, cl] at this
  exact this

end Ordered

end Stopping
end PriceGames.Priority
