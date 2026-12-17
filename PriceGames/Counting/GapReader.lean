import PriceGames.Counting.GapJump
import PriceGames.Counting.SparseWords.CountWords

/-! The mask reader fits the finite difference lemma. Only the all-zero
letter can preserve the remaining capacity. Along this branch every
carry becomes 0 or -1 within width H single steps. -/
namespace PriceGames.Gap
open Finset Count
variable {L F : Type*} {K H : ℕ} [Fintype L]

def empty (L : Type*) : Bits L := fun _ => false

def left (q : State L F K H) : ℕ := ∑ l, (K - (q.1 l).val)

theorem bound (q : State L F K H) : left q < Fintype.card L * K + 1 := by
  apply Nat.lt_succ_of_le
  exact (sum_le_sum (s:=univ) (fun l _ => Nat.sub_le K (q.1 l).val)).trans (by simp)

omit [Fintype L] in
theorem fits (q : State L F K H) : Advance q (empty L) := by
  intro i
  simpa [empty] using Nat.le_of_lt_succ (q.1 i).isLt

def half (a : Score L F) (q : State L F K H) := move a 0 q (empty L) (fits q)

theorem same (a : Score L F) (q : State L F K H) : left (half a q) = left q := by
  simp [half,left,move,empty]

theorem drops (a : Score L F) (q : State L F K H) (x : Bits L)
    (hx : x ≠ empty L) (h : Advance q x) : left (move a 0 q x h) < left q := by
  have ht : ∃ i, x i = true := by
    by_contra! he
    exact hx (funext fun i => Bool.eq_false_iff.mpr (he i))
  obtain ⟨i,hi⟩ := ht
  apply Finset.sum_lt_sum
  · intro j _
    simp only [move]
    omega
  · refine ⟨i,mem_univ _,?_⟩
    have hl := h i
    simp only [move,hi,Bool.toNat_true] at hl ⊢
    omega

variable [DecidableEq L]

def step (a : Score L F) (c : F → ℤ) : Op (State L F K H) :=
  fun v q => ∑ x : Bits L, if h : Advance q x then v (move a c q x h) else 0

theorem linear (a : Score L F) (c : F → ℤ) :
    Linear (step (K:=K) (H:=H) a c) := by
  intro v w
  funext q
  simp only [step,Pi.sub_apply,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  split <;> simp

variable {k : ℕ} {v : V (State L F K H)}

theorem only_empty (a : Score L F) (hv : ∀ q, left q < k → v q = 0)
    (q : State L F K H) (h : left q ≤ k) :
    step a 0 v q = v (half a q) := by
  unfold step
  rw [Fintype.sum_eq_single (empty L)]
  · rw [dif_pos (fits q)]; rfl
  · intro x hx
    split
    · rename_i he
      exact hv _ (lt_of_lt_of_le (drops a q x hx he) h)
    · rfl

theorem below (a : Score L F) (hv : ∀ q, left q < k → v q = 0) (n : ℕ) :
    ∀ q, left q < k → times (step a 0) n v q = 0 := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    intro q hq
    rw [succ,only_empty a ih q hq.le]
    exact ih _ (by rwa [same])

variable {a : Score L F}

omit [Fintype L] [DecidableEq L] in
theorem carry_half (ha : ∀ i, a (empty L) i = 0) (q : State L F K H) (i : F) :
    ((half a q).2 i).val = (q.2 i).val / 2 := by
  simp [half,move,ha,carry_ok _ (show |(0:ℤ)| ≤ (H:ℤ) by simp)]

theorem settles (ha : ∀ i, a (empty L) i = 0) (hv : ∀ q, left q < k → v q = 0)
    (b : ℕ) (q : State L F K H) (hq : left q ≤ k)
    (hs : ∀ i, -(2:ℤ)^b ≤ (q.2 i).val ∧ (q.2 i).val < (2:ℤ)^b) :
    times (step a 0) (b+1) v q = times (step a 0) b v q := by
  induction b generalizing q with
  | zero =>
    have he : half a q = q := by
      apply Prod.ext
      · funext l; apply Fin.ext; simp [half,move,empty]
      · funext i
        apply Subtype.ext
        rw [carry_half ha]
        specialize hs i
        rw [pow_zero] at hs
        omega
    exact (only_empty a hv q hq).trans (congrArg v he)
  | succ b ih =>
    rw [succ _ b.succ,only_empty a (below a hv _) q hq]
    refine (ih (half a q) (by rwa [same]) ?_).trans (only_empty a (below a hv b) q hq).symm
    intro i
    rw [carry_half ha]
    specialize hs i
    rw [pow_succ] at hs
    omega

theorem nilpotent (ha : ∀ i, a (empty L) i = 0) (v : V (State L F K H)) :
    let d := Fintype.card L*K+1
    times (diff (step a 0)) d (times (step a 0) (width H*d) v) = 0 := by
  exact vanish (linear a 0) left _ _ bound (fun _ _ hv q hq =>
    settles ha hv _ q hq (fun i => by
      have hl : (H:ℤ) < (2:ℤ)^width H := by exact_mod_cast lt_width H
      have hb := mem_Icc.mp (q.2 i).property
      omega)) v

end PriceGames.Gap
