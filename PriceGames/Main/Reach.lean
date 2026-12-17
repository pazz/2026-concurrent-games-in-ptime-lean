import PriceGames.MeanPayoff.Value.Mean

/-! Standard concurrent reachability. A target need not be absorbing in
the input. We stop crediting further motion on the first hit. -/
noncomputable section
namespace PriceGames

structure Arena (I A B : Type*) [Fintype I] where
  next : I → A → B → Mix I
  goal : I → Bool

theorem Matrix.constant {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (c : ℝ) :
    Matrix.val (fun _ : A => fun _ : B => c) = c := by
  refine le_antisymm (Matrix.upper (Mix.pure (Classical.arbitrary B)) ?_)
    (Matrix.lower (Mix.pure (Classical.arbitrary A)) ?_) <;> simp

namespace Arena
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : Arena I A B)

def move (x : I → ℝ) (i : I) (a : A) (b : B) := (G.next i a b).avg x

def op (x : I → ℝ) (i : I) := if G.goal i then 1 else Matrix.val (G.move x i)

def value := limitValue G.op

theorem stable : Stable G.op := by
  intro x y c hc h i
  unfold op
  split
  · linarith
  · exact Matrix.le_add fun a b => by
      simpa only [move,Mix.shift] using (G.next i a b).mono h

theorem preserves : Preserves G.op := by
  intro x hx i
  unfold op
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact Matrix.val_unit fun a b => (G.next i a b).avg_unit hx

theorem unit : UnitVec G.value := limit_unit G.preserves

theorem fixed (i : I) : G.op G.value i = G.value i := limit_fixed G.stable G.preserves i

theorem goal_one {i : I} (h : G.goal i = true) : G.value i = 1 := by
  rw [← G.fixed i,op,if_pos h]

def raw : Game I A B := ⟨G.next,fun _ _ _ => 0,fun _ _ _ => ⟨le_rfl,zero_le_one⟩⟩

def absorb : Game I A B where
  next i a b := if G.goal i then Mix.pure i else G.next i a b
  reward i _ _ := if G.goal i then 1 else 0
  range := by intros; split <;> simp

variable {x : ℝ}

theorem goal_paid (hl : 0 < x) (hu : x ≤ 1) {i : I} (hi : G.goal i = true) :
    Patience.value G.absorb x i = 1 := by
  let v := Patience.value G.absorb x
  have hh : G.absorb.op x v i = v i :=
    limit_fixed (G.absorb.op_stable hl.le hu) (G.absorb.op_unit hl.le hu) i
  simp only [Game.op,absorb,hi,if_true,Mix.avg_pure,Matrix.constant] at hh
  change v i = 1
  apply mul_left_cancel₀ hl.ne'
  linarith only [hh]

theorem discounted_le (hl : 0 < x) (hu : x ≤ 1) (i : I) :
    Patience.value G.absorb x i ≤ G.value i := by
  refine limit_le (G.absorb.op_stable hl.le hu) (fun i => (G.unit i).1) ?_ i
  intro j
  cases he : G.goal j with
  | true =>
    rw [G.goal_one he]
    exact (G.absorb.op_unit hl.le hu _ G.unit j).2
  | false =>
    conv_rhs => rw [← G.fixed j,op,if_neg (by simp [he])]
    apply Matrix.mono
    intro a b
    simp only [Game.op,absorb,he,Bool.false_eq_true,if_false,move,mul_zero,add_zero]
    exact mul_le_of_le_one_left ((G.next j a b).avg_unit G.unit).1 (by linarith)

theorem paid_horizon (hl : 0 < x) (hu : x ≤ 1) (n : ℕ) (i : I) :
    horizon G.op n i ≤ Patience.value G.absorb x i + n*x := by
  let v := Patience.value G.absorb x
  have hv : UnitVec v := Patience.unit G.absorb hl hu
  induction n generalizing i with
  | zero => simpa [horizon] using (hv i).1
  | succ n ih =>
    rw [horizon,op]
    split
    · rename_i h
      rw [G.goal_paid hl hu h]
      exact le_add_of_nonneg_right (by positivity)
    · rename_i h
      have he : G.absorb.op x v i = v i :=
        limit_fixed (G.absorb.op_stable hl.le hu) (G.absorb.op_unit hl.le hu) i
      change _ ≤ v i + _
      rw [← he]
      apply Matrix.le_add
      intro a b
      simp only [Game.op,absorb,h,Bool.false_eq_true,if_false,mul_zero,add_zero,move]
      have h1 := (G.next i a b).mono ih
      rw [Mix.shift] at h1
      have h2 := ((G.next i a b).avg_unit hv).2
      change _ ≤ (G.next i a b).avg v + _ at h1
      rw [Nat.cast_succ]
      linarith only [h1,mul_le_mul_of_nonneg_left h2 hl.le]

theorem abel : Patience.abel G.absorb = G.value := by
  funext i
  apply le_antisymm
  · exact Patience.abel_le _ _ one_pos le_rfl fun _ hl hu => G.discounted_le hl hu _
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    apply le_of_forall_pos_le_add
    intro ε he
    rw [← sub_le_iff_le_add]
    apply Patience.le_abel _ _ (lt_min one_pos (show 0 < ε/((n:ℝ)+1) by positivity))
    intro x hx hm
    obtain ⟨hx',h⟩ := le_min_iff.mp hm
    linarith only [G.paid_horizon hx hx' n i,(le_div_iff₀ (by positivity)).mp h,hx]

structure Common (N : ℕ) (G : Arena I A B) : Prop where
  pos : 0 < N
  next : ∀ i a b j, ∃ c : ℕ, (N:ℝ)*(G.next i a b).prob j = c

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] in
theorem absorb_common {N : ℕ} (h : Common N G) : Input.Common N G.absorb := by
  classical
  refine ⟨h.pos,?_,?_⟩
  · intro i a b j
    by_cases he : G.goal i = true
    · by_cases hij : j = i
      · exact ⟨N,by simp [absorb,he,Mix.pure,hij]⟩
      · exact ⟨0,by simp [absorb,he,Mix.pure,hij]⟩
    · simpa [absorb,he] using h.next i a b j
  · intro i a b
    cases he : G.goal i
    · exact ⟨0,by simp [absorb,he]⟩
    · exact ⟨N,by simp [absorb,he]⟩

end Arena
end PriceGames
