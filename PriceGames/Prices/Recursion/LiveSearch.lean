import PriceGames.Prices.Recursion.LiveFlow

/-! Every term in the potential is live. At depth k use just the
current true pair distribution and the most recent actual pivot.
No dormant level has a coefficient. -/
noncomputable section
namespace PriceGames.Live
open scoped Classical
open Learn Learn.Claim Scores Finset Real
variable {I E U : Type*} [Fintype U]
variable {μ ν : Mix U} {P Q : Pair U E} {F : Future U E}

def value (μ : Mix U) (P : Pair U E) (F : Future U E) (n : ℕ) (f : E → ℝ) :=
  128 * two μ P f + three μ (F n) f

theorem plus (μ : Mix U) (P : Pair U E) (F : Future U E) (n : ℕ) (a b : E → ℝ) :
    value μ P F n (fun e => a e + b e) = value μ P F n a + value μ P F n b := by
  simp only [value,three,two_add,Mix.add]; ring

theorem mono (μ : Mix U) (P : Pair U E) (F : Future U E) (n : ℕ)
    {a b : E → ℝ} (h : ∀ e, a e ≤ b e) : value μ P F n a ≤ value μ P F n b :=
  add_le_add (mul_le_mul_of_nonneg_left (two_mono μ P h) (by norm_num))
    (μ.mono fun i => two_mono μ (F n i) h)

theorem konst (μ : Mix U) (P : Pair U E) (F : Future U E) (n : ℕ) (a : ℝ) :
    value μ P F n (fun _ => a) = 129*a := by
  simp only [value,three,two,Mix.const]; ring


/-- The strict upper tail keeps every tie at the boundary. -/
theorem outside (μ : Mix U) (x : U → ℝ) :
    mass μ (fun i => 19/60 < tail μ x (x i)) ≤ 41/60 := by
  let L (i : U) := 19/60 < tail μ x (x i)
  have l : mass μ L ≤ 41/60 := by
    by_cases he : (univ.filter L).Nonempty
    · obtain ⟨i,hi,hle⟩ := exists_max_image _ x he
      have hi' : 19/60 < tail μ x (x i) := (mem_filter.mp hi).2
      have hh : mass μ L + tail μ x (x i) ≤ 1 := by
        unfold tail mass
        rw [← Mix.add]
        apply μ.upper
        intro j
        by_cases hj : L j
        · rw [mark_true hj,mark_false (not_lt.mpr (hle j (mem_filter.mpr ⟨mem_univ _,hj⟩)))]
          norm_num
        · rw [mark_false hj,zero_add]; exact mark_le _
      linarith
    · apply μ.upper
      intro i
      rw [mark_false (show ¬ L i from fun h => he ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)]
      norm_num
  exact l

/-- Charge just those bids in the upper quantile that fail to win. -/
theorem pair_charge (μ : Mix U) (P : Pair U E) {g : E → ℝ} (hg : ∀ e, -1 ≤ g e)
    (x r : U → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i, tail μ x (x i) ≤ 19/60 →
      (∀ j, g (P i j) = 1 ∧ g (P j i) = 1) ∨ 1024 ≤ r i + μ.avg r) :
    7 ≤ 128 * two μ P g + μ.avg r := by
  let m := fun i => mark (19/60 < tail μ x (x i))
  have h0 (i : U) : 0 ≤ m i := mark_nonneg _
  have hn := μ.lower h0
  have hb : μ.avg m ≤ 41/60 := outside μ x
  have hp := μ.lower hr
  have each (i j : U) : 1 - 2*(m i * m j) ≤ g (P i j) +
      (1/512)*(r i+r j+2*μ.avg r) := by
    have h1 := hg (P i j)
    have h2 := mul_nonneg (h0 i) (h0 j)
    by_cases hi : tail μ x (x i) ≤ 19/60
    · rcases h i hi with win|big
      · linarith only [(win j).1,h2,hr i,hr j,hp]
      · linarith only [h1,h2,big,hr j,hp]
    by_cases hj : tail μ x (x j) ≤ 19/60
    · rcases h j hj with win|big
      · linarith only [(win i).2,h2,hr i,hr j,hp]
      · linarith only [h1,h2,big,hr i,hp]
    have ei : m i = 1 := mark_true (not_le.mp hi)
    have ej : m j = 1 := mark_true (not_le.mp hj)
    rw [ei,ej]
    linarith only [h1,hr i,hr j,hp]
  have he : (μ.avg fun i => m i * μ.avg m) = μ.avg m * μ.avg m := by
    conv_lhs => arg 2; ext i; rw [mul_comm]
    rw [Mix.scale]
  have ha := μ.mono (fun i => μ.mono (each i))
  simp only [Mix.sub,Mix.scale,Mix.const,Mix.add] at ha
  have hs : μ.avg m * μ.avg m ≤ 41/60*(41/60) := mul_le_mul hb hb hn (by norm_num)
  unfold two
  linarith only [ha,hs,he]

variable [Fintype E] {M : Engine I E} {C : Claim U I} {D : ℕ} {T : ℕ → ℕ}
variable (W : Witness M C (D+1)) (R : ℕ → Link E)
structure Routes : Prop where
  old : ∀ n, n < D → ∀ H P t, W.live (n+1) H P t →
    ∀ i j, (R n).src (P i j) = P i j
  new : ∀ n, n < D → ∀ c i j, (R n).src (W.future n c i j) = W.future (n+1) c i j

variable (rt : Routes W R)


omit [Fintype E] in
theorem compare_paid {b : E → ℝ} (hb : ∀ e, 0 ≤ b e) (hd : ∀ i, ν.prob i ≤ 2 * μ.prob i)
    (Q : Pair U E) (F : Future U E) (n : ℕ)
    (hc : 1000000 ≤ value ν Q F n b) :
    1024 ≤ two μ Q b + three μ (F n) b := by
  unfold value at hc
  linarith only [hc,three_pos μ F hb n,dom_two hd Q hb,dom_three hd (F n) hb]

include rt in
theorem amortize {μ : Mix U} {P : Pair U E} {n : ℕ} {H : History I} {t : ℝ}
    (hn : n < D) (ht : Track C D (n+1) H t μ) (hP : W.live (n+1) H P t)
    (p x : I → ℝ) {b : E → ℝ} (hb : ∀ e, 0 ≤ b e)
    (child : ∀ (ν : Mix U) (Q : Pair U E) (u : ℝ),
      Track C D n (put H n p) u ν → W.live n (put H n p) Q u →
      C.Fits x u ∨ 1000000 ≤ value ν Q W.future n b) (i : U) :
    7*mark (t < C.gap x i) - 1 ≤ value μ P W.future (n+1)
      (fun e => M.pay (n+1) H p x e + (R n).merge b e) := by
  let g := M.pay (n+1) H p x
  let z := (R n).merge b
  have ha : two μ P b ≤ two μ P z := μ.mono fun c => μ.mono fun j => by
    have h := (R n).takes b (P c j)
    rw [rt.old n hn H P t hP c j] at h
    exact h
  have hf : three μ (W.future n) b ≤ three μ (W.future (n+1)) z :=
    μ.mono fun c => μ.mono fun j => μ.mono fun k => by
      have h := (R n).takes b (W.future n c j k)
      rw [rt.new n hn c j k] at h
      exact h
  have lo : -1 ≤ three μ (W.future (n+1)) g := by
    exact μ.lower fun _ => μ.lower fun _ => μ.lower fun _ => (M.range _ _ _ _ _).1
  change _ ≤ value μ P W.future (n+1) (fun e => g e + z e)
  rw [plus]
  have hz := two_pos μ P hb
  have hy := three_pos μ W.future hb n
  have gain : 7*mark (t < C.gap x i) ≤ 128*two μ P g + 128*two μ P b +
      three μ (W.future n) b := by
    by_cases ok : C.Fits x t
    · rw [mark_false (not_lt.mpr (ok i))]
      have good : 0 ≤ two μ P g := μ.lower fun j => μ.lower fun k =>
        W.light _ _ _ _ _ _ hP ht.nonneg ok j k
      linarith only [good,hz,hy]
    by_cases h : tail μ (C.gap p) t ≤ 19/60
    · obtain ⟨ν,hν,dom⟩ := advance ht hn le_rfl h
      have sub := (child ν P t hν (W.stay n H P t p hP)).resolve_left ok
      have low : -1 ≤ two μ P g := μ.lower fun _ => μ.lower fun _ => (M.range _ _ _ _ _).1
      linarith only [compare_paid hb dom _ _ _ sub,hz,low,mark_le (t < C.gap x i)]
    have high : 7 ≤ 128*two μ P g + three μ (W.future n) b := by
      apply pair_charge μ P (fun _ => (M.range _ _ _ _ _).1) (C.gap p)
        (fun c => two μ (W.future n c) b) (fun _ => two_pos μ _ hb)
      intro c hc
      have h3 : t < C.gap p c := by
        by_contra! hu
        have hm : tail μ (C.gap p) t ≤ tail μ (C.gap p) (C.gap p c) :=
          mass_le μ (fun _ he => lt_of_le_of_lt hu he)
        exact h (hm.trans hc)
      obtain ⟨ν,hν,dom⟩ := advance ht hn h3.le hc
      rcases child ν _ _ hν (W.activate n (by omega) H p c) with fit|big
      · left
        have win := W.hit (n+1) H P t p x _ hP ht.nonneg h3 fit
        exact fun j => ⟨win c j (.inl le_rfl),win j c (.inr le_rfl)⟩
      · exact .inr (compare_paid hb dom _ _ _ big)
    linarith only [high,hz,mark_le (t < C.gap x i)]
  unfold value
  linarith only [ha,hf,lo,gain]

omit [Fintype E] [Fintype U] in
theorem majority {step : Step I E} {w : Wallet E}
    {C : Claim U I} {t : ℝ} {i : U} (F : Wallet E → ℝ)
    (hstep : ∀ v, F v + 7*mark (t < C.gap (step v).price i) - 1 ≤
        F (step v).funds)
    {T : ℕ} (ht : 0 < T) (hbad : t < C.gap (repeatStep step w T).price i) :
    F w + T*(5/2) ≤ F (repeatStep step w T).funds := by
  let r := fun k => mark (t < C.gap (step (trajectory step w k)).price i)
  have e : ∀ n, F w + 7*(∑ j : Fin n, r j.val) - n ≤
      F (trajectory step w n) := by
    intro n
    induction n with
    | zero => simp [trajectory]
    | succ n ih =>
      rw [Fin.sum_univ_castSucc,Nat.cast_succ]
      have hg : F (trajectory step w n) + 7*r n - 1 ≤ F (trajectory step w (n+1)) :=
        hstep _
      simp only [Fin.coe_castSucc,Fin.val_last]
      linarith only [ih,hg]
  have hv : (T:ℝ)/2 ≤ ∑ j : Fin T, r j.val :=
    C.votes ht (responses step w T) hbad
  change _ ≤ F (trajectory step w T)
  linarith only [e T,hv]

include rt in
theorem failure (hD : 0 < D) (hd : 10 * log (Fintype.card U) < D * log 2)
    (hT : ∀ j, 1000000 ≤ (T j : ℝ))
    (n : ℕ) (hn : n ≤ D) (H : History I) {P : Pair U E} {μ : Mix U} {t : ℝ}
    (tr : Track C D n H t μ) (hp : W.live n H P t) (s : Wallet E) :
    let a := run M R D T n H s
    C.Fits a.price t ∨ (T (n-1) : ℝ) ≤ value μ P W.future n a.funds := by
  induction n generalizing H P μ t s with
  | zero => exact Or.inl (leaf_ok tr hD hd)
  | succ n ih =>
    let next := run M R D T n
    let f := step M R next n H
    let F := value μ P W.future (n+1)
    let r := repeatStep f s (T n)
    change C.Fits r.price t ∨ (T n:ℝ) ≤ F (report s r.funds (T n))
    by_cases ok : C.Fits r.price t
    · exact Or.inl ok
    right
    unfold Claim.Fits at ok
    push_neg at ok
    obtain ⟨i,hi⟩ := ok
    have per (v : Wallet E) :
        F v + 7*mark (t < C.gap (f v).price i) - 1 ≤ F (f v).funds := by
      let p := M.quote (n+1) H (weights v)
      let a := next (put H n p) ((R n).copy v)
      let g := M.pay (n+1) H p a.price
      have sub : ∀ (ν : Mix U) (Q : Pair U E) (u : ℝ),
          Track C D n (put H n p) u ν → W.live n (put H n p) Q u →
          C.Fits a.price u ∨ 1000000 ≤ value ν Q W.future n a.funds := by
        intro ν Q u ht hQ
        rcases ih (by omega) _ ht hQ ((R n).copy v) with success|fail
        · exact .inl success
        · exact .inr (le_trans (by linarith [hT (n-1)]) fail)
      have he := amortize W R rt hn tr hp p a.price (nn M R D T n (put H n p) ((R n).copy v)) sub i
      have h1 : 7*mark (t < C.gap (f v).price i) - 1 ≤
          F (fun e => g e + (R n).merge a.funds e) := he
      change F v + _ - 1 ≤ F (fun e => v e + g e + (R n).merge a.funds e)
      simp only [add_assoc]
      rw [show F (fun e => v e + (g e + (R n).merge a.funds e)) =
        F v + F (fun e => g e + (R n).merge a.funds e) from plus _ _ _ _ _ _]
      linarith only [h1]
    have ht : 0 < T n := Nat.cast_pos (α:=ℝ) |>.mp (by linarith [hT n])
    have hg : F s + T n*(5/2) ≤ F r.funds := majority F per ht hi
    have hl := mono μ P W.future (n+1) (fun e => by
      have h : r.funds e - s e - (T n:ℝ)/128 ≤ report s r.funds (T n) e := le_max_right _ _
      exact (show r.funds e ≤ s e + (report s r.funds (T n) e + (T n:ℝ)/128) by linarith only [h]))
    rw [plus,plus,konst] at hl
    change F r.funds ≤ F s + (F (report s r.funds (T n)) + 129*((T n:ℝ)/128)) at hl
    linarith only [hg,hl,Nat.cast_nonneg (α:=ℝ) (T n)]

include rt in
theorem solves [Nonempty U] (disc : discrete M)
    (hD : 0 < D) (hd : 10 * log (Fintype.card U) < D * log 2)
    (hT : ∀ j, 1000000 ≤ (T j:ℝ))
    (root : 65536*log (1+Fintype.card E) < T (D-1)) (H : History I)
    (start : W.live D H W.base 0) :
    C.Fits (run M R D T D H 0).price 0 := by
  have hlog : 0 ≤ log (1+Fintype.card E) := log_nonneg (by simp)
  have hb := liveBudget disc R D (T:=T) (fun j => by linarith [hT j]) D H 0
  have hs : small 0 (run M R D T D H 0).funds := by
    apply hb.trans
    have hn : 0 ≤ total (0 : Wallet E) := sum_nonneg fun _ _ => (power_pos _).le
    linarith
  have cap := mono (uniform U) W.base W.future D (ceiling hs (nn M R D T D H 0))
  rw [konst] at cap
  rcases failure W R rt hD hd hT D le_rfl H (beginTrack C D H) start 0 with ok|bad
  · exact ok
  · exact False.elim (by have h := bad.trans cap; linarith only [h,hlog,root])

end PriceGames.Live
