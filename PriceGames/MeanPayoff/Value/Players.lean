import PriceGames.MeanPayoff.Value.Memory
import PriceGames.Foundations.Floor

/-! The two players can use different discount levels at the same history.
Each guarantee holds against any behavioral strategy of the opponent. -/
noncomputable section
namespace PriceGames.Mean
open Patience (value localPay abel)
open Play
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    {G : Game I A B} {e : ℝ} {T : Clock e}

def step (G : Game I A B) (z : ℝ) (v : I → ℝ) (h : Hist I A B) (a : Move I A B) :=
  (1-z)*v a.2.2 + z*gain G h a

theorem step_eq (z : ℝ) (v : I → ℝ) (h : Hist I A B) (σ : Play.Max I A B) (τ : Play.Min I A B) :
    (play G σ τ h).avg (step G z v h) =
      (σ h).avg (fun a => (τ h).avg (localPay G z v h.state a)) := by
  rw [play_eq]
  apply congrArg (σ h).avg
  funext a
  apply congrArg (τ h).avg
  funext b
  simp only [step,gain,localPay,Mix.add,Mix.scale,Mix.const]

theorem complement (r x z : ℝ) :
    (1-z)*(1-x) + z*(1-r) = 1-((1-z)*x + z*r) := by ring

variable [Nonempty A] [Nonempty B]

abbrev Series (G : Game I A B) (T : Clock e) := fun k => value G (T.discount k)

theorem players (ht : Tracks T (Series G T) (abel G)) :
    ∃ (σ : Play.Max I A B) (τ : Play.Min I A B),
      (∀ y, Guides ht (gain_unit G) (play G σ y)) ∧
      ∀ x, Guides ht.reverse ((gain_unit G).flip) (play G x τ) := by
  choose X Y hx hy using fun k => Patience.local_pair G (T.lower k).le (T.upper k)
  let a := fun h => (recall ht (gain_unit G) h).k
  let b := fun h => (recall ht.reverse (gain_unit G).flip h).k
  let σ : Play.Max I A B := fun h => X (a h) h.state
  let τ : Play.Min I A B := fun h => Y (b h) h.state
  refine ⟨σ,τ,?_,?_⟩
  · intro y h
    let k := a h
    let v := Series G T k
    change v h.state ≤ (play G σ y h).avg (step G (T.discount k) v h)
    rw [step_eq,Mix.comm]
    exact (y h).lower (hx k h.state)
  · intro x h
    let k := b h
    let v := Series G T k
    change 1-v h.state ≤ (play G x τ h).avg (fun z =>
      (1-T.discount k)*(1-v z.2.2) + T.discount k*(1-gain G h z))
    simp only [complement,Expect.sub,Expect.const]
    apply sub_le_sub_left
    rw [← show step G (T.discount k) v h =
        (fun z => (1-T.discount k)*v z.2.2 + T.discount k*gain G h z) from rfl,step_eq]
    exact (x h).upper (hy k h.state)

theorem allowance [Nonempty I] (u : I → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ e, 0 < e ∧ e ≤ 1/8 ∧ 15*e ≤ ε ∧ Apart e u := by
  let f := fun z : I × I => if u z.1 = u z.2 then (1:ℝ) else |u z.1-u z.2|
  have hp (p : I × I) : 0 < f p := by
    unfold f
    split
    · exact one_pos
    · exact abs_pos.mpr (sub_ne_zero.mpr (by assumption))
  obtain ⟨p,_,hm⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  let e := min (f p/16) (min (1/8) (ε/15))
  have hs := hp p
  have h0 : 0 < e := by unfold e; positivity
  have h1 : e ≤ f p/16 := min_le_left _ _
  have h2 : e ≤ min (1/8) (ε/15) := min_le_right _ _
  refine ⟨e,h0,h2.trans (min_le_left _ _),by linarith [(le_min_iff.mp h2).2],?_⟩
  intro i j hn
  have hb := hm (i,j) (Finset.mem_univ _)
  simpa only [f,if_neg hn] using (le_trans (by linarith : 16*e ≤ f p) hb)

theorem many_rounds {a : ℝ} (hp : 0 < a) (he : 0 < e) :
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ≤ n → (3/a)/n ≤ e := by
  obtain ⟨m,hm⟩ := exists_nat_gt (3/a/e)
  have hm' : 0 < (m:ℝ) := lt_trans (by positivity) hm
  have ht := Nat.cast_pos.mp hm'
  refine ⟨m,ht,fun n hn => ?_⟩
  have hd : 0 < (n:ℝ) := Nat.cast_pos.mpr (ht.trans_le hn)
  have hl := (div_lt_iff₀ he).mp hm
  rw [div_le_iff₀ hd]
  linarith only [hl,mul_le_mul_of_nonneg_right (by exact_mod_cast hn : (m:ℝ) ≤ n) he.le]

end PriceGames.Mean
