import PriceGames.Foundations.Payoff

/-!
One-sided certificates for a strategy on a finite branching tree. The
potential tracks the current state's value. Credits at the lower barrier
are charged against the increase of the expected potential.
-/
noncomputable section
namespace PriceGames.Play
variable {I A B : Type*}

def inc (u : I → ℝ) : Signal I A B := fun h z => |u (h.snoc z).state - u h.state|
def earned (u : I → ℝ) : Signal I A B := fun h z => u (h.snoc z).state

def Apart (e : ℝ) (u : I → ℝ) := ∀ i j, u i ≠ u j → 16*e ≤ |u i-u j|

structure Account (p : Policy I A B) (g : Signal I A B) (u : I → ℝ) (e : ℝ) where
  Z : Hist I A B → ℝ
  balance : Hist I A B → ℝ
  cost : Signal I A B
  rate : ℝ
  pos : 0 < rate
  ep : 0 < e
  small : e ≤ 1/8
  unit : UnitVec u
  apart : Apart e u
  nonneg : ∀ h z, 0 ≤ cost h z
  start : ∀ i, balance (.root i) = 0
  safe : ∀ h, 0 ≤ balance h
  price : ∀ h, |Z h-u h.state| ≤ 4*e
  flow : ∀ h z, u (h.snoc z).state - 5*e + (balance (h.snoc z) - balance h) - cost h z ≤ g h z
  drift : ∀ h, Z h + rate*(p h).avg (cost h) ≤ (p h).avg (fun z => Z (h.snoc z))

variable {p : Policy I A B} {g : Signal I A B} {u : I → ℝ} {e : ℝ}

theorem telescope {Z : Hist I A B → ℝ} {c : ℝ}
    (h : ∀ a, Z a + c * (p a).avg (g a) ≤ (p a).avg (fun z => Z (a.snoc z))) (i : I) (n : ℕ) :
    Z (.root i) + c * (law p i n).avg (total g) ≤ (law p i n).avg Z := by
  induction n with
  | zero => simp [initial,total]
  | succ n ih =>
    have hh := (law p i n).mono h
    rw [Expect.add,Expect.scale] at hh
    rw [total_succ,next p i n Z]
    linarith

theorem path_mono {g : Signal I A B} (hg : ∀ h z, 0 ≤ g h z) (p : Policy I A B) (i : I) :
    Monotone (fun n => (law p i n).avg (total g)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [total_succ]
  exact le_add_of_nonneg_right ((law p i n).lower fun a => (p a).lower (hg a))

namespace Account
variable (H : Account p g u e)
include H

theorem Z_bounds (h : Hist I A B) : -1 ≤ H.Z h ∧ H.Z h ≤ 2 := by
  have b := H.unit h.state
  have d := abs_le.mp (H.price h)
  constructor <;> linarith only [b,d,H.small]

theorem next_Z (h : Hist I A B) : H.Z h ≤ (p h).avg (fun z => H.Z (h.snoc z)) :=
  (le_add_of_nonneg_right (mul_nonneg H.pos.le ((p h).lower (H.nonneg h)))).trans (H.drift h)

theorem expected (i : I) (n : ℕ) : H.Z (.root i) ≤ (law p i n).avg H.Z := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [next]
    exact ih.trans ((law p i n).mono H.next_Z)

theorem expected_u (i : I) (n : ℕ) :
    u i - 8*e ≤ (law p i n).avg (fun h => u h.state) := by
  have hh := (law p i n).mono fun h => sub_le_iff_le_add'.mp (abs_le.mp (H.price h)).2
  rw [Expect.add,Expect.const] at hh
  have h0 : -(4*e) ≤ H.Z (.root i)-u i := (abs_le.mp (H.price (.root i))).1
  linarith only [hh,h0,H.expected i n]

theorem cost_bound (i : I) (n : ℕ) : (law p i n).avg (total H.cost) ≤ 3/H.rate := by
  rw [le_div_iff₀ H.pos]
  linarith only [telescope H.drift i n,(H.Z_bounds (.root i)).1,
    (law p i n).upper fun h => (H.Z_bounds h).2]

theorem path (h : Hist I A B) :
    total (earned u) h - h.len * (5*e) + H.balance h - total H.cost h ≤ total g h := by
  induction h with
  | root i => simp [total,Hist.len,H.start]
  | snoc h z ih =>
    simp only [total,Hist.len,Nat.cast_succ,earned]
    linarith only [ih,H.flow h z]

theorem score (h : Hist I A B) :
    total (earned u) h - h.len * (5*e) - total H.cost h ≤ total g h := by
  linarith only [H.path h,H.safe h]

theorem paid (i : I) (n : ℕ) :
    n*(u i-8*e) ≤ (law p i n).avg (total (earned u)) := by
  induction n with
  | zero => simp [initial,total]
  | succ n ih =>
    rw [Nat.cast_succ,total_succ,add_mul,one_mul]
    apply add_le_add ih
    exact H.expected_u i (n+1)

theorem uniform (i : I) {n : ℕ} (hn : 0 < n) :
    u i - 13*e - (3/H.rate)/n ≤ horizon p g i n := by
  let E := law p i n
  have hh : E.avg (fun h => total (earned u) h - n*(5*e) - total H.cost h) ≤ E.avg (total g) :=
    restrict _ _ _ fun h hl => by rw [← hl]; exact H.score h
  rw [Expect.sub,Expect.sub,Expect.const] at hh
  have he : horizon p g i n = E.avg (total g) / n := by
    rw [← Expect.div]
    exact at_len _ _ _ fun h hl => by simp [average,hl]
  rw [he,le_div_iff₀ (by positivity : (0:ℝ)<n)]
  unfold E at *
  have hq := mul_div_cancel₀ (3/H.rate) (by positivity : (n:ℝ) ≠ 0)
  linarith only [hh,H.paid i n,H.cost_bound i n,hq]

end Account
end PriceGames.Play
