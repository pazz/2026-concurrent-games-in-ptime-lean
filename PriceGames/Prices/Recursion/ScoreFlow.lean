import PriceGames.Markets.Clearing

/-! After a block of T probes return only the positive excess over T/128.
Scores have real semantics. For the concrete bids, increments are integers
and the weights are powers of a rational number. -/
noncomputable section
namespace PriceGames.Scores
open Learn Learn.Claim Finset Real

variable {I E : Type*}
def rate := log (129/128)
def power (a : ℝ) := exp (rate*a)
def weights (s : Wallet E) : Wallet E := fun e => power (s e)

theorem rate_lb : 1/129 ≤ rate := by
  have h := log_low (by norm_num : (0:ℝ) < 129/128)
  unfold rate
  linarith

theorem power_pos (a : ℝ) : 0 < power a := exp_pos _
@[simp] theorem power_zero : power 0 = 1 := by simp [power]
theorem power_add (x y : ℝ) : power (x+y) = power x * power y := by
  rw [power,mul_add,exp_add]; rfl

def report (s z : Wallet E) (T : ℕ) : Wallet E :=
  fun e => max 0 (z e - s e - (T:ℝ)/128)

variable [Fintype E]
def discrete (M : Engine I E) := ∀ n H p x e, M.pay n H p x e = -1 ∨
  M.pay n H p x e = 0 ∨ M.pay n H p x e = 1

theorem bids_discrete {C : Type*} [Fintype I] [LinearOrder I] [Fintype C] [Nonempty C]
    (D : ℕ) (d : C → ℝ) (L : Price.Label I) : discrete (Bids.engine D d L) := by
  intro n H p x e
  change Bids.pay d L n H p x e = -1 ∨ Bids.pay d L n H p x e = 0 ∨ Bids.pay d L n H p x e = 1
  obtain ⟨o,_,h⟩ := Market.gain_at (Bids.slots d n H e) (Bids.offers d n H e) p (Bids.unitDir L p x)
  unfold Bids.pay
  rw [h]
  cases (Bids.slots d n H e o) <;> simp [Market.Slot.read,Bids.direction] <;> split_ifs <;> norm_num <;> assumption

def total (s : Wallet E) := ∑ e, power (s e)
def small (s b : Wallet E) :=
  (∑ e, power (s e) * (power (b e) - 1)) ≤ total s / 131072

theorem tick {g : ℝ} (h : g = -1 ∨ g = 0 ∨ g = 1) :
    power g ≤ (1+1/33024) + (257/33024)*g ∧ power g ≤ 129/128 := by
  have he : exp rate = 129/128 := exp_log (by norm_num)
  rcases h with rfl | rfl | rfl <;> norm_num [power,exp_neg,he]

theorem growth {s b g : Wallet E} (hb : ∀ e, 0 ≤ b e) (hs : small s b)
    (hg : ∀ e, g e = -1 ∨ g e = 0 ∨ g e = 1) (hf : (∑ e, weights s e * g e) ≤ 0) :
    total (fun e => s e + g e + b e) ≤ exp (1/24576) * total s := by
  have step (e : E) : power (s e + g e + b e) ≤ (1+1/33024)*power (s e) +
      (257/33024)*(power (s e)*g e) + (129/128)*(power (s e)*(power (b e)-1)) := by
    have hp : 0 ≤ power (b e)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr
      (mul_nonneg (by linarith [rate_lb]) (hb e)))
    have hw := (power_pos (s e)).le
    rw [power_add,power_add]
    linarith only [mul_le_mul_of_nonneg_left (tick (hg e)).1 hw,
      mul_le_mul_of_nonneg_left (tick (hg e)).2 (mul_nonneg hw hp)]
  have h := sum_le_sum (s:=univ) (fun e _ => step e)
  simp only [sum_add_distrib,← mul_sum] at h
  have hn : 0 ≤ total s := sum_nonneg fun e _ => (power_pos _).le
  have hl := mul_le_mul_of_nonneg_right (add_one_le_exp (1/24576)) hn
  unfold small at hs
  unfold weights at hf
  unfold total at *
  linarith only [h,hs,hf,hn,hl]

theorem ceiling {s : Wallet E} (hs : small 0 s) (hn : ∀ e, 0 ≤ s e) (e : E) :
    s e ≤ 129 * log (1+Fintype.card E) := by
  have hp (j : E) : 0 ≤ power (s j) - 1 :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg (by linarith [rate_lb]) (hn j)))
  simp only [small,total,Pi.zero_apply,power_zero,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
  have hle := (single_le_sum (fun j _ => hp j) (mem_univ e)).trans hs
  have hv := log_le_log (power_pos (s e))
    (by linarith only [hle,Nat.cast_nonneg (α:=ℝ) (Fintype.card E)] :
      power (s e) ≤ 1+Fintype.card E)
  rw [power,log_exp] at hv
  linarith only [hv,mul_le_mul_of_nonneg_right rate_lb (hn e)]

end PriceGames.Scores
