import PriceGames.Prices.Recursion.ScoreFlow
import PriceGames.Prices.Recursion.ScoreDepth

/-! A child gets a copy of the most recent live pivot for each triple.
Old accounts keep their scores. Only the larger of two reports comes back.
The mathematical representation pads absent accounts with zero scores. -/
noncomputable section
namespace PriceGames.Live
open Learn Learn.Claim Scores Finset Real
open scoped Classical
variable {I E : Type*}

/-- Every child account has one source. Only a new account is relabelled.
The permutation certifies that each parent has at most two children. -/
structure Link (E : Type*) where
  swap : E ≃ E
  fresh : E → Prop
  rev : ∀ e, swap (swap e) = e
  apart : ∀ e, fresh e → ¬ fresh (swap e)

namespace Link
variable (r : Link E)
def src (e : E) := if r.fresh e then r.swap e else e
def copy (s : Wallet E) : Wallet E := fun e => s (r.src e)
def merge (b : Wallet E) : Wallet E := fun e =>
  if r.fresh e then 0 else if r.fresh (r.swap e) then max (b e) (b (r.swap e)) else b e

theorem takes (b : Wallet E) (e : E) : b e ≤ r.merge b (r.src e) := by
  by_cases h : r.fresh e
  · simp only [src,if_pos h,merge,if_neg (r.apart e h),r.rev]
    exact le_max_right _ _
  · rw [src,if_neg h,merge,if_neg h]
    split
    · exact le_max_left _ _
    · exact le_rfl

theorem nn {b : Wallet E} (hb : ∀ e, 0 ≤ b e) (e : E) : 0 ≤ r.merge b e := by
  unfold merge
  split_ifs
  · exact le_rfl
  · exact le_max_of_le_left (hb e)
  · exact hb e

variable [Fintype E]
theorem total_copy (s : Wallet E) : total (r.copy s) ≤ 2*total s := by
  have h (e : E) : power (r.copy s e) ≤ power (s e) + power (s (r.swap e)) := by
    unfold copy src
    split
    · exact le_add_of_nonneg_left (power_pos _).le
    · exact le_add_of_nonneg_right (power_pos _).le
  have eq := r.swap.sum_comp (fun e => power (s e))
  have hp := sum_le_sum (s:=univ) (fun e _ => h e)
  rw [sum_add_distrib,eq,← two_mul] at hp
  exact hp

def charge (w b : ℝ) := power w * (power b - 1)

theorem cost {s b : Wallet E} (hb : ∀ e, 0 ≤ b e) :
    (∑ e, charge (s e) (r.merge b e)) ≤ ∑ e, charge (r.copy s e) (b e) := by
  let f := fun e => charge (r.copy s e) (b e)
  have hn (e : E) : 0 ≤ f e := mul_nonneg (power_pos _).le
    (sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg (by linarith [rate_lb]) (hb e))))
  have h (e : E) : charge (s e) (r.merge b e) ≤
      (if r.fresh e then 0 else f e) + (if r.fresh (r.swap e) then f (r.swap e) else 0) := by
    by_cases he : r.fresh e
    · simp [merge,he,r.apart e he,charge]
    have old : f e = charge (s e) (b e) := by simp [f,copy,src,he]
    rw [merge,if_neg he,if_neg he]
    by_cases hh : r.fresh (r.swap e)
    · rw [if_pos hh,if_pos hh]
      have new : f (r.swap e) = charge (s e) (b (r.swap e)) := by simp [f,copy,src,hh,r.rev]
      rcases le_total (b e) (b (r.swap e)) with hle | hle
      · rw [max_eq_right hle,← new]; exact le_add_of_nonneg_left (hn e)
      · rw [max_eq_left hle,← old]; exact le_add_of_nonneg_right (hn _)
    · rw [if_neg hh,if_neg hh,add_zero,old]
  have hp := sum_le_sum (s:=univ) (fun e _ => h e)
  have eq := r.swap.sum_comp (fun e => if r.fresh e then f e else 0)
  rw [sum_add_distrib,eq,← sum_add_distrib] at hp
  exact hp.trans_eq (sum_congr rfl (fun e _ => by split <;> simp [f]))

end Link

variable [Fintype E]
def cheap (s b : Wallet E) := (∑ e, Link.charge (s e) (b e)) ≤ total s / 262144

theorem fold_cost (r : Link E) {s b : Wallet E} (hb : ∀ e, 0 ≤ b e)
    (h : cheap (r.copy s) b) : small s (r.merge b) := by
  have ht := (r.cost (s:=s) hb).trans h
  apply ht.trans
  linarith only [r.total_copy s]

def step (M : Engine I E) (R : ℕ → Link E) (next : Call I E) (n : ℕ) (H : History I)
    (s : Wallet E) : Result I E :=
  let p := M.quote (n+1) H (weights s)
  let sub := next (put H n p) ((R n).copy s)
  ⟨sub.price,fun e => s e + M.pay (n+1) H p sub.price e + (R n).merge sub.funds e⟩

def run (M : Engine I E) (R : ℕ → Link E) (D : ℕ) (T : ℕ → ℕ) : ℕ → Call I E
  | 0,H,_ => ⟨vote (fun j : Fin D => H j.val),0⟩
  | n+1,H,s =>
    let r := repeatStep (step M R (run M R D T n) n H) s (T n)
    ⟨r.price,report s r.funds (T n)⟩

theorem nn (M : Engine I E) (R : ℕ → Link E) (D : ℕ) (T : ℕ → ℕ) (n : ℕ) (H : History I)
    (s : Wallet E) (e : E) : 0 ≤ (run M R D T n H s).funds e := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_left _ _

theorem tight {s z : Wallet E} {T : ℕ} (hT : 1000000 ≤ (T:ℝ))
    (h : total z ≤ exp ((T:ℝ)/24576) * total s) : cheap s (report s z T) := by
  have hn : 0 ≤ total s := sum_nonneg fun _ _ => (power_pos _).le
  have bound : (T:ℝ)/24576 + 18*log 2 ≤ rate*((T:ℝ)/128) := by
    linarith only [hT,mul_le_mul_of_nonneg_right rate_lb (Nat.cast_nonneg (α:=ℝ) T),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ratio := exp_le_exp.mpr bound
  rw [exp_add,show exp (18 * log 2) = 262144 by
    rw [show (18:ℝ) = ↑(18:ℕ) by norm_num,← log_pow,exp_log (by norm_num)]; norm_num] at ratio
  have per (e : E) : power ((T:ℝ)/128) *
      (power (s e)*(power (report s z T e)-1)) ≤ power (z e) := by
    by_cases hp : z e - s e - (T:ℝ)/128 ≤ 0
    · rw [report,max_eq_left hp,power_zero,sub_self,mul_zero,mul_zero]
      exact (power_pos _).le
    · rw [report,max_eq_right (not_le.mp hp).le,mul_sub,mul_one,mul_sub,
        ← power_add,← power_add,show (T:ℝ)/128+(s e+(z e-s e-(T:ℝ)/128))=z e by ring]
      exact sub_le_self _ (mul_nonneg (power_pos _).le (power_pos _).le)
  have he := sum_le_sum (s:=univ) (fun e _ => per e)
  rw [← mul_sum] at he
  apply le_of_mul_le_mul_left _ (power_pos ((T:ℝ)/128))
  apply he.trans
  apply h.trans
  unfold power
  linarith only [mul_le_mul_of_nonneg_right ratio hn]

theorem liveBudget {M : Engine I E} (disc : discrete M) (R : ℕ → Link E) (D : ℕ) {T : ℕ → ℕ}
    (ht : ∀ j, 1000000 ≤ (T j:ℝ)) (n : ℕ) (H : History I) (s : Wallet E) :
    cheap s (run M R D T n H s).funds := by
  induction n generalizing H s with
  | zero =>
    have hn : 0 ≤ total s := sum_nonneg fun e _ => (power_pos _).le
    simp only [cheap,Link.charge,run,Pi.zero_apply,power_zero,sub_self,mul_zero,sum_const_zero]
    positivity
  | succ n ih =>
    let f := step M R (run M R D T n) n H
    have step (w : Wallet E) : total (f w).funds ≤ exp (1/24576) * total w := by
      let p := M.quote (n+1) H (weights w)
      let H' := put H n p
      let x := (run M R D T n H' ((R n).copy w)).price
      have hb := nn M R D T n H' ((R n).copy w)
      exact growth ((R n).nn hb) (fold_cost _ hb (ih H' ((R n).copy w)))
        (disc (n+1) H p x) (M.fair _ H (weights w) (fun _ => power_pos _) x)
    have iter (j : ℕ) : total (trajectory f s j) ≤ exp ((j:ℝ)/24576)*total s := by
      induction j with
      | zero => simp [trajectory]
      | succ j hj =>
        rw [trajectory,Nat.cast_succ,show ((j:ℝ)+1)/24576 = 1/24576 + (j:ℝ)/24576 by ring,
          exp_add,mul_assoc]
        exact (step _).trans (mul_le_mul_of_nonneg_left hj (exp_pos _).le)
    exact tight (ht n) (iter (T n))

end PriceGames.Live
