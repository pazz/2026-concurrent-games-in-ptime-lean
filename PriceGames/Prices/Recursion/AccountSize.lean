import PriceGames.Prices.Recursion.LiveBound

/-!
# Score and weight sizes in Appendix B

The semantic version of the recursion uses real scores. On the actual
schedule all scores, including those copied to a child, are integers of
absolute value at most the number of probes in the tree. In particular the
exponential weights can be stored as ratios of short positive integers.
-/
noncomputable section
namespace PriceGames.Live.Accounts
open Learn Learn.Claim Bids Price
open Scores (power rate weights report)

def Short (v : ℕ) (x : ℝ) : Prop := (∃ z : ℤ, x = z) ∧ |x| ≤ v

variable {u v : ℕ} {x y : ℝ}

private theorem zero (v : ℕ) : Short v 0 :=
  ⟨⟨0,by simp⟩,by simp⟩

private theorem widen (hx : Short u x) (hu : u ≤ v) : Short v x :=
  ⟨hx.1,hx.2.trans (by exact_mod_cast hu)⟩

private theorem plus (hx : Short u x) (hy : Short v y) : Short (u+v) (x+y) := by
  obtain ⟨⟨a,rfl⟩,ha⟩ := hx
  obtain ⟨⟨b,rfl⟩,hb⟩ := hy
  exact ⟨⟨a+b,by simp⟩,(abs_add_le _ _).trans (by rw [Nat.cast_add]; exact add_le_add ha hb)⟩

private theorem larger (hx : Short u x) (hy : Short u y) : Short u (max x y) := by
  rcases le_total x y with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem pay {x : ℝ} (h : x = -1 ∨ x = 0 ∨ x = 1) : Short 1 x := by
  rcases h with rfl|rfl|rfl
  · exact ⟨⟨-1,by norm_num⟩,by norm_num⟩
  · exact zero _
  · exact ⟨⟨1,by norm_num⟩,by norm_num⟩

private theorem merge {E : Type*} (r : Link E) {s : Wallet E} (hs : ∀ e, Short v (s e))
    (e : E) : Short v (r.merge s e) := by
  unfold Link.merge
  split
  · exact zero v
  split
  · exact larger (hs e) (hs _)
  · exact hs _

private theorem keep {T : ℕ} (hT : 128 ∣ T) (hx : Short v x) :
    Short v (max 0 (x - (T:ℝ)/128)) := by
  obtain ⟨a,ha⟩ := hx.1
  obtain ⟨k,rfl⟩ := hT
  have eq : ((128*k:ℕ):ℝ)/128 = (k:ℝ) := by push_cast; ring
  rw [eq]
  rcases le_total (x-k) 0 with h|h
  · rw [max_eq_left h]
    exact zero v
  · rw [max_eq_right h]
    exact ⟨⟨a-k,by simp [ha]⟩,by
      rw [abs_of_nonneg h]
      exact (sub_le_self _ (Nat.cast_nonneg _)).trans ((le_abs_self _).trans hx.2)⟩

/-- All weights use the common denominator 16512^v. The numerator and
denominator are at most 129^(2v), even for negative scores. -/
theorem weight (hx : Short v x) :
    ∃ a b : ℕ, (a:ℝ) = v+x ∧ (b:ℝ) = v-x ∧ a+b = 2*v ∧
      power x = ((129^a*128^b : ℕ):ℝ) / ((16512^v : ℕ):ℝ) ∧
      (129:ℕ)^a*128^b ≤ 129^(2*v) ∧ (16512:ℕ)^v ≤ 129^(2*v) := by
  obtain ⟨⟨z,rfl⟩,h⟩ := hx
  have hz : |z| ≤ (v:ℤ) := by exact_mod_cast h
  obtain ⟨hz1,hz2⟩ := abs_le.mp hz
  let a := ((v:ℤ)+z).toNat
  let b := ((v:ℤ)-z).toNat
  have ha : (a:ℤ) = v+z := Int.toNat_of_nonneg (by omega)
  have hb : (b:ℤ) = v-z := Int.toNat_of_nonneg (by omega)
  have he : a+b = 2*v := by omega
  have he' : (a:ℝ) = (v:ℝ)+z := by exact_mod_cast ha
  have hp (k : ℕ) : power k = ((129:ℝ)/128)^k := by
    unfold power rate
    rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  have hd : (16512:ℝ)^v = power v * 128^(2*v) := by
    rw [hp,pow_mul,← mul_pow]
    norm_num
  refine ⟨a,b,he',by exact_mod_cast hb,he,?_,?_,?_⟩
  · push_cast
    rw [eq_div_iff (by positivity),hd,← mul_assoc,← Scores.power_add,add_comm,
      ← he',hp,← he,pow_add,div_pow]
    field_simp
    ring
  · rw [← he,pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : (128:ℕ) ≤ 129) _)
  · rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) v

variable {I A : Type*} [Fintype I] [LinearOrder I] [Fintype A] [Nonempty A]
variable (d : A → ℝ) (J K D : ℕ) (L : Label I) (T : ℕ → ℕ)

/-- One probe of the local run, shared by the size and replay proofs. -/
def probe (n : ℕ) (H : History I) : Step I (Expert I A (D+1)) := fun v =>
  let p := Program.propose d J K n H (weights v)
  let sub := localRun d J K D L T n (put H n p) ((wire D n).copy v)
  let g := Bids.pay (D:=D+1) d L (n+1) H p sub.price
  ⟨sub.price,fun e => v e + g e + (wire D n).merge sub.funds e⟩

/-- Each probe charges one unit for its own gain and at most one child's
probe count for the merged report. -/
private theorem drift (n : ℕ)
    (child : ∀ H s e, Short (Program.calls T n) ((localRun d J K D L T n H s).funds e))
    (H : History I) (s : Wallet (Expert I A (D+1))) (t : ℕ) (e : Expert I A (D+1)) :
    Short (t * (1+Program.calls T n))
      (trajectory (probe d J K D L T n H) s t e - s e) := by
  induction t with
  | zero =>
    rw [trajectory,sub_self]
    exact zero _
  | succ t ih =>
    let z := trajectory (probe d J K D L T n H) s t
    let p := Program.propose d J K n H (weights z)
    let H' := put H n p
    let w := (wire D n).copy z
    let sub := localRun d J K D L T n H' w
    let g := Bids.pay (D:=D+1) d L (n+1) H p sub.price
    let b := (wire D n).merge sub.funds
    have hg : Short 1 (g e) :=
      pay (Scores.bids_discrete (D+1) d L (n+1) H p sub.price e)
    have hb : Short (Program.calls T n) (b e) := merge (wire D n) (child H' w) e
    change Short _ (z e + g e + b e - s e)
    rw [Nat.succ_mul,show z e + g e + b e - s e = z e - s e + (g e + b e) by ring]
    exact plus ih (plus hg hb)

variable (divisible : ∀ n, 128 ∣ T n)

include divisible in
theorem report_size (n : ℕ) (H : History I) (s : Wallet (Expert I A (D+1)))
    (e : Expert I A (D+1)) :
    Short (Program.calls T n) ((localRun d J K D L T n H s).funds e) := by
  induction n generalizing H s e with
  | zero => exact zero _
  | succ n ih =>
    rw [Program.calls]
    exact keep (divisible n) (drift d J K D L T n ih H s (T n) e)

/-- Inspect the scores after every prefix of probes at a node and in each
child call. The latter starts from exactly the copied scores. -/
def Within (v : ℕ) : ℕ → History I → Wallet (Expert I A (D+1)) → Prop
  | 0,_,s => ∀ e, Short v (s e)
  | n+1,H,s =>
    let z := trajectory (probe d J K D L T n H) s
    (∀ t ≤ T n, ∀ e, Short v (z t e)) ∧
    ∀ t < T n, Within v n (put H n (Program.propose d J K n H (weights (z t))))
      ((wire D n).copy (z t))

include divisible in
private theorem prefixes (n : ℕ) (H : History I) (s : Wallet (Expert I A (D+1)))
    (hs : ∀ e, Short u (s e)) (hv : u + Program.calls T n ≤ v) :
    Within d J K D L T v n H s := by
  induction n generalizing H s u with
  | zero => exact fun e => widen (hs e) (by omega)
  | succ n ih =>
    rw [Program.calls] at hv
    let z := trajectory (probe d J K D L T n H) s
    have bound (t : ℕ) (e : Expert I A (D+1)) :
        Short (u+t*(1+Program.calls T n)) (z t e) := by
      have h := drift d J K D L T n (report_size d J K D L T divisible n) H s t e
      have h' : Short (u+t*(1+Program.calls T n)) (s e + (z t e - s e)) := plus (hs e) h
      rwa [show s e + (z t e - s e) = z t e by ring] at h'
    rw [Within]
    constructor
    · intro t ht e
      exact widen (bound t e) ((Nat.add_le_add_left (Nat.mul_le_mul_right _ ht) u).trans hv)
    · intro t ht
      apply ih _ _ (fun e => bound t ((wire D n).src e))
      have le := Nat.mul_le_mul_right (1+Program.calls T n) (show t+1 ≤ T n from ht)
      rw [Nat.succ_mul] at le
      omega

theorem plan_divisible (n m k j : ℕ) : 128 ∣ plan n m k j := by
  unfold plan rounds
  split <;> omega

/-- All scores in the recursion used for the output are integral and
bounded in absolute value by the total probe count. -/
theorem scores (J K : ℕ) (L : Label I) :
    let n := Fintype.card I
    let D := levels n
    let T := plan n (J+K) K
    Within (@Binary.decode (J+K) K) (J+K) (2*K) D L T (Program.calls T D) D (fun _ => 0) 0 := by
  intro n D T
  exact prefixes _ _ _ _ _ _ (plan_divisible _ _ _) _ _ _ (fun _ => zero 0) (by simp [T])

end PriceGames.Live.Accounts
