import PriceGames.Prices.Recursion.LiveSearch
import PriceGames.Prices.ProbeBound

/-! The active pivot at the root uses the zero vector. Its slot is separate
from the D proposals that enter the leaf median. At the next level,
only the pivot level field changes when a score is copied. -/
noncomputable section
namespace PriceGames.Live
open Learn Learn.Claim Bids Price Real
open Scores (weights report discrete bids_discrete power_pos)

section Wiring
variable {I A U : Type*} {D : ℕ}

def turn (j k : Fin (D+1)) : Expert I A (D+1) → Expert I A (D+1)
  | (h,p,none) => (h,p,none)
  | (h,p,some (l,c)) => (h,p,some (Equiv.swap j k l,c))

theorem twice (j k : Fin (D+1)) (e : Expert I A (D+1)) : turn j k (turn j k e) = e := by
  rcases e with ⟨h,p,_|⟨l,c⟩⟩
  · rfl
  · simp [turn]

def wire (D n : ℕ) : Link (Expert I A (D+1)) :=
  if hn : n < D then
    let j : Fin (D+1) := ⟨n,by omega⟩
    let k : Fin (D+1) := ⟨n+1,by omega⟩
    { swap := ⟨turn j k,turn j k,twice j k,twice j k⟩
      fresh := fun e => match e.2.2 with
        | none => False
        | some (l,_) => l.val = n
      rev := twice j k
      apart := by
        rintro ⟨h,p,_|⟨l,c⟩⟩ hl
        · exact hl.elim
        · have eq : l = j := Fin.ext hl
          change ¬ (Equiv.swap j k l).val = n
          rw [eq,Equiv.swap_apply_left]
          exact Nat.succ_ne_self _ }
  else
    { swap := Equiv.refl _
      fresh := fun _ => False
      rev := fun _ => rfl
      apart := fun _ h => h.elim }

variable [Fintype I] [LinearOrder I] [Fintype A] [Nonempty A]
variable {L : Label I} {d : A → ℝ} {a : U → Atom I A} {h : Bool}
theorem linked (hv : Valid L (claim d h a)) :
    Routes (D:=D) (witness (quote_clears (D:=D+1) d) hv) (wire D) := by
  constructor
  · intro n hn H P t live i j
    change Bids.live d h a (n+1) H P t at live
    obtain ⟨r,rfl,hr⟩ := live
    unfold Link.src
    apply if_neg
    rcases r with _ | ⟨l,c⟩
    · simp [wire,hn,pair]
    · have hl : n+1 ≤ l.val := by
        by_contra bad
        simp [threshold,bad] at hr
      simp [wire,hn,pair,show l.val ≠ n by omega]
  · intro n hn c i j
    change (wire D n).src (future (D+1) h a n c i j) =
      future (D+1) h a (n+1) c i j
    simp [future,show n < D+1 by omega,show n+1 < D+1 by omega,pair,Link.src,wire,hn,turn]

end Wiring

def levels (n : ℕ) := 10*width n + 1
def rounds (n m K : ℕ) := 2^20 + 65536*Program.expertBits n m K (levels n+1)
def plan (n m K j : ℕ) := if j+1 < levels n then 2^20 else rounds n m K

theorem plan_min (n m K j : ℕ) : 1000000 ≤ plan n m K j := by
  unfold plan rounds
  split <;> omega

theorem plan_root (n m K : ℕ) : plan n m K (levels n - 1) = rounds n m K := by
  simp [plan,levels]

theorem leaves_exact (n m K : ℕ) :
    Program.leaves (plan n m K) (levels n) =
      rounds n m K * (2^width n)^200 := by
  rw [levels,Program.leaves,show plan n m K (10*width n) = rounds n m K from plan_root n m K]
  apply congrArg (fun u : ℕ => rounds n m K * u)
  rw [Program.uniform_leaves (T:=plan n m K) (c:=2^20) (k:=10*width n)
    (by intro j hj; simp [plan,levels,show j+1 < 10*width n+1 by omega])]
  rw [← pow_mul,← pow_mul,show 20*(10*width n) = width n*200 by omega]

theorem probes (n m K : ℕ) :
    Program.calls (plan n m K) (levels n) ≤ 2*rounds n m K * (2*(n+1))^200 := by
  have h := Program.probes_le (T:=plan n m K) (k:=levels n)
    (fun j => le_trans (by decide : 2 ≤ 1000000) (plan_min _ _ _ _))
  rw [leaves_exact,← mul_assoc] at h
  exact ((Nat.le_add_left _ 2).trans h).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (upper_width n) _))

variable {I : Type*} [Fintype I] [LinearOrder I]

section LocalMarket
variable {A : Type*} [Fintype A] [Nonempty A]
def localRun (d : A → ℝ) (J K D : ℕ) (L : Label I) (T : ℕ → ℕ) :
    ℕ → Call I (Expert I A (D+1))
  | 0,H,_ => ⟨vote (fun j : Fin D => H j.val),0⟩
  | n+1,H,s =>
    let step := fun v : Wallet (Expert I A (D+1)) =>
      let p := Program.propose d J K n H (weights v)
      let sub := localRun d J K D L T n (put H n p) ((wire D n).copy v)
      let g := Bids.pay d L (n+1) H p sub.price
      (⟨sub.price,fun e => v e + g e + (wire D n).merge sub.funds e⟩ : Result I (Expert I A (D+1)))
    let r := repeatStep step s (T n)
    ⟨r.price,report s r.funds (T n)⟩

theorem local_eq {J K D n : ℕ} {H : History I} {d : A → ℝ} (hd : ∀ c, Sparse J K (d c))
    (L : Label I) (T : ℕ → ℕ) (hn : n ≤ D) (hh : Program.Ready J K (D+1) n H)
    (s : Wallet (Expert I A (D+1))) :
    localRun d J K D L T n H s = run (engine (D+1) d L) (wire D) D T n H s := by
  induction n generalizing H s with
  | zero => rfl
  | succ n ih =>
    have eq : (fun v : Wallet (Expert I A (D+1)) =>
        let p := Program.propose d J K n H (weights v)
        let sub := localRun d J K D L T n (put H n p) ((wire D n).copy v)
        let g := Bids.pay d L (n+1) H p sub.price
        (⟨sub.price,fun e => v e + g e + (wire D n).merge sub.funds e⟩ : Result I (Expert I A (D+1)))) =
        step (engine (D+1) d L) (wire D) (run (engine (D+1) d L) (wire D) D T n) n H := by
      funext v
      obtain ⟨he,hh'⟩ := Program.proposal (w:=weights v) hd (by omega) hh (fun _ => power_pos _)
      simp only [ih (by omega) hh' ((wire D n).copy v)]
      rw [he]
      rfl
    rw [localRun,run]
    simp only [eq]

end LocalMarket

def output (J K : ℕ) (L : Label I) :=
  let n := Fintype.card I
  let D := levels n
  let T := plan n (J+K) K
  (localRun (@Binary.decode (J+K) K) (J+K) (2*K) D L T D (fun _ => 0) 0).price

theorem extremal (J K : ℕ) (L : Label I) : Meets (Sparse J K) L (output J K L) := by
  let n := Fintype.card I
  let m := J+K
  let D := levels n
  let T := plan n m K
  let d := @Binary.decode m K
  let H : History I := fun _ => 0
  have ht (j : ℕ) : 1000000 ≤ (T j:ℝ) := by exact_mod_cast plan_min n m K j
  have hr : 65536*log (1 + Fintype.card (Expert I (Binary.Code m K) (D+1))) < T (D-1) := by
    have hl := Program.log_bound (Program.expert_bound I m K (D+1))
    unfold T D
    rw [plan_root]
    unfold rounds
    push_cast at *
    unfold D at hl
    linarith only [hl]
  change Meets _ _ (localRun d m (2*K) D L T D H 0).price
  have hh : Program.Ready m (2*K) (D+1) D H := fun _ _ _ _ => Sparse.zero _ _
  rw [local_eq (@Binary.short m K) L T le_rfl hh 0]
  intro S h f hf hc i hi
  letI : Nonempty S := ⟨⟨i,hi⟩⟩
  choose c eq using fun j : S => Binary.cover (f j) (hf j j.property)
  let a := fun j : S => (j.val,c j)
  have hg (p : I → ℝ) (j : S) : (claim d h a).gap p j = diff h (f j) (p j) := by
    simp only [Claim.gap,claim,a,d,eq]
  have hv : Valid L (claim d h a) := by
    intro p k hk hmax
    rw [hg] at hk
    apply hc p k k.property hk
    intro j hj
    have e := hmax ⟨j,hj⟩
    rwa [hg,hg] at e
  have hd : 10 * log (Fintype.card S) < D * log 2 := by
    have hs := (Fintype.card_subtype_le (fun j => j ∈ S)).trans_lt (lt_width n)
    have ht : (Fintype.card S:ℝ) < 2^width n := by exact_mod_cast hs
    have hl := log_lt_log (by positivity) ht
    rw [log_pow] at hl
    unfold D levels
    push_cast
    linarith only [hl,log_pos (by norm_num : (1:ℝ)<2)]
  have hfirst := solves (witness (quote_clears (D:=D+1) d) hv) (wire D)
    (linked (D:=D) hv) (bids_discrete (D+1) d L)
    (Nat.succ_pos _) hd ht hr H ⟨none,rfl,rfl⟩ ⟨i,hi⟩
  rwa [hg] at hfirst

end PriceGames.Live
