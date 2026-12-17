import PriceGames.Prices.Recursion.LiveBound
import PriceGames.Counting.SparseWords.Sums

/-!
# Integer queries in the sparse search

The interface in Section 2 uses integer queries. The recursive proof works
over the reals. Flooring a real query rounds all deficits in one direction,
preserving a nonnegative maximum, including every tie. We also verify that
the recursion uses only sparse integer vectors on its actual calls.
-/
noncomputable section
namespace PriceGames.Live
open Learn Learn.Claim Bids Price
open Scores (weights power_pos)

namespace IntegerSearch
variable {I : Type*}

abbrev Oracle (I : Type*) := (I → ℤ) → I → Bool

def lift (L : Oracle I) : Label I := fun x => L (fun i => ⌊x i⌋)

def gap (h : Bool) (b p : ℤ) := if h then b-p else p-b

def Consistent (S : Finset I) (h : Bool) (b : I → ℤ) (L : Oracle I) : Prop :=
  ∀ p i, i ∈ S → 0 ≤ gap h (b i) (p i) →
    (∀ j ∈ S, gap h (b j) (p j) ≤ gap h (b i) (p i)) → L p i = h

/-- For the lower orientation take ceilings, for the upper one take floors. -/
private def roundGap (h : Bool) (x : ℝ) : ℤ := if h then ⌈x⌉ else ⌊x⌋

private theorem round_mono (h : Bool) : Monotone (roundGap h) := by
  cases h
  · exact fun _ _ e => Int.floor_le_floor e
  · exact fun _ _ e => Int.ceil_le_ceil e

private theorem round_eq (h : Bool) (b : ℤ) (p : ℝ) :
    roundGap h (diff h b p) = gap h b ⌊p⌋ := by
  cases h <;> simp [roundGap, diff, gap, Int.floor_sub_intCast]
  rw [← neg_sub, Int.ceil_neg, Int.floor_sub_intCast, neg_sub]

theorem lift_consistent {S : Finset I} {h : Bool} {b : I → ℤ} {L : Oracle I}
    (hc : Consistent S h b L) :
    Price.Consistent S h (fun i => (b i : ℝ)) (lift L) := by
  intro p i hi h0 hm
  apply hc (fun j => ⌊p j⌋) i hi
  · rw [← round_eq]
    have hz : roundGap h 0 = 0 := by cases h <;> simp [roundGap]
    exact hz ▸ round_mono h h0
  · intro j hj
    rw [← round_eq, ← round_eq]
    exact round_mono h (hm j hj)

private theorem floor_meets (h : Bool) (b : ℤ) (x : ℝ)
    (hx : diff h b x ≤ 0) : gap h b ⌊x⌋ ≤ 0 := by
  have hz : roundGap h 0 = 0 := by cases h <;> simp [roundGap]
  rw [← round_eq, ← hz]
  exact round_mono h hx

private theorem sparse_vote {J K n : ℕ} (p : Fin n → I → ℝ)
    (hs : ∀ j i, Sparse J K (p j i)) (i : I) : Sparse J K (vote p i) := by
  by_cases h : 0 < n
  · obtain ⟨j,hj⟩ := (median_spec h (fun r => p r i)).1
    unfold vote
    rw [← hj]
    exact hs j i
  · obtain rfl : n = 0 := by omega
    exact Sparse.zero J K

variable [Fintype I] [LinearOrder I]

/-- A call returns a sparse vector and depends on its oracle only at such
vectors. The equality includes the scores reported to the parent. -/
private theorem invariant {A : Type*} [Fintype A] [Nonempty A] {J K D n : ℕ}
    {H : History I} {d : A → ℝ} (hd : ∀ c, Sparse J K (d c)) {L L' : Label I}
    (agree : ∀ x, (∀ i, Sparse J (Program.budget (Fintype.card I) K (D+1) 0) (x i)) →
      L x = L' x) (T : ℕ → ℕ) (hn : n ≤ D) (hh : Program.Ready J K (D+1) n H)
    (s : Wallet (Expert I A (D+1))) :
    localRun d J K D L T n H s = localRun d J K D L' T n H s ∧
    ∀ i, Sparse J (Program.budget (Fintype.card I) K (D+1) 0)
      ((localRun d J K D L T n H s).price i) := by
  induction n generalizing H s with
  | zero =>
    refine ⟨rfl, ?_⟩
    rw [localRun]
    exact sparse_vote (fun j : Fin D => H j.val) (fun j => hh j.val (Nat.zero_le _)
      (Nat.lt_succ_of_lt j.isLt))
  | succ n ih =>
    let step (lab : Label I) : Step I (Expert I A (D+1)) := fun v =>
      let p := Program.propose d J K n H (weights v)
      let sub := localRun d J K D lab T n (put H n p) ((wire D n).copy v)
      let g := Bids.pay d lab (n+1) H p sub.price
      ⟨sub.price,fun e => v e + g e + (wire D n).merge sub.funds e⟩
    have ready (v : Wallet (Expert I A (D+1))) :=
      (Program.proposal (w:=weights v) hd (by omega) hh (fun _ => power_pos _)).2
    constructor
    · have he : step L = step L' := by
        funext v
        obtain ⟨eq,hs⟩ := ih (by omega) (ready v) ((wire D n).copy v)
        have same := agree _ hs
        have dir (p x : I → ℝ) (h : L x = L' x) :
            Bids.direction L p x = Bids.direction L' p x := by
          funext i
          unfold Bids.direction
          rw [h]
        simp only [step, ← eq, Bids.pay, dir _ _ same]
      let finish (f : Step I (Expert I A (D+1))) : Result I (Expert I A (D+1)) :=
        let r := repeatStep f s (T n)
        ⟨r.price,Scores.report s r.funds (T n)⟩
      rw [localRun,localRun]
      exact congrArg finish he
    · rw [localRun]
      apply sparse_vote (responses (step L) s (T n))
      intro j
      let v := trajectory (step L) s j.val
      exact (ih (by omega) (ready v) ((wire D n).copy v)).2

/-- A uniform bound on the number of terms in a query or in the answer. -/
def terms (n K : ℕ) := Program.budget n (2*K) (levels n + 1) 0

theorem terms_eq (n K : ℕ) : terms n K = 4*K*n*(levels n + 1) := by
  unfold terms Program.budget
  rw [Nat.sub_zero]
  ring

theorem support (J K : ℕ) {L L' : Label I}
    (agree : ∀ x, (∀ i, Sparse (J+K) (terms (Fintype.card I) K) (x i)) → L x = L' x) :
    output J K L = output J K L' ∧
    ∀ i, Sparse (J+K) (terms (Fintype.card I) K) (output J K L i) := by
  let n := Fintype.card I
  let D := levels n
  let T := plan n (J+K) K
  have hh : Program.Ready (J+K) (2*K) (D+1) D (fun _ => (0 : I → ℝ)) :=
    fun _ _ _ _ => Sparse.zero _ _
  obtain ⟨eq,hs⟩ := invariant (@Binary.short (J+K) K) (D:=D) agree T le_rfl hh 0
  exact ⟨congrArg Result.price eq,hs⟩

def search (J K : ℕ) (L : Oracle I) (i : I) : ℤ := ⌊output J K (lift L) i⌋

/-- The lift and the final floor change no answers for the game oracles. -/
theorem restrict (J K : ℕ) (L : Label I) (i : I) :
    (search J K (fun p j => L (fun k => (p k : ℝ)) j) i : ℝ) = output J K L i := by
  let R : Oracle I := fun p j => L (fun k => (p k : ℝ)) j
  have same (x : I → ℝ) (hx : ∀ k, Sparse (J+K) (terms (Fintype.card I) K) (x k)) :
      L x = lift R x := by
    have e : (fun k => (⌊x k⌋ : ℝ)) = x := by
      funext k
      obtain ⟨z,hz⟩ := (hx k).integer
      simp only [hz, Int.floor_intCast]
    change L x = L (fun k => (⌊x k⌋ : ℝ))
    rw [e]
  obtain ⟨eq,hs⟩ := support J K same
  obtain ⟨z,hz⟩ := (hs i).integer
  change (⌊output J K (lift R) i⌋ : ℝ) = output J K L i
  rw [← eq, hz, Int.floor_intCast]

/-- Theorem 2.5 for the integer oracle and integer answer of the paper. -/
theorem extremal (J K : ℕ) (L : Oracle I) (S : Finset I) (h : Bool) (b : I → ℤ)
    (hb : ∀ i ∈ S, Sparse J K (b i : ℝ)) (hc : Consistent S h b L) :
    ∀ i ∈ S, gap h (b i) (search J K L i) ≤ 0 := by
  intro i hi
  exact floor_meets h (b i) _ (Live.extremal J K (lift L) S h
    (fun j => (b j : ℝ)) hb (lift_consistent hc) i hi)

end IntegerSearch
end PriceGames.Live
