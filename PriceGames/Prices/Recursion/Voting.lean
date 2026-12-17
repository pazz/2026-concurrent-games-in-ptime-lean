import PriceGames.Prices.Recursion.Boost
import PriceGames.Prices.Spec

/-! Coordinate medians and the logarithmic depth bound, including ties. -/

noncomputable section
open Finset Real
open scoped Classical
namespace PriceGames.Learn
open Price

variable {I U : Type*}

def Median {n : ℕ} (f : Fin n → ℝ) (x : ℝ) : Prop :=
  (∃ i, f i = x) ∧
  (n:ℝ)/2 ≤ ∑ i, mark (f i ≤ x) ∧
  (n:ℝ)/2 ≤ ∑ i, mark (x ≤ f i)

theorem has_median {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : ∃ x, Median f x := by
  let P := fun i : Fin n => (n:ℝ)/2 ≤ ∑ j, mark (f j ≤ f i)
  have ne : (univ.filter P).Nonempty := by
    obtain ⟨i,_,h⟩ := exists_max_image univ f ⟨⟨0,hn⟩,mem_univ _⟩
    have e : ∑ j, mark (f j ≤ f i) = (n:ℝ) := by
      simp [mark_true (h _ (mem_univ _))]
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,by unfold P; rw [e]; linarith⟩⟩
  obtain ⟨i,hi,hl⟩ := exists_min_image _ f ne
  refine ⟨f i, ⟨i,rfl⟩,(mem_filter.mp hi).2, ?_⟩
  let S := univ.filter (fun j => f j < f i)
  have b : ∑ j, mark (f j < f i) ≤ (n:ℝ)/2 := by
    by_cases hS : S.Nonempty
    · obtain ⟨k,hk,hmax⟩ := exists_max_image _ f hS
      have hk' : ¬ P k := fun hp =>
        (not_le.mpr (mem_filter.mp hk).2) (hl k (mem_filter.mpr ⟨mem_univ k,hp⟩))
      apply le_trans _ (not_le.mp hk').le
      exact sum_le_sum fun j _ => mark_mono (fun hj => hmax _ (mem_filter.mpr ⟨mem_univ j,hj⟩))
    · have he (j : Fin n) : mark (f j < f i) = 0 :=
        mark_false fun h => hS ⟨j,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      simp [he]
      positivity
  have e : (∑ j, mark (f j < f i)) + (∑ j, mark (f i ≤ f j)) = (n:ℝ) := by
    rw [← sum_add_distrib]
    have eq (j : Fin n) : mark (f j < f i) + mark (f i ≤ f j) = 1 := by
      rcases lt_or_ge (f j) (f i) with h|h
      · rw [mark_true h,mark_false (not_le.mpr h),add_zero]
      · rw [mark_false (not_lt.mpr h),mark_true h,zero_add]
    simp [eq]
  linarith

/-- Duplicate the first entry to resolve an even median. A nonempty odd
list has a unique median. No extra query is made. -/
def repeatFirst {n : ℕ} (f : Fin n → ℝ) (h : 0 < n) (j : Fin (n+1)) :=
  f ⟨j.val-1, by omega⟩

private def pick {n : ℕ} (f : Fin n → ℝ) : ℝ :=
  if h : 0 < n then Classical.choose (has_median h f) else 0

private theorem pick_spec {n : ℕ} (h : 0 < n) (f : Fin n → ℝ) : Median f (pick f) := by
  rw [pick, dif_pos h]
  exact Classical.choose_spec (has_median h f)

def median {n : ℕ} (f : Fin n → ℝ) : ℝ :=
  if h : 0 < n ∧ n%2 = 0 then pick (repeatFirst f h.1) else pick f

theorem median_even {n : ℕ} (h : 0 < n ∧ n%2 = 0) (f : Fin n → ℝ) :
    median f = median (repeatFirst f h.1) := by
  rw [median, dif_pos h, median, dif_neg (by omega)]

private theorem remove_one {n : ℕ} (h : 0 < n ∧ n%2 = 0) (f : Fin n → ℝ)
    (p : ℝ → Prop) (hp : ((n+1 : ℕ) : ℝ)/2 ≤ ∑ i, mark (p (repeatFirst f h.1 i))) :
    (n:ℝ)/2 ≤ ∑ j, mark (p (f j)) := by
  rw [Fin.sum_univ_succ, Nat.cast_succ] at hp
  have eq (j : Fin n) : repeatFirst f h.1 j.succ = f j := by simp [repeatFirst]
  simp only [eq] at hp
  have hu := mark_le (p (repeatFirst f h.1 0))
  have he : (∑ j : Fin n, mark (p (f j))) = ((univ.filter (fun j => p (f j))).card:ℝ) := by
    rw [← sum_boole]; rfl
  rw [he] at hp ⊢
  let c := (univ.filter (fun j => p (f j))).card
  have hn : n+1 ≤ 2 + 2*c := by
    exact_mod_cast (show (n:ℝ)+1 ≤ 2 + 2*(c:ℝ) by unfold c; linarith)
  have hh : n ≤ 2*c := by omega
  exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr (by exact_mod_cast hh)

theorem median_spec {n : ℕ} (hn : 0 < n) (f : Fin n → ℝ) : Median f (median f) := by
  unfold median
  split
  · rename_i h
    obtain ⟨⟨j,hj⟩,lo,hi⟩ := pick_spec (Nat.succ_pos _) (repeatFirst f h.1)
    exact ⟨⟨⟨j.val-1, by omega⟩,hj⟩,remove_one h f (· ≤ _) lo,remove_one h f (_ ≤ ·) hi⟩
  · exact pick_spec hn f

def vote {n : ℕ} (f : Fin n → I → ℝ) (i : I) := median fun j => f j i

/-- The algorithm never sees U (the true selected slots). -/
structure Claim (U I : Type*) where
  coord : U → I
  bound : U → ℝ
  sign : Bool

namespace Claim

def gap (C : Claim U I) (p : I → ℝ) (i : U) := diff C.sign (C.bound i) (p (C.coord i))
def Fits (C : Claim U I) (p : I → ℝ) (t : ℝ) := ∀ i, C.gap p i ≤ t

theorem votes (C : Claim U I) {n : ℕ} (hn : 0 < n) (f : Fin n → I → ℝ)
    {t : ℝ} {i : U} (h : t < C.gap (vote f) i) :
    (n:ℝ)/2 ≤ ∑ j, mark (t < C.gap (f j) i) := by
  obtain ⟨_,lo,hi⟩ := median_spec hn (fun j => f j (C.coord i))
  unfold gap diff vote at *
  cases e : C.sign
  · simp only [e,Bool.false_eq_true,if_false] at h ⊢
    apply hi.trans
    exact sum_le_sum (fun j _ => mark_mono (fun hj => by linarith))
  · simp only [e,if_true] at h ⊢
    apply lo.trans
    exact sum_le_sum (fun j _ => mark_mono (fun hj => by linarith))

abbrev History (I : Type*) := ℕ → I → ℝ

def put (H : History I) (n : ℕ) (p : I → ℝ) (j : ℕ) := if j = n then p else H j

def hits (C : Claim U I) (D n : ℕ) (H : History I) (t : ℝ) (i : U) :=
  ∑ j : Fin D, mark (n ≤ j.val ∧ t < C.gap (H j.val) i)

theorem hits_step (C : Claim U I) {D n : ℕ} (hn : n < D)
    (H : History I) (p : I → ℝ) {t u : ℝ} (htu : t ≤ u) (i : U) :
    C.hits D n (put H n p) u i ≤
    C.hits D (n+1) H t i + mark (u < C.gap p i) := by
  let k : Fin D := ⟨n,hn⟩
  let v := mark (u < C.gap p i)
  have e : (∑ j : Fin D, if j = k then v else 0) = v := by simp
  unfold hits
  refine le_trans ?_ (le_of_eq (congrArg (fun z => (∑ j : Fin D,
    mark (n+1 ≤ j.val ∧ t < C.gap (H j.val) i)) + z) e))
  dsimp only
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases hj : j = k
  · subst j; simp [k,put,v,mark]
  · have he : j.val ≠ n := fun eq => hj (Fin.ext eq)
    rw [if_neg hj,add_zero,put,if_neg he]
    apply mark_mono
    rintro ⟨a,b⟩
    exact ⟨by omega, lt_of_le_of_lt htu b⟩

def uniform (U : Type*) [Fintype U] [Nonempty U] : Mix U :=
  ⟨fun _ => 1/(Fintype.card U:ℝ),fun _ => by positivity,by
    have hc : 0 < (Fintype.card U:ℝ) := by positivity
    simp [hc.ne']⟩

end Claim
end PriceGames.Learn
