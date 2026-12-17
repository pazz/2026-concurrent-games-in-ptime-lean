import PriceGames.Counting.Machine
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Fin

/-!
Signed linear inequalities over a fixed number of binary masks.
Only non-strict comparisons are needed. An ordinary floor carry decides
the sign; no remainder register or numerical separation bound is needed.
-/
namespace PriceGames.Count
open Finset
variable {L F : Type*} {K H n : ℕ}

abbrev Band (H : ℕ) := ↥(Icc (-(H:ℤ)) (H:ℤ))
abbrev State (L F : Type*) (K H : ℕ) := (L → Fin (K+1)) × (F → Band H)
abbrev Bits (L : Type*) := L → Bool
abbrev Word (L : Type*) (n : ℕ) := Fin n → Bits L
abbrev Tape (F : Type*) (n : ℕ) := Fin n → F → ℤ
abbrev Score (L F : Type*) := Bits L → F → ℤ

theorem states (L F : Type*) [Fintype L] [Fintype F] [DecidableEq L] [DecidableEq F]
    (K H : ℕ) :
    Fintype.card (State L F K H) =
      (K+1)^Fintype.card L * (2*H+1)^Fintype.card F := by
  have he : Fintype.card (Band H) = 2*H+1 := by
    unfold Band
    rw [Fintype.card_coe,Int.card_Icc]
    omega
  unfold State
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fun,he,Fintype.card_fin]

def zeroBand (H : ℕ) : Band H := ⟨0,mem_Icc.mpr (by omega)⟩

def start (L F : Type*) (K H : ℕ) : State L F K H :=
  (fun _ => ⟨0,Nat.succ_pos _⟩,fun _ => zeroBand H)

def carry (b : Band H) (z : ℤ) : Band H :=
  let v := (b.val + z) / 2
  if h : v ∈ Icc (-(H:ℤ)) (H:ℤ) then ⟨v,h⟩ else zeroBand H

theorem carry_ok (b : Band H) {z : ℤ} (hz : |z| ≤ (H:ℤ)) :
    (carry b z).val = (b.val + z) / 2 := by
  have hb := mem_Icc.mp b.property
  have h := abs_le.mp hz
  have he : (b.val+z)/2 ∈ Icc (-(H:ℤ)) (H:ℤ) := mem_Icc.mpr (by omega)
  simp [carry,he]

def usage (w : Word L n) (l : L) := ∑ i, (w i l).toNat

def Fits (q : State L F K H) (w : Word L n) :=
  ∀ l, (q.1 l).val + usage w l ≤ K

def Advance (q : State L F K H) (x : Bits L) :=
  ∀ l, (q.1 l).val + (x l).toNat ≤ K

def move (a : Score L F) (c : F → ℤ) (q : State L F K H) (x : Bits L)
    (h : Advance q x) : State L F K H :=
  (fun l => ⟨(q.1 l).val + (x l).toNat,Nat.lt_succ_of_le (h l)⟩,
   fun f => carry (q.2 f) (c f + a x f))

variable [Fintype L]

instance (q : State L F K H) (x : Bits L) : Decidable (Advance q x) := by
  unfold Advance
  infer_instance

def reader (K H : ℕ) (a : Score L F) : Machine (State L F K H) (F → ℤ) (Bits L) :=
  fun c q x => if h : Advance q x then some (move a c q x h) else none

omit [Fintype L] in
theorem usage_cons (w : Word L (n+1)) (l : L) :
    usage w l = (w 0 l).toNat + usage (fun i : Fin n => w i.succ) l :=
  Fin.sum_univ_succ _

theorem fits_iff (a : Score L F) (c : Tape F n) (q : State L F K H) (w : Word L n) :
    Fits q w ↔ ∃ u, follow (reader K H a) c q w = some u := by
  induction n generalizing q with
  | zero =>
    simp only [follow,Option.some.injEq,exists_eq',iff_true]
    exact fun l => by simpa [usage] using Nat.le_of_lt_succ (q.1 l).isLt
  | succ n ih =>
    rw [follow,reader]
    split
    · simp only [Option.bind,← ih]
      unfold Fits
      simp only [usage_cons,move,Nat.add_assoc]
    · rename_i h
      simp only [Option.bind,reduceCtorEq,exists_false,iff_false]
      exact fun h' => h fun l => by have := h' l; rw [usage_cons] at this; omega

def score (a : Score L F) (c : Tape F n) (w : Word L n) (f : F) : ℤ :=
  ∑ i, (2:ℤ)^i.val * (c i f + a (w i) f)

omit [Fintype L] in
theorem score_cons (a : Score L F) (c : Tape F (n+1)) (w : Word L (n+1)) (f : F) :
    score a c w f = c 0 f + a (w 0) f +
      2 * score a (fun i : Fin n => c i.succ) (fun i => w i.succ) f := by
  unfold score
  rw [Fin.sum_univ_succ,mul_sum]
  simp only [Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem carry_sign (a : Score L F) (c : Tape F n) (q u : State L F K H)
    (ok : ∀ i x f, |c i f + a x f| ≤ (H:ℤ)) (w : Word L n)
    (h : follow (reader K H a) c q w = some u) (f : F) (top : ℤ) :
    0 ≤ (u.2 f).val + top ↔
    0 ≤ (q.2 f).val + score a c w f + 2^n * top := by
  induction n generalizing q with
  | zero =>
    simp only [follow,Option.some.injEq] at h
    subst u
    simp [score]
  | succ n ih =>
    rw [follow,reader] at h
    split at h
    · rename_i ha
      let v := move a (c 0) q (w 0) ha
      have ht := ih (fun i => c i.succ) v (fun i => ok i.succ) (fun i => w i.succ) h
      rw [ht,score_cons,pow_succ]
      simp only [v,move,carry_ok _ (ok _ _ _)]
      rw [show (2:ℤ)^n * 2 * top = 2*(2^n * top) by ring]
      omega
    · contradiction

end PriceGames.Count
