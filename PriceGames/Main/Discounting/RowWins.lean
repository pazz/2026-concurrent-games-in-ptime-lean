import PriceGames.Main.Discounting.Transport
import Mathlib.Data.Fintype.Sum

/-! A matrix cannot have a strictly winning row combination at one small
discount and a strictly winning column combination at another. -/
noncomputable section
namespace PriceGames.Patience
open Finset
open Discount (bits)
variable {A B : Type*} [Fintype A] [Fintype B] {U : A → B → ℝ}

def RowWins (U : A → B → ℝ) :=
  ∃ x : A → ℝ, (∀ i, 0 ≤ x i) ∧ ∀ j, 0 < ∑ i, x i * U i j

def ColWins (U : A → B → ℝ) :=
  ∃ y : B → ℝ, (∀ j, 0 ≤ y j) ∧ ∀ i, (∑ j, y j * U i j) < 0

theorem conflict [Nonempty B] (h : RowWins U) (g : ColWins U) : False := by
  obtain ⟨x,hx,hr⟩ := h
  obtain ⟨y,hy,hc⟩ := g
  have ex : ∃ i, 0 < x i := by
    by_contra! hn
    have hz (i : A) := le_antisymm (hn i) (hx i)
    have h0 := hr (Classical.arbitrary B)
    simp [hz] at h0
  obtain ⟨i,hi⟩ := ex
  have h1 : (∑ a, x a * ∑ j, y j * U a j) < 0 :=
    sum_neg' (fun a _ => mul_nonpos_of_nonneg_of_nonpos (hx a) (hc a).le)
      ⟨i,mem_univ _,mul_neg_of_pos_of_neg hi (hc i)⟩
  simp only [mul_sum] at h1
  rw [sum_comm] at h1
  apply (not_lt.mpr _ h1)
  apply sum_nonneg
  intro j _
  simpa only [mul_sum,mul_left_comm (y j)] using mul_nonneg (hy j) (hr j).le

variable [DecidableEq A]

def coeff (U : A → B → ℝ) : A ⊕ B → A → ℝ
  | .inl i,j => if j = i then 1 else 0
  | .inr l,j => U j l

def rhs : A ⊕ B → ℝ
  | .inl _ => 0
  | .inr _ => 1

omit [Fintype B] in
theorem coord (U : A → B → ℝ) (i : A) (x : A → ℝ) :
    dot (coeff U (.inl i)) x = x i := by simp [dot,coeff,ite_mul]

omit [Fintype B] in
theorem col (U : A → B → ℝ) (j : B) (x : A → ℝ) :
    dot (coeff U (.inr j)) x = ∑ i, x i * U i j :=
  sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype B] in
theorem pointed (U : A → B → ℝ) : TrivialKernel (coeff U) := by
  intro d hd
  funext i
  exact (coord _ _ _).symm.trans (hd (.inl i))

theorem row_iff [Nonempty B] : RowWins U ↔ ∃ x, Feasible (coeff U) rhs x := by
  constructor
  · rintro ⟨x,hx,hr⟩
    obtain ⟨l,_,hl⟩ := exists_min_image univ (fun j => ∑ i, x i*U i j) univ_nonempty
    let r := ∑ i, x i * U i l
    have hpos : 0 < r := hr l
    refine ⟨fun i => (r⁻¹)*x i,?_⟩
    rintro (i|j)
    · rw [coord]
      exact mul_nonneg (inv_pos.mpr hpos).le (hx _)
    · rw [col,rhs]
      simp only [mul_assoc,← mul_sum]
      exact (one_le_inv_mul₀ hpos).mpr (hl j (mem_univ _))
  · rintro ⟨x,hx⟩
    refine ⟨x,fun i => (hx (.inl i)).trans_eq (coord _ _ _),fun j => ?_⟩
    exact zero_lt_one.trans_le ((hx (.inr j)).trans_eq (col _ _ _))

def cutoff (r q m : ℕ) := constraints r (r+q) m + 1

theorem no_cross [Nonempty B] {m : ℕ} {W : ℝ → A → B → ℝ}
    (ha : ∀ i j, Bounded m (fun z => W z i j)) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≤ bits (cutoff (Fintype.card A) (Fintype.card B) m))
    (hy' : y ≤ bits (cutoff (Fintype.card A) (Fintype.card B) m))
    (h : RowWins (W x)) (g : ColWins (W y)) : False := by
  have hw (k : A ⊕ B) (i : A) : Bounded m (fun z => coeff (W z) k i) := by
    cases k with
    | inl j =>
      by_cases he : i = j
      · simp only [coeff,he,if_true]; exact Bounded.one _
      · simp only [coeff,he,if_false]; exact Bounded.zero _
    | inr j => exact ha i j
  have hb (k : A ⊕ B) : Bounded m (fun _ => rhs k) := by
    cases k
    · exact Bounded.zero _
    · exact Bounded.one _
  apply conflict _ g
  rw [row_iff]
  exact transport (A:=fun z => coeff (W z)) (b:=fun _ => rhs) hw hb hx hy
    (by simpa only [Fintype.card_sum] using hx')
    (by simpa only [Fintype.card_sum] using hy')
    (pointed _) (row_iff.mp h)

end PriceGames.Patience
