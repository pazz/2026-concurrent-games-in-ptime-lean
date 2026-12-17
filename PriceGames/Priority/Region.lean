import PriceGames.Priority.Ordered
import PriceGames.MeanPayoff.Discount.Precision
import PriceGames.Markets.Resolve

/-!
# The region of stopping probabilities in Appendix C.3

A bound on the diameter of the stopping values in the region also
bounds their distance to the nearest-fixed-point recursion. The proof
takes limits from the first state to the last, keeping the inequalities
on the remaining variables. The second part checks the exponents used
for the absorbing copies in Appendix C.4.
-/
noncomputable section
namespace PriceGames.Priority
open Filter Function Topology Ordered Discount

variable {n m T k : ℕ} {lam : Fin n → ℝ}

/-- After k ordered limits, only the inequalities on indices k,...,n-1
remain. The final index has upper bound 2^(-T). -/
def Region (m T k : ℕ) (lam : Fin n → ℝ) : Prop :=
  ∀ i : Fin n, k ≤ i.val → (0 < lam i ∧ lam i ≤ 1) ∧
    (i.val+1 = n → lam i ≤ bits T) ∧
    ∀ j : Fin n, j.val = i.val+1 → lam i ≤ lam j ^ (m+1)

theorem Region.insert (hk : k < n) (ha : Region m T (k+1) lam) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), Region m T k (update lam ⟨k,hk⟩ ε) := by
  let i : Fin n := ⟨k,hk⟩
  let cap := if h : k+1 < n then lam ⟨k+1,h⟩ ^ (m+1) else bits T
  have pos : 0 < cap := by
    unfold cap
    split
    · next h => exact pow_pos (ha ⟨k+1,h⟩ le_rfl).1.1 _
    · exact bits_pos T
  filter_upwards [Ioo_mem_nhdsGT (lt_min (show (0:ℝ) < 1 by norm_num) pos)] with ε he
  have ne (j : Fin n) (hj : k < j.val) : j ≠ i := by
    intro h
    rw [h] at hj
    exact lt_irrefl k hj
  intro l hl
  rcases hl.eq_or_lt with h|h
  · have e : l = i := Fin.ext h.symm
    subst l
    change (0 < update lam i ε i ∧ update lam i ε i ≤ 1) ∧ _
    simp only [i, update_self]
    refine ⟨⟨he.1, (lt_min_iff.mp he.2).1.le⟩, ?_, ?_⟩
    · intro hn
      have h1 : ¬ k+1 < n := by omega
      simpa [cap, h1] using (lt_min_iff.mp he.2).2.le
    · intro j hj
      have h1 : k+1 < n := hj ▸ j.isLt
      have h2 : j = (⟨k+1,h1⟩ : Fin n) := Fin.ext hj
      rw [update_of_ne (ne j (by omega)), h2]
      simpa [cap, h1] using (lt_min_iff.mp he.2).2.le
  · rw [update_of_ne (ne l h)]
    obtain ⟨hb,ht,hs⟩ := ha l h
    refine ⟨hb,ht,fun j hj => ?_⟩
    rw [update_of_ne (ne j (by omega))]
    exact hs j hj

/-- Passing from a uniform bound on stopping values to the last ordered
limit uses exactly the order of quantifiers of Lemma C.1. -/
theorem through_limits {F : (Fin n → ℝ) → Fin n → ℝ} {r u : Fin n → ℝ} {d : ℝ}
    (H : Hyp F r) (h : ∀ x, Region m T 0 x → ∀ j, |W F r 0 x j - u j| ≤ d) :
    ∀ j, |V F r n 0 j - u j| ≤ d := by
  have go (l : ℕ) (hl : l ≤ n) (x : Fin n → ℝ) (hx : Region m T l x) (j : Fin n) :
      |W F r l x j - u j| ≤ d := by
    induction l generalizing x with
    | zero => exact h x hx j
    | succ k ih =>
      have tend := Ordered.step H (show k < n from hl)
        (lam:=x) (fun i hi => (hx i hi).1)
      have conv := ((tendsto_pi_nhds.mp tend j).sub (tendsto_const_nhds (x:=u j))).abs
      apply le_of_tendsto conv
      filter_upwards [hx.insert (show k < n from hl)] with ε hε
      exact ih (by omega) _ hε
  intro j
  rw [← W_last H (0 : Fin n → ℝ)]
  exact go n le_rfl 0 (fun i hi => (not_le.mpr i.isLt hi).elim) j

/-- The exponent of variable i (from 1 to n) has depth n-i. The
uniform discount has depth n. -/
def exponent (m T : ℕ) : ℕ → ℕ
  | 0 => T+1
  | l+1 => (m+1) * exponent m T l + 1

theorem exponent_pos (m T l : ℕ) : 0 < exponent m T l := by
  cases l <;> rw [exponent] <;> omega

theorem exponent_mono (m T : ℕ) : Monotone (exponent m T) := by
  apply monotone_nat_of_le_succ
  intro l
  rw [exponent, add_mul, one_mul]
  omega

theorem exponent_bound (m T l : ℕ) :
    exponent m T l ≤ (T+1)*(m+2)^l := by
  induction l with
  | zero => simp [exponent]
  | succ l ih =>
    calc
      _ ≤ (m+2)*exponent m T l := by
        rw [exponent]
        have := exponent_pos m T l
        nlinarith
      _ ≤ (m+2)*((T+1)*(m+2)^l) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

theorem exponent_width (m T l : ℕ) :
    width (exponent m T l) ≤ width (T+1) + l*width (m+2) := by
  have bound : exponent m T l < 2 ^ (width (T+1) + l*width (m+2)) := by
    rw [pow_add, Nat.mul_comm l, pow_mul]
    exact (exponent_bound m T l).trans_lt
      (Nat.mul_lt_mul_of_lt_of_le (lt_width (T+1))
        (Nat.pow_le_pow_left (lt_width (m+2)).le l) (by positivity))
  exact Nat.succ_le_of_lt ((Nat.log2_lt (exponent_pos m T l).ne').mpr bound)

theorem bits_unit (b : ℕ) : bits b ≤ 1 := by
  simpa [bits] using bits_mono (Nat.zero_le b)

def jump (m T : ℕ) (i : Fin n) := bits (exponent m T (n-1-i.val))

def effective (m T : ℕ) (i : Fin n) :=
  bits (exponent m T n) + (1 - bits (exponent m T n)) * jump m T i

theorem effective_bounds (m T : ℕ) (i : Fin n) :
    jump m T i ≤ effective m T i ∧ effective m T i ≤ 2 * jump m T i := by
  have hs : bits (exponent m T n) ≤ jump m T i :=
    bits_mono (exponent_mono m T (by omega))
  have hu : jump m T i ≤ 1 := bits_unit _
  have hl : 0 < jump m T i := bits_pos _
  have hp := bits_pos (exponent m T n)
  unfold effective
  constructor <;> nlinarith

theorem schedule (m T : ℕ) :
    Region m T 0 (effective m T : Fin n → ℝ) := by
  intro i _
  have hlo := (effective_bounds m T i).1
  have hhi := (effective_bounds m T i).2
  have hu : jump m T i ≤ 1 := bits_unit _
  have hs := bits_unit (exponent m T n)
  refine ⟨⟨lt_of_lt_of_le (bits_pos _) hlo,?_⟩,?_,?_⟩
  · unfold effective
    nlinarith
  · intro hi
    apply hhi.trans
    unfold jump
    rw [show n-1-i.val = 0 by omega, exponent]
    unfold bits
    rw [pow_succ]
    exact le_of_eq (by ring)
  · intro j hj
    have rel : 2 * jump m T i = jump m T j ^ (m+1) := by
      unfold jump
      rw [show n-1-i.val = (n-1-j.val)+1 by omega, exponent]
      unfold bits
      rw [pow_succ, Nat.mul_comm (m+1), pow_mul, div_pow, one_pow]
      ring
    exact hhi.trans (rel.le.trans (pow_le_pow_left₀ (bits_pos _).le
      (effective_bounds m T j).1 _))

end PriceGames.Priority
