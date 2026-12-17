import PriceGames.Main.GapRounding.RoundedCurve
import PriceGames.Main.Labels

/-!
Section 4. A supporting line proves the same expectation bound as Jensen's
inequality. Its slope is fixed before either action is chosen. Only the
values at knots need sparse codes, and only after the second rounding.
-/
noncomputable section
namespace PriceGames.Rises
open Finset Certificates

variable {N k H : ℕ} {δ g lam : ℝ}
variable {I : Type*} [Fintype I]

structure Grid (N k H : ℕ) (δ g lam : ℝ) : Prop extends Precision N k δ where
  positive : 0 < g
  dyadic : g * 2^H = 1
  stop : 0 < lam ∧ lam ≤ 1
  cost : N*g ≤ lam*δ/4
  offset : Sparse (H+k) 1 (2*δ/g)

namespace Curve
variable (C : Curve N k δ)

/-- Finite Jensen inequality. No sorting of the probabilities is needed. -/
theorem jensen (P : Mix I) (w : I → ℝ) : C.Y (P.avg w) ≤ P.avg (fun i => C.Y (w i)) := by
  obtain ⟨m,_,_,hm⟩ := C.supporting (P.avg w)
  have h := P.mono (fun i => hm (w i))
  rw [Mix.add,Mix.const,Mix.scale,Mix.sub_const,sub_self,mul_zero,add_zero] at h
  exact h

/-- Before clipping to the grid a stop contributes at least lam * δ. -/
theorem stop_margin (w : I → ℝ) (i : I) (hl : 0 < lam ∧ lam ≤ 1) :
    ∃ m : ℝ, 1 ≤ m ∧ ∀ (P : Mix I) (r : ℝ), 0 ≤ r ∧ r ≤ 1 →
      m * residual P r lam w i + lam*δ ≤ residual P r lam (fun j => C.Y (w j)) i := by
  obtain ⟨m,hm,_,hs⟩ := C.supporting (w i)
  refine ⟨m,hm,fun P r hr => ?_⟩
  have e := P.mono (fun j => hs (w j))
  rw [Mix.add,Mix.const,Mix.scale,Mix.sub_const] at e
  have f := (hs r).trans (C.bounds hr).2
  unfold residual
  linarith only [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hl.2),mul_le_mul_of_nonneg_left f hl.1.le]

def price (g : ℝ) (j : ℕ) := -2*δ + ∑ i ∈ range j, snap g (C.rise i)

theorem price_loss (hg : 0 < g) {j : ℕ} (hj : j ≤ C.q) :
    C.Y (C.x j) - N*g ≤ C.price g j ∧ C.price g j ≤ C.Y (C.x j) := by
  have h (i : ℕ) : 0 ≤ C.rise i - snap g (C.rise i) ∧ C.rise i - snap g (C.rise i) < g :=
    snap_loss hg (mul_nonneg (Nat.cast_nonneg _) (step_pos _ _).le)
  have lb := sum_nonneg (s:=range j) fun i _ => (h i).1
  have ub := sum_le_sum (s:=range j) fun i _ => (h i).2.le
  rw [sum_sub_distrib] at lb
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at ub
  have hn : (j:ℝ) ≤ N := by exact_mod_cast hj.trans C.count
  rw [C.at_knot hj,price]
  constructor <;> linarith only [lb,ub,mul_le_mul_of_nonneg_right hn hg.le]

theorem price_code (p : Grid N k H δ g lam) {j : ℕ} (hj : j ≤ C.q) :
    Sparse (H+k) (j*k+1) (C.price g j/g) := by
  induction j with
  | zero =>
    rw [price,sum_range_zero,add_zero,neg_mul,neg_div,Nat.zero_mul]
    exact p.offset.neg
  | succ j ih =>
    have hl := C.length (j:=j) hj
    have hh := (p.range (j:=j) (lt_of_lt_of_le hj C.count)).2
    have ht : target N j δ (C.gap j) ≤ 2 := by
      unfold target
      have he : 1 + ((j:ℝ)+1)*δ/N ≤ 2 := by linarith [p.small]
      exact (mul_le_mul_of_nonneg_right he hl.1.le).trans (by linarith only [hl.2])
    have hs := snap_sparse p.positive p.dyadic p.two (target_pos p.pos hl.1 N j) ht
    have refresh : C.price g (j+1) = C.price g j + snap g (C.rise j) := by
      rw [price,price,sum_range_succ,add_assoc]
    rw [refresh,add_div,Nat.succ_mul,show j*k+k+1 = j*k+1+k by omega]
    exact (ih (by omega)).add hs

end Curve

/-- One sparse lower certificate, good against every row and column.
For the upper certificate apply this to 1-w and use the reflected reward. -/
theorem Grid.certificate (p : Grid N k H δ g lam) (hn : Fintype.card I + 1 ≤ N)
    {w : I → ℝ} (hw : UnitVec w) :
    ∃ l : I → ℝ, (∀ i, Sparse (H+k) (N*k+1) (l i/g)) ∧
      (∀ i, w i - 3*δ ≤ l i ∧ l i ≤ w i - δ) ∧
      ∀ i, ∃ m : ℝ, 1 ≤ m ∧ ∀ (P : Mix I) (r : ℝ), 0 ≤ r ∧ r ≤ 1 →
        m * residual P r lam w i + 3*lam*δ/4 ≤ residual P r lam l i := by
  obtain ⟨C,hC⟩ := Curve.exists_for p.toPrecision hn w hw
  choose j hj he using hC
  let l := fun i => C.price g (j i)
  have hl (i : I) : C.Y (w i) - N*g ≤ l i ∧ l i ≤ C.Y (w i) := by
    simpa only [he] using C.price_loss p.positive (hj i)
  refine ⟨l,fun i => (C.price_code p (hj i)).extend
    (Nat.add_le_add_right (Nat.mul_le_mul_right k ((hj i).trans C.count)) 1),?_,?_⟩
  · intro i
    have loss : (N:ℝ)*g ≤ δ := by
      linarith only [p.cost,mul_le_mul_of_nonneg_right p.stop.2 p.pos.le,p.pos]
    constructor <;> linarith only [(C.bounds (hw i)).1,(C.bounds (hw i)).2,(hl i).1,(hl i).2,loss]
  · intro i
    obtain ⟨m,hm,hs⟩ := C.stop_margin w i p.stop
    refine ⟨m,hm,fun P r hr => ?_⟩
    have e := P.mono (fun j => (hl j).1)
    rw [Mix.sub_const] at e
    have h := hs P r hr
    unfold residual at *
    have pos := p.positive
    have stop := p.stop.1
    linarith only [h,(hl i).2,p.cost,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr p.stop.2),
      show 0 ≤ lam*(N:ℝ)*g by positivity]

end PriceGames.Rises
