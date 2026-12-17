import PriceGames.Main.GapRounding.RoundedReach

/-! Section 4. The relative-error bounds use the same curve and grid.
The supporting slope is chosen before the multiplier in a cell is known. -/
noncomputable section
namespace PriceGames.Rises
open Finset Certificates Ratios
open Discount (bits bits_pos)
variable {N k H : ℕ} {δ g lam c : ℝ} {I : Type*} [Fintype I]

/-- The extra precision in the uniform schedule gives the first bound in Equation (6). -/
theorem spacing (N a : ℕ) :
    64*(N:ℝ)*tiny (precision N a) < bits (a+3) := by
  have hn : (N:ℝ) < 2^width N := by exact_mod_cast lt_width N
  unfold tiny precision bits
  rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity),
    pow_add, pow_add, pow_add]
  linarith only [mul_lt_mul_of_pos_left hn (by positivity : 0 < (2:ℝ)^a)]

namespace Curve
variable (C : Curve N k δ)

def supportSlope {N : ℕ} {δ : ℝ} (j : ℕ) : ℝ := 1 + ((j:ℝ)+1/2)*δ/N

include C in
theorem supportMono : Monotone (supportSlope (N:=N) (δ:=δ)) := by
  intro i j hij
  have h := C.prec.pos
  unfold supportSlope
  gcongr

theorem perturbed (space : 64*(N:ℝ)*tiny k ≤ δ) {j : ℕ} (hj : j < C.q)
    (hc : 1-tiny k ≤ c ∧ c ≤ 1+tiny k) :
    supportSlope (N:=N) (δ:=δ) j * C.gap j ≤ c*C.rise j ∧
    c*C.rise j ≤ supportSlope (N:=N) (δ:=δ) (j+1) * C.gap j := by
  have hd := (C.length hj).1
  have ht := target_pos C.prec.pos hd N j
  have hn : 0 < (N:ℝ) := by exact_mod_cast C.prec.states
  have hb : 0 ≤ C.rise j ∧ C.rise j ≤ 2*C.gap j := by
    have hu := C.slope_bounds hj
    rw [slope] at hu
    have hr := C.prec.range (hj.trans_le C.count)
    constructor
    · have hd' := (le_div_iff₀ hd).mp
        (by linarith [hu.1,hr.1] : 0 ≤ C.rise j / C.gap j)
      simpa using hd'
    · exact (div_le_iff₀ hd).mp (by linarith [hu.2,hr.2,C.prec.small])
  have hk : 1 / (2:ℝ)^(k-1) = 2*tiny k := by
    have hk : 1 ≤ k := le_trans (by decide) C.prec.two
    unfold tiny
    rw [show (2:ℝ)^k = 2^(k-1)*2 by rw [←pow_succ,Nat.sub_add_cancel hk]]
    field_simp
  have err := (relative_loss ht k).2
  rw [hk,div_lt_iff₀ ht] at err
  have top : target N j δ (C.gap j) ≤ 2*C.gap j := by
    unfold target
    exact mul_le_mul_of_nonneg_right
      (by linarith [(C.prec.range (hj.trans_le C.count)).2,C.prec.small]) hd.le
  have h1 : target N j δ (C.gap j) - C.rise j ≤ 4*tiny k*C.gap j := by
    unfold rise
    linarith only [err,mul_le_mul_of_nonneg_left top (tiny_pos k).le]
  have h2 : C.rise j ≤ target N j δ (C.gap j) := sub_nonneg.mp (tail ht k).1
  have h3 := mul_le_mul_of_nonneg_right hc.1 hb.1
  have h4 := mul_le_mul_of_nonneg_right hc.2 hb.1
  have h5 := mul_le_mul_of_nonneg_left hb.2 (tiny_pos k).le
  have room : 64*tiny k ≤ δ/N := (le_div_iff₀ hn).mpr (by linarith only [space])
  have h6 := mul_le_mul_of_nonneg_right room hd.le
  have h7 := mul_pos (tiny_pos k) hd
  unfold supportSlope
  unfold target at h1 h2
  push_cast
  simp only [mul_div_assoc] at h1 h2 ⊢
  constructor <;> linarith only [h1,h2,h3,h4,h5,h6,h7]

theorem between (space : 64*(N:ℝ)*tiny k ≤ δ)
    (hc : 1-tiny k ≤ c ∧ c ≤ 1+tiny k) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.q) :
    supportSlope (N:=N) (δ:=δ) i * (C.x j-C.x i) ≤ c*(C.Y (C.x j)-C.Y (C.x i)) ∧
    c*(C.Y (C.x j)-C.Y (C.x i)) ≤ supportSlope (N:=N) (δ:=δ) j * (C.x j-C.x i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have old := ih (by omega)
    have new := C.perturbed space hj hc
    have riseEq : C.Y (C.x (j+1)) = C.Y (C.x j) + C.rise j := by
      rw [C.at_knot hj,C.at_knot (by omega : j ≤ C.q),sum_range_succ,add_assoc]
    have lo := mul_le_mul_of_nonneg_right (C.supportMono hij) (C.length hj).1.le
    have hi := mul_le_mul_of_nonneg_right (C.supportMono (Nat.le_succ j))
      (sub_nonneg.mpr (C.ordered hij (by omega)))
    unfold gap at new lo
    rw [riseEq]
    constructor <;> linarith only [old.1,old.2,new.1,new.2,lo,hi]

/-- Equation (7). Only the last truncation spends grid steps. -/
theorem robustPair (space : 64*(N:ℝ)*tiny k ≤ δ) (hg : 0 < g)
    (hc : 1-tiny k ≤ c ∧ c ≤ 1+tiny k) {i j : ℕ} (hi : i ≤ C.q) (hj : j ≤ C.q) :
    supportSlope (N:=N) (δ:=δ) i * (C.x j-C.x i) - 2*N*g ≤
      c*(C.price g j-C.price g i) := by
  have pair : supportSlope (N:=N) (δ:=δ) i * (C.x j-C.x i) ≤
      c*(C.Y (C.x j)-C.Y (C.x i)) := by
    rcases le_total i j with h|h
    · exact (C.between space hc h hj).1
    · linarith only [(C.between space hc h hi).2]
  have cp : 0 ≤ c := by linarith only [hc.1,tiny_le k]
  linarith only [pair,mul_le_mul_of_nonneg_left (C.price_loss hg hj).1 cp,
    mul_le_mul_of_nonneg_left (C.price_loss hg hi).2 cp,
    mul_le_mul_of_nonneg_right (show c ≤ 2 by linarith [hc.2,tiny_le k])
      (show 0 ≤ (N:ℝ)*g by positivity)]

end Curve

/-- The margin in Lemma 4.1(1) holds even at every tied maximal nonnegative
deficit. The two possible terminal payments also allow any reward in [0,1]. -/
theorem Grid.robustLower (p : Grid N k H δ g lam)
    (space : 64*(N:ℝ)*tiny k ≤ δ) (cost : (N:ℝ)*g ≤ lam*δ/64)
    (hn : Fintype.card I + 1 ≤ N) {w : I → ℝ} (hw : UnitVec w) :
    ∃ l : I → ℝ, (∀ i, Sparse (H+k) (N*k+1) (l i/g)) ∧
      (∀ i, w i - 3*δ ≤ l i ∧ l i ≤ w i - δ) ∧
      ∀ i, ∃ s : ℝ, 1 ≤ s ∧ ∀ v : I → ℝ, v i ≤ l i →
        (∀ j, l j - v j ≤ l i - v i) →
        ∀ (P : Mix I) (r : ℝ), 0 ≤ r ∧ r ≤ 1 → ∀ c : ℝ,
          1-tiny k ≤ c ∧ c ≤ 1+tiny k →
          s * residual P r lam w i + lam*δ/2 ≤ c * residual P r lam v i := by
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
  intro i
  let s := Curve.supportSlope (N:=N) (δ:=δ) (j i)
  have hs : 1 ≤ s := by
    have := p.pos
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨s,hs,?_⟩
  intro v hi hmax P r hr c hc
  have cp := sub_nonneg.mpr (tiny_le k)
  have hc0 := cp.trans hc.1
  have hm (b : I) : s*(w b-w i)-2*N*g ≤ c*(v b-v i) := by
    have hh := C.robustPair space p.positive hc (hj i) (hj b)
    rw [he,he] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (show l b-l i ≤ v b-v i by linarith only [hmax b]) hc0)
  have hold (b : ℕ) (hb : b ≤ C.q) :
      s*(C.x b-w i)-2*N*g+(1-tiny k)*δ ≤ c*(C.x b-v i) := by
    have hx := C.robustPair space p.positive hc (hj i) hb
    rw [he] at hx
    have hu := (C.price_loss p.positive hb).2.trans
      (C.bounds ⟨C.zero ▸ C.ordered (Nat.zero_le b) hb, C.one ▸ C.ordered hb le_rfl⟩).2
    change s * _ - _ ≤ c*(C.price g b-l i) at hx
    linarith only [hx,mul_le_mul_of_nonneg_left hi hc0,
      mul_le_mul_of_nonneg_right hc.1 p.pos.le,mul_le_mul_of_nonneg_left hu hc0]
  have a := hold 0 (Nat.zero_le _)
  have b := hold C.q le_rfl
  rw [C.zero] at a
  rw [C.one] at b
  have stop : s*(r-w i)-2*N*g+(1-tiny k)*δ ≤ c*(r-v i) := by
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hr.2),
      mul_le_mul_of_nonneg_left b hr.1]
  have cont := P.mono hm
  rw [Mix.sub, Mix.const, Mix.scale, Mix.sub_const, Mix.scale, Mix.sub_const] at cont
  have hN : (1:ℝ) ≤ N := by exact_mod_cast p.states
  have sig : tiny k ≤ 1/64 := by
    linarith only [space,p.small,mul_le_mul_of_nonneg_right hN (tiny_pos k).le]
  unfold residual
  linarith only [mul_le_mul_of_nonneg_left cont (sub_nonneg.mpr p.stop.2),
    mul_le_mul_of_nonneg_left stop p.stop.1.le,cost,
    mul_le_mul_of_nonneg_left sig (mul_pos p.stop.1 p.pos).le,mul_pos p.stop.1 p.pos]
end PriceGames.Rises
