import PriceGames.MeanPayoff.Value.Switch
import PriceGames.Main.Discounting.Modulus

/-!
The linear discount modulus supplies a discrete clock. No differentiability,
Puiseux expansion or monotonicity of the discounted values is needed.
-/
noncomputable section
namespace PriceGames.Mean
open Finset
open Patience (value time abel)
open Discount (bits bits_pos)
variable {e : ℝ} {C : ℕ}

theorem slow (he : 0 < e) (hu : e ≤ 1/8) (C : ℕ) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ 1-e/8 ≤ s^C := by
  let d := e/8 / ((C:ℝ)+1)
  have hd : 0 < d := by unfold d; positivity
  have h : (C:ℝ)*d+d = e/8 := by dsimp [d]; field_simp; ring
  have h1 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) C) hd.le
  refine ⟨1-d,by linarith,by linarith,?_⟩
  rw [sub_eq_add_neg]
  have hh := one_add_mul_le_pow (show -2 ≤ -d by linarith) C
  rw [show 1-d = 1+ -d by ring]
  linarith

theorem ladder (he : 0 < e) (hu : e ≤ 1/8) (hC : 0 < C) :
    ∃ T : Clock e, (∀ k, T.gap (k+1) ≤ T.gap k) ∧
      ∀ k, T.discount k ≤ bits C * (e/64*T.gap k)^C := by
  obtain ⟨s,hp,hs,hs'⟩ := slow he hu C
  let w := 1-e/8
  have hw : 0 < w := by unfold w; linarith
  let f := fun k : ℕ => e*(1-s^k)
  let g := fun k : ℕ => e*(1-s)*s^k
  have hf (k : ℕ) : 0 ≤ f k := mul_nonneg he.le (sub_nonneg.mpr (pow_le_one₀ hp.le hs.le))
  have hf' (k : ℕ) : f k ≤ e := mul_le_of_le_one_right he.le (sub_le_self _ (pow_pos hp _).le)
  have hg (k : ℕ) : 0 < g k := mul_pos (mul_pos he (sub_pos.mpr hs)) (pow_pos hp _)
  have hfg (k : ℕ) : f (k+1) = f k + g k := by unfold f g; rw [pow_succ]; ring
  have hg' (k : ℕ) : g k ≤ e := by linarith only [hf k,hf' (k+1),hfg k]
  let a := e/64 * (e*(1-s))
  have ha : 0 < a := mul_pos (by positivity) (mul_pos he (sub_pos.mpr hs))
  let l := fun k : ℕ => bits C * a^C * w^k
  have hl (k : ℕ) : 0 < l k := mul_pos (mul_pos (bits_pos _) (pow_pos ha _)) (pow_pos hw _)
  have hb (k : ℕ) : l k ≤ bits C * (e/64*g k)^C := by
    have hh := pow_le_pow_left₀ hw.le hs' k
    rw [show e/64*g k = a*s^k by unfold a g; ring,mul_pow,← mul_assoc]
    rw [← pow_mul,Nat.mul_comm,pow_mul] at hh
    exact mul_le_mul_of_nonneg_left hh (mul_pos (bits_pos _) (pow_pos ha _)).le
  have ll (k : ℕ) : l k ≤ g k/8 := by
    have h0 := mul_pos (show 0 < e/64 by positivity) (hg k)
    have h1 : e/64*g k ≤ g k/8 := by
      linarith only [mul_le_mul_of_nonneg_right hu (hg k).le,hg k]
    apply (hb k).trans
    apply (mul_le_of_le_one_left (pow_pos h0 _).le (show bits C ≤ 1 from Ratios.tiny_le _)).trans
    exact (pow_le_of_le_one h0.le (by linarith only [h1,hg' k,hu]) hC.ne').trans h1
  let L := fun k => g k/l k
  have hL (k) : 8 ≤ L k := (le_div_iff₀ (hl k)).mpr (by linarith only [ll k])
  have hL' (k) : l k*L k = g k := mul_div_cancel₀ _ (hl k).ne'
  let T : Clock e :=
    ⟨he,hu,l,L,f,fun k => ∑ i ∈ range k, L i,hl,
      fun k => by linarith only [ll k,hg' k,hu],hL,hf,hf',by simp,sum_range_succ L,
      fun k => by unfold l w; rw [pow_succ]; ring,
      fun k => by rw [hL' k,hfg]⟩
  have eg (k) : T.gap k = g k := hL' k
  refine ⟨T,?_,fun k => by rw [eg]; exact hb k⟩
  intro k
  rw [eg,eg]
  have h : g (k+1) = g k*s := by unfold g; rw [pow_succ]; ring
  rw [h]
  exact mul_le_of_le_one_right (hg _).le hs.le

variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [Nonempty I] [Nonempty A]
    [Nonempty B] [DecidableEq I] {G : Game I A B} {N : ℕ}

theorem choose_clock (h : Input.Common N G) (he : 0 < e) (hu : e ≤ 1/8) :
    ∃ T : Clock e, Tracks T (fun k => value G (T.discount k)) (abel G) := by
  obtain ⟨T,hg,hl⟩ := ladder he hu (Patience.time_pos G N 1)
  have ha (k i) : |value G (T.discount k) i - abel G i| ≤ 2*(e/64*T.gap k) := by
    refine Patience.holder h (mul_pos (by positivity) (T.gap_pos k)) ?_ (T.lower k) (hl k) i
    linarith only [mul_le_mul_of_nonneg_right hu (T.gap_pos k).le,T.gap_bound k,hu]
  refine ⟨T,fun k => Patience.unit _ (T.lower _) (T.upper _),?_,?_⟩
  · intro k i
    exact (ha k i).trans (by linarith only [he,T.gap_bound k,hu,
      mul_le_mul_of_nonneg_right hu (T.gap_pos k).le])
  · intro k i
    apply (abs_sub_le (value G (T.discount (k+1)) i) (abel G i) (value G (T.discount k) i)).trans
    rw [abs_sub_comm (abel G i)]
    linarith only [ha k i,ha (k+1) i,mul_le_mul_of_nonneg_left (hg k) he.le,mul_pos he (T.gap_pos k)]

end PriceGames.Mean
