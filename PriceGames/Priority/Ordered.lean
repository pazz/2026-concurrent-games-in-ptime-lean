import PriceGames.Priority.Nearest
import PriceGames.Foundations.Values
import Mathlib.Topology.MetricSpace.Contracting

/-!
Appendix C.2, the iterated limit. States are 0, …, n-1 in the order in which
their stopping probabilities go to zero. V k is the recursion of nearest
fixed points for the first k states (the values V_k of Lemma C.1), and
W k lam is the vector of values after the first k limits have been taken.
The theorem step says that one more limit takes W k to W (k+1); W 0 is the
solution of the stopping equation and W n is V n.
-/
noncomputable section
namespace PriceGames.Ordered
open Function Filter Topology Nearest

variable {n : ℕ} (F : (Fin n → ℝ) → Fin n → ℝ) (r : Fin n → ℝ)

structure Hyp : Prop where
  stable : Stable F
  unit : ∀ x i, 0 ≤ F x i ∧ F x i ≤ 1
  range : ∀ i, 0 ≤ r i ∧ r i ≤ 1

def V : ℕ → (Fin n → ℝ) → Fin n → ℝ
  | 0, x => x
  | k+1, x => if h : k < n then
      V k (update x ⟨k, h⟩ (nearest (fun t => F (V k (update x ⟨k, h⟩ t)) ⟨k, h⟩) (r ⟨k, h⟩)))
    else V k x

/-- The map whose nearest fixed point is the value of state k. -/
def loc (k : ℕ) (h : k < n) (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  F (V F r k (update x ⟨k, h⟩ t)) ⟨k, h⟩

theorem V_succ {k : ℕ} (h : k < n) (x : Fin n → ℝ) :
    V F r (k+1) x = V F r k (update x ⟨k, h⟩ (nearest (loc F r k h x) (r ⟨k, h⟩))) := by
  simp only [V, dif_pos h]; rfl

theorem V_out {k : ℕ} (h : ¬ k < n) (x : Fin n → ℝ) : V F r (k+1) x = V F r k x := by
  simp only [V, dif_neg h]

theorem stable_comp {I : Type*} {S T : (I → ℝ) → I → ℝ} (hS : Stable S) (hT : Stable T) :
    Stable (fun x => S (T x)) :=
  fun x y c hc h i => hS _ _ c hc (hT x y c hc h) i

theorem stable_abs {I : Type*} {S : (I → ℝ) → I → ℝ} (hS : Stable S) {x y : I → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (h : ∀ j, |x j - y j| ≤ d) (i : I) : |S x i - S y i| ≤ d := by
  rw [abs_le]; constructor
  · have := hS y x d hd (fun j => by linarith [(abs_le.mp (h j)).1]) i; linarith
  · have := hS x y d hd (fun j => by linarith [(abs_le.mp (h j)).2]) i; linarith

theorem upd_le {x y : Fin n → ℝ} {K : Fin n} {t s c : ℝ} (h : ∀ j, x j ≤ y j + c)
    (hts : t ≤ s + c) (j : Fin n) : update x K t j ≤ update y K s j + c := by
  rcases eq_or_ne j K with rfl | hj
  · simpa using hts
  · simpa [update_of_ne hj] using h j

theorem upd_abs {x y : Fin n → ℝ} {K : Fin n} {t s d : ℝ} (h : ∀ j, |x j - y j| ≤ d)
    (hts : |t - s| ≤ d) (j : Fin n) : |update x K t j - update y K s j| ≤ d := by
  rcases eq_or_ne j K with rfl | hj
  · simpa using hts
  · simpa [update_of_ne hj] using h j

variable {F r}

theorem good_loc (H : Hyp F r) {k : ℕ} (h : k < n) (hV : Stable (V F r k)) (x : Fin n → ℝ) :
    Good (loc F r k h x) where
  mono s t hst := by
    have := stable_comp H.stable hV (update x ⟨k, h⟩ s) (update x ⟨k, h⟩ t) 0 le_rfl
      (upd_le (fun j => by linarith) (by linarith)) ⟨k, h⟩
    simp only [loc]; linarith
  lip s t hst := by
    have := stable_comp H.stable hV (update x ⟨k, h⟩ t) (update x ⟨k, h⟩ s) (t - s) (by linarith)
      (upd_le (fun j => by linarith) (by linarith)) ⟨k, h⟩
    simp only [loc]; linarith
  unit t _ _ := H.unit _ _

theorem sol_le (H : Hyp F r) {k : ℕ} (h : k < n) (hV : Stable (V F r k)) {x y : Fin n → ℝ}
    {c ε : ℝ} (hc : 0 ≤ c) (hxy : ∀ j, x j ≤ y j + c) (hε : 0 < ε ∧ ε ≤ 1) :
    sol (loc F r k h x) (r ⟨k, h⟩) ε ≤ sol (loc F r k h y) (r ⟨k, h⟩) ε + c := by
  have hr := H.range ⟨k, h⟩
  obtain ⟨ea, -, -⟩ := sol_spec (good_loc H h hV x) hr ⟨hε.1.le, hε.2⟩
  obtain ⟨eb, -, -⟩ := sol_spec (good_loc H h hV y) hr ⟨hε.1.le, hε.2⟩
  set a := sol (loc F r k h x) (r ⟨k, h⟩) ε
  set b := sol (loc F r k h y) (r ⟨k, h⟩) ε
  by_contra hab
  push_neg at hab
  have key := stable_comp H.stable hV (update x ⟨k, h⟩ a) (update y ⟨k, h⟩ b) (a - b)
    (by linarith) (upd_le (fun j => by linarith [hxy j]) (by linarith)) ⟨k, h⟩
  change loc F r k h x a ≤ loc F r k h y b + (a - b) at key
  unfold mix at ea eb
  have : ε * (a - b) ≤ 0 := by nlinarith
  nlinarith [mul_pos hε.1 (show 0 < a - b by linarith)]

theorem nearest_le (H : Hyp F r) {k : ℕ} (h : k < n) (hV : Stable (V F r k)) {x y : Fin n → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hxy : ∀ j, x j ≤ y j + c) :
    nearest (loc F r k h x) (r ⟨k, h⟩) ≤ nearest (loc F r k h y) (r ⟨k, h⟩) + c := by
  have tx := sol_tendsto (good_loc H h hV x) (H.range ⟨k, h⟩)
  have ty := (sol_tendsto (good_loc H h hV y) (H.range ⟨k, h⟩)).add_const c
  apply le_of_tendsto_of_tendsto tx ty
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
  exact sol_le H h hV hc hxy ⟨hε.1, hε.2.le⟩

theorem stable_V (H : Hyp F r) : ∀ k, Stable (V F r k)
  | 0 => fun _ _ _ _ h i => h i
  | k+1 => by
    intro x y c hc hxy i
    by_cases h : k < n
    · rw [V_succ F r h, V_succ F r h]
      exact stable_V H k _ _ c hc (upd_le hxy (nearest_le H h (stable_V H k) hc hxy)) i
    · rw [V_out F r h, V_out F r h]
      exact stable_V H k x y c hc hxy i

theorem sol_abs (H : Hyp F r) {k : ℕ} (h : k < n) {x y : Fin n → ℝ} {d ε : ℝ} (hd : 0 ≤ d)
    (hxy : ∀ j, |x j - y j| ≤ d) (hε : 0 < ε ∧ ε ≤ 1) :
    |sol (loc F r k h x) (r ⟨k, h⟩) ε - sol (loc F r k h y) (r ⟨k, h⟩) ε| ≤ d := by
  rw [abs_le]; constructor
  · have := sol_le H h (stable_V H k) hd
      (fun j => (by linarith [(abs_le.mp (hxy j)).1] : y j ≤ x j + d)) hε
    linarith
  · have := sol_le H h (stable_V H k) hd
      (fun j => (by linarith [(abs_le.mp (hxy j)).2] : x j ≤ y j + d)) hε
    linarith

variable (F r)

/-- The equations for the states k, …, n-1, with values V k at the others. -/
def Sys (k : ℕ) (lam y : Fin n → ℝ) : Prop :=
  ∀ j : Fin n, y j = if k ≤ j.val then lam j * r j + (1 - lam j) * F (V F r k y) j else 0

open Classical in
def W (k : ℕ) (lam : Fin n → ℝ) : Fin n → ℝ :=
  if h : ∃ y, Sys F r k lam y then V F r k h.choose else 0

variable {F r}

theorem W_spec {k : ℕ} {lam : Fin n → ℝ} (h : ∃ y, Sys F r k lam y) :
    ∃ y, Sys F r k lam y ∧ W F r k lam = V F r k y :=
  ⟨h.choose, h.choose_spec, dif_pos h⟩

theorem exists_lower (P : Fin n → Prop) [DecidablePred P] (lam : Fin n → ℝ)
    (hl : ∀ j, P j → 0 < lam j) : ∃ c, 0 < c ∧ c ≤ 1 ∧ ∀ j, P j → c ≤ lam j := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨1, one_pos, le_rfl, fun j => isEmptyElim j⟩
  · obtain ⟨j0, hj0⟩ := Finite.exists_min (fun j => if P j then lam j else 1)
    refine ⟨min 1 (if P j0 then lam j0 else 1), lt_min one_pos ?_, min_le_left _ _, fun j hj => ?_⟩
    · split_ifs with hp
      · exact hl j0 hp
      · exact one_pos
    · exact (min_le_right _ _).trans ((hj0 j).trans (le_of_eq (if_pos hj)))

theorem sys_exists (H : Hyp F r) (k : ℕ) {lam : Fin n → ℝ}
    (hl : ∀ j : Fin n, k ≤ j.val → 0 < lam j ∧ lam j ≤ 1) : ∃ y, Sys F r k lam y := by
  obtain ⟨c, c0, c1, hc⟩ := exists_lower (fun j : Fin n => k ≤ j.val) lam (fun j hj => (hl j hj).1)
  let T : (Fin n → ℝ) → Fin n → ℝ := fun y j =>
    if k ≤ j.val then lam j * r j + (1 - lam j) * F (V F r k y) j else 0
  have hFV : Stable (fun y => F (V F r k y)) := stable_comp H.stable (stable_V H k)
  have lip : ∀ x y, dist (T x) (T y) ≤ (1 - c) * dist x y := by
    intro x y
    apply (dist_pi_le_iff (mul_nonneg (by linarith) dist_nonneg)).2
    intro j
    rw [Real.dist_eq]
    simp only [T]
    split_ifs with hj
    · have h1 := stable_abs hFV dist_nonneg
        (fun i => by have := dist_le_pi_dist x y i; rwa [Real.dist_eq] at this) j
      have h2 := hc j hj
      have h3 := (hl j hj).2
      rw [show lam j * r j + (1 - lam j) * F (V F r k x) j - (lam j * r j + (1 - lam j) *
          F (V F r k y) j) = (1 - lam j) * (F (V F r k x) j - F (V F r k y) j) by ring,
        abs_mul, abs_of_nonneg (by linarith)]
      calc (1 - lam j) * |F (V F r k x) j - F (V F r k y) j|
          ≤ (1 - lam j) * dist x y := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ ≤ (1 - c) * dist x y := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    · rw [sub_self, abs_zero]; exact mul_nonneg (by linarith) dist_nonneg
  let K : NNReal := ⟨1 - c, by linarith⟩
  have hK : K < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]; show 1 - c < 1; linarith
  have hT : ContractingWith K T := ⟨hK, LipschitzWith.of_dist_le_mul (fun x y => lip x y)⟩
  exact ⟨ContractingWith.fixedPoint T hT,
    fun j => (congrFun (ContractingWith.fixedPoint_isFixedPt hT) j).symm⟩

/-- Before any limit is taken, W 0 solves the stopping equation of Appendix C.2. -/
theorem W_zero (H : Hyp F r) {lam : Fin n → ℝ} (hl : ∀ j, 0 < lam j ∧ lam j ≤ 1) (j : Fin n) :
    W F r 0 lam j = lam j * r j + (1 - lam j) * F (W F r 0 lam) j := by
  obtain ⟨y, hy, hW⟩ := W_spec (sys_exists H 0 (lam := lam) (fun j _ => hl j))
  rw [hW]
  have := hy j
  rw [if_pos (Nat.zero_le _)] at this
  exact this

/-- After all limits, W n is the recursion of nearest fixed points. -/
theorem W_last (H : Hyp F r) (lam : Fin n → ℝ) : W F r n lam = V F r n 0 := by
  obtain ⟨y, hy, hW⟩ := W_spec (sys_exists H n (lam := lam) (fun j hj => absurd j.isLt (by omega)))
  have y0 : y = 0 := funext fun j => by rw [hy j, if_neg (by omega)]; rfl
  rw [hW, y0]

/-- One limit: sending the stopping probability of state k to zero takes W k to W (k+1). -/
theorem step (H : Hyp F r) {k : ℕ} (hk : k < n) {lam : Fin n → ℝ}
    (hl : ∀ j : Fin n, k < j.val → 0 < lam j ∧ lam j ≤ 1) :
    Tendsto (fun ε => W F r k (update lam ⟨k, hk⟩ ε)) (𝓝[>] 0) (𝓝 (W F r (k+1) lam)) := by
  set K : Fin n := ⟨k, hk⟩ with hKdef
  have hV := stable_V H k
  have hFV : Stable (fun y => F (V F r k y)) := stable_comp H.stable hV
  have hr := H.range K
  obtain ⟨c, c0, c1, hc⟩ := exists_lower (fun j : Fin n => k < j.val) lam (fun j hj => (hl j hj).1)
  obtain ⟨y0, hy0, hW0⟩ := W_spec (sys_exists H (k+1) (lam := lam) (fun j hj => hl j (by omega)))
  set t := fun (x : Fin n → ℝ) ε => sol (loc F r k hk x) (r K) ε with ht
  set p := nearest (loc F r k hk y0) (r K) with hp
  have ne : ∀ j : Fin n, j ≠ K → j.val ≠ k := fun j hj h => hj (Fin.ext h)
  -- the bound for one ε
  have bound : ∀ ε, 0 < ε → ε < 1 →
      dist (W F r k (update lam K ε)) (W F r (k+1) lam) ≤ (2 / c + 1) * |t y0 ε - p| := by
    intro ε ε0 ε1
    have hl' : ∀ j : Fin n, k ≤ j.val → 0 < update lam K ε j ∧ update lam K ε j ≤ 1 := by
      intro j hj
      rcases eq_or_ne j K with rfl | hjK
      · simp only [update_self]; exact ⟨ε0, ε1.le⟩
      · rw [update_of_ne hjK]; exact hl j (lt_of_le_of_ne hj (Ne.symm (ne j hjK)))
    obtain ⟨yε, hyε, hWε⟩ := W_spec (sys_exists H k hl')
    set y' := update yε K 0 with hy'
    have back : update y' K (yε K) = yε := by rw [hy', update_idem, update_eq_self]
    have hsol : t y' ε = yε K := by
      apply sol_eq (good_loc H hk hV y') hr ⟨ε0, ε1.le⟩
      have := hyε K
      rw [if_pos le_rfl, update_self] at this
      unfold mix loc
      rw [back]
      exact this
    set e := |t y0 ε - p|
    have e0 : 0 ≤ e := abs_nonneg _
    set D := dist y' y0
    have hjD : ∀ j, |y' j - y0 j| ≤ D := fun j => by
      have := dist_le_pi_dist y' y0 j; rwa [Real.dist_eq] at this
    have D0 : 0 ≤ D := dist_nonneg
    have htt : |t y' ε - t y0 ε| ≤ D := sol_abs H hk D0 hjD ⟨ε0, ε1.le⟩
    have hDle : D ≤ (1 - c) * D + e := by
      apply (dist_pi_le_iff (by nlinarith)).2
      intro j
      rw [Real.dist_eq]
      by_cases hj : k < j.val
      · have hjK : j ≠ K := fun h => by rw [h] at hj; exact lt_irrefl _ hj
        have a1 := hyε j
        rw [if_pos hj.le, update_of_ne hjK] at a1
        have a2 := hy0 j
        rw [if_pos (by omega : k + 1 ≤ j.val), V_succ F r hk, ← hKdef, ← hp] at a2
        have a3 : y' j = yε j := update_of_ne hjK _ _
        have b1 := stable_abs hFV D0 (upd_abs (K := K) hjD htt) j
        have b2 := stable_abs hFV e0 (upd_abs (K := K) (x := y0) (y := y0)
          (fun i => by simp [e0]) (le_refl e)) j
        have hV' : V F r k yε = V F r k (update y' K (t y' ε)) := by rw [hsol, back]
        rw [hV'] at a1
        have hl1 := (hl j hj)
        have hcj := hc j hj
        rw [a3, a1, a2]
        rw [show lam j * r j + (1 - lam j) * F (V F r k (update y' K (t y' ε))) j -
            (lam j * r j + (1 - lam j) * F (V F r k (update y0 K p)) j) =
            (1 - lam j) * ((F (V F r k (update y' K (t y' ε))) j -
              F (V F r k (update y0 K (t y0 ε))) j) +
             (F (V F r k (update y0 K (t y0 ε))) j - F (V F r k (update y0 K p)) j)) by ring,
          abs_mul, abs_of_nonneg (by linarith)]
        have b3 := abs_add (F (V F r k (update y' K (t y' ε))) j -
              F (V F r k (update y0 K (t y0 ε))) j)
            (F (V F r k (update y0 K (t y0 ε))) j - F (V F r k (update y0 K p)) j)
        calc (1 - lam j) * |_| ≤ (1 - lam j) * (D + e) :=
              mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ ≤ (1 - c) * (D + e) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          _ ≤ (1 - c) * D + e := by nlinarith
      · have z1 : y' j = 0 := by
          rcases eq_or_ne j K with rfl | hjK
          · simp [hy']
          · rw [hy', update_of_ne hjK, hyε j, if_neg (fun h => ne j hjK (by omega))]
        have z2 : y0 j = 0 := by rw [hy0 j, if_neg (by omega)]
        rw [z1, z2, sub_self, abs_zero]; nlinarith
    have hDe : D ≤ e / c := by rw [le_div_iff₀ c0]; nlinarith
    have htp : |t y' ε - p| ≤ 2 * D + e := by
      have := abs_sub_le (t y' ε) (t y0 ε) p
      linarith
    rw [hWε, hW0, V_succ F r hk, ← back, ← hsol]
    calc dist (V F r k (update y' K (t y' ε))) (V F r k (update y0 K p))
        ≤ 2 * D + e := (dist_pi_le_iff (by linarith)).2 (fun j => by
          rw [Real.dist_eq]
          exact stable_abs hV (by linarith)
            (upd_abs (fun i => (hjD i).trans (by linarith)) htp) j)
      _ ≤ 2 * (e / c) + e := by linarith
      _ = (2 / c + 1) * e := by ring
  have conv : Tendsto (fun ε => (2 / c + 1) * |t y0 ε - p|) (𝓝[>] 0) (𝓝 0) := by
    have h1 := sol_tendsto (good_loc H hk hV y0) hr
    have h2 := (tendsto_iff_dist_tendsto_zero.1 h1).const_mul (2 / c + 1)
    simpa [Real.dist_eq] using h2
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ conv
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with ε hε
  exact bound ε hε.1 hε.2

end PriceGames.Ordered
