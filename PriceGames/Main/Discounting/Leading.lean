import PriceGames.Main.Discounting.Expansion

/-!
Below a short explicit threshold a nonzero integer polynomial has the
sign of its first nonzero coefficient. A coefficient-norm bound suffices
even for arbitrarily large degrees.
-/
noncomputable section
namespace PriceGames.Patience
open Finset
open Discount (bits bits_pos bits_mono)
variable {M m : ℕ} {f : ℝ → ℝ} {x y : ℝ}

theorem combined (h : Expansion M f) :
    ∃ (S : Finset ℕ) (c : ℕ → ℤ), (∑ j ∈ S, (c j).natAbs) ≤ M ∧
      (∀ j ∈ S, c j ≠ 0) ∧ ∀ x, f x = ∑ j ∈ S, (c j:ℝ)*x^j := by
  obtain ⟨I,u,a,e,ha,hf⟩ := h
  let T := univ.image e
  let c := fun j => ∑ i ∈ univ.filter (fun i => e i = j), a i
  have ht (i : I) (_ : i ∈ univ) : e i ∈ T := mem_image_of_mem e (mem_univ _)
  have hc : (∑ j ∈ T, (c j).natAbs) ≤ M := by
    apply le_trans _ ha
    rw [← sum_fiberwise_of_maps_to ht (fun i => (a i).natAbs)]
    apply sum_le_sum
    intro j _
    rw [← Nat.cast_le (α:=ℤ),Nat.cast_sum,Int.natCast_natAbs]
    simp only [Int.natCast_natAbs,c]
    exact abs_sum_le_sum_abs _ _
  refine ⟨T.filter (fun j => c j ≠ 0),c,
    (sum_le_sum_of_subset (filter_subset _ _)).trans hc,fun _ hh => (mem_filter.mp hh).2,?_⟩
  intro x
  rw [hf,← sum_fiberwise_of_maps_to ht (fun i => (a i:ℝ)*x^(e i)),sum_filter]
  apply sum_congr rfl
  intro j _
  have he : (∑ i ∈ univ.filter (fun i => e i = j), (a i:ℝ)*x^(e i)) = (c j:ℝ)*x^j := by
    unfold c
    rw [Int.cast_sum,sum_mul]
    exact sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
  rw [he]
  split
  · rfl
  · simp_all only [not_not,Int.cast_zero,zero_mul]

def Small (M : ℕ) (x : ℝ) := 0 < x ∧ x ≤ 1 ∧ (M:ℝ)*x < 1

theorem small_of_bits (hx : 0 < x) (hs : x ≤ bits (m+1)) : Small (2^m) x := by
  refine ⟨hx,hs.trans (by simpa [bits] using bits_mono (Nat.zero_le (m+1))),?_⟩
  push_cast
  have he : (2:ℝ)^m * bits (m+1) = 1/2 := by unfold bits; rw [pow_succ]; field_simp
  linarith only [he,mul_le_mul_of_nonneg_left hs (by positivity : (0:ℝ) ≤ 2^m)]

theorem leading {S : Finset ℕ} {c : ℕ → ℤ} (hc : (∑ j ∈ S, (c j).natAbs) ≤ M)
    {k : ℕ} (hk : k ∈ S) (hm : ∀ j ∈ S, k ≤ j) (hn : c k ≠ 0)
    (hx : Small M x) :
    0 < ∑ j ∈ S, (c j:ℝ)*x^j ↔ 0 < c k := by
  let T := S.erase k
  have h1 : |∑ j ∈ T, (c j:ℝ)*x^j| ≤ (M:ℝ)*x^(k+1) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have he : (∑ j ∈ T, |(c j:ℝ)|) ≤ (M:ℝ) := by
      have hl := (sum_le_sum_of_subset (erase_subset k S)).trans hc
      rw [← Nat.cast_le (α:=ℝ),Nat.cast_sum] at hl
      simpa only [Int.cast_natAbs,Int.cast_abs,T] using hl
    apply le_trans _ (mul_le_mul_of_nonneg_right he (pow_nonneg hx.1.le _))
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    obtain ⟨ha,hb⟩ := mem_erase.mp hj
    have hj' := hm _ hb
    rw [abs_mul,abs_of_pos (pow_pos hx.1 _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx.1.le hx.2.1 (by omega))
      (abs_nonneg _)
  have hp : 0 < x^k := pow_pos hx.1 _
  have h2 : |∑ j ∈ T, (c j:ℝ)*x^j| < x^k := by
    apply h1.trans_lt
    rw [pow_succ,mul_left_comm]
    exact mul_lt_of_lt_one_right hp hx.2.2
  rw [← sum_erase_add _ _ hk]
  obtain ⟨lo,hi⟩ := abs_lt.mp h2
  constructor
  · intro h
    by_contra! he
    have hneg : (c k:ℝ) ≤ -1 := by exact_mod_cast (show c k ≤ -1 by omega)
    linarith only [hi,h,mul_le_mul_of_nonneg_right hneg hp.le]
  · intro h
    have hpos : 1 ≤ (c k:ℝ) := by exact_mod_cast (show 1 ≤ c k by omega)
    linarith only [lo,mul_le_mul_of_nonneg_right hpos hp.le]

theorem Expansion.same (h : Expansion M f) (hx : Small M x) (hy : Small M y) :
    0 < f x ↔ 0 < f y := by
  obtain ⟨S,c,hc,hn,hf⟩ := combined h
  rw [hf,hf]
  by_cases hs : S.Nonempty
  · have ht := min'_mem S hs
    have hm (j) := min'_le S j
    exact (leading hc ht hm (hn _ ht) hx).trans (leading hc ht hm (hn _ ht) hy).symm
  · simp [not_nonempty_iff_eq_empty.mp hs]

theorem Expansion.nonneg (h : Expansion M f) (hx : Small M x) (hy : Small M y) :
    0 ≤ f x ↔ 0 ≤ f y := by
  simpa only [neg_pos,not_lt] using not_congr (h.neg.same hx hy)

theorem Expansion.nonzero (h : Expansion M f) (hx : Small M x) (hy : Small M y)
    (he : f x ≠ 0) : f y ≠ 0 := by
  intro h0
  have hh := (h.nonneg hx hy).mpr (le_of_eq h0.symm)
  have hl := not_lt.mp fun a => (not_lt.mpr h0.le) ((h.same hx hy).mp a)
  exact he (le_antisymm hl hh)

end PriceGames.Patience
