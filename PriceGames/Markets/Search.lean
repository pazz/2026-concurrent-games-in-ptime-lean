import PriceGames.Markets.Scale

/-!
Recovery of an exact global minimizer from local LP answers. The fuel bounds
are independent of the numerical size of the exponent of the initial radius.
-/

noncomputable section
namespace PriceGames.Scale
open Finset Market
open scoped Classical

variable {I D : Type*}

def rad (k : ℕ) : ℝ := 2^k

theorem rad_pos (k : ℕ) : 0 < rad k := by unfold rad; positivity

theorem rad_mono {k l : ℕ} (h : k ≤ l) : rad k ≤ rad l :=
  pow_le_pow_right₀ (by norm_num) h

@[simp] theorem rad_zero : rad 0 = 1 := by simp [rad]

abbrev Probe (I : Type*) := (I → ℝ) → ℕ → (I → ℝ)

/-- The top radius is a known upper bound. -/
def test (A : Probe I) (z : I → ℝ) (k j : ℕ) : Bool :=
  decide (j < k ∧ ¬ Box z (rad j / 2) (A z j))

theorem test_true {A : Probe I} {z : I → ℝ} {k j : ℕ} :
    test A z k j = true ↔ j < k ∧ ¬ Box z (rad j / 2) (A z j) := by simp [test]

/-- If the scale test at 1 says near we are done. Otherwise bisect, round
the boxed optimizer and iterate. At grid 1 return immediately. -/
def recover (A : Probe I) (pad bits : ℕ) : ℕ → (I → ℝ) → ℕ → I → ℝ
  | 0, z, _ => z
  | f+1, z, k =>
    if test A z k 0 then
      let r := bisect (test A z k) bits 0 k
      let l := r - pad
      let y := fun i => nearest (rad l) (A z r i)
      if l = 0 then y else recover A pad bits f y l
    else z

structure Valid (p z : I → ℝ) (k : ℕ) : Prop where
  grid : ∀ i, Grid (rad k) (z i)
  bound : Box z (9*rad k/16) p

def AccurateAt (A : Probe I) (p : I → ℝ) (pad : ℕ) : Prop :=
  ∀ z j, Accurate p z (A z j) (rad j) (rad (j-pad))

theorem success {A : Probe I} {p z : I → ℝ} {pad k j : ℕ}
    (a : AccurateAt A p pad) (v : Valid p z k) (hj : j ≤ k)
    (ht : test A z k j = false) : Box z (9*rad j/16) p := by
  rcases hj.eq_or_lt with e|hlt
  · subst j; exact v.bound
  · apply near (a z j) (rad_mono (Nat.sub_le _ _))
    by_contra hh
    have hx := test_true.mpr (And.intro hlt hh)
    simp [hx] at ht

theorem one_step {A : Probe I} {p z : I → ℝ} {pad k bits : ℕ}
    (a : AccurateAt A p pad) (v : Valid p z k)
    (hbits : k ≤ 2^bits) (h0 : test A z k 0 = true) :
    let r := bisect (test A z k) bits 0 k
    let l := r - pad
    let y := fun i => nearest (rad l) (A z r i)
    r ≤ k ∧ Valid p y l ∧ ∃ i, 7 * rad r / 32 < |p i - z i| := by
  let r := bisect (test A z k) bits 0 k
  have hk : test A z k k = false := by simp [test]
  obtain ⟨hr,hu,hlo,hhi⟩ := bisect_ok _ bits 0 k (test_true.mp h0).1 (by simpa) h0 hk
  have hinside : Box z (rad r) p := by
    intro i
    have hsuccess : Box z (9 * rad r / 16) p := success a v hu hhi
    linarith [hsuccess i, rad_pos r]
  obtain ⟨hg,hb⟩ := update (a z r) hinside le_rfl (rad_pos _)
  refine ⟨hu, ⟨hg,hb⟩, ?_⟩
  obtain ⟨i,hi⟩ := far (a z (r-1)) (rad_pos _) (rad_mono (Nat.sub_le _ _))
    (test_true.mp hlo).2
  have heq : rad r = rad (r-1) * 2 := by
    unfold rad
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ r from hr)]
  exact ⟨i, by change 7*rad r/32 < _; rw [heq]; linarith⟩

variable [Fintype I] [Fintype D]

structure Expansion (p : I → ℝ) (x : I → D → ℝ) : Prop where
  value : ∀ i, p i = ∑ d, x i d
  aligned : ∀ i d k, rad k ≤ |x i d| → Grid (rad k) (x i d)
  integral : ∀ i, Grid 1 (p i)

def remaining (x : I → D → ℝ) (k : ℕ) : Finset (I × D) :=
  univ.filter (fun w => |x w.1 w.2| < rad k)

theorem decreases {x : I → D → ℝ} {p z : I → ℝ} {pad k r : ℕ}
    (ex : Expansion p x) (v : Valid p z k) (hs : 16 * Fintype.card D ≤ rad pad)
    (hr : r ≤ k) (hl : r-pad ≠ 0) (hd : ∃ i, 7 * rad r / 32 < |p i - z i|) :
    (remaining x (r-pad)).card < (remaining x k).card := by
  have hsub : remaining x (r-pad) ⊆ remaining x k := by
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hu).2
      (rad_mono (by omega))⟩
  apply card_lt_card
  rw [ssubset_iff_of_subset hsub]
  obtain ⟨i,hi⟩ := hd
  have hi' := v.bound i
  rw [ex.value i] at hi hi'
  have heq : rad (r-pad) * rad pad = rad r := by
    unfold rad
    rw [← pow_add, Nat.sub_add_cancel (by omega : pad ≤ r)]
  have ha : (Fintype.card D : ℝ) * rad (r-pad) ≤ rad r/16 := by
    linarith [mul_le_mul_of_nonneg_left hs (rad_pos (r-pad)).le]
  obtain ⟨d, hl', hd'⟩ := charge (x i) (rad_pos k) (rad_mono hr) (rad_pos (r-pad))
    ha (v.grid i) (fun d => ex.aligned i d k) hi hi'
  exact ⟨(i,d), mem_filter.mpr ⟨mem_univ _,hd'⟩, fun h => (not_lt.mpr hl') (mem_filter.mp h).2⟩

omit [Fintype I] in
theorem valid_zero {x : I → D → ℝ} {p z : I → ℝ} (ex : Expansion p x)
    (hz : Valid p z 0) : z = p := by
  have h1 := hz.grid
  have h2 := hz.bound
  simp only [rad_zero, mul_one] at h1 h2
  exact exact_centers ex.integral h1 h2

theorem recover_aux {A : Probe I} {p : I → ℝ} {x : I → D → ℝ}
    {pad bits fuel : ℕ} (ex : Expansion p x) (a : AccurateAt A p pad)
    (hs : 16 * Fintype.card D ≤ rad pad) {k : ℕ} {z : I → ℝ} (v : Valid p z k)
    (hb : k ≤ 2^bits) (hf : (remaining x k).card < fuel) :
    recover A pad bits fuel z k = p := by
  induction fuel generalizing z k with
  | zero => omega
  | succ f ih =>
    simp only [recover]
    split
    · rename_i h0
      let r := bisect (test A z k) bits 0 k
      let y := fun i => nearest (rad (r-pad)) (A z r i)
      obtain ⟨hr,hv,hd⟩ := one_step a v hb h0
      change Valid p y (r-pad) at hv
      by_cases he : r-pad = 0
      · change (if r-pad = 0 then y else _) = _
        rw [if_pos he]
        rw [he] at hv
        exact valid_zero ex hv
      · change (if r-pad = 0 then y else recover A pad bits f y (r-pad)) = _
        rw [if_neg he]
        have hdec := decreases ex v hs hr he hd
        exact ih hv ((Nat.sub_le _ _).trans (hr.trans hb)) (lt_of_lt_of_le hdec (Nat.le_of_lt_succ hf))
    · rename_i ht
      have he := success a v (Nat.zero_le k) (Bool.not_eq_true _ ▸ ht)
      simp only [rad_zero, mul_one] at he
      have hz (i : I) : Grid 1 (z i) := by
        obtain ⟨l,hl⟩ := v.grid i
        exact ⟨l*(2:ℤ)^k, by unfold rad at hl; push_cast; simpa⟩
      exact exact_centers ex.integral hz he

/-- At most one refinement per coordinate and term, plus one last round.
Each round uses bisection with the specified bit budget. -/
theorem recover_exact {A : Probe I} {p : I → ℝ} {x : I → D → ℝ} {pad H bits : ℕ}
    (ex : Expansion p x) (a : AccurateAt A p pad) (hs : 16 * Fintype.card D ≤ rad pad)
    (hb : H ≤ 2^bits) (hstart : ∀ i, |p i| ≤ 9*rad H/16) :
    recover A pad bits (Fintype.card I * Fintype.card D + 1) 0 H = p := by
  apply recover_aux ex a hs _ hb
  · apply Nat.lt_succ_of_le
    have h : (remaining x H).card ≤ (univ : Finset (I × D)).card := card_filter_le _ _
    simpa using h
  · exact ⟨fun _ => grid_zero _, fun i => by simpa using hstart i⟩

/-- Assemble price recovery from the ordinary rounded LPs. Every LP has
at most 1+2R/h distinct normalized gap values per option. -/
theorem recover_from_LPs [LinearOrder I]
    {E O : Type*} [Fintype E] [Fintype O] [Nonempty O]
    {slots : E → O → Slot I} {w : E → ℝ} {b : E → O → ℝ}
    {A : Probe I} {p : I → ℝ} {x : I → D → ℝ} {pad H bits : ℕ}
    (hw : ∀ e, 0 ≤ w e) (hp : LexMin (fun _ => True) (cost slots w b) p)
    (ex : Expansion p x) (hs : 16 * Fintype.card D ≤ rad pad)
    (hb : H ≤ 2^bits) (hstart : ∀ i, |p i| ≤ 9*rad H/16)
    (h : ℕ → ℝ) (hpos : ∀ j, 0 < h j) (hsize : ∀ j, 2 * h j ≤ rad j)
    (hsmall : ∀ j, Fintype.card I * (4 * h j) ≤ rad (j-pad) / 16)
    (lp : ∀ z j, LexMin (Box z (rad j)) (localCost slots w b z (rad j) (h j)) (A z j)) :
    recover A pad bits (Fintype.card I * Fintype.card D + 1) 0 H = p := by
  apply recover_exact ex _ hs hb hstart
  intro z j hin i
  exact (boxed_error hw (hpos j) (hsize j) hp (lp z j) hin i).trans (hsmall j)

end PriceGames.Scale
