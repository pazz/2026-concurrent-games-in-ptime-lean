import PriceGames.Counting.SparseWords.Sparse

/-!
Section 4. The rounding here is for the proof with exact local signs.
First truncate a positive real to k significant bits, without limiting the
exponent. Only after proving the slope bounds do we impose the search grid.
-/
noncomputable section
namespace PriceGames.Rises

/-- Exponent of the leading one. Only positive arguments are used. -/
def first (t : ℝ) : ℤ :=
  if h : 0 < t then (exists_mem_Ico_zpow h (show (1:ℝ) < 2 by norm_num)).choose else 0

def lastExp (k : ℕ) (t : ℝ) : ℤ := first t - ((k-1 : ℕ) : ℤ)
def step (k : ℕ) (t : ℝ) : ℝ := 2 ^ lastExp k t
def mant (k : ℕ) (t : ℝ) : ℕ := ⌊t / step k t⌋₊
def truncate (k : ℕ) (t : ℝ) : ℝ := (mant k t : ℝ) * step k t

variable {k N H : ℕ} {t d δ g : ℝ}

theorem first_spec (ht : 0 < t) : (2:ℝ)^first t ≤ t ∧ t < 2^first t * 2 := by
  rw [first, dif_pos ht]
  have h := (exists_mem_Ico_zpow ht (show (1:ℝ) < 2 by norm_num)).choose_spec
  rw [Set.mem_Ico, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), zpow_one] at h
  exact h

theorem step_pos (k : ℕ) (t : ℝ) : 0 < step k t := by exact zpow_pos (by norm_num : (0:ℝ) < 2) _

theorem step_eq (k : ℕ) (t : ℝ) : step k t = (2:ℝ)^first t / 2^(k-1) := by
  rw [step, lastExp, zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]

theorem mant_lt (ht : 0 < t) (hk : 0 < k) : mant k t < 2^k := by
  have hp := step_pos k t
  apply (Nat.floor_lt (div_nonneg ht.le hp.le)).mpr
  push_cast
  rw [div_lt_iff₀ hp,step_eq,show (2:ℝ)^k = 2^(k-1)*2 by
    rw [← pow_succ,Nat.sub_add_cancel hk]]
  convert (first_spec ht).2 using 1
  field_simp
  ring

/-- The discarded tail is strictly smaller than the last place retained. -/
theorem tail (ht : 0 < t) (k : ℕ) :
    0 ≤ t - truncate k t ∧ t - truncate k t < step k t := by
  have hp := step_pos k t
  have lo := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg ht.le hp.le))
  have hi := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (t / step k t))
  unfold truncate mant
  constructor <;> linarith only [lo,hi]

theorem relative_loss (ht : 0 < t) (k : ℕ) :
    0 ≤ (t - truncate k t) / t ∧ (t - truncate k t) / t < 1 / 2^(k-1) := by
  refine ⟨div_nonneg (tail ht k).1 ht.le,(div_lt_iff₀ ht).mpr ((tail ht k).2.trans_le ?_)⟩
  rw [step_eq, div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right (first_spec ht).1 (by positivity)

/-- The decrease in slope is the relative loss times the unrounded slope.
This lemma makes no assumption about how the rise was rounded. -/
theorem slope_drop {Δ : ℝ} (hd : 0 < d) (ht : 0 < t) (hu : t/d ≤ 2)
    (down : Δ ≤ t) (loss : (t-Δ)/t ≤ δ/(2*N)) :
    0 ≤ (t-Δ)/d ∧ (t-Δ)/d ≤ δ/N := by
  have h := div_nonneg (sub_nonneg.mpr down) ht.le
  refine ⟨div_nonneg (sub_nonneg.mpr down) hd.le, ?_⟩
  calc
    (t-Δ)/d = (t-Δ)/t * (t/d) := by field_simp
    _ ≤ δ/(2*N) * 2 := mul_le_mul loss hu (by positivity) (h.trans loss)
    _ = δ/N := by ring

structure Precision (N k : ℕ) (δ : ℝ) : Prop where
  states : 0 < N
  pos : 0 < δ
  small : δ ≤ 1
  enough : 4*(N:ℝ) ≤ δ*2^k

theorem Precision.two (h : Precision N k δ) : 2 ≤ k := by
  by_contra! bad
  have he := h.enough
  have hk : (2:ℝ)^k ≤ 2 := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show k ≤ 1 by omega)
  have hh := mul_le_mul_of_nonneg_left hk h.pos.le
  have hn : (1:ℝ) ≤ N := by exact_mod_cast h.states
  linarith [h.small]

theorem Precision.allowed (h : Precision N k δ) : 1 / (2:ℝ)^(k-1) ≤ δ/(2*N) := by
  have hn := h.states
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := h.enough
  rw [show (2:ℝ)^k = 2^(k-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (show 1 ≤ k from le_trans (by decide) h.two)]] at he
  linarith only [he]

/-- The unrounded rise on the j-th gap, indexed from zero. -/
def target (N j : ℕ) (δ d : ℝ) := (1 + ((j:ℝ)+1)*δ/N)*d

theorem Precision.range (h : Precision N k δ) {j : ℕ} (hj : j < N) :
    0 ≤ (j:ℝ)*δ/N ∧ ((j:ℝ)+1)*δ/N ≤ δ := by
  have hd := h.pos
  have hn : 0 < (N:ℝ) := by exact_mod_cast h.states
  have hj' : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
  exact ⟨by positivity,(div_le_iff₀ hn).mpr (by rw [mul_comm δ]; gcongr)⟩

theorem target_pos (hδ : 0 < δ) (hd : 0 < d) (N j : ℕ) :
    0 < target N j δ d := by unfold target; positivity

/-- The upper endpoint on one gap is the lower endpoint on the next. -/
theorem Precision.slope (h : Precision N k δ) {j : ℕ} (hj : j < N) (hd : 0 < d) :
    1 + (j:ℝ)*δ/N ≤ truncate k (target N j δ d)/d ∧
    truncate k (target N j δ d)/d ≤ 1 + ((j:ℝ)+1)*δ/N := by
  have ht := target_pos h.pos hd N j
  have eq : target N j δ d/d = 1 + ((j:ℝ)+1)*δ/N := mul_div_cancel_right₀ _ hd.ne'
  have hu : target N j δ d/d ≤ 2 := by rw [eq]; linarith [(h.range hj).2,h.small]
  have drop := slope_drop hd ht hu (sub_nonneg.mp (tail ht k).1)
    ((relative_loss ht k).2.le.trans h.allowed)
  rw [sub_div,eq,add_mul,one_mul,add_div] at drop
  rw [add_mul,one_mul,add_div]
  constructor <;> linarith only [drop.1,drop.2]

/-- Dropping all bits below g is the same as rounding down to the grid. -/
def snap (g t : ℝ) := (⌊t/g⌋₊:ℝ)*g

theorem snap_loss (hg : 0 < g) (ht : 0 ≤ t) :
    0 ≤ t - snap g t ∧ t - snap g t < g := by
  have lo := (le_div_iff₀ hg).mp (Nat.floor_le (div_nonneg ht hg.le))
  have hi := (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one (t/g))
  unfold snap
  constructor <;> linarith only [lo,hi]

/-- If the last bit is above the grid, the entire short mantissa survives.
Otherwise the retained integer is smaller than 2^k. -/
theorem snap_sparse (hg : 0 < g) (grid : g*2^H = 1)
    (hk : 2 ≤ k) (ht : 0 < t) (ht' : t ≤ 2) :
    Sparse (H+k) k (snap g (truncate k t)/g) := by
  have hm := mant_lt (k:=k) ht (by omega)
  have hs := step_pos k t
  have hp : 0 ≤ truncate k t := mul_nonneg (by positivity) hs.le
  rw [snap,mul_div_cancel_right₀ _ hg.ne']
  by_cases h : step k t < g
  · have hv : ⌊truncate k t/g⌋₊ < 2^k := by
      apply (Nat.floor_lt (div_nonneg hp hg.le)).mpr
      push_cast
      rw [div_lt_iff₀ hg,truncate]
      have hm' : (mant k t:ℝ) < 2^k := by exact_mod_cast hm
      exact (mul_lt_mul_of_pos_right hm' hs).trans_le (mul_le_mul_of_nonneg_left h.le (by positivity))
    simpa using (Sparse.mantissa 0 k _ hv).enlarge (J':=H+k) (by omega) le_rfl
  · let e := lastExp k t + H
    have he : (2:ℝ)^e = step k t / g := by
      rw [show e = lastExp k t + (H:ℤ) from rfl,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
          zpow_natCast,eq_div_iff hg.ne',step,mul_assoc,mul_comm _ g,grid,mul_one]
    have hz : 0 ≤ e := by
      apply (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      rw [zpow_zero,he]
      exact (one_le_div hg).mpr (not_lt.mp h)
    have htop : first t ≤ 1 := by
      apply (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
      rw [zpow_one]
      exact (first_spec ht).1.trans ht'
    have eq : truncate k t/g = ((mant k t * 2^e.toNat : ℕ) : ℝ) := by
      push_cast
      rw [truncate,mul_div_assoc,← he,← zpow_natCast,Int.toNat_of_nonneg hz]
    rw [eq,Nat.floor_natCast]
    push_cast
    exact (Sparse.mantissa e.toNat k _ hm).enlarge (by unfold e lastExp; omega) le_rfl

end PriceGames.Rises
