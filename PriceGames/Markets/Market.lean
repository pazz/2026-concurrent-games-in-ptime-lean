import PriceGames.Foundations.Basic

/-!
**Stability of a market of unit-demand experts.**

The proof swaps two maximizers, with no derivatives or numerical tilt. In
particular the price error does not depend on the smallest expert weight.
-/

noncomputable section
open Finset
namespace PriceGames.Market
variable {I E O : Type*}

/-- The outside option or a signed coordinate. We use the sign of the utility slope. -/
inductive Slot (I : Type*) where
  | cash
  | up (i : I)
  | down (i : I)

def Slot.read (p : I → ℝ) : Slot I → ℝ
  | cash => 0
  | up i => p i
  | down i => -p i

/-- A gap in a finite collection of magnitudes. -/
theorem gap (S : Finset I) (x : I → ℝ) (r δ : ℝ) (hd : 0 < δ) :
    ∃ t : ℝ, r ≤ t ∧ t ≤ r + S.card * δ ∧
      ∀ i ∈ S, x i ≤ t ∨ t + δ ≤ x i := by
  classical
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    by_cases h : ∀ i ∈ S, x i ≤ r ∨ r + δ ≤ x i
    · exact ⟨r, le_rfl, le_add_of_nonneg_right (by positivity), h⟩
    push_neg at h
    obtain ⟨i, hi, _, hi'⟩ := h
    obtain ⟨t, ht, ht', hh⟩ := ih (S.erase i) (erase_ssubset hi) (r + δ)
    refine ⟨t, by linarith, ?_, ?_⟩
    · have hc : (S.card : ℝ) = (S.erase i).card + (1 : ℝ) := by
        exact_mod_cast (card_erase_add_one hi).symm
      rw [hc]
      linarith
    · intro j hj
      by_cases e : j = i
      · left; subst j; linarith
      · exact hh j (mem_erase.mpr ⟨e, hj⟩)

/-- Move only the coordinates whose displacements are above the gap. -/
def step (t h x : ℝ) : ℝ := if t < x then h else if t < -x then -h else 0

theorem step_neg {t : ℝ} (ht : 0 ≤ t) (h x : ℝ) :
    step t h (-x) = -step t h x := by
  unfold step
  split_ifs <;> linarith

theorem step_between {t h x : ℝ} (ht : 0 ≤ t) (hh : 0 < h)
    (hx : |x| ≤ t ∨ t + 4*h ≤ |x|) :
    (0 ≤ step t h x ∧ step t h x ≤ x) ∨
    (x ≤ step t h x ∧ step t h x ≤ 0) := by
  rcases le_total 0 x with hp | hp
  · left
    rw [abs_of_nonneg hp] at hx
    unfold step
    split_ifs <;> rcases hx with hx|hx <;> constructor <;> linarith
  · right
    rw [abs_of_nonpos hp] at hx
    unfold step
    split_ifs <;> rcases hx with hx|hx <;> constructor <;> linarith

/-- If one option moves more than another, the old-to-new utility changes are
separated by at least the gap. -/
theorem step_order {t h x y : ℝ} (ht : 0 ≤ t) (hh : 0 < h)
    (hx : |x| ≤ t ∨ t + 4*h ≤ |x|) (hy : |y| ≤ t ∨ t + 4*h ≤ |y|)
    (hxy : step t h y < step t h x) :
    step t h x - step t h y + 2*h ≤ x - y := by
  have aux : ∀ z : ℝ, (|z| ≤ t ∨ t + 4*h ≤ |z|) →
      (t < z → t + 4*h ≤ z) ∧ (t < -z → t + 4*h ≤ -z) := by
    intro z hz
    constructor
    · intro hz'
      rw [abs_of_pos (by linarith : 0 < z)] at hz
      exact hz.resolve_left (not_le.mpr hz')
    · intro hz'
      rw [abs_of_neg (by linarith : z < 0)] at hz
      exact hz.resolve_left (not_le.mpr hz')
  obtain ⟨px, nx⟩ := aux x hx
  obtain ⟨py, ny⟩ := aux y hy
  unfold step at hxy ⊢
  split_ifs at hxy ⊢ <;> first | linarith | (specialize px (by assumption); linarith) |
    (specialize ny (by assumption); linarith)

def jump (p q : I → ℝ) (t h : ℝ) (i : I) : ℝ := step t h (q i - p i)

theorem read_jump (s : Slot I) (p q : I → ℝ) {t h : ℝ} (ht : 0 ≤ t) :
    s.read (jump p q t h) = step t h (s.read q - s.read p) := by
  cases s with
  | cash => simp [Slot.read, step, not_lt.mpr ht]
  | up i => rfl
  | down i =>
    simp only [Slot.read, jump]
    rw [← step_neg ht, neg_sub, neg_sub_neg]

theorem read_gap (s : Slot I) (p q : I → ℝ) {t h : ℝ} (ht : 0 ≤ t)
    (hg : ∀ i, |q i - p i| ≤ t ∨ t + 4*h ≤ |q i - p i|) :
    |s.read q - s.read p| ≤ t ∨ t + 4*h ≤ |s.read q - s.read p| := by
  cases s with
  | cash => left; simpa [Slot.read]
  | up i => exact hg i
  | down i => simpa only [Slot.read, neg_sub_neg, abs_sub_comm (p i) (q i)] using hg i

theorem read_add (s : Slot I) (p v : I → ℝ) :
    s.read (p + v) = s.read p + s.read v := by
  cases s <;> simp [Slot.read, neg_add, add_comm]

theorem read_sub (s : Slot I) (p v : I → ℝ) :
    s.read (p - v) = s.read p - s.read v := by
  cases s <;> simp [Slot.read, sub_eq_add_neg, add_comm]

variable [Fintype O] [Nonempty O]

def utility (s : O → Slot I) (b : O → ℝ) (p : I → ℝ) :=
  topVal (fun o => b o + (s o).read p)

/-- Compare the maximizing pair after the move with the original pair in the
same or the opposite order. -/
theorem exchange (s : O → Slot I) (b c : O → ℝ) (p q : I → ℝ)
    {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h)
    (hg : ∀ i, |q i - p i| ≤ t ∨ t + 4*h ≤ |q i - p i|)
    (hb : ∀ o, |c o - b o| ≤ h) :
    utility s b (p + jump p q t h) + utility s c (q - jump p q t h) ≤
    utility s b p + utility s c q := by
  let v := jump p q t h
  obtain ⟨i, hi⟩ := topVal_at (fun o => b o + (s o).read (p + v))
  obtain ⟨j, hj⟩ := topVal_at (fun o => c o + (s o).read (q - v))
  have left (o : O) : b o + (s o).read p ≤ utility s b p :=
    le_topVal (fun k => b k + (s k).read p) o
  have right (o : O) : c o + (s o).read q ≤ utility s c q :=
    le_topVal (fun k => c k + (s k).read q) o
  change topVal _ + topVal _ ≤ _
  rw [← hi, ← hj, read_add, read_sub]
  by_cases hle : (s i).read v ≤ (s j).read v
  · linarith only [left i, right j, hle]
  · have he := lt_of_not_ge hle
    dsimp [v] at he
    rw [read_jump _ _ _ ht, read_jump _ _ _ ht] at he
    have hstep := step_order ht hh (read_gap (s i) p q ht hg) (read_gap (s j) p q ht hg) he
    rw [← read_jump (s i) _ _ ht, ← read_jump (s j) _ _ ht] at hstep
    dsimp [v]
    linarith only [left j, right i, (abs_le.mp (hb i)).1, (abs_le.mp (hb j)).2, hstep]

variable [Fintype E]

def cost (s : E → O → Slot I) (w : E → ℝ) (b : E → O → ℝ) (p : I → ℝ) :=
  ∑ e, w e * utility (s e) (b e) p

/-- Feasible set closed under coordinatewise interpolation, in particular
a product of intervals or the whole space. -/
def IsBox (B : (I → ℝ) → Prop) : Prop :=
  ∀ p q, B p → B q → ∀ x, (∀ i, (p i ≤ x i ∧ x i ≤ q i) ∨
                                   (q i ≤ x i ∧ x i ≤ p i)) → B x

variable [LinearOrder I]

structure LexMin (B : (I → ℝ) → Prop) (F : (I → ℝ) → ℝ) (p : I → ℝ) : Prop where
  mem : B p
  opt : ∀ x, B x → F p ≤ F x
  lex : ∀ x, B x → F x ≤ F p → ∀ i, (∀ j, j < i → x j = p j) → p i ≤ x i

/-- Equal-cost opposite moves from two lexicographic minima must vanish. -/
theorem no_move [Fintype I] {B D : (I → ℝ) → Prop}
    {F G : (I → ℝ) → ℝ} {p q v : I → ℝ}
    (hp : LexMin B F p) (hq : LexMin D G q)
    (ha : B (p+v)) (hb : D (q-v)) (hc : F (p+v) + G (q-v) ≤ F p + G q) :
    ∀ i, v i = 0 := by
  classical
  have h1 := hp.opt _ ha
  have h2 := hq.opt _ hb
  by_contra! bad
  let S := univ.filter (fun i => v i ≠ 0)
  have hs : S.Nonempty := by
    obtain ⟨i, hi⟩ := bad
    exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
  let i := S.min' hs
  have he : ∀ j, j < i → v j = 0 := by
    intro j hj
    by_contra h
    exact (not_le.mpr hj) (min'_le _ j (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hu := hp.lex _ ha (by linarith) i (by intro j hj; simp [he j hj])
  have hv := hq.lex _ hb (by linarith) i (by intro j hj; simp [he j hj])
  have hi : v i ≠ 0 := (mem_filter.mp (min'_mem S hs)).2
  simp only [Pi.add_apply, Pi.sub_apply] at hu hv
  exact hi (by linarith)

theorem stability_of_moves [Fintype I] {B D : (I → ℝ) → Prop}
    {s : E → O → Slot I} {w : E → ℝ} {b c : E → O → ℝ} {p q : I → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hp : LexMin B (cost s w b) p) (hq : LexMin D (cost s w c) q)
    {h : ℝ} (hh : 0 < h) (hb : ∀ e o, |c e o - b e o| ≤ h)
    (moves : ∀ t, 0 ≤ t → (∀ i, |q i - p i| ≤ t ∨ t + 4*h ≤ |q i - p i|) →
      B (p + jump p q t h) ∧ D (q - jump p q t h)) :
    ∀ i, |q i - p i| ≤ Fintype.card I * (4*h) := by
  obtain ⟨t, ht, ht', hg⟩ := gap univ (fun i => |q i - p i|) 0 (4*h) (by positivity)
  simp only [card_univ, zero_add] at ht'
  simp only [mem_univ, forall_true_left] at hg
  let v := jump p q t h
  obtain ⟨ha, hd⟩ := moves t ht hg
  have hc : cost s w b (p+v) + cost s w c (q-v) ≤ cost s w b p + cost s w c q := by
    unfold cost
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro e _
    rw [← mul_add, ← mul_add]
    exact mul_le_mul_of_nonneg_left (exchange (s e) (b e) (c e) p q ht hh hg (hb e)) (hw e)
  have hv := no_move hp hq ha hd hc
  intro i
  refine le_trans ?_ ht'
  have hi := hv i
  simp only [v, jump, step] at hi
  rw [abs_le]
  split_ifs at hi <;> constructor <;> linarith

omit [LinearOrder I] in
theorem jump_between {p q : I → ℝ} {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h)
    (hg : ∀ i, |q i - p i| ≤ t ∨ t + 4*h ≤ |q i - p i|)
    (i : I) :
    ((p i ≤ (p + jump p q t h) i ∧ (p + jump p q t h) i ≤ q i) ∨
     (q i ≤ (p + jump p q t h) i ∧ (p + jump p q t h) i ≤ p i)) ∧
    ((p i ≤ (q - jump p q t h) i ∧ (q - jump p q t h) i ≤ q i) ∨
     (q i ≤ (q - jump p q t h) i ∧ (q - jump p q t h) i ≤ p i)) := by
  simp only [Pi.add_apply, Pi.sub_apply, jump]
  rcases step_between ht hh (hg i) with h|h
  · constructor <;> left <;> constructor <;> linarith
  · constructor <;> right <;> constructor <;> linarith

theorem price_stability [Fintype I] {B : (I → ℝ) → Prop} (box : IsBox B)
    {s : E → O → Slot I} {w : E → ℝ} {b c : E → O → ℝ} {p q : I → ℝ}
    (hw : ∀ e, 0 ≤ w e) (hp : LexMin B (cost s w b) p) (hq : LexMin B (cost s w c) q)
    {h : ℝ} (hh : 0 < h) (hb : ∀ e o, |c e o - b e o| ≤ h) :
    ∀ i, |q i - p i| ≤ Fintype.card I * (4*h) := by
  apply stability_of_moves hw hp hq hh hb
  intro t ht hg
  exact ⟨box _ _ hp.mem hq.mem _ (fun i => (jump_between ht hh hg i).1),
    box _ _ hp.mem hq.mem _ (fun i => (jump_between ht hh hg i).2)⟩

end PriceGames.Market
