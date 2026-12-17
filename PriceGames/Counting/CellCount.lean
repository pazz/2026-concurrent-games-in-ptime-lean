import PriceGames.Counting.Cells

/-! One compressed conjunction counts a cell of the entire history. -/
noncomputable section
namespace PriceGames.Cells
open Finset Binary Count
open scoped Classical

variable {F L : Type*} {S : Finset ℝ} {m K J B P : ℕ}

def test (r : Cell F S) (z : F × Bool) : Bin S := if z.2 then r z.1 else upper (r z.1)

def threshold (r : Cell F S) (z : F × Bool) : ℝ :=
  match test r z with
  | none => 0
  | some t => -t.val

def compare (r : Cell F S) (a : Score L F) : Score L (F × Bool) :=
  fun x z => if (test r z).isSome then a x z.1 else 0

def sense (r : Cell F S) (z : F × Bool) : Bool :=
  if (test r z).isSome then z.2 else true

theorem test_eq (r : Cell F S) (a : Score L F) (x : L → Mask m K) (z : F × Bool) :
    (decide (0 ≤ threshold r z + Count.eval (compare r a) x z) = sense r z) ↔
    optional (test r z) (Count.eval a x z.1) z.2 := by
  cases he : test r z with
  | none => simp [threshold,compare,sense,Count.eval,he,optional]
  | some t =>
    have hh : Count.eval (compare r a) x z = Count.eval a x z.1 := by
      simp [Count.eval,compare,he]
    rw [hh]
    simp [threshold,sense,he,optional]

theorem tests (r : Cell F S) (a : Score L F) (x : L → Mask m K) :
    allowed (compare r a) (threshold r) (sense r) x ↔ locate S (Count.eval a x) = r := by
  simp only [allowed,test_eq,funext_iff,locate,bin_iff,two_tests]
  exact ⟨fun h f => ⟨h (f,true),h (f,false)⟩,fun h z => by
    rcases z with ⟨f,_|_⟩
    · exact (h f).2
    · exact (h f).1⟩

theorem small (r : Cell F S) (hs : ∀ t ∈ S, Sparse J B t) :
    ∀ z, Sparse J B (threshold r z) := by
  intro z
  unfold threshold
  cases test r z with
  | none => exact Sparse.zero _ _
  | some t => exact (hs _ t.property).neg

theorem bounded (r : Cell F S) {a : Score L F} (ha : ∀ x f, |a x f| ≤ (P:ℤ)) :
    ∀ x z, |compare r a x z| ≤ (P:ℤ) := by
  intro x z
  unfold compare
  split
  · exact ha _ _
  · simp

variable [Fintype F] [DecidableEq F] [Fintype L] [DecidableEq L]

def count (m K : ℕ) (a : Score L F) (r : Cell F S) :=
  (univ.filter (fun x : L → Mask m K => locate S (Count.eval a x) = r)).card

theorem by_runs (r : Cell F S) {a : Score L F} (ha : ∀ x f, |a x f| ≤ (P:ℤ))
    (hs : ∀ t ∈ S, Sparse J B t) (m K : ℕ) :
    ∃ (rs : Runs (F × Bool → ℤ)) (z : F × Bool → ℤ),
      rs.length ≤ 2 * (Fintype.card (F × Bool) * B) + 1 ∧ (expand rs).length = m ∧
      (∀ f, |z f| ≤ ((B+P:ℕ):ℤ)+1) ∧
      cost rs ≤ (2 * (Fintype.card (F × Bool) * B) + 1) * (1+2*width m) ∧
      solve K (B+P) (compare r a) rs z (sense r) = count m K a r := by
  obtain ⟨rs,z,h1,h2,h3,h4,h5⟩ := representation (bounded r ha) (small r hs) (sense r) m K
  refine ⟨rs,z,h1,h2,h3,h4,?_⟩
  rw [h5,count,card_filter]
  apply sum_congr rfl
  intro x _
  simp only [tests]

/-- The table has one value per cell. Only nonempty cells matter. -/
theorem table_sum (a : Score L F) (v : (L → Mask m K) → ℝ)
    (same : ∀ x y, Same S (Count.eval a x) (Count.eval a y) → v x = v y) :
    ∃ w : Cell F S → ℝ, (∀ x, w (locate S (Count.eval a x)) = v x) ∧
      (∑ x, v x) = ∑ r, (count m K a r : ℝ) * w r := by
  let g := fun x : L → Mask m K => locate S (Count.eval a x)
  let w := fun r : Cell F S => if h : ∃ x, g x = r then v (Classical.choose h) else 0
  have hw (x : L → Mask m K) : w (g x) = v x := by
    have hx : ∃ y, g y = g x := ⟨x,rfl⟩
    rw [show w (g x) = v (Classical.choose hx) from dif_pos hx]
    exact same _ _ ((locate_iff _ _ _).mp (Classical.choose_spec hx))
  refine ⟨w,hw,?_⟩
  rw [← sum_fiberwise univ g v]
  apply sum_congr rfl
  intro r _
  let T := univ.filter (fun x => g x = r)
  have he : (∑ x ∈ T, v x) = ∑ _ ∈ T, w r := by
    apply sum_congr rfl
    intro x hx
    exact (hw x).symm.trans (congrArg w (mem_filter.mp hx).2)
  rw [he,sum_const,nsmul_eq_mul]
  rfl

end PriceGames.Cells
