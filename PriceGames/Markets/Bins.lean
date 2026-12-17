import PriceGames.Markets.Resolve
import PriceGames.Markets.Compact
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
Only bounded integer gaps need to enter an LP. Group equal local
objectives by their slopes and clipped, discretized losses, and rescale
the price displacement into integer grid units.
-/
noncomputable section
namespace PriceGames.Local
open Market Scale Finset
variable {I O E F : Type*} {r : ℕ} {h : ℝ}

abbrev Tag (I : Type*) := Option (Bool × I)
abbrev Key (I O : Type*) (r : ℕ) := O → Tag I × Fin (2*r+1)

def tag : Slot I → Tag I
  | .cash => none
  | .up i => some (true,i)
  | .down i => some (false,i)

def untag : Tag I → Slot I
  | none => .cash
  | some (true,i) => .up i
  | some (false,i) => .down i

@[simp] theorem untag_tag (s : Slot I) : untag (tag s) = s := by cases s <;> rfl

def bin (r : ℕ) (h a : ℝ) : Fin (2*r+1) :=
  ⟨min (2*r) ⌊a/h⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

theorem le_bin (hp : 0 < h) {a : ℝ} (ha : 0 ≤ a) (m : Fin (2*r+1)) :
    m.val ≤ (bin r h a).val ↔ (m.val:ℝ)*h ≤ a := by
  change m.val ≤ min _ _ ↔ _
  rw [le_min_iff, and_iff_right (Nat.le_of_lt_succ m.isLt),
    Nat.le_floor_iff (div_nonneg ha hp.le), le_div_iff₀ hp]

theorem bin_exact (r : ℕ) (hp : 0 < h) {a : ℝ} (ha : 0 ≤ a) :
    min (2*((r:ℝ)*h)) (floorGap h a) = (bin r h a).val * h := by
  unfold bin floorGap
  dsimp
  rw [← Int.natCast_floor_eq_floor (div_nonneg ha hp.le)]
  push_cast
  rw [min_mul_of_nonneg _ _ hp.le]
  ring_nf

variable [Fintype O] [Nonempty O]

def key (r : ℕ) (h : ℝ) (z : I → ℝ) (s : O → Slot I) (b : O → ℝ) : Key I O r :=
  fun o => (tag (s o),bin r h (loss s b z o))

def plane (f : Key I O r) (o : O) := untag (f o).1
def constant (f : Key I O r) (o : O) : ℝ := -((f o).2.val:ℝ)

def lift (z : I → ℝ) (h : ℝ) (y : I → ℝ) := fun i => z i + h*y i

theorem top_scale (hp : 0 < h) (f : O → ℝ) :
    topVal (fun o => h * f o) = h * topVal f := by
  refine le_antisymm (topVal_le fun o => mul_le_mul_of_nonneg_left (le_topVal _ o) hp.le) ?_
  obtain ⟨o,ho⟩ := topVal_at f
  rw [← ho]
  exact le_topVal (fun o => h * f o) o

theorem key_value (r : ℕ) (hp : 0 < h) (s : O → Slot I) (b : O → ℝ) (z y : I → ℝ) :
    localValue s b z (r*h) h (lift z h y) =
      h * utility (plane (key r h z s b)) (constant (key r h z s b)) y := by
  unfold utility localValue
  rw [← top_scale hp]
  apply congrArg topVal
  funext o
  have hl : 0 ≤ loss s b z o := sub_nonneg.mpr
    (le_topVal (fun o => b o + (s o).read z) o)
  have hr : (s o).read (lift z h y - z) = h * (s o).read y := by
    cases s o <;> simp [Slot.read,lift]
  rw [hr,bin_exact r hp hl]
  simp only [plane,constant,key,untag_tag]
  ring

section Group
variable [Fintype E] [Fintype F] [DecidableEq F]

def mass (w : E → ℝ) (g : E → F) (a : F) : ℝ :=
  ∑ e ∈ univ.filter (fun e => g e = a), w e

theorem sum_mass (w : E → ℝ) (g : E → F) (v : F → ℝ) :
    (∑ e, w e * v (g e)) = ∑ f, mass w g f * v f := by
  rw [← Finset.sum_fiberwise univ g (fun e => w e * v (g e))]
  apply sum_congr rfl
  intro f _
  rw [mass,sum_mul]
  exact sum_congr rfl (fun e he => by rw [(mem_filter.mp he).2])

end Group

variable [Fintype I] [LinearOrder I] [DecidableEq O] [Fintype E]

omit [LinearOrder I] [Nonempty O] in
theorem key_count (I O : Type*) [Fintype I] [Fintype O] [DecidableEq O] (r : ℕ) :
    Fintype.card (Key I O r) =
      ((2*Fintype.card I + 1)*(2*r+1))^Fintype.card O := by
  simp [Key,Tag,Fintype.card_fun,Fintype.card_option]

def weights (s : E → O → Slot I) (w : E → ℝ) (b : E → O → ℝ)
    (z : I → ℝ) (r : ℕ) (h : ℝ) := mass w (fun e => key r h z (s e) (b e))

theorem key_cost (r : ℕ) (hp : 0 < h) (s : E → O → Slot I) (w : E → ℝ)
    (b : E → O → ℝ) (z y : I → ℝ) :
    localCost s w b z (r*h) h (lift z h y) =
      h * cost plane (weights s w b z r h) constant y := by
  unfold localCost cost weights
  rw [← sum_mass w _ (fun f => utility (plane f) (constant f) y),mul_sum]
  apply sum_congr rfl
  intro e _
  rw [key_value _ hp]
  ring

theorem box_compact (r : ℕ) (I : Type*) :
    IsCompact {x : I → ℝ | Box 0 (r:ℝ) x} := by
  have he : {x : I → ℝ | Box 0 (r:ℝ) x} =
      Set.Icc (fun _ => -(r:ℝ)) (fun _ => (r:ℝ)) := by
    ext x
    simp only [Set.mem_setOf_eq,Box,Pi.zero_apply,sub_zero,abs_le,Set.mem_Icc,Pi.le_def,
      forall_and]
  rw [he]
  exact isCompact_Icc

/-- The only optimization problem needed at a given scale. -/
theorem small_exists (v : Key I O r → ℝ) :
    ∃ y, LexMin (Box 0 r) (cost plane v constant) y :=
  compact_lex (box_compact _ _) ⟨0,by intro i; simp⟩ (continuous_cost _ _ _)

def small (v : Key I O r → ℝ) := Classical.choose (small_exists v)

theorem small_spec (v : Key I O r → ℝ) :
    LexMin (Box 0 r) (cost plane v constant) (small v) :=
  Classical.choose_spec (small_exists v)

omit [Fintype I] in
theorem translate {F G : (I → ℝ) → ℝ} {z y : I → ℝ} (hp : 0 < h)
    (hy : LexMin (Box 0 r) G y)
    (he : ∀ x, F (lift z h x) = h * G x) : LexMin (Box z (r*h)) F (lift z h y) := by
  have back (x : I → ℝ) (hx : Box z (r*h) x) :
      ∃ u, Box 0 r u ∧ x = lift z h u := by
    refine ⟨fun i => (x i - z i)/h,?_,?_⟩
    · intro i
      simp only [Pi.zero_apply, sub_zero, abs_div, abs_of_pos hp]
      exact (div_le_iff₀ hp).mpr (hx i)
    · funext i
      simp [lift,mul_div_cancel₀ _ hp.ne']
  refine ⟨?_,?_,?_⟩
  · intro i
    have h1 := hy.mem i
    simp only [Pi.zero_apply, sub_zero] at h1
    simp only [lift,add_sub_cancel_left,abs_mul,abs_of_pos hp]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h1 hp.le
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := back x hx
    rw [he,he]
    exact mul_le_mul_of_nonneg_left (hy.opt u hu) hp.le
  · intro x hx hl i hprev
    obtain ⟨u,hu,rfl⟩ := back x hx
    rw [he,he] at hl
    have hle := hy.lex _ hu (le_of_mul_le_mul_left hl hp) i (fun j hj =>
      mul_left_cancel₀ hp.ne' (add_left_cancel (hprev j hj)))
    exact add_le_add_left (mul_le_mul_of_nonneg_left hle hp.le) (z i)

def probe (s : E → O → Slot I) (w : E → ℝ) (b : E → O → ℝ) (B : ℕ) : Probe I :=
  fun z j =>
    let r := rangeSize (Fintype.card I) B j
    let q := mesh (Fintype.card I) B j
    lift z q (small (weights s w b z r q))

theorem probe_spec (s : E → O → Slot I) (w : E → ℝ) (b : E → O → ℝ)
    (B : ℕ) (z : I → ℝ) (j : ℕ) :
    LexMin (Box z (rad j)) (localCost s w b z (rad j) (mesh (Fintype.card I) B j))
      (probe s w b B z j) := by
  rw [← range_eq (Fintype.card I) B j]
  exact translate (mesh_pos _ B j) (small_spec _) (key_cost _ (mesh_pos _ B j) s w b z)

theorem via_small {s : E → O → Slot I} {w : E → ℝ} {b : E → O → ℝ}
    {J B : ℕ} {p : I → ℝ} (hw : ∀ e, 0 ≤ w e)
    (hp : LexMin (fun _ => True) (cost s w b) p) (hs : ∀ i, Sparse J B (p i)) :
    solve (probe s w b B) J B = p :=
  solve_exact hw hp hs (probe_spec _ _ _ _)

end PriceGames.Local
