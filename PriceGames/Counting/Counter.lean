import PriceGames.Counting.Split

/-!
Count a conjunction of signed inequalities. The variables are sparse
binary masks. Each inequality can be reversed (complemented), so an open
and a closed end of a cell need no special treatment.
-/
noncomputable section
namespace PriceGames.Count
open Finset Binary
open scoped Classical

variable {L F : Type*} {K H n J B P : ℕ}

def eval (a : Score L F) (x : L → Mask n K) (f : F) : ℝ :=
  ∑ i, (2:ℝ)^i.val * (a (emit x i) f:ℝ)

def allowed (a : Score L F) (b : F → ℝ) (sense : F → Bool) (x : L → Mask n K) :=
  ∀ f, decide (0 ≤ b f + eval a x f) = sense f

def clip (H : ℕ) (z : ℤ) : ℤ := min (H:ℤ) (max (-H-1 : ℤ) z)

theorem clip_bound (H : ℕ) (z : ℤ) : |clip H z| ≤ (H:ℤ)+1 := by
  rw [abs_le]
  unfold clip
  omega

theorem clip_ok (z : ℤ) (v : Band H) :
    (0 ≤ v.val + clip H z) ↔ 0 ≤ v.val + z := by
  have := mem_Icc.mp v.property
  unfold clip
  omega

variable {c : Tape F n} {b : F → ℝ} {a : Score L F} {top : F → ℤ} {sense : F → Bool}

theorem Cuts.eqn (hc : Cuts J B b c top) (a : Score L F) (x : L → Mask n K) (f : F) :
    b f + eval a x f = ((score a c (emit x) f + 2^n * top f : ℤ):ℝ) := by
  rw [(hc f).exact]
  unfold eval score
  push_cast
  simp only [mul_add,sum_add_distrib]
  ring

theorem Cuts.passes (hc : Cuts J B b c top) (a : Score L F) (x : L → Mask n K)
    (sense : F → Bool) : Count.passes a c top sense (emit x) ↔ allowed a b sense x := by
  have he (f : F) : (0 ≤ b f + eval a x f) ↔ 0 ≤ score a c (emit x) f + 2^n * top f := by
    rw [hc.eqn]
    exact Int.cast_nonneg
  simp only [Count.passes,allowed,he]

theorem Cuts.bound (hc : Cuts J B b c top) (ha : ∀ x f, |a x f| ≤ (P:ℤ))
    (i : Fin n) (x : Bits L) (f : F) : |c i f + a x f| ≤ ((B+P:ℕ):ℤ) := by
  rw [Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hc.column i f) (ha x f))

variable [Fintype L] [Fintype F] [DecidableEq L] [DecidableEq F]

def solve (K H : ℕ) (a : Score L F) (rs : Runs (F → ℤ)) (z : F → ℤ) (sense : F → Bool) :=
  execute (reader K H a) rs (start L F K H) (accept K H z sense)

theorem compressed_count (ha : ∀ x f, |a x f| ≤ (P:ℤ)) (hc : Cuts J B b c top)
    (sense : F → Bool) (K : ℕ) {rs : Runs (F → ℤ)} (h : expand rs = List.ofFn c) :
    solve K (B+P) a rs (fun f => clip (B+P) (top f)) sense =
      ∑ x : L → Mask n K, if allowed a b sense x then 1 else 0 := by
  have he : accept (L:=L) K (B+P) (fun f => clip (B+P) (top f)) sense =
      accept K (B+P) top sense := by
    funext q
    simp only [accept,clip_ok]
  unfold solve
  rw [he,masks_count _ _ _ _ (hc.bound ha) h]
  apply sum_congr rfl
  intro x _
  simp only [hc.passes a x sense]

/-- Each tape has short run length, polynomially bounded carries and
a small final offset at every comparison. -/
theorem representation (ha : ∀ x f, |a x f| ≤ (P:ℤ)) (hb : ∀ f, Sparse J B (b f))
    (sense : F → Bool) (n K : ℕ) :
    ∃ (rs : Runs (F → ℤ)) (z : F → ℤ),
      rs.length ≤ 2 * (Fintype.card F * B) + 1 ∧ (expand rs).length = n ∧
      (∀ f, |z f| ≤ ((B+P:ℕ):ℤ)+1) ∧
      cost rs ≤ (2 * (Fintype.card F * B) + 1) * (1+2*width n) ∧
      solve K (B+P) a rs z sense =
        ∑ x : L → Mask n K, if allowed a b sense x then 1 else 0 := by
  obtain ⟨c,top,hc⟩ := cut_exists hb n
  let rs := pack 0 0 (List.ofFn c)
  have he : expand rs = List.ofFn c := by simp [rs,unpack]
  have hlen : (expand rs).length = n := by simp [he]
  refine ⟨rs,_,hc.runs,hlen,fun _ => clip_bound _ _,?_,compressed_count ha hc sense K he⟩
  apply (cost_le rs).trans
  rw [hlen]
  exact Nat.mul_le_mul_right _ hc.runs

end PriceGames.Count
