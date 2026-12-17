import PriceGames.Counting.Carry
import PriceGames.Counting.Runs
import PriceGames.Counting.Codes

/-!
All intermediate matrix entries have short binary representations, even
for a product computed starting at an arbitrary intermediate state.
-/
namespace PriceGames.Count
open Binary Finset
variable {L F : Type*} {K H n : ℕ}

def Modest (K : ℕ) (w : Word L n) := ∀ l, usage w l ≤ K

def emit (x : L → Mask n K) : Word L n := fun i l => decide (i ∈ (x l).val)

def collect (w : Word L n) (l : L) := univ.filter fun i => w i l = true

theorem used (w : Word L n) (l : L) : (collect w l).card = usage w l := by
  unfold collect usage
  rw [card_filter]
  apply sum_congr rfl
  intro i _
  cases w i l <;> rfl

theorem collect_emit (x : L → Mask n K) (l : L) : collect (emit x) l = (x l).val := by
  ext i
  simp [collect,emit]

theorem emit_ok (x : L → Mask n K) : Modest K (emit x) := fun l => by
  rw [← used,collect_emit]
  exact (x l).property

def bijection (L : Type*) (n K : ℕ) : (L → Mask n K) ≃ {w : Word L n // Modest K w} where
  toFun x := ⟨emit x,emit_ok x⟩
  invFun w l := ⟨collect w.val l,by rw [used]; exact w.property l⟩
  left_inv x := funext fun l => Subtype.ext (collect_emit x l)
  right_inv w := by
    apply Subtype.ext
    funext i l
    simp [emit,collect]

variable [Fintype L] [DecidableEq L]

theorem sum_valid {f : Word L n → ℕ} (h : ∀ w, f w ≠ 0 → Modest K w) :
    ∑ w, f w = ∑ x : L → Mask n K, f (emit x) := by
  classical
  let S := univ.filter (Modest (L:=L) (n:=n) K)
  have he : ∑ w, f w = ∑ w ∈ S, f w :=
    (sum_subset (filter_subset _ _) (fun w hw hn => by
      by_contra he
      exact hn (mem_filter.mpr ⟨hw,h w he⟩))).symm
  rw [he,Finset.sum_subtype S (p:=Modest K) (by simp [S]) f]
  exact (Fintype.sum_equiv (bijection L n K) _ _ (fun _ => rfl)).symm

omit [DecidableEq L] in
theorem limited {q : State L F K H} {c : Tape F n} {a : Score L F} {w : Word L n}
    {u : State L F K H} (h : follow (reader K H a) c q w = some u) : Modest K w :=
  fun l => (Nat.le_add_left _ _).trans ((fits_iff a c q w).mpr ⟨u,h⟩ l)

variable [Fintype F] [DecidableEq F]

/-- For an arbitrary tape, and arbitrary starting and ending states. -/
theorem product_limit (a : Score L F) (c : Tape F n) (q u : State L F K H) :
    product (reader K H a) (List.ofFn c) q u ≤ (n+1)^(K*Fintype.card L) := by
  rw [product_eq,sum_valid (K:=K)]
  · have h : (∑ _ : L → Mask n K, (1:ℕ)) ≤ (n+1)^(K*Fintype.card L) := by
      simp only [sum_const,card_univ,smul_eq_mul,mul_one,Fintype.card_fun,pow_mul]
      exact Nat.pow_le_pow_left (card_mask n K) _
    refine le_trans ?_ h
    exact sum_le_sum fun _ _ => by split <;> decide
  · intro w hw
    split at hw
    · exact limited (by assumption)
    · contradiction

theorem list_limit (a : Score L F) (cs : List (F → ℤ)) (q u : State L F K H) :
    product (reader K H a) cs q u ≤ (cs.length+1)^(K*Fintype.card L) := by
  simpa using product_limit a cs.get q u

theorem product_bits (a : Score L F) (cs : List (F → ℤ)) (q u : State L F K H) :
    product (reader K H a) cs q u ≤ 2^(width cs.length * K * Fintype.card L) := by
  apply (list_limit a cs q u).trans
  rw [Nat.mul_assoc, pow_mul 2]
  exact Nat.pow_le_pow_left (Nat.succ_le_of_lt (lt_width _)) _

def accept (K H : ℕ) (top : F → ℤ) (sense : F → Bool) (q : State L F K H) :=
  decide (∀ f, decide (0 ≤ (q.2 f).val + top f) = sense f)

def passes (a : Score L F) (c : Tape F n) (top : F → ℤ) (sense : F → Bool) (w : Word L n) :=
  ∀ f, decide (0 ≤ score a c w f + 2^n * top f) = sense f

omit [DecidableEq L] [DecidableEq F] in
theorem accept_iff (a : Score L F) (c : Tape F n) (top : F → ℤ) (sense : F → Bool)
    (ok : ∀ i x f, |c i f + a x f| ≤ (H:ℤ)) (x : L → Mask n K) :
    ((follow (reader K H a) c (start L F K H) (emit x)).any (accept K H top sense)) = true ↔
      passes a c top sense (emit x) := by
  have hf : Fits (start L F K H) (emit x) := fun l => by
    simpa [start] using emit_ok x l
  obtain ⟨q,hq⟩ := (fits_iff a c _ _).mp hf
  rw [hq,Option.any_some,accept,decide_eq_true_eq]
  have eq (f : F) : (0 ≤ (q.2 f).val + top f) ↔
      (0 ≤ score a c (emit x) f + 2^n * top f) := by
    simpa [start,zeroBand] using carry_sign a c (start L F K H) q ok _ hq f (top f)
  simp only [eq,passes]

open scoped Classical in
theorem masks_count (a : Score L F) (c : Tape F n) (top : F → ℤ) (sense : F → Bool)
    (ok : ∀ i x f, |c i f + a x f| ≤ (H:ℤ)) {rs : Runs (F → ℤ)}
    (h : expand rs = List.ofFn c) :
    execute (reader K H a) rs (start L F K H) (accept K H top sense) =
      ∑ x : L → Mask n K, if passes a c top sense (emit x) then 1 else 0 := by
  rw [execute_correct _ h,sum_valid (K:=K)]
  · apply sum_congr rfl
    intro x _
    simp only [accept_iff a c top sense ok]
  · intro w hw
    cases he : follow (reader K H a) c (start L F K H) w with
    | none => simp [he] at hw
    | some q => exact limited he

end PriceGames.Count
