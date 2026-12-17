import PriceGames.ArbitraryActions.Columns.Margin
import PriceGames.Markets.Resolve

/-! Arithmetic for signed powers. Multiplication adds the exponent bounds
and multiplies the term counts. The least nonzero magnitude is one. -/
noncomputable section
namespace PriceGames
open Finset
variable {J J' K K' : ℕ} {x y : ℝ}

theorem Digit.product (hx : Digit J x) (hy : Digit J' y) : Digit (J+J') (x*y) := by
  rcases hx with rfl|⟨k,hk,he⟩
  · exact .inl (zero_mul _)
  rcases hy with rfl|⟨l,hl,hf⟩
  · exact .inl (mul_zero _)
  exact .inr ⟨k+l,Nat.add_le_add hk hl,by rw [abs_mul,he,hf,pow_add]⟩

theorem Sparse.product (hx : Sparse J K x) (hy : Sparse J' K' y) :
    Sparse (J+J') (K*K') (x*y) := by
  obtain ⟨l,rfl,rfl,hd⟩ := hx
  induction l with
  | nil => simpa using Sparse.zero (J+J') 0
  | cons a l ih =>
    have h : Sparse (J+J') K' (a*y) := hy.scale fun _ => (hd a (by simp)).product
    rw [List.length_cons,List.sum_cons,Nat.succ_mul,add_mul a,add_comm (a*y)]
    exact (ih (fun i hi => hd i (List.mem_cons_of_mem _ hi))).add h

theorem Sparse.sum {I : Type*} {f : I → ℝ} (s : Finset I) (h : ∀ i ∈ s, Sparse J K (f i)) :
    Sparse J (s.card*K) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Sparse.zero J 0
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_not_mem hi,Nat.succ_mul,add_comm (f i)]
    exact (ih (fun j hj => h _ (mem_insert_of_mem hj))).add (h _ (mem_insert_self _ _))

theorem Sparse.total {I : Type*} [Fintype I] {f : I → ℝ} (h : ∀ i, Sparse J K (f i)) :
    Sparse J (Fintype.card I*K) (∑ i, f i) := by
  simpa using Sparse.sum univ (fun i _ => h i)

theorem Sparse.integer (h : Sparse J K x) : ∃ z : ℤ, x = z := by
  obtain ⟨l,rfl,rfl,hd⟩ := h
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨z,hz⟩ := ih (fun i hi => hd i (List.mem_cons_of_mem _ hi))
    rw [List.sum_cons,hz]
    rcases hd a (by simp) with rfl|⟨j,_,he⟩
    · exact ⟨z,zero_add _⟩
    rcases (abs_eq (by positivity : 0 ≤ (2:ℝ)^j)).mp he with rfl|rfl
    · exact ⟨2^j+z,by push_cast; rfl⟩
    · exact ⟨-(2^j)+z,by push_cast; rfl⟩

theorem Sparse.abs_bound (h : Sparse J K x) : |x| ≤ K * (2:ℝ)^J := by
  obtain ⟨l,rfl,rfl,hd⟩ := h
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 : |a| ≤ (2:ℝ)^J := by
      rcases hd a (by simp) with rfl|⟨j,hj,he⟩
      · simp
      · rw [he]; exact pow_le_pow_right₀ (by norm_num) hj
    have h2 := ih (fun i hi => hd i (List.mem_cons_of_mem _ hi))
    rw [List.sum_cons,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm ((l.length:ℝ)*_)]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

theorem Sparse.envelope (h : Sparse J K x) :
    Ratios.Envelope (Ratios.tiny (width K+J)) (2^(width K+J)) x := by
  refine ⟨h.abs_bound.trans ?_,fun hx => (Ratios.tiny_le _).trans ?_⟩
  · rw [pow_add]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (lt_width K).le
  · obtain ⟨a,rfl⟩ := h.integer
    have h0 : a ≠ 0 := by exact_mod_cast hx
    exact_mod_cast Int.one_le_abs h0

theorem Sparse.shift (h : Sparse J K x) (e : ℕ) : Sparse (e+J) K ((2:ℝ)^e*x) := by
  simpa using (Sparse.power (le_refl e)).product h

theorem Sparse.natural {x k : ℕ} (h : x < 2^k) : Sparse k k (x:ℝ) := by
  simpa using Sparse.mantissa 0 k x h

end PriceGames
