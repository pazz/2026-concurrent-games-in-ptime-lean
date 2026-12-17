import PriceGames.Counting.Masks

/-!
Split signed sparse constants at the end of the masks. The low columns
are read by the carry automaton. The high part is still a short signed sum,
and occurs only in a final comparison with the bounded carry.
-/
noncomputable section
namespace PriceGames.Count
open Finset
variable {J B n : ℕ} {x : ℝ}

structure Split (J B : ℕ) (x : ℝ) (c : Fin n → ℤ) (z : ℤ) : Prop where
  exact : x = (∑ i, (2:ℝ)^i.val * (c i:ℝ)) + 2^n * (z:ℝ)
  small : (∑ i, (c i).natAbs) ≤ B
  short : Sparse J B (z:ℝ)
  vanishes : J < n → z = 0

theorem split_zero (J B n : ℕ) : Split J B 0 (fun _ : Fin n => 0) 0 := by
  exact ⟨by simp,by simp,by simpa using Sparse.zero J B,fun _ => rfl⟩

theorem Split.neg {c : Fin n → ℤ} {z : ℤ} (h : Split J B x c z) :
    Split J B (-x) (-c) (-z) := by
  refine ⟨?_,?_,by simpa using h.short.neg,by intro hn; simp [h.vanishes hn]⟩
  · rw [h.exact]
    simp only [Pi.neg_apply,Int.cast_neg,mul_neg,sum_neg_distrib]
    ring
  · simpa using h.small

theorem Split.add {D : ℕ} {y : ℝ} {c d : Fin n → ℤ} {z w : ℤ}
    (h : Split J B x c z) (g : Split J D y d w) : Split J (B+D) (x+y) (c+d) (z+w) := by
  refine ⟨?_,?_,by simpa using h.short.add g.short,?_⟩
  · rw [h.exact,g.exact]
    simp only [Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]
    ring
  · apply le_trans _ (Nat.add_le_add h.small g.small)
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => Int.natAbs_add_le _ _
  · intro hn
    simp [h.vanishes hn,g.vanishes hn]

theorem split_power {j : ℕ} (hj : j ≤ J) (n : ℕ) :
    ∃ c : Fin n → ℤ, ∃ z, Split J 1 (2^j) c z := by
  by_cases h : j < n
  · let k : Fin n := ⟨j,h⟩
    let c := fun i : Fin n => if i = k then (1:ℤ) else 0
    have he (i : Fin n) : (c i).natAbs = if i = k then 1 else 0 := by unfold c; split <;> rfl
    refine ⟨c,0,?_,by simp [he],by simpa using Sparse.zero J 1,fun _ => rfl⟩
    simp [c,mul_ite,k]
  · refine ⟨fun _ => 0,(2:ℤ)^(j-n),?_,by simp,?_,fun h' => by omega⟩
    · simp [← pow_add,Nat.add_sub_of_le (not_lt.mp h)]
    · simpa using Sparse.power (J:=J) (j:=j-n) (by omega)

theorem split_digit (h : Digit J x) (n : ℕ) :
    ∃ c : Fin n → ℤ, ∃ z, Split J 1 x c z := by
  rcases h with rfl|⟨j,hj,he⟩
  · exact ⟨_,_,split_zero J 1 n⟩
  obtain ⟨c,z,hz⟩ := split_power hj n
  rcases (abs_eq (by positivity : 0 ≤ (2:ℝ)^j)).mp he with rfl|rfl
  · exact ⟨c,z,hz⟩
  · exact ⟨_,_,hz.neg⟩

theorem split_sparse (h : Sparse J B x) (n : ℕ) :
    ∃ c : Fin n → ℤ, ∃ z, Split J B x c z := by
  obtain ⟨l,rfl,rfl,hd⟩ := h
  induction l with
  | nil => exact ⟨_,_,split_zero J 0 n⟩
  | cons a l ih =>
    obtain ⟨_,_,ha⟩ := split_digit (hd a (by simp)) n
    obtain ⟨_,_,hl⟩ := ih (fun i h => hd i (List.mem_cons_of_mem _ h))
    rw [List.length_cons,Nat.add_comm,List.sum_cons]
    exact ⟨_,_,ha.add hl⟩

variable {F : Type*} [Fintype F] [DecidableEq F]
variable {c : Tape F n} {top : F → ℤ} {b : F → ℝ}

def Cuts (J B : ℕ) (b : F → ℝ) (c : Tape F n) (top : F → ℤ) : Prop :=
  ∀ f, Split J B (b f) (fun i => c i f) (top f)

omit [Fintype F] [DecidableEq F] in
theorem cut_exists (hs : ∀ f, Sparse J B (b f)) (n : ℕ) :
    ∃ c : Tape F n, ∃ z, Cuts J B b c z := by
  choose a z h using fun f => split_sparse (hs f) n
  exact ⟨fun i f => a f i,z,h⟩

omit [Fintype F] [DecidableEq F] in
theorem Cuts.column (h : Cuts J B b c top) (i : Fin n) (f : F) : |c i f| ≤ (B:ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (single_le_sum (f:=fun j => (c j f).natAbs) (fun _ _ => Nat.zero_le _)
    (mem_univ i)).trans (h f).small

omit [DecidableEq F] in
theorem Cuts.runs (h : Cuts J B b c top) :
    (pack 0 0 (List.ofFn c)).length ≤ 2*(Fintype.card F * B)+1 := by
  rw [pack_size,changes_ofFn]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  have h1 (i : Fin n) : (if c i = 0 then 0 else 1) ≤ ∑ f, (c i f).natAbs := by
    split
    · exact Nat.zero_le _
    · rename_i he
      obtain ⟨f,hf⟩ := Function.ne_iff.mp he
      exact (Int.natAbs_pos.mpr hf).trans_le (single_le_sum (fun f _ => Nat.zero_le (c i f).natAbs)
        (mem_univ f))
  apply (sum_le_sum (s:=univ) fun i _ => h1 i).trans
  rw [sum_comm]
  simpa using (sum_le_sum (s:=univ) fun f _ => (h f).small)

end PriceGames.Count
