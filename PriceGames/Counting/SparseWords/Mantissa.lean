import PriceGames.Counting.SparseWords.Signed

/-! Converting a short binary integer to a signed word. -/
namespace PriceGames.Radix

def digits : ℕ → ℕ → Word
  | 0,_ => []
  | k+1,n =>
    let v := raise 1 (digits k (n/2))
    if n%2 = 0 then v else (0,true) :: v

def nat (n : ℕ) := digits (width n) n
def int (z : ℤ) := if z < 0 then neg (nat z.natAbs) else nat z.natAbs

theorem digits_ok {n k : ℕ} (h : n < 2^k) : eval (digits k n) = n := by
  induction k generalizing n with
  | zero =>
    have hh : n = 0 := by simpa using h
    simp [digits,hh]
  | succ k ih =>
    rw [pow_succ] at h
    have he := ih ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr h)
    have eq : (n:ℝ) = 2*((n/2:ℕ):ℝ)+(n%2:ℕ) := by exact_mod_cast (show n = 2*(n/2)+n%2 by omega)
    rcases Nat.mod_two_eq_zero_or_one n with hm|hm <;> simp [digits,he,hm] at * <;> linarith

theorem digits_size (n k : ℕ) : Fits k (digits k n) ∧ (digits k n).length ≤ k := by
  induction k generalizing n with
  | zero => simp [digits,Fits]
  | succ k ih =>
    obtain ⟨hf,hl⟩ := ih (n/2)
    have hh := hf.raised 1
    rw [Nat.add_comm 1] at hh
    rw [digits]
    split
    · exact ⟨hh,by rw [len_raise]; omega⟩
    · exact ⟨by simp only [Fits,List.forall_mem_cons]; exact ⟨Nat.zero_le _,hh⟩,
        by rw [List.length_cons,len_raise]; omega⟩

@[simp] theorem nat_value (n : ℕ) : eval (nat n) = n := digits_ok (lt_width n)
@[simp] theorem int_value (z : ℤ) : eval (int z) = z := by
  simp only [int]
  split
  · rename_i h
    rw [negate,nat_value,Int.cast_natAbs,Int.cast_abs,abs_of_neg (by exact_mod_cast h),neg_neg]
  · rename_i h
    rw [nat_value,Int.cast_natAbs,Int.cast_abs,abs_of_nonneg (by exact_mod_cast not_lt.mp h)]

theorem nat_size (n : ℕ) : Fits (width n) (nat n) ∧ (nat n).length ≤ width n :=
  digits_size n _

theorem int_size (z : ℤ) : Fits (width z.natAbs) (int z) ∧ (int z).length ≤ width z.natAbs := by
  unfold int
  split
  · exact ⟨(nat_size _).1.negate,by rw [len_neg]; exact (nat_size _).2⟩
  · exact nat_size _

end PriceGames.Radix
