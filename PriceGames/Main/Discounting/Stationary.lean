import PriceGames.Foundations.Saddle
import PriceGames.Main.Discounting.Multilinear
import PriceGames.Main.Discounting.RowWins

/-!
Strict sides of a threshold give opposite winning combinations in the
same auxiliary matrix. Only these two implications are needed.
-/
noncomputable section
namespace PriceGames.Patience
open Finset
variable {I A B : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
    [Nonempty I] [Nonempty A] [Nonempty B] {N : ℕ} {z : ℝ}

def value (G : Game I A B) (z : ℝ) := limitValue (G.op z)

def comparisonGame (G : Game I A B) (N : ℕ) (k : I) (q : ℝ) (z : I → ℝ)
    (a : I → A) (b : I → B) :=
  score N (fun i => G.next i (a i) (b i)) (fun i => G.reward i (a i) (b i)) k q z

def localPay (G : Game I A B) (z : ℝ) (v : I → ℝ) (i : I) (a : A) (b : B) :=
  (1-z)*(G.next i a b).avg v + z*G.reward i a b

omit [DecidableEq I] [Nonempty I] in
theorem local_pair_at (G : Game I A B) {z v : I → ℝ}
    (he : ∀ i, Matrix.val (localPay G (z i) v i) = v i) :
    ∃ (x : I → Mix A) (y : I → Mix B),
      (∀ i b, v i ≤ (x i).avg (fun a => localPay G (z i) v i a b)) ∧
      ∀ i a, (y i).avg (localPay G (z i) v i a) ≤ v i := by
  choose x y hr hc using fun i => Matrix.saddle (localPay G (z i) v i)
  exact ⟨x,y,fun i b => (he i).symm.trans_le (hr i b),fun i a => (hc i a).trans_eq (he i)⟩

omit [DecidableEq I] [Nonempty I] in
theorem local_pair (G : Game I A B) (hl : 0 ≤ z) (hu : z ≤ 1) :
    let v := value G z
    ∃ (x : I → Mix A) (y : I → Mix B),
      (∀ i b, v i ≤ (x i).avg (fun a => localPay G z v i a b)) ∧
      ∀ i a, (y i).avg (localPay G z v i a) ≤ v i := by
  exact local_pair_at G (z:=fun _ => z) (v:=value G z)
    (limit_fixed (G.op_stable hl hu) (G.op_unit hl hu))

section Variable
variable {p v : I → ℝ}

theorem above (G : Game I A B) (hN : 0 < N) (hz : ∀ i, 0 < p i) (hu : ∀ i, p i ≤ 1)
    (fix : ∀ i, Matrix.val (localPay G (p i) v i) = v i)
    {k : I} {q : ℝ} (hk : q < v k) :
    RowWins (comparisonGame G N k q p) := by
  obtain ⟨x,_,hr,_⟩ := local_pair_at G fix
  refine ⟨weight x,weight_nonneg x,fun b => ?_⟩
  let P := fun i a => G.next i a (b i)
  let r := fun i a => G.reward i a (b i)
  have he := score_mixed N x P r k q p
  apply lt_of_lt_of_eq _ he
  apply score_pos hN _ _ hz hu _ hk
  intro i
  have h := hr i (b i)
  simp only [localPay,Mix.add,Mix.scale] at h
  simp only [mixed,mixed_avg,reward]
  exact h

theorem below (G : Game I A B) (hN : 0 < N) (hz : ∀ i, 0 < p i) (hu : ∀ i, p i ≤ 1)
    (fix : ∀ i, Matrix.val (localPay G (p i) v i) = v i)
    {k : I} {q : ℝ} (hk : v k < q) :
    ColWins (comparisonGame G N k q p) := by
  obtain ⟨_,y,_,hc⟩ := local_pair_at G fix
  refine ⟨weight y,weight_nonneg y,fun a => ?_⟩
  let P := fun i b => G.next i (a i) b
  let r := fun i b => G.reward i (a i) b
  have he := score_mixed N y P r k q p
  apply lt_of_eq_of_lt he.symm
  apply score_neg hN _ _ hz hu _ hk
  intro i
  have h := hc i (a i)
  unfold localPay at h
  rw [Mix.add,Mix.scale,Mix.scale] at h
  simp only [mixed,mixed_avg,reward]
  exact h

def dyadicGame (G : Game I A B) (N : ℕ) (k : I) (l r : ℕ) (z : I → ℝ)
    (a : I → A) (b : I → B) :=
  2^r * comparisonGame G N k ((l:ℝ)/2^r) z a b

omit [Fintype A] [Fintype B] [Nonempty I] [Nonempty A] [Nonempty B] in
theorem integer_form (G : Game I A B) (N : ℕ) (k : I) (l r : ℕ) (z : I → ℝ)
    (a : I → A) (b : I → B) :
    let R := system N (fun i => G.next i (a i) (b i)) z
    let c := income N (fun i => G.reward i (a i) (b i)) z
    dyadicGame G N k l r z a b = 2^r * R.cramer c k - l*R.det := by
  unfold dyadicGame comparisonGame score
  simp only [mul_sub,← mul_assoc,mul_div_cancel₀ _ (by positivity : (2:ℝ)^r ≠ 0)]

theorem row_at (G : Game I A B) (hN : 0 < N) (hz : ∀ i, 0 < p i) (hu : ∀ i, p i ≤ 1)
    (fix : ∀ i, Matrix.val (localPay G (p i) v i) = v i)
    {k : I} {l r : ℕ} (hk : (l:ℝ)/2^r < v k) :
    RowWins (dyadicGame G N k l r p) := by
  obtain ⟨x,hx,h⟩ := above G hN hz hu fix hk
  refine ⟨x,hx,fun b => ?_⟩
  simpa only [dyadicGame,mul_sum,mul_left_comm ((2:ℝ)^r)] using
    mul_pos (by positivity : 0 < (2:ℝ)^r) (h b)

theorem column_at (G : Game I A B) (hN : 0 < N) (hz : ∀ i, 0 < p i) (hu : ∀ i, p i ≤ 1)
    (fix : ∀ i, Matrix.val (localPay G (p i) v i) = v i)
    {k : I} {l r : ℕ} (hk : v k < (l:ℝ)/2^r) :
    ColWins (dyadicGame G N k l r p) := by
  obtain ⟨y,hy,h⟩ := below G hN hz hu fix hk
  refine ⟨y,hy,fun a => ?_⟩
  simpa only [dyadicGame,mul_sum,mul_left_comm ((2:ℝ)^r)] using
    mul_neg_of_pos_of_neg (by positivity : 0 < (2:ℝ)^r) (h a)

end Variable

theorem row (G : Game I A B) (hN : 0 < N) (hz : 0 < z) (hu : z ≤ 1)
    {k : I} {l r : ℕ} (hk : (l:ℝ)/2^r < value G z k) :
    RowWins (dyadicGame G N k l r (fun _ => z)) :=
  row_at G hN (fun _ => hz) (fun _ => hu)
    (limit_fixed (G.op_stable hz.le hu) (G.op_unit hz.le hu)) hk

theorem column (G : Game I A B) (hN : 0 < N) (hz : 0 < z) (hu : z ≤ 1)
    {k : I} {l r : ℕ} (hk : value G z k < (l:ℝ)/2^r) :
    ColWins (dyadicGame G N k l r (fun _ => z)) :=
  column_at G hN (fun _ => hz) (fun _ => hu)
    (limit_fixed (G.op_stable hz.le hu) (G.op_unit hz.le hu)) hk

end PriceGames.Patience
