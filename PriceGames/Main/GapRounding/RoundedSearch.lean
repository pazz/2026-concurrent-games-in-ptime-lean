import PriceGames.Main.GapRounding.RoundedGrid
import PriceGames.ArbitraryActions.Columns.Margin
import PriceGames.MeanPayoff.Discount.Precision
import PriceGames.Prices.Recursion.LiveBound

/-! Sections 2, 4 and 6. The residual matrix, the precision grid and the outer search. -/
noncomputable section
namespace PriceGames.Rises
open Finset Certificates Price
open Discount (bits bits_pos)

variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {N k H : ℕ} {δ g lam : ℝ} {G : Game I A B}

/-- The matrix evaluated by an exact local test, in unscaled prices. -/
def matrix (G : Game I A B) (lam : ℝ) (z : I → ℝ) (i : I) (a : A) (b : B) :=
  residual (G.next i a b) (G.reward i a b) lam z i

theorem matrix_value (G : Game I A B) (lam : ℝ) (z : I → ℝ) (i : I) :
    Matrix.val (matrix G lam z i) = G.op lam z i - z i := by
  unfold matrix residual Game.op
  simp only [sub_eq_add_neg]
  rw [Matrix.shift]

def ask (test : I → (A → B → ℝ) → Bool) (G : Game I A B) (lam g : ℝ) : Label I :=
  fun z i => test i (matrix G lam (fun j => g*z j) i)

/-- The parameters used for the binary precision request 2^-a.
The exact test also works with smaller k when the displayed inequality holds. -/
theorem binary_grid (M a k : ℕ) (hn : 0 < N) (hk : a+2 ≤ k)
    (he : 4*(N:ℝ) ≤ bits (a+3)*2^k) :
    Grid N k (M+k) (bits (a+3)) (bits (M+k)) (bits M) := by
  have hg := bits_pos (M+k)
  have hd := bits_pos (a+3)
  have grid : bits (M+k)*2^(M+k) = 1 := by unfold bits; field_simp
  refine ⟨⟨hn,hd,Ratios.tiny_le _,he⟩,hg,grid,⟨bits_pos _,Ratios.tiny_le _⟩,?_,?_⟩
  · have eq : bits (M+k) * 2^k = bits M := by
      unfold bits
      rw [pow_add]
      field_simp
      ring
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^k)
    linarith only [mul_le_mul_of_nonneg_left he (bits_pos M).le,
      congrArg (fun y : ℝ => (N:ℝ)*y) eq]
  · have e : 2*bits (a+3)/bits (M+k) = 2^(M+k-(a+2)) := by
      have heq : 2^(M+k : ℕ) = (2:ℝ)^(M+k-(a+2))*2^(a+2) := by
        rw [←pow_add,Nat.sub_add_cancel (by omega)]
      unfold bits
      rw [heq,show a+3 = a+2+1 from rfl,pow_succ (2:ℝ) (a+2)]
      field_simp
      ring
    rw [e]
    exact Sparse.power (by omega)

variable [LinearOrder I]

def estimate (test : I → (A → B → ℝ) → Bool)
    (G : Game I A B) (M k : ℕ) (i : I) :=
  let H := M+k
  bits H * Live.output (H+k) (size I*k+2) (ask test G (bits M) (bits H)) i

end PriceGames.Rises
