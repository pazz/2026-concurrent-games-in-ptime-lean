import PriceGames.Prices.Recursion.IntegerSearch
import PriceGames.ArbitraryActions.RobustRises
import PriceGames.ArbitraryActions.UnitMargin
import PriceGames.Main.Hitting
import PriceGames.Main.Approx
import PriceGames.ArbitraryActions.Columns.MatrixSearch

/-! Sections 5 and 6. Both the column search and the state search use the
two-guess algorithm with integer queries. The output is a bounded numerator
over the dyadic denominator 2^(a+3). -/

noncomputable section
namespace PriceGames.Rises.Unit
open Finset Certificates Ratios Price
open Discount (bits bits_pos)
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [LinearOrder B] {N k H : ℕ} {δ g lam F : ℝ} {G : Game I A B}

/-- At integer queries Sign.height is the least nonnegative exponent
bounding all entries in magnitude. The extension to other prices is harmless. -/
def reply (first : B) (F : ℝ) (k : ℕ) (U : A → B → ℝ) :=
  let W := fun a b => F * U a b
  Sign.Threshold.UnitMargin.test first (Sign.height W) W k

theorem sandwich (first : B)
    (p : Grid N k H δ g lam) (space : 64*(N:ℝ)*tiny k ≤ δ)
    (cost : (N:ℝ)*g ≤ lam*δ/64) (hn : Fintype.card I + 1 ≤ N)
    (hf : 0 < F) (unit : 1 ≤ F*(lam*δ/2))
    {x : I → ℝ} (out : Meets (Sparse (H+k) (N*k+2))
      (ask (fun _ => reply first F k) G lam g) x) (i : I) :
    |g*x i - limitValue (G.op lam) i| ≤ 3*δ := by
  let w := limitValue (G.op lam)
  have pres := G.op_unit p.stop.1.le p.stop.2
  have fix : ∀ j, G.op lam w j = w j := limit_fixed (G.op_stable p.stop.1.le p.stop.2) pres
  have hw : UnitVec w := limit_unit pres
  obtain ⟨l,cl,bl,hl⟩ := p.robustLower space cost hn hw
  obtain ⟨r,cr,br,hr⟩ := p.robustLower space cost hn (w:=fun j => 1-w j)
    (by intro j; dsimp; constructor <;> linarith [(hw j).1,(hw j).2])
  let u := fun j => 1-r j
  let L := ask (fun _ => reply first F k) G lam g
  have hg := p.positive
  have lo : Consistent univ true (fun j => l j/g) L := by
    intro z t _ ht hj
    simp only [diff,if_true,mem_univ,forall_true_left] at ht hj
    let v := fun j => g*z j
    have e (j : I) : g*(l j/g - z j) = l j-v j := by
      rw [mul_sub,mul_div_cancel₀ _ hg.ne']
    obtain ⟨s,hs,h⟩ := hl t
    specialize h v (by linarith only [e t,mul_nonneg hg.le ht]) (fun j => by
      rw [← e,← e]; exact mul_le_mul_of_nonneg_left (hj j) hg.le)
    let W := fun a b => F * matrix G lam v t a b
    apply (Sign.Threshold.UnitMargin.test_spec first
      (fun a b => (Sign.height_spec W a b).upper) k).1
    have bound : Matrix.val (fun a b => (F*s)*matrix G lam w t a b + F*(lam*δ/2))
        ≤ Matrix.val (Sign.lower W k) := by
      apply Matrix.mono
      intro a b
      have hcell := h (G.next t a b) _ (G.range t a b) _
        (Sign.multiplier_ok false k (W a b))
      change _ ≤ W a b - tiny k * |W a b|
      rw [← Sign.multiplier_minus]
      change _ ≤ Sign.multiplier false k (W a b) * (F * residual _ _ _ _ _)
      unfold matrix
      linarith only [mul_le_mul_of_nonneg_left hcell hf.le]
    rw [Matrix.affine _ (mul_pos hf (by linarith : 0 < s)),matrix_value,fix,sub_self,
        mul_zero,zero_add] at bound
    exact unit.trans bound
  have hi : Consistent univ false (fun j => u j/g) L := by
    intro z t _ ht hj
    simp only [diff,Bool.false_eq_true,if_false,mem_univ,forall_true_left] at ht hj
    let v := fun j => g*z j
    have e (j : I) : g*(z j - u j/g) = r j-(1-v j) := by
      rw [mul_sub,mul_div_cancel₀ _ hg.ne']; unfold v u; ring
    obtain ⟨s,hs,h⟩ := hr t
    specialize h (fun j => 1-v j) (sub_nonneg.mp ((e t) ▸ mul_nonneg hg.le ht :
        0 ≤ r t - (1-v t))) (fun j => by
      rw [← e,← e]; exact mul_le_mul_of_nonneg_left (hj j) hg.le)
    let W := fun a b => F * matrix G lam v t a b
    apply (Sign.Threshold.UnitMargin.test_spec first
      (fun a b => (Sign.height_spec W a b).upper) k).2
    have bound : Matrix.val (Sign.upper W k) ≤
        Matrix.val (fun a b => (F*s)*matrix G lam w t a b + -(F*(lam*δ/2))) := by
      apply Matrix.mono
      intro a b
      have hcell := h (G.next t a b) (1-G.reward t a b)
        (by constructor <;> linarith [(G.range t a b).1,(G.range t a b).2]) _
        (Sign.multiplier_ok true k (W a b))
      rw [reflect,reflect] at hcell
      change W a b + tiny k * |W a b| ≤ _
      rw [← Sign.multiplier_plus]
      change Sign.multiplier true k (W a b) * (F * residual _ _ _ _ _) ≤ _
      unfold matrix
      linarith only [mul_le_mul_of_nonneg_left hcell hf.le]
    rw [Matrix.affine _ (mul_pos hf (by linarith : 0 < s)),matrix_value,fix,sub_self,
        mul_zero,zero_add] at bound
    exact bound.trans (neg_le_neg unit)
  have cu (j : I) : Sparse (H+k) (N*k+2) (u j/g) := by
    have e : 1/g = 2^H := (div_eq_iff hg.ne').mpr (by rw [mul_comm,p.dyadic])
    unfold u
    rw [sub_div,e]
    exact ((Sparse.power (show H ≤ H+k by omega)).sub (cr j)).extend (by omega)
  have left := out univ true _ (fun j _ => (cl j).extend (by omega)) lo i (mem_univ i)
  have right := out univ false _ (fun j _ => cu j) hi i (mem_univ i)
  simp only [diff,if_true,sub_nonpos,div_le_iff₀ hg] at left
  simp only [diff,Bool.false_eq_true,if_false,sub_nonpos,le_div_iff₀ hg,u] at right
  change |g*x i - w i| ≤ 3*δ
  rw [abs_le]
  constructor <;> linarith only [left,right,(bl i).1,(br i).1]

/-- The denominator clearing factor in Section 6. -/
def factor (D M k : ℕ) : ℝ := D * (2:ℝ)^(M+(M+k))

theorem unit_reserve (M a : ℕ) {D : ℕ} (hd : 0 < D) (hk : a+4 ≤ k) :
    1 ≤ factor D M k * (bits M * bits (a+3) / 2) := by
  have hn : 1 ≤ (D:ℝ) := by exact_mod_cast hd
  have ht : 2^M * (2:ℝ)^(a+3) * 2 ≤ (2:ℝ)^(M+(M+k)) := by
    rw [← pow_add,← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  unfold factor bits
  field_simp
  rw [le_div_iff₀ (by positivity),one_mul]
  exact ht.trans (le_mul_of_one_le_left (by positivity) hn)

variable [LinearOrder I]
theorem search_error (first : B) (G : Game I A B)
    {D : ℕ} (hd : 0 < D) (M a : ℕ) (i : I) :
    let k := precision (size I) a
    |estimate (fun _ => reply first (factor D M k) k) G M k i -
      limitValue (G.op (bits M)) i| ≤ 3*bits (a+3) := by
  let k := precision (size I) a
  have hk : a+4 ≤ k := by unfold k precision; omega
  have p := binary_grid M a k (N:=size I) (Nat.succ_pos _) (by omega) (sufficient _ _)
  have cost : (size I:ℝ)*bits (M+k) ≤ bits M * bits (a+3) / 64 := by
    have e : bits (M+k) = bits M * tiny k := by
      unfold bits tiny
      rw [pow_add]
      ring
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left (spacing (size I) a).le (bits_pos M).le]
  exact sandwich first (G:=G) p (spacing _ _).le cost le_rfl
    (by unfold factor; positivity) (unit_reserve M a hd hk) (Live.extremal _ _ _) i

/-- The inner search sees integer column scales. -/
def column (first : B) (W : A → B → ℝ) (k : ℕ) : Bool :=
  let D := width (Sign.height W + width (Fintype.card B) + 1)
  decide (0 < Live.IntegerSearch.search D D
    (fun p j => Sign.Threshold.label W k (fun b => (p b : ℝ)) j) first)

theorem column_eq (first : B) (W : A → B → ℝ) (k : ℕ) :
    column first W k = Sign.Threshold.UnitMargin.test first (Sign.height W) W k := by
  apply Bool.eq_iff_iff.mpr
  simp only [column, Sign.Threshold.UnitMargin.test, decide_eq_true_eq]
  rw [← Int.cast_pos (R:=ℝ), Live.IntegerSearch.restrict]

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [LinearOrder B] [LinearOrder I] in
/-- The entries of the matrix in Section 6 are sparse integers on every
sparse query. The expression is exactly the one in the paper. -/
theorem scaled {G : Game I A B} {D m t : ℕ} (h : Input.Common D G) (M H : ℕ)
    {p : I → ℤ} (hp : ∀ i, Sparse m t (p i : ℝ)) (i : I) (u : A) (v : B) :
    let w := Input.raw G D H 1 (2^M) (fun j => (p j : ℝ)) i u v
    Sparse (Input.exponent (width D) M m H)
      (Input.length (Fintype.card I) (width D) 1 t) w ∧ ∃ z : ℤ, w = z := by
  have hs := Input.short h (Input.dyadic M) (p:=fun j => (p j : ℝ)) hp H i u v
  exact ⟨hs,hs.integer⟩

def query (first : B) (G : Game I A B) (D M k : ℕ) : Live.IntegerSearch.Oracle I :=
  fun p i => column first (Input.raw G D (M+k) 1 (2^M) (fun j => (p j : ℝ)) i) k

omit [LinearOrder I] in
/-- Clearing denominators before the local test implements the scaled
residual used in the proof. -/
theorem query_eq (first : B) (G : Game I A B) (D M k : ℕ) :
    query first G D M k = fun p i =>
      ask (fun _ => reply first (factor D M k) k) G (bits M) (bits (M+k))
        (fun j => (p j : ℝ)) i := by
  funext p i
  have he : Input.raw G D (M+k) 1 (2^M) (fun j => (p j : ℝ)) i =
      fun u v => factor D M k * matrix G (bits M)
        (fun j => bits (M+k)*(p j : ℝ)) i u v := by
    funext u v
    rw [Input.clears D (M+k) G 1 (by positivity : 0 < (2:ℝ)^M)]
    have e : Input.multiplier D (M+k) (2^M) = factor D M k := by
      unfold Input.multiplier factor
      rw [pow_add _ M (M+k)]
      ring
    rw [e]
    rfl
  rw [query, column_eq, he]
  rfl

/-- The natural number returned in Section 6 is the numerator over 2^(a+3).
Both searches use integer queries and the two-guess recursion. -/
def answer (first : B) (G : Game I A B) (D M a : ℕ) (i : I) : ℕ :=
  let k := precision (size I) a
  let H := M+k
  let p := Live.IntegerSearch.search (H+k) (size I*k+2) (query first G D M k)
  Algorithm.binary (a+3) (bits H * (p i : ℝ))

theorem answer_eq (first : B) (G : Game I A B) (D M a : ℕ) (i : I) :
    let k := precision (size I) a
    answer first G D M a i = Algorithm.binary (a+3)
      (estimate (fun _ => reply first (factor D M k) k) G M k i) := by
  simp only [answer, query_eq, Live.IntegerSearch.restrict, estimate]

theorem answer_le (first : B) (G : Game I A B) (D M a : ℕ) (i : I) :
    answer first G D M a i ≤ 2^(a+3) :=
  Algorithm.binary_le _ _

/-- The rounded estimate uses at most half the error budget. -/
theorem discounted (first : B) (G : Game I A B)
    {D : ℕ} (hd : 0 < D) (M a : ℕ) (i : I) :
    |(answer first G D M a i : ℝ) * bits (a+3) - limitValue (G.op (bits M)) i| ≤
      bits (a+1) := by
  let k := precision (size I) a
  let z := estimate (fun _ => reply first (factor D M k) k) G M k i
  let w := limitValue (G.op (bits M))
  have h : |z-w i| ≤ 3*bits (a+3) := search_error first G hd M a i
  have hw : UnitVec w := limit_unit (G.op_unit (bits_pos M).le (tiny_le M))
  have last := Algorithm.rounding (a+3) z (w i) (hw i)
  have h3 : 4*bits (a+3) = bits (a+1) := by unfold bits; rw [pow_add, pow_succ]; ring
  rw [answer_eq]
  exact last.trans (by linarith only [h,h3])

/-- A single rounding argument controls both limiting objectives. -/
theorem combine (first : B) (G : Game I A B) {D : ℕ} (hd : 0 < D) (M a : ℕ)
    (i : I) {y : ℝ} (close : |limitValue (G.op (bits M)) i - y| ≤ bits (a+1)) :
    |(answer first G D M a i : ℝ) * bits (a+3) - y| ≤ bits a := by
  have h := discounted first G hd M a i
  have h1 : bits (a+1) = bits a / 2 := by unfold bits; rw [pow_succ]; ring
  exact (abs_sub_le _ (limitValue (G.op (bits M)) i) _).trans
    (by linarith only [h,close,h1])

theorem reachability [Nonempty I] (first : B) {D : ℕ}
    {G : Arena I A B} (h : G.Common D) (a : ℕ) (i : I) :
    let M := Patience.time G.absorb D (a+1)
    |(answer first G.absorb D M a i : ℝ) * bits (a+3) - G.lower i| ≤ bits a := by
  intro M
  rw [(G.hitting i).1]
  apply combine first G.absorb h.pos M a i
  rw [← G.abel]
  exact Patience.rate (G.absorb_common h) (a+1) (bits_pos M) le_rfl i

end PriceGames.Rises.Unit
