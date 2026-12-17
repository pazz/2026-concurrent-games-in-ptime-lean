import PriceGames.Priority.Basis
import PriceGames.Priority.Stopping
import PriceGames.Main.Discounting.DiscountBound

/-! The quantitative step in Appendix C.3. We use the same comparison
matrix as in Appendix A. For a vector of stopping probabilities, its
entries have degree at most n in each variable and the same norm bound.
The tight-row test therefore has degree at most n(R+1). -/
noncomputable section
namespace PriceGames.Priority
open Finset Discount
open Patience (rowBits gameBits detBits system income dyadicGame localPay)

variable {n N r l : ℕ} {A B : Type*} {G : Game (Fin n) A B}

private theorem data {z : ℝ} (h : ∃ k : ℕ, z = k) (hz : z ≤ N) :
    Bounded (n:=n) 0 (width N) (fun _ => z) := by
  obtain ⟨k,rfl⟩ := h
  exact Bounded.nat ((show k ≤ N by exact_mod_cast hz).trans (lt_width _).le)

private theorem system_bound (h : Input.Common N G) (a : Fin n → A) (b : Fin n → B)
    (i j : Fin n) :
    Bounded 1 (rowBits N) (fun z => system N (fun i => G.next i (a i) (b i)) z i j) := by
  let P := G.next i (a i) (b i)
  have hp : P.prob j ≤ 1 := (single_le_sum (s:=univ) (fun i _ => P.pos i)
    (mem_univ j)).trans_eq P.mass
  have h0 : Bounded 1 0 (fun z => z i) := Expansion.variable i
  have h1 := data (n:=n) (h.next i (a i) (b i) j) (mul_le_of_le_one_right (by positivity) hp)
  have h2 := ((Bounded.one 1 0).sub h0).mul h1
  have h3 : Bounded (n:=n) 1 (1 + width N) (fun _ => if i = j then (N:ℝ) else 0) := by
    by_cases e : i = j
    · simp only [e,if_true]
      exact (Bounded.nat (d:=1) (lt_width N).le).up le_rfl (by omega)
    · simp only [e,if_false]; exact Bounded.zero _ _
  exact h3.sub h2

private theorem income_bound (h : Input.Common N G) (a : Fin n → A) (b : Fin n → B)
    (i : Fin n) :
    Bounded 1 (rowBits N) (fun z => income N (fun i => G.reward i (a i) (b i)) z i) := by
  have hh := data (n:=n) (h.reward i (a i) (b i))
    (mul_le_of_le_one_right (by positivity) (G.range i (a i) (b i)).2)
  have hz : Bounded 1 0 (fun z => z i) := Expansion.variable i
  exact (hz.mul hh).up le_rfl (by unfold rowBits; omega)

theorem game_bound (h : Input.Common N G) (k : Fin n) (hl : l ≤ 2^r)
    (a : Fin n → A) (b : Fin n → B) :
    Bounded n (gameBits n N r) (fun z => dyadicGame G N k l r z a b) := by
  let R := system N (fun i => G.next i (a i) (b i))
  let c := income N (fun i => G.reward i (a i) (b i))
  have h1 : Bounded (1*Fintype.card (Fin n)) (detBits (Fintype.card (Fin n)) (rowBits N))
      (fun z => (R z).cramer (c z) k) := by
    simp only [Matrix.cramer_apply]
    apply Bounded.det
    intro i j
    by_cases e : j = k
    · simp only [Matrix.updateCol_apply,e,if_true]
      exact income_bound h a b i
    · simp only [Matrix.updateCol_apply,e,if_false]
      exact system_bound h a b i j
  have h2 := Bounded.det (A:=R) (system_bound h a b)
  have h3 : Bounded (n:=n) 0 r (fun _ => (2:ℝ)^r) := by
    simpa using Bounded.nat (n:=n) (d:=0) (le_refl (2^r))
  simp only [Patience.integer_form]
  simpa only [Fintype.card_fin,one_mul,zero_add] using
    (h3.mul h1).sub ((Bounded.nat (d:=0) hl).mul h2)

def degree (n a : ℕ) := n*(a^n+1)
def threshold (n a N r : ℕ) := Basis.cutoff (a^n) (gameBits n N r)

/-- An explicit bit bound in terms of the original input. It applies to
the common exponent and to every exponent used for an absorbing copy. -/
theorem schedule_width (n a N r : ℕ) {j : ℕ} (hj : j ≤ n) :
    width (exponent (degree n a) (threshold n a N r) j) ≤
      2*(n*width a) + gameBits n N r + 4 + n*(width n + n*width a + 2) := by
  let E := 2^(n*width a)
  let U := gameBits n N r
  let Q := 2^U
  have he : 1 ≤ E := Nat.one_le_two_pow
  have hq : 1 ≤ Q := Nat.one_le_two_pow
  have hu : U < Q := Nat.lt_two_pow_self
  have hr : a^n ≤ E := Patience.pow_le_width a n
  have wt : width (threshold n a N r + 1) ≤ 2*(n*width a) + U + 4 := by
    apply Nat.succ_le_of_lt
    apply (Nat.log2_lt (Nat.succ_ne_zero _)).mpr
    have sz : 2^(2*(n*width a) + U + 4) = 16*(E*E*Q) := by
      simp only [E,Q,← pow_add]; ring_nf
    rw [sz]
    have w : width (a^n) ≤ E+1 := (Patience.width_le_succ _).trans (by omega)
    have w' : width (a^n+1) ≤ E+2 := (Patience.width_le_succ _).trans (by omega)
    have er : width (a^n) * a^n ≤ (E+1)*E := Nat.mul_le_mul w hr
    have qr : U * a^n ≤ Q*E := Nat.mul_le_mul hu.le hr
    have h1 : E ≤ E*E := Nat.le_mul_of_pos_left E he
    have h2 : E*E ≤ E*E*Q := Nat.le_mul_of_pos_right _ hq
    have h3 : Q*E ≤ E*E*Q := by rw [Nat.mul_comm Q]; exact Nat.mul_le_mul_right _ h1
    have h4 : Q ≤ Q*E := Nat.le_mul_of_pos_right _ he
    unfold threshold Basis.cutoff detBits
    change width (a^n) * a^n + U*a^n + U + width (a^n+1) + 2 + 1 < _
    rw [add_mul,one_mul] at er
    omega
  have wm : width (degree n a + 2) ≤ width n + n*width a + 2 := by
    apply Nat.succ_le_of_lt
    apply (Nat.log2_lt (Nat.succ_ne_zero _)).mpr
    rw [pow_add,pow_add]
    have h1 : (n+1)*(E+1) ≤ 2^(width n)*(2*E) :=
      Nat.mul_le_mul (lt_width n) (by omega)
    have h2 : n*(a^n+1)+2 ≤ (n+1)*(E+1) := by
      rw [add_mul,one_mul]
      have hle := Nat.mul_le_mul_left n (Nat.add_le_add_right hr 1)
      omega
    have h3 : (2:ℕ)^width n * E > 0 := Nat.mul_pos (by positivity) he
    change n*(a^n+1)+2 < 2^width n * E * 2^2
    rw [← mul_assoc, mul_comm (2^width n) 2,mul_assoc] at h1
    omega
  exact (exponent_width _ _ _).trans (Nat.add_le_add wt (Nat.mul_le_mul hj wm))

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [NeZero n]

/-- No two solutions of the stopping equations in the specified region
can lie on strictly opposite sides of a dyadic threshold. -/
private theorem separated (h : Input.Common N G) {x y u v : Fin n → ℝ}
    (hx : Region (degree n (Fintype.card A)) (threshold n (Fintype.card A) N r) 0 x)
    (hy : Region (degree n (Fintype.card A)) (threshold n (Fintype.card A) N r) 0 y)
    (fx : ∀ i, Matrix.val (localPay G (x i) u i) = u i)
    (fy : ∀ i, Matrix.val (localPay G (y i) v i) = v i)
    (k : Fin n) (hl : l ≤ 2^r) (hi : (l:ℝ)/2^r < u k) (lo : v k < (l:ℝ)/2^r) :
    False := by
  classical
  have hr := Patience.row_at G h.pos (fun i => (hx i (Nat.zero_le _)).1.1)
    (fun i => (hx i (Nat.zero_le _)).1.2) fx hi
  have hc := Patience.column_at G h.pos (fun i => (hy i (Nat.zero_le _)).1.1)
    (fun i => (hy i (Nat.zero_le _)).1.2) fy lo
  apply Patience.conflict _ hc
  apply Basis.propagate (W:=dyadicGame G N k l r) (game_bound h k hl) _ _ hr
  · simpa only [Fintype.card_fun,Fintype.card_fin,degree,threshold] using hx
  · simpa only [Fintype.card_fun,Fintype.card_fin,degree,threshold] using hy

theorem diameter (h : Input.Common N G) {x y u v : Fin n → ℝ}
    (hx : Region (degree n (Fintype.card A)) (threshold n (Fintype.card A) N r) 0 x)
    (hy : Region (degree n (Fintype.card A)) (threshold n (Fintype.card A) N r) 0 y)
    (fx : ∀ i, Matrix.val (localPay G (x i) u i) = u i)
    (fy : ∀ i, Matrix.val (localPay G (y i) v i) = v i)
    (hu : UnitVec u) (hv : UnitVec v) (k : Fin n) : |u k - v k| ≤ bits r := by
  rw [abs_sub_le_iff]
  constructor
  · apply le_of_not_gt
    intro hgap
    obtain ⟨l,hl,hi,lo⟩ := Patience.between (hv k).1 (hu k).2 hgap
    exact separated h hx hy fx fy k hl hi lo
  · apply le_of_not_gt
    intro hgap
    obtain ⟨l,hl,hi,lo⟩ := Patience.between (hu k).1 (hv k).2 hgap
    exact separated h hy hx fy fx k hl hi lo

namespace Stopping
open Ordered
variable (S : Stopping (Fin n) A B)

/-- The data on the original states, excluding the jumps to absorbing copies. -/
def original : Game (Fin n) A B where
  next := S.next
  reward i _ _ := S.pay i
  range i _ _ := S.range i

omit [NeZero n] in
/-- The clamping in the analytic construction is inactive at a solution. -/
theorem at_zero {z : Fin n → ℝ} (hz : ∀ i, 0 < z i ∧ z i ≤ 1) :
    let w := W S.Fc S.pay 0 z
    UnitVec w ∧ ∀ i, Matrix.val (localPay S.original (z i) w i) = w i := by
  intro w
  have eq := W_zero S.hyp hz
  have hw : UnitVec w := by
    intro j
    have e := eq j
    have u := S.hyp.unit w j
    have p := S.range j
    have s := hz j
    change w j = z j * S.pay j + (1-z j) * S.Fc w j at e
    constructor <;> nlinarith
  have cl : (fun j => max 0 (min 1 (w j))) = w := funext fun j => by
    rw [min_eq_right (hw j).2, max_eq_right (hw j).1]
  refine ⟨hw,fun i => ?_⟩
  have hi : w i = z i * S.pay i + (1-z i) * S.Fc w i := eq i
  rw [Fc,cl] at hi
  change Matrix.val (fun a b => (1-z i)*(S.next i a b).avg w + z i*S.pay i) = w i
  rcases (hz i).2.eq_or_lt with he|he
  · rw [he] at hi ⊢
    simpa only [sub_self,zero_mul,zero_add,add_zero,Matrix.constant] using hi.symm
  · rw [Matrix.affine (fun a b => (S.next i a b).avg w) (sub_pos.mpr he)]
    exact (add_comm _ _).trans hi.symm

/-- Proposition C.2, with the priority value expressed by the nearest
fixed point recursion of Lemma C.1. -/
theorem several (h : Input.Common N S.original) {z : Fin n → ℝ}
    (hregion : Region (degree n (Fintype.card A)) (threshold n (Fintype.card A) N r) 0 z)
    (i : Fin n) :
    |W S.Fc S.pay 0 z i - V S.Fc S.pay n 0 i| ≤ bits r := by
  rw [abs_sub_comm]
  apply through_limits (m:=degree n (Fintype.card A))
    (T:=threshold n (Fintype.card A) N r) S.hyp _ i
  intro x hx j
  obtain ⟨ux,fx⟩ := S.at_zero (z:=x) (fun i => (hx i (Nat.zero_le _)).1)
  obtain ⟨uz,fz⟩ := S.at_zero (z:=z) (fun i => (hregion i (Nat.zero_le _)).1)
  exact diameter h hx hregion fx fz ux uz j

/-- Replace the jumps by the schedule of Proposition C.2. -/
def scheduled (m T : ℕ) : Stopping (Fin n) A B where
  next := S.next
  pay := S.pay
  range := S.range
  jump := Priority.jump m T
  jump_range _ := ⟨(bits_pos _).le,bits_unit _⟩


omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [NeZero n] in
/-- Clearing the common denominator of the doubled game costs at most
two shifted input words for each probability or reward. -/
theorem sparse_data (h : Input.Common N S.original) (m T : ℕ)
    (s t : Fin n ⊕ Fin n) (a : A) (b : B) :
    let M := exponent m T n
    let G := (S.scheduled m T).game
    let D : ℝ := (N:ℝ)*2^M
    Sparse (M+width N) (width N+width N) (D*(G.next s a b).prob t) ∧
    Sparse (M+width N) (width N+width N) (D*G.reward s a b) := by
  intro M G D
  have plain {x : ℝ} (hx : Sparse (width N) (width N) ((N:ℝ)*x)) :
      Sparse (M+width N) (width N) (D*x) := by
    have he : D*x = 2^M*((N:ℝ)*x) := by unfold D; ring
    rw [he]
    exact hx.shift M
  have single {x : ℝ} (hx : Sparse (width N) (width N) ((N:ℝ)*x)) (i : Fin n) :
      Sparse (M+width N) (width N) (D*(Priority.jump m T i*x)) := by
    let d := exponent m T (n-1-i.val)
    have hd : d ≤ M := exponent_mono m T (by omega)
    have e : D*(Priority.jump m T i*x) = 2^(M-d)*((N:ℝ)*x) := by
      change ((N:ℝ)*2^M)*(1/2^d*x) = _
      conv_lhs => rw [← Nat.sub_add_cancel hd, pow_add]
      field_simp
      ring
    rw [e]
    exact (hx.shift (M-d)).enlarge (by omega) le_rfl
  have rw0 (i : Fin n) : Sparse (M+width N) (width N+width N) (D*S.pay i) :=
    (plain (x:=S.pay i) (h.r i a b)).extend (by omega)
  have unit : Sparse (width N) (width N) ((N:ℝ)*1) := by
    rw [mul_one]
    exact Sparse.natural (lt_width N)
  rcases s with i|i
  · refine ⟨?_,rw0 i⟩
    cases t with
    | inl j =>
      let p := (S.next i a b).prob j
      have hp : Sparse (width N) (width N) ((N:ℝ)*p) := h.p i a b j
      change Sparse _ _ (D*((1-Priority.jump m T i)*p))
      rw [sub_mul,one_mul,mul_sub]
      exact (plain hp).sub (single hp i)
    | inr j =>
      change Sparse _ _ (D*(if j = i then Priority.jump m T i else 0))
      split
      · simpa only [mul_one] using (single unit i).extend (Nat.le_add_right _ (width N))
      · rw [mul_zero]; exact Sparse.zero _ _
  · refine ⟨?_,rw0 i⟩
    change Sparse _ _ (D*(Mix.pure (Sum.inr i : Fin n ⊕ Fin n)).prob t)
    simp only [Mix.pure]
    split
    · exact (plain unit).extend (by omega)
    · rw [mul_zero]; exact Sparse.zero _ _
omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [NeZero n] in
/-- In the matrix actually queried by the doubled game, M contributes
to the exponent bound only. The term count depends on the bit length
of the original common denominator N, even when N * 2^M is long. -/
theorem scaled (h : Input.Common N S.original) (m T H : ℕ)
    {e t : ℕ} {p : Fin n ⊕ Fin n → ℤ} (hp : ∀ i, Sparse e t (p i : ℝ))
    (s : Fin n ⊕ Fin n) (a : A) (b : B) :
    let M := exponent m T n
    let G := (S.scheduled m T).game
    let w := Input.raw G (N*2^M) H 1 (2^M) (fun j => (p j : ℝ)) s a b
    Sparse (Input.exponent (M+width N) M e H)
      (Input.length (Fintype.card (Fin n ⊕ Fin n)) (width N+width N) 1 t) w ∧
      ∃ z : ℤ, w = z := by
  intro M G w
  have eq : ((N*2^M : ℕ):ℝ) = (N:ℝ)*2^M := by simp
  have hn : Sparse (M+width N) (width N+width N) ((N*2^M : ℕ):ℝ) := by
    rw [eq, mul_comm]
    exact ((Sparse.natural (lt_width N)).shift M).extend (Nat.le_add_right _ _)
  have hs := Input.short_of_words (G:=G) (p:=fun j => (p j : ℝ)) hn
    (fun i u v j => by rw [eq]; exact (S.sparse_data h m T i j u v).1)
    (fun i u v => by rw [eq]; exact (S.sparse_data h m T i i u v).2)
    (Input.dyadic M) hp H s a b
  exact ⟨hs,hs.integer⟩

/-- Apply the same dyadic solver as for Theorem 1.1 to the doubled game.
The target is the nearest fixed point recursion. Its identification with
the infinite-play value is the cited priority game theorem. -/
theorem approximate [LinearOrder (Fin n ⊕ Fin n)] [LinearOrder B]
    (first : B) (h : Input.Common N S.original) (a : ℕ) (i : Fin n) :
    let m := degree n (Fintype.card A)
    let T := threshold n (Fintype.card A) N (a+1)
    let M := exponent m T n
    let G := (S.scheduled m T).game
    |(Rises.Unit.answer first G (N*2^M) M (a+1) (.inl i) : ℝ) * bits (a+1+3)
      - V S.Fc S.pay n 0 i| ≤ bits a := by
  intro m T M G
  let C := S.scheduled m T
  have hd : 0 < N*2^M := Nat.mul_pos h.pos (by positivity)
  have bound := C.solve first hd M (a+1) i
  have rate : |C.value (bits M) i - V S.Fc S.pay n 0 i| ≤ bits (a+1) := by
    rw [← C.W_zero_eq (bits_pos M) (bits_unit M)]
    exact S.several h (r:=a+1) (schedule m T) i
  have h1 : bits (a+1) = bits a / 2 := by unfold bits; rw [pow_succ]; ring
  have h2 : bits (a+1+1) ≤ bits (a+1) := bits_mono (Nat.le_succ _)
  exact (abs_sub_le _ (C.value (bits M) i) _).trans (by
    change |(Rises.Unit.answer first C.game (N*2^M) M (a+1) (.inl i) : ℝ) * bits (a+1+3)
      - C.value (bits M) i| + _ ≤ _
    linarith only [h1,h2,bound,rate])

end Stopping

end PriceGames.Priority
