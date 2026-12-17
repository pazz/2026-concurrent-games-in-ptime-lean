import PriceGames.BitCost.Joint
import PriceGames.Priority.Value

/-!
# Sparse input for the priority reduction

In the semantics the denominator is D = N * 2^M. The algorithm only
shifts words for N and the old numerators. In particular it never
converts D to a word by enumerating its bits.
-/

namespace PriceGames.Priority.Costed
open Exec Discount Degree

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
  (g : Data (Fin n) A B) (m T : ℕ)

abbrev Double (n : ℕ) := Fin n ⊕ Fin n

def shift (i : Fin n) := exponent m T n - exponent m T (n-1-i.val)

def shifted (e c : ℕ) : Num := Num.pow2 e * Num.fromNat c

def weight (s : Double n) (a : A) (b : B) (t : Double n) : Num :=
  match s,t with
  | .inl i,.inl j =>
    shifted (exponent m T n) (g.jump i a b j) - shifted (shift m T i) (g.jump i a b j)
  | .inl i,.inr j => if j = i then shifted (shift m T i) g.den else 0
  | .inr i,.inr j => if j = i then shifted (exponent m T n) g.den else 0
  | .inr _,.inl _ => 0

def prize (s : Double n) (a : A) (b : B) : Num :=
  shifted (exponent m T n) (g.reward (Sum.elim id id s) a b)

def source : Joint.Source (Double n) A B where
  base := g.den
  eval H M p i a b :=
    let d := Num.pow2 M
    (d-1)*(∑ j, weight g m T i a b j * p j) +
      Num.pow2 H * prize g m T i a b - d*(shifted (exponent m T n) g.den * p i)

variable {g} {S : Stopping (Fin n) A B}

theorem scale (i : Fin n) :
    (2:ℝ)^shift m T i = 2^exponent m T n * Priority.jump m T i := by
  let d := exponent m T (n-1-i.val)
  have hd : d ≤ exponent m T n := exponent_mono m T (by omega)
  change (2:ℝ)^(exponent m T n - d) = 2^exponent m T n * (1/2^d)
  conv_rhs => rw [← Nat.sub_add_cancel hd, pow_add]
  field_simp

omit [Fintype A] [Fintype B] in
theorem weight_eq (h : Encodes g S.original) (s : Double n) (a : A) (b : B) (t : Double n) :
    (weight g m T s a b t).val =
      (g.den:ℝ)*2^exponent m T n * (((S.scheduled m T).game.next s a b).prob t) := by
  have hj (i j : Fin n) : (g.jump i a b j : ℝ) = g.den * (S.next i a b).prob j :=
    (h.jump i a b j).symm
  rcases s with i|i <;> rcases t with j|j
  · simp only [weight,shifted,Num.sub_val,Num.mul_val,Num.pow2_val,Num.nat_val,
      Stopping.game,Stopping.scheduled,Stopping.step,hj,scale]
    ring
  · by_cases he : j = i <;>
      simp [weight,he,shifted,Stopping.game,Stopping.scheduled,Stopping.step,scale]
    ring
  · simp [weight,Stopping.game,Mix.pure]
  · by_cases he : j = i <;> simp [weight,he,shifted,Stopping.game,Mix.pure]
    ring

omit [Fintype A] [Fintype B] in
theorem prize_eq (h : Encodes g S.original) (s : Double n) (a : A) (b : B) :
    (prize g m T s a b).val =
      (g.den:ℝ)*2^exponent m T n * (S.scheduled m T).game.reward s a b := by
  have hr (i : Fin n) : (g.reward i a b : ℝ) = g.den * S.pay i := (h.reward i a b).symm
  cases s <;> simp [prize,shifted,hr,Stopping.game,Stopping.scheduled] <;> ring

omit [Fintype A] [Fintype B] in
theorem raw_eq (h : Encodes g S.original) (H : ℕ) (p : Vec (Double n)) (s : Double n) (a : A) :
    let M := exponent m T n
    view ((source g m T).eval H M p s a) =
      Input.raw (S.scheduled m T).game (g.den*2^M) H 1 (2^M) (view p) s a := by
  intro M
  funext b
  simp [view,source,Input.raw,weight_eq m T h,prize_eq m T h,shifted,M,mul_comm (2^exponent m T n : ℝ) (g.den:ℝ)]

theorem represents (h : Encodes g S.original) (a : ℕ) :
    let M := exponent m T n
    Joint.Represents (source g m T) (S.scheduled m T).game (g.den*2^M) M a := by
  intro M
  unfold Joint.Represents
  intro y p hp s
  have eq (u : A) : view (Joint.matrix (source g m T) y p s u) =
      Input.raw (S.scheduled m T).game (g.den*2^M) y.H 1 (2^M) (view p) s u :=
    raw_eq m T h y.H p s u
  simp only [eq]
  constructor
  · have den : Sparse (M+width g.den) (width g.den+width g.den) ((g.den*2^M:ℕ):ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
      exact ((Sparse.natural (lt_width g.den)).shift M).extend (Nat.le_add_right _ _)
    have H := Input.short_of_words (G:=(S.scheduled m T).game) den
      (fun i u v j => by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact (S.sparse_data h.common m T i j u v).1)
      (fun i u v => by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        exact (S.sparse_data h.common m T i i u v).2)
      (Input.dyadic M) hp y.H s
    exact fun u v => (H u v).envelope
  · funext u v
    rw [Input.clears _ _ _ _ (by positivity)]
    change _ = Rises.Unit.factor (g.den*2^M) M y.k *
      Rises.matrix (S.scheduled m T).game (bits M) (fun j => bits (M+y.k) * view p j) s u v
    unfold Input.multiplier Rises.Unit.factor Rises.matrix bits
    have ey : y.H = M+y.k := rfl
    rw [ey,pow_add _ M (M+y.k)]
    ring

/-- Original dimensions and denominator, before adding the absorbing copies. -/
structure Fits (g : Data (Fin n) A B) (a L : ℕ) : Prop where
  states : 2*(n+n+1) ≤ baseSize L
  rows : Lim (baseSize L) 1 (Fintype.card A)
  cols : 2*(Fintype.card B+1) ≤ baseSize L
  den : Lim (baseSize L) 1 (width g.den)
  accuracy : Lim (baseSize L) 1 (a+1)

variable {a L : ℕ}

/-- The whole schedule is stored as binary exponents, including the
one at each intermediate step of the recurrence. -/
theorem schedule_size (h : Fits g a L) {j : ℕ} (hj : j ≤ n) :
    Lim (baseSize L) 12 (width (exponent (degree n (Fintype.card A))
      (threshold n (Fintype.card A) g.den (a+1)) j)) := by
  let Z := baseSize L
  letI : Large Z := ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  have hn : Lim Z 1 n := by rw [Lim,pow_one]; have := h.states; unfold Z; omega
  have u := small Z 1
  have t := small Z 2
  have det := (hn.log.mul hn).add (((u.add h.den).add u).mul hn)
  have game := (h.accuracy.add det).add u
  have f := hn.mul h.rows.log
  have b := (((t.mul f).add game).add (small Z 4)).add (hn.mul ((hn.log.add f).add t))
  exact (b.raise (by decide : _ ≤ 12)).smaller (schedule_width _ _ _ _ hj)

def prepare (g : Data (Fin n) A B) (a : ℕ) :=
  source g (degree n (Fintype.card A)) (threshold n (Fintype.card A) g.den (a+1))

def rate (g : Data (Fin n) A B) (a : ℕ) :=
  exponent (degree n (Fintype.card A)) (threshold n (Fintype.card A) g.den (a+1)) n

theorem fits (h : Fits g a L) :
    Joint.FitsInput (Joint.parameters (prepare g a) (rate g a) (a+1)) (baseSize L) := by
  refine ⟨?_,h.rows,h.cols,h.den,schedule_size h le_rfl,h.accuracy⟩
  simpa only [Joint.parameters,Double,Fintype.card_sum,Fintype.card_fin] using h.states

local instance doubleOrder : LinearOrder (Double n) :=
  LinearOrder.lift' (finSumFinEquiv : Double n ≃ Fin (n+n)) finSumFinEquiv.injective

variable [DecidableEq A] [LinearOrder B] [Nonempty B] [NeZero n] (first : B)

/-- Restrict the vector to the original states. The cost includes
both copies of every state. -/
def run (g : Data (Fin n) A B) (a L : ℕ) : (Fin n → ℕ) × ℕ :=
  let z := Joint.timed first (prepare g a) (rate g a) (a+1) L
  (fun i => z.1 (.inl i),z.2)

omit [NeZero n] in
theorem jobs (h : Fits g a L) :
    let y := Joint.parameters (prepare g a) (rate g a) (a+1)
    Pivot.Three.Billed (Joint.vector first (prepare g a) y).spent (baseSize L) 84750 :=
  Joint.billed first _ _ _ _ (fits h)

theorem bound (h : Fits g a L) : (run first g a L).2 ≤ Joint.budget L :=
  (Joint.time_bound first _ _ _ _ (fits h)).2

variable [Nonempty A]

theorem correct (h : Fits g a L) (hg : Encodes g S.original) (i : Fin n) :
    (run first g a L).1 i ≤ 2^(a+1+3) ∧
    |((run first g a L).1 i : ℝ) * bits (a+1+3) - lower S.original S.pay i| ≤ bits a := by
  have e := (Joint.source_eq first (represents _ _ hg (a+1)) L (fits h)).1
  change (Joint.timed first (prepare g a) (rate g a) (a+1) L).1 = _ at e
  simp only [run,e]
  exact ⟨Rises.Unit.answer_le _ _ _ _ _ _,S.approximate_value first hg.common a i⟩

end PriceGames.Priority.Costed
