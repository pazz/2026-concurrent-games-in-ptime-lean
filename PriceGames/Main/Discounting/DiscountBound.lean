import PriceGames.Main.Discounting.Stationary
import PriceGames.Main.Numerators

/-!
An explicit discount bound from dyadic thresholds. Let n be the number of
states, N a common denominator and r the requested bits. The exponent of
the discount is polynomial in the numbers of pure stationary strategies.
We never enumerate them.
-/
noncomputable section
namespace PriceGames.Patience
open Finset
open Discount (bits bits_pos bits_mono)
variable {I A B : Type*} [Fintype I] [DecidableEq I] {G : Game I A B}
    {N r l : ℕ} {x y : ℝ}

def rowBits (N : ℕ) := 1 + width N + 1
def gameBits (n N r : ℕ) := r + detBits n (rowBits N) + 1

theorem data {z : ℝ} (h : ∃ k : ℕ, z = k) (hz : z ≤ N) :
    Bounded (width N) (fun _ => z) := by
  obtain ⟨k,rfl⟩ := h
  exact Bounded.nat ((show k ≤ N by exact_mod_cast hz).trans (lt_width _).le)

theorem system_bound (h : Input.Common N G) (a : I → A) (b : I → B) (i j : I) :
    Bounded (rowBits N)
      (fun z => system N (fun i => G.next i (a i) (b i)) (fun _ => z) i j) := by
  let P := G.next i (a i) (b i)
  have hp : P.prob j ≤ 1 := (single_le_sum (s:=univ) (fun i _ => P.pos i)
    (mem_univ j)).trans_eq P.mass
  have h0 : Bounded 0 (fun z => z) := Expansion.indeterminate
  have h1 := data (h.next i (a i) (b i) j) (mul_le_of_le_one_right (by positivity) hp)
  have h2 := ((Bounded.one 0).sub h0).mul h1
  have h3 : Bounded (1 + width N) (fun _ => if i = j then (N:ℝ) else 0) := by
    by_cases e : i = j
    · simp only [e,if_true]
      exact (Bounded.nat (lt_width N).le).up (by omega)
    · simp only [e,if_false]; exact Bounded.zero _
  exact h3.sub h2

omit [DecidableEq I] in
theorem income_bound (h : Input.Common N G) (a : I → A) (b : I → B) (i : I) :
    Bounded (rowBits N)
      (fun z => income N (fun i => G.reward i (a i) (b i)) (fun _ => z) i) := by
  have hh := data (h.reward i (a i) (b i))
    (mul_le_of_le_one_right (by positivity) (G.range i (a i) (b i)).2)
  have hz : Bounded 0 (fun z => z) := Expansion.indeterminate
  exact (hz.mul hh).up (by unfold rowBits; omega)

theorem game_bound (h : Input.Common N G) (k : I) (hl : l ≤ 2^r) (a : I → A) (b : I → B) :
    Bounded (gameBits (Fintype.card I) N r) (fun z => dyadicGame G N k l r (fun _ => z) a b) := by
  let R := fun z : ℝ => system N (fun i => G.next i (a i) (b i)) (fun _ => z)
  let c := fun z : ℝ => income N (fun i => G.reward i (a i) (b i)) (fun _ => z)
  have h1 : Bounded (detBits (Fintype.card I) (rowBits N)) (fun z => (R z).cramer (c z) k) := by
    simp only [Matrix.cramer_apply]
    apply Bounded.det
    intro i j
    by_cases e : j = k
    · simp only [Matrix.updateCol_apply,e,if_true]
      exact income_bound h a b i
    · simp only [Matrix.updateCol_apply,e,if_false]
      exact system_bound h a b i j
  have h2 := Bounded.det (A:=R) (system_bound h a b)
  have h3 : Bounded r (fun _ => (2:ℝ)^r) := by simpa using Bounded.nat (le_refl (2^r))
  simp only [integer_form]
  exact (h3.mul h1).sub ((Bounded.nat hl).mul h2)

def exponent (n a b N r : ℕ) := cutoff (a^n) (b^n) (gameBits n N r)

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [Nonempty I]

def time (_G : Game I A B) (N r : ℕ) :=
  exponent (Fintype.card I) (Fintype.card A) (Fintype.card B) N r

theorem separated (h : Input.Common N G) (k : I) (hl : l ≤ 2^r)
    (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≤ bits (time G N r)) (hy' : y ≤ bits (time G N r))
    (ha : (l:ℝ)/2^r < value G x k) (hb : value G y k < (l:ℝ)/2^r) : False := by
  classical
  have hu : bits (time G N r) ≤ 1 := Ratios.tiny_le _
  apply no_cross (W:=fun z => dyadicGame G N k l r (fun _ => z)) (game_bound h k hl) hx hy _ _
    (row G h.pos hx (hx'.trans hu) ha) (column G h.pos hy (hy'.trans hu) hb)
  · simpa only [Fintype.card_fun] using hx'
  · simpa only [Fintype.card_fun] using hy'

theorem between (hy : 0 ≤ y) (hx : x ≤ 1) (h : bits r < x-y) :
    ∃ l : ℕ, l ≤ 2^r ∧ (l:ℝ)/2^r < x ∧ y < (l:ℝ)/2^r := by
  let l := ⌊y*2^r⌋₊+1
  have he : (l:ℝ) < x*2^r := by
    have e := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^r)).mp h
    have ht := Nat.floor_le (show 0 ≤ y*2^r by positivity)
    dsimp [l]
    push_cast
    linarith
  have hu : (l:ℝ) ≤ 2^r := he.le.trans (mul_le_of_le_one_left (by positivity) hx)
  refine ⟨l,by exact_mod_cast hu,(div_lt_iff₀ (by positivity)).mpr he,
    (lt_div_iff₀ (by positivity)).mpr ?_⟩
  simpa [l] using Nat.lt_floor_add_one (y*2^r)

theorem small_discounts (h : Input.Common N G) (r : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hx' : x ≤ bits (time G N r)) (hy' : y ≤ bits (time G N r)) (k : I) :
    |value G x k - value G y k| ≤ bits r := by
  have hu : bits (time G N r) ≤ 1 := Ratios.tiny_le _
  have vx := limit_unit (G.op_unit hx.le (hx'.trans hu)) k
  have vy := limit_unit (G.op_unit hy.le (hy'.trans hu)) k
  rw [abs_sub_le_iff]
  constructor
  · by_contra! hn
    obtain ⟨l,hl,ha,hb⟩ := between vy.1 vx.2 hn
    exact separated h k hl hx hy hx' hy' ha hb
  · by_contra! hn
    obtain ⟨l,hl,ha,hb⟩ := between vx.1 vy.2 hn
    exact separated h k hl hy hx hy' hx' ha hb

end PriceGames.Patience
