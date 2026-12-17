import PriceGames.BitCost.Words

/-! Integer linear programs for the game and the market, including the LP decision algorithm. -/

/- Shift -/
section
namespace PriceGames.Exec
open Finset Sign
variable {B : Type*} {m K D : ℕ}

def mag (x : Num) := if 0 ≤ x then x else -x

@[simp] theorem mag_eq (x : Num) : (mag x).val = |x.val| := by
  rw [mag]
  split
  · exact (abs_of_nonneg (by simpa using ‹0 ≤ x›)).symm
  · simp only [Num.neg_val]
    exact (abs_of_neg (by simpa using ‹¬ 0 ≤ x›)).symm

def boost (H : ℕ) (p : Num) := Num.pow2 ((H:ℤ) - p.bound H).toNat

theorem boost_ok {H : ℕ} {p : Num} (hp : |p.val| ≤ H) :
    (boost H p).val = 2^H * scale p.val := by
  have e := Num.bound_val H p hp
  have h : p.bound H ≤ (H:ℤ) := by
    exact_mod_cast (e.trans_le (abs_le.mp hp).2)
  have hf : ⌊p.val⌋ = p.bound H := by rw [← e,Int.floor_intCast]
  rw [boost,Num.pow2_val,scale,hf,← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h),
    sub_eq_add_neg,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast]

variable [Fintype B]

def shift (q m K D : ℕ) := Ledger.cap q K D * 2^m

theorem shifted {p : Vec B} (h : Ledger.Simple m K D (view p)) (i : B) :
    (boost (shift (Fintype.card B) m K D) (p i)).val =
      2^(shift (Fintype.card B) m K D) * scale (view p i) := by
  apply boost_ok
  simpa [shift,view] using (h i).abs_bound

variable [Nonempty B]

def rowMax (x : Vec B) : Num := univ.sup' univ_nonempty (fun i => mag (x i))

theorem rowMax_eq (x : Vec B) : (rowMax x).val = topVal (fun i => |(x i).val|) := by
  apply le_antisymm
  · obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty (fun i => mag (x i))
    rw [rowMax,hj,mag_eq]; exact le_topVal (fun i => |(x i).val|) j
  · apply topVal_le; intro i
    rw [← mag_eq]; exact Num.le_iff.mp (le_sup' (fun i => mag (x i)) (mem_univ i))

theorem normalize {H : ℕ} {x : Vec B} {v : B → ℝ}
    (h : ∀ i, (x i).val = 2^H * v i) (j : B) :
    0 ≤ (rowMax x).val ∧ |(x j).val / (rowMax x).val| ≤ 1 ∧
    (x j).val / (rowMax x).val = v j / topVal (fun i => |v i|) := by
  rw [rowMax_eq]
  have hu (i : B) := le_topVal (fun i => |(x i).val|) i
  have hz := (abs_nonneg _).trans (hu j)
  refine ⟨hz,?_,?_⟩
  · rw [abs_div,abs_of_nonneg hz]
    exact div_le_one_of_le₀ (hu j) hz
  · have hp : 0 < (2:ℝ)^H := by positivity
    have e : topVal (fun i => |(x i).val|) = 2^H * topVal (fun i => |v i|) := by
      simp only [h,abs_mul,abs_of_pos hp]
      apply le_antisymm
      · exact topVal_le (fun i => mul_le_mul_of_nonneg_left (le_topVal (fun i => |v i|) i) hp.le)
      · obtain ⟨i,hi⟩ := topVal_at (fun i => |v i|)
        rw [← hi]; exact le_topVal (fun i => 2^H * |v i|) i
    rw [e,h,mul_div_mul_left _ _ hp.ne']

end PriceGames.Exec
end

/- RationalLP -/
section
namespace PriceGames.LP
open Finset
variable {X Y : Type*}

abbrev Clause (X : Type*) := (X → ℚ) × ℚ
abbrev System (X : Type*) := Finset (Clause X)
abbrev Test (X : Type*) := System X → Bool

variable [Fintype X]

noncomputable def dot (a : X → ℚ) (x : X → ℝ) := ∑ i, (a i:ℝ)*x i
def Holds (c : Clause X) (x : X → ℝ) := dot c.1 x ≤ c.2
def Sat (S : System X) (x : X → ℝ) := ∀ c ∈ S, Holds c x
def Correct (solve : Test X) := ∀ S, solve S = true ↔ ∃ x, Sat S x

theorem combine (S T : System X) (x : X → ℝ) :
    Sat (S ∪ T) x ↔ Sat S x ∧ Sat T x := by
  simp [Sat,or_imp,forall_and]

theorem one (c : Clause X) (x : X → ℝ) :
    Sat {c} x ↔ Holds c x := by simp [Sat]

def rows (s : Finset Y) (c : Y → Clause X) : System X := s.image c

theorem each (s : Finset Y) (c : Y → Clause X) (x : X → ℝ) :
    Sat (rows s c) x ↔ ∀ i ∈ s, Holds (c i) x := by
  simp [Sat,rows]

theorem all [Fintype Y] (c : Y → Clause X) (x : X → ℝ) :
    Sat (rows univ c) x ↔ ∀ i, Holds (c i) x := by simp [each]

theorem dot_zero (x : X → ℝ) : dot 0 x = 0 := by simp [dot]

theorem dot_sub (a b : X → ℚ) (x : X → ℝ) :
    dot (a-b) x = dot a x - dot b x := by simp [dot,sub_mul,sum_sub_distrib]

theorem dot_mul (q : ℚ) (a : X → ℚ) (x : X → ℝ) :
    dot (q • a) x = q * dot a x := by simp [dot,mul_sum,mul_assoc]

theorem dot_neg (a : X → ℚ) (x : X → ℝ) : dot (-a) x = -dot a x := by
  simp [dot]

theorem union_ok (s : Finset Y) (c : Y → System X) (x : X → ℝ) :
    Sat (s.biUnion c) x ↔ ∀ i ∈ s, Sat (c i) x := by
  simp [Sat]
  aesop

variable [DecidableEq X]

def basis (i : X) : X → ℚ := fun j => if i = j then 1 else 0

theorem dot_basis (i : X) (x : X → ℝ) : dot (basis i) x = x i := by
  simp [dot,basis,apply_ite,ite_mul]

def bounds (i : X) (l r : ℚ) : System X := {(-basis i,-l),(basis i,r)}

theorem bounds_ok (i : X) (l r : ℚ) (x : X → ℝ) :
    Sat (bounds i l r) x ↔ (l:ℝ) ≤ x i ∧ x i ≤ r := by
  simp [bounds,Sat,Holds,dot_basis,dot_neg]

end PriceGames.LP
end

/- SignLP -/
section
namespace PriceGames.Exec
open LP Finset Sign
variable {A B : Type*}

def demand (Q : ℕ) (z : A → ℤ) (c : ℚ) : Clause A :=
  (fun i => -((z i:ℚ)/Q),-c)
end PriceGames.Exec
end

/- Column -/
section
namespace PriceGames.Exec
open Finset Sign
variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [Nonempty B]
    {m K D : ℕ} {U : A → Vec B} {p : Vec B} {test : LP.Test A}

noncomputable def atScale (U : A → Vec B) (p : Vec B) :=
  scaled (fun i => view (U i)) (fun j => scale (view p j))

def inflate (m K D : ℕ) (U : A → Vec B) (p : Vec B) (i : A) (j : B) :=
  U i j * boost (shift (Fintype.card B) m K D) (p j)

omit [Fintype A] [DecidableEq A] in
theorem inflate_eq (h : Ledger.Simple m K D (view p)) (U : A → Vec B) (i : A) (j : B) :
    let x := inflate m K D U p i
    0 ≤ (rowMax x).val ∧ |(x j).val / (rowMax x).val| ≤ 1 ∧
    (x j).val / (rowMax x).val = atScale U p i j := by
  let v := fun j => (U i j).val * scale (view p j)
  have he (l : B) : (inflate m K D U p i l).val = 2^(shift (Fintype.card B) m K D)*v l := by
    rw [inflate,Num.mul_val,shifted h,mul_left_comm]
  have hf : topVal (fun i => |v i|) =
      factor (fun i => view (U i)) (fun j => scale (view p j)) i := by
    simp [v,factor,view,abs_mul,abs_of_pos (scale_pos _)]
  have hr := normalize he j
  rw [hf] at hr
  exact hr
end PriceGames.Exec
end

/- IntegerGame -/
section
namespace PriceGames.Exec
variable {I A B : Type*}

structure Data (I A B : Type*) where
  den : ℕ
  jump : I → A → B → I → ℕ
  reward : I → A → B → ℕ

structure Graph (I A B : Type*) where
  den : ℕ
  jump : I → A → B → I → ℕ
  goal : I → Bool

variable [Fintype I]

structure Encodes (g : Data I A B) (G : Game I A B) : Prop where
  pos : 0 < g.den
  jump : ∀ i a b j, (g.den:ℝ) * (G.next i a b).prob j = g.jump i a b j
  reward : ∀ i a b, (g.den:ℝ) * G.reward i a b = g.reward i a b

theorem Encodes.common {g : Data I A B} {G : Game I A B} (h : Encodes g G) :
    Input.Common g.den G :=
  ⟨h.pos,fun i a b j => ⟨_,h.jump i a b j⟩,fun i a b => ⟨_,h.reward i a b⟩⟩

structure Describes (g : Graph I A B) (G : Arena I A B) : Prop where
  pos : 0 < g.den
  jump : ∀ i a b j, (g.den:ℝ) * (G.next i a b).prob j = g.jump i a b j
  goal : G.goal = g.goal

def Graph.absorb [DecidableEq I] (g : Graph I A B) : Data I A B where
  den := g.den
  jump i a b j := if g.goal i then (if j = i then g.den else 0) else g.jump i a b j
  reward i _ _ := if g.goal i then g.den else 0

theorem Describes.absorb [DecidableEq I] {g : Graph I A B} {G : Arena I A B} (h : Describes g G) :
    Encodes g.absorb G.absorb := by
  refine ⟨h.pos,?_,?_⟩
  · intro i a b j
    cases he : g.goal i
    · simp [Arena.absorb,Graph.absorb,h.goal,he,h.jump]
    · by_cases e : j = i <;> simp [Arena.absorb,Graph.absorb,h.goal,he,Mix.pure,e]
  · intro i a b
    cases he : g.goal i <;> simp [Arena.absorb,Graph.absorb,h.goal,he]

end PriceGames.Exec
end

/- Encode -/
section
namespace PriceGames

instance : AddCommMonoid Num where
  add_assoc a b c := Num.eq_of_val (by simp [add_assoc])
  zero_add a := Num.eq_of_val (by simp)
  add_zero a := Num.eq_of_val (by simp)
  add_comm a b := Num.eq_of_val (by simp [add_comm])
  nsmul := nsmulRec

@[simp] theorem Num.sum_val {I : Type*} (s : Finset I) (f : I → Num) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi,ih]

namespace Exec
open Discount (bits)
variable {I A B : Type*} [Fintype I] {g : Data I A B} {G : Game I A B}

def raw (g : Data I A B) (H : ℕ) (a d : Num) (p : Vec I) (i : I) (u : A) (v : B) :=
  (d-a)*(∑ j, Num.fromNat (g.jump i u v j)*p j) +
    Num.pow2 H*(a*Num.fromNat (g.reward i u v)) - d*(Num.fromNat g.den*p i)

theorem raw_ok (hg : Encodes g G) (H : ℕ) (a d : Num) (p : Vec I) (i : I) (u : A) :
    view (raw g H a d p i u) =
    Input.raw G g.den H a.val d.val (view p) i u := by
  funext v
  simp [view,raw,Input.raw,hg.jump,hg.reward]

def round (H b : ℕ) (p : Num) :=
  let y := Num.pow2 H
  let x := max 0 (min y p)
  (-Num.ceiling (2^b) (-x) y).toNat

theorem round_ok (H b : ℕ) (p : Num) :
    round H b p = Algorithm.binary b (bits H*p.val) := by
  let y := Num.pow2 H
  let x := max 0 (min y p)
  have hp : 0 < y.val := by simp [y]
  have he : x.val = max 0 (min y.val p.val) := by
    have g (a b : Num) : (min a b).val = min a.val b.val := by
      simp only [min_def,Num.le_iff]; split <;> rfl
    have f (a b : Num) : (max a b).val = max a.val b.val := by
      simp only [max_def,Num.le_iff]; split <;> rfl
    unfold x
    rw [f,g,Num.zero_val]
  have h : x.val / y.val = Algorithm.clip (bits H*p.val) := by
    rw [he,← max_div_div_right hp.le,zero_div,← min_div_div_right hp.le,div_self hp.ne',
      Algorithm.clip,bits,div_mul_eq_mul_div,one_mul]
    simp [y]
  have hu : |(-x).val / y.val| ≤ 1 := by
    rw [Num.neg_val,neg_div,abs_neg,h,Algorithm.clip,abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  change (-Num.ceiling (2^b) (-x) y).toNat = _
  rw [Num.ceiling_ok _ hp.le hu,Num.neg_val,neg_div,h,mul_neg,Int.ceil_neg,neg_neg,
    Int.floor_toNat,Algorithm.binary,mul_comm _ (Algorithm.clip _)]
  simp
end Exec
end PriceGames
end

/- ThresholdLP -/
section
namespace PriceGames.Exec.Signed
open LP Finset
open Sign.Threshold (grid threshold)
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]

def system (C : A → B → ℤ) (j : B) : System A :=
  univ.biUnion (fun i => bounds i 0 1) ∪
    rows univ (fun l => demand 1 (fun i => C i l) 0) ∪
    {demand 1 (fun i => C i j) (threshold A B)}

theorem lp_ok {check : Test A} (ho : Correct check) (C : A → B → ℤ) (j : B) :
    check (system C j) = true ↔ Sign.Threshold.Pass C j := by
  rw [ho,Sign.Threshold.Pass]
  apply exists_congr
  intro x
  have e (l : B) (a : ℚ) :
      LP.Holds (demand 1 (fun i => C i l) a) x ↔ (a:ℝ) ≤ Sign.Threshold.score C x l := by
    simp only [LP.Holds,demand,LP.dot,Rat.cast_neg,Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,
      Nat.cast_one,div_one,neg_mul,sum_neg_distrib,neg_le_neg_iff,Sign.Threshold.score]
    simp only [mul_comm (x _)]
  simp only [system,combine,union_ok,bounds_ok,mem_univ,true_implies,all,one,e,
    Rat.cast_zero,Rat.cast_one,Rat.cast_natCast,and_assoc,UnitVec]

variable [Nonempty B] {check : LP.Test A}

def column (check : LP.Test A) (m K D : ℕ) (U : A → Vec B) (k : ℕ) : Lab B :=
  fun p =>
    let Q := grid A B k
    let x := inflate m K D U p
    let y := readAt 0 (save (fun i => rowMax (x i)))
    let F := fun i l => Num.ceiling Q (x i l) (y i)
    fun j => check (system F j)

theorem column_ok [Nonempty A] (ht : LP.Correct check) (m K D k : ℕ) (U : A → Vec B) :
    Reflects m K D (column check m K D U k) (Sign.Threshold.label (fun i => view (U i)) k) := by
  intro p h
  have eq : (fun i l => Num.ceiling (grid A B k) (inflate m K D U p i l)
      (rowMax (inflate m K D U p i))) = Sign.Threshold.round k (atScale U p) := by
    funext i l
    obtain ⟨hn,hu,he⟩ := inflate_eq h U i l
    rw [Num.ceiling_ok _ hn hu,he]; rfl
  funext j
  apply Bool.eq_iff_iff.mpr
  simp only [column,saved,eq,lp_ok ht,Sign.Threshold.label,decide_eq_true_eq]
  rfl

end PriceGames.Exec.Signed
end

/- WeightGrid -/
section
namespace PriceGames.Optimize
open Finset
variable {E : Type*} [Fintype E]

def divisor (w : E → ℚ) := ∏ e, (w e).den

def clear (w : E → ℚ) (e : E) : ℤ := (w e).num * (divisor w / (w e).den : ℕ)

theorem positive (w : E → ℚ) : (0:ℝ) < divisor w := by
  exact_mod_cast (prod_pos (s:=univ) (fun e _ => Rat.den_pos (w e)))

theorem clear_eq (w : E → ℚ) (e : E) :
    (clear w e:ℝ) = (divisor w:ℝ) * w e := by
  have h : (w e).den ∣ divisor w := dvd_prod_of_mem (fun e => (w e).den) (mem_univ e)
  have he : ((divisor w / (w e).den : ℕ):ℝ) * (w e).den = divisor w := by
    exact_mod_cast Nat.div_mul_cancel h
  have hp : (0:ℝ) < (w e).den := by exact_mod_cast Rat.den_pos _
  rw [clear,Int.cast_mul,Int.cast_natCast,Rat.cast_def,← mul_div_assoc,
    eq_div_iff hp.ne',mul_assoc,he,mul_comm]

def load (w : E → ℚ) (R : ℕ) := ∑ e, (clear w e).natAbs * R

theorem load_grid (w : E → ℚ) (R : ℕ) (f : E → ℝ)
    (h : ∀ e, ∃ z : ℤ, f e = z ∧ |z| ≤ (R:ℤ)) :
    ∃ t : ℤ, (divisor w:ℝ) * (∑ e, (w e:ℝ)*f e) = t ∧ |t| ≤ (load w R:ℤ) := by
  choose z hz hb using h
  refine ⟨∑ e, clear w e * z e,?_,?_⟩
  · simp [mul_sum,hz,clear_eq,mul_assoc]
  · simp only [load,Nat.cast_sum,Nat.cast_mul,Int.natCast_natAbs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun e _ => ?_))
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb e) (abs_nonneg _)

end PriceGames.Optimize
end

/- Objective -/
section
namespace PriceGames.Optimize
open Finset Local Exec Market
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {w : Exec.Key I r → ℚ} {x : I → ℝ} {u : Exec.Key I r → ℝ}

noncomputable def score (w : Exec.Key I r → ℚ) (u : Exec.Key I r → ℝ) :=
  2 * (divisor w:ℝ) * obj (fun e => (w e:ℝ)) u

omit [LinearOrder I] in
theorem score_le (w : Exec.Key I r → ℚ) (u v : Exec.Key I r → ℝ) :
    score w u ≤ score w v ↔ obj (fun e => (w e:ℝ)) u ≤ obj (fun e => (w e:ℝ)) v :=
  ⟨fun h => le_of_mul_le_mul_left h (mul_pos (by norm_num) (positive w)),
    fun h => mul_le_mul_of_nonneg_left h (mul_pos (by norm_num : (0:ℝ)<2) (positive w)).le⟩

theorem slot_grid (hw : ∀ e, 0 ≤ (w e:ℝ))
    (ho : Optimum (fun e => (w e:ℝ)) x u) (s : Slot I) :
    ∃ z : ℤ, 2*s.read x = z ∧ |z| ≤ 2*(r:ℤ) := by
  cases s with
  | cash => exact ⟨0,by simp [Slot.read],by simp⟩
  | up i => exact price_bits hw ho i
  | down i =>
    obtain ⟨z,hz,hb⟩ := price_bits hw ho i
    exact ⟨-z,by simp [Slot.read,hz],by simpa using hb⟩

theorem graph_grid (hw : ∀ e, 0 ≤ (w e:ℝ))
    (ho : Optimum (fun e => (w e:ℝ)) x (exactGraph r x)) (e : Exec.Key I r) :
    ∃ z : ℤ, 2*exactGraph r x e = z ∧ |z| ≤ ((6*r:ℕ):ℤ) := by
  obtain ⟨o,he⟩ := topVal_at (fun j => constant e j + (plane e j).read x)
  obtain ⟨z,hz,hb⟩ := slot_grid hw ho (plane e o)
  have hn := (e o).2.isLt
  rw [abs_le] at hb
  refine ⟨z - 2*((e o).2.val:ℤ),?_,by rw [abs_le]; omega⟩
  unfold exactGraph utility
  rw [← he,constant,mul_add,hz]
  push_cast; ring

theorem objective_grid (hw : ∀ e, 0 ≤ (w e:ℝ))
    (ho : Optimum (fun e => (w e:ℝ)) x (exactGraph r x)) :
    ∃ z : ℤ, score w (exactGraph r x) = z ∧ |z| ≤ (load w (6*r):ℤ) := by
  obtain ⟨z,hz,hb⟩ := load_grid w (6*r) _ (graph_grid hw ho)
  refine ⟨z,?_,hb⟩
  unfold score obj
  rw [← hz]
  simp only [mul_sum,← mul_assoc]
  apply sum_congr rfl
  intro i _
  ring

end PriceGames.Optimize
end

/- Minimize -/
section
namespace PriceGames.LP
variable {X : Type*} [Fintype X] {test : Test X}

def restrict (S : System X) (a : X → ℚ) (b : ℤ) := S ∪ {(a,(b:ℚ))}

theorem restrict_ok (S : System X) (a : X → ℚ) (b : ℤ) (x : X → ℝ) :
    Sat (restrict S a b) x ↔ Sat S x ∧ dot a x ≤ b := by
  simp only [restrict,combine,one,Holds,Rat.cast_intCast]

def minimize (test : Test X) (S : System X) (a : X → ℚ) (B : ℕ) : ℤ :=
  -Radix.search B (fun t => test (restrict S a (-t)))

theorem minimize_ok (ht : Correct test) {S : System X} {a : X → ℚ} {B : ℕ}
    {x : X → ℝ} (hx : Sat S x) (hm : ∀ y, Sat S y → dot a x ≤ dot a y)
    (hb : ∃ z : ℤ, dot a x = z ∧ |z| ≤ (B:ℤ)) :
    (minimize test S a B:ℝ) = dot a x := by
  obtain ⟨z,he,hz⟩ := hb
  have hs (t : ℤ) : test (restrict S a (-t)) = true ↔ t ≤ -z := by
    rw [ht]
    simp only [restrict_ok]
    constructor
    · rintro ⟨y,hy,hy'⟩
      have h := (hm y hy).trans hy'
      rw [he,Int.cast_le] at h
      omega
    · intro h
      refine ⟨x,hx,?_⟩
      rw [he,Int.cast_le]
      omega
  rw [minimize,Radix.search_ok hs,he]
  rw [abs_le] at hz
  have h : -Count.clip B (-z) = z := by unfold Count.clip; omega
  rw [h]

end PriceGames.LP
end

/- MarketLP -/
section
namespace PriceGames.Optimize
open LP Finset Local Market
variable {I : Type*} [Fintype I] [DecidableEq I] {r : ℕ}

abbrev Space (I : Type*) (r : ℕ) := I ⊕ Exec.Key I r

def axis (r : ℕ) : Slot I → Space I r → ℚ
  | .up i => basis (.inl i)
  | .down i => -basis (.inl i)
  | .cash => 0

theorem axis_eq (s : Slot I) (y : Space I r → ℝ) :
    dot (axis r s) y = s.read (fun i => y (.inl i)) := by
  cases s <;> simp [axis,Slot.read,dot_basis,dot_neg,dot_zero]

def side (e : Exec.Key I r) (o : Bids.Choice) : Clause (Space I r) :=
  (axis r (plane e o) - basis (.inr e), (e o).2.val)

def constraints (I : Type*) [Fintype I] [DecidableEq I] (r : ℕ) : System (Space I r) :=
  univ.biUnion (fun i => bounds (.inl i) (-(r:ℚ)) r) ∪
    univ.biUnion (fun e => rows univ (side e))

theorem constraints_ok (y : Space I r → ℝ) :
    Sat (constraints I r) y ↔ Feasible (r:=r) (O:=Bids.Choice)
      (fun i => y (.inl i)) (fun e => y (.inr e)) := by
  simp only [constraints,combine,union_ok,mem_univ,true_implies,bounds_ok,Rat.cast_neg,
    Rat.cast_natCast,LP.all,Holds,side,dot_sub,axis_eq,dot_basis]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,fun e o => ?_⟩
    rw [constant]
    linarith only [h2 e o]
  · intro h
    refine ⟨h.bounds,fun e o => ?_⟩
    have hh := h.epi e o
    rw [constant] at hh
    linarith only [hh]

def objective (w : Exec.Key I r → ℚ) : Space I r → ℚ :=
  let d := divisor w
  Sum.elim (fun _ => 0) (fun e => 2*(d:ℚ)*w e)

omit [DecidableEq I] in
theorem objective_eq (w : Exec.Key I r → ℚ) (y : Space I r → ℝ) :
    dot (objective w) y = score w (fun e => y (.inr e)) := by
  simp [dot,objective,Fintype.sum_sum_type,score,obj,mul_sum,mul_assoc]

def coordinate (r : ℕ) (i : I) : Space I r → ℚ :=
  (2:ℚ) • basis (.inl i)

theorem coordinate_eq (i : I) (y : Space I r → ℝ) :
    dot (coordinate r i) y = 2*y (.inl i) := by rw [coordinate,dot_mul,dot_basis]; norm_num

def face (test : Test (Space I r)) (w : Exec.Key I r → ℚ) :=
  let a := objective w
  let S := constraints I r
  restrict S a (minimize test S a (load w (6*r)))

section
variable {J : Type*} [Fintype J] [LinearOrder J] {w : Exec.Key J r → ℚ}
    {test : Test (Space J r)} {x : J → ℝ}

theorem face_ok (ht : Correct test) (hw : ∀ e, 0 ≤ (w e:ℝ))
    (ho : Optimum (fun e => (w e:ℝ)) x (exactGraph r x)) (y : Space J r → ℝ) :
    Sat (face test w) y ↔
      Feasible (fun i => y (.inl i)) (fun e => y (.inr e)) ∧
      obj (fun e => (w e:ℝ)) (fun e => y (.inr e)) ≤
        obj (fun e => (w e:ℝ)) (exactGraph r x) := by
  let p := Sum.elim x (exactGraph (O:=Bids.Choice) r x)
  have hp : Sat (constraints J r) p := (constraints_ok p).mpr ho.feasible
  have hm (v : Space J r → ℝ) (hv : Sat (constraints J r) v) :
      dot (objective w) p ≤ dot (objective w) v := by
    rw [objective_eq,objective_eq,score_le]
    exact ho.minimum _ _ ((constraints_ok v).mp hv)
  have hb : ∃ z : ℤ, dot (objective w) p = z ∧ |z| ≤ (load w (6*r):ℤ) := by
    rw [objective_eq]
    exact objective_grid hw ho
  simp only [face,restrict_ok,minimize_ok ht hp hm hb,constraints_ok,objective_eq,score_le]
  rfl

end
end PriceGames.Optimize
end

/- TieBreak -/
section
namespace PriceGames.Optimize
open LP Finset Local
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}

def select (test : Test (Space I r)) : List I → System (Space I r) → I → ℤ
  | [],_ => fun _ => 0
  | i::l,S =>
    let a := coordinate r i
    let t := minimize test S a (2*r)
    let y := select test l (restrict S a t)
    fun j => if j = i then t else y j

variable {w : Exec.Key I r → ℚ} {test : Test (Space I r)} {x : I → ℝ}

theorem select_ok (ht : Correct test) (hw : ∀ e, 0 ≤ (w e:ℝ))
    (ho : Optimum (fun e => (w e:ℝ)) x (exactGraph r x))
    {l : List I} (hl : l.Sorted (· < ·)) {S : System (Space I r)}
    (hp : Sat S (Sum.elim x (exactGraph r x)))
    (hs : ∀ y, Sat S y → Sat (face test w) y)
    (ha : ∀ y, Sat S y → ∀ j, j ∉ l → y (.inl j) = x j) :
    ∀ i ∈ l, (select test l S i:ℝ) = 2*x i := by
  induction l generalizing S with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hlt,hso⟩ := List.sorted_cons.mp hl
    let p := Sum.elim x (exactGraph (O:=Bids.Choice) r x)
    let a := coordinate r i
    let t := minimize test S a (2*r)
    have lo (y : Space I r → ℝ) (hy : Sat S y) : x i ≤ y (.inl i) := by
      obtain ⟨hf,hv⟩ := (face_ok ht hw ho y).mp (hs y hy)
      refine ho.lex _ _ hf hv i (fun j hj => ha y hy j ?_)
      intro h
      rcases List.mem_cons.mp h with h|h
      · exact hj.ne h
      · exact (not_le.mpr hj) (hlt j h).le
    have hm (y : Space I r → ℝ) (hy : Sat S y) : dot a p ≤ dot a y := by
      rw [coordinate_eq,coordinate_eq]
      exact mul_le_mul_of_nonneg_left (lo y hy) (by norm_num)
    have hb : ∃ z : ℤ, dot a p = z ∧ |z| ≤ ((2*r:ℕ):ℤ) := by
      rw [coordinate_eq]
      push_cast
      exact price_bits hw ho i
    have ht' : (t:ℝ) = dot a p := minimize_ok ht hp hm hb
    have he : (t:ℝ) = 2*x i := ht'.trans (coordinate_eq i p)
    let S' := restrict S a t
    have hp' : Sat S' p := (restrict_ok _ _ _ _).mpr ⟨hp,ht'.ge⟩
    have hg (y : Space I r → ℝ) (hy : Sat S' y) : Sat S y ∧ dot a y ≤ (t:ℝ) :=
      (restrict_ok _ _ _ _).mp hy
    have ha' (y : Space I r → ℝ) (hy : Sat S' y) (j : I) (hj : j ∉ l) :
        y (.inl j) = x j := by
      obtain ⟨hy,hv⟩ := hg y hy
      by_cases h : j = i
      · subst j
        rw [coordinate_eq,he] at hv
        exact le_antisymm (by linarith) (lo y hy)
      · exact ha y hy _ (by simp [h,hj])
    have hx := ih hso hp' (fun y hy => hs _ (hg y hy).1) ha'
    intro j hj
    rw [select]
    change ((if j = i then t else select test l S' j:ℤ):ℝ) = _
    rcases List.mem_cons.mp hj with h|h
    · subst j; rw [if_pos rfl,he]
    · rw [if_neg (hlt _ h).ne']; exact hx j h

def market (tests : (r : ℕ) → Test (Space I r)) : Exec.Solver I :=
  fun r w => select (tests r) (univ.sort (· ≤ ·)) (face (tests r) w)

theorem market_ok {tests : (r : ℕ) → Test (Space I r)} (ht : ∀ r, Correct (tests r)) :
    Exec.MarketOK (market tests) := by
  intro r w hw
  have h (e) : 0 ≤ (w e:ℝ) := by exact_mod_cast hw e
  let x := small (fun e => (w e:ℝ))
  have ho := small_opt h
  have hp := (face_ok (ht r) h ho (Sum.elim x (exactGraph r x))).mpr ⟨ho.feasible,le_rfl⟩
  have hx := select_ok (ht r) h ho (sort_sorted_lt univ) hp
    (fun _ hy => hy) (fun y _ j hj => by simp at hj)
  have eq : (fun i => (market tests r w i:ℝ)/2) = x := by
    funext i
    unfold market
    rw [hx i (by simp)]
    change 2*x i/2 = x i
    ring
  rw [eq]
  exact ⟨_,ho⟩

end PriceGames.Optimize
end

/- ConstantTerm -/
section
noncomputable section
namespace PriceGames.Patience
open Finset
variable {m M : ℕ} {x : ℝ} {f : ℝ → ℝ}

theorem Bounded.int {z : ℤ} (h : |z| ≤ (2:ℤ)^m) :
    Bounded m (fun _ => (z:ℝ)) := by
  refine ⟨Unit,inferInstance,fun _ => z,fun _ => 0,?_,by simp⟩
  simp only [Fintype.sum_unique]
  apply Nat.cast_le (α:=ℤ) |>.mp
  simpa [Int.natCast_natAbs]

theorem Expansion.constant (h : Expansion M f) :
    ∃ z : ℤ, f 0 = z ∧ |z| ≤ (M:ℤ) := by
  obtain ⟨S,c,hc,_,he⟩ := combined h
  by_cases hn : 0 ∈ S
  · refine ⟨c 0,?_,?_⟩
    · rw [he,sum_eq_single_of_mem 0 hn (fun k _ hk => by simp [zero_pow hk]),pow_zero,mul_one]
    · have ha : (c 0).natAbs ≤ M :=
        (single_le_sum (f:=fun i => (c i).natAbs) (fun _ _ => Nat.zero_le _) hn).trans hc
      simpa [Int.natCast_natAbs] using (Nat.cast_le (α:=ℤ) |>.mpr ha)
  · exact ⟨0,by rw [he,Int.cast_zero]; exact sum_eq_zero (fun k hk => by
      have he : k ≠ 0 := by rintro rfl; contradiction
      rw [zero_pow he,mul_zero]),by simp⟩

theorem Expansion.zero_pos (h : Expansion M f) (hx : Small M x) (hf : 0 < f 0) :
    0 < f x := by
  obtain ⟨S,c,hc,hn,he⟩ := combined h
  rw [he] at hf ⊢
  have hz : 0 ∈ S := by
    by_contra ha
    have hu : ∑ i ∈ S, (c i:ℝ)*0^i = 0 := sum_eq_zero (fun i hi => by
      have hne : i ≠ 0 := by rintro rfl; contradiction
      rw [zero_pow hne,mul_zero])
    exact hf.ne' hu
  rw [sum_eq_single_of_mem 0 hz (fun k _ hk => by simp [zero_pow hk]),pow_zero,mul_one] at hf
  exact (leading hc hz (fun _ _ => Nat.zero_le _) (hn _ hz) hx).mpr (by exact_mod_cast hf)

theorem Expansion.to_zero (h : Expansion M f) (hx : Small M x) (hf : 0 ≤ f x) :
    0 ≤ f 0 := by
  by_contra! hn
  exact (not_lt.mpr hf) (neg_pos.mp (h.neg.zero_pos hx (neg_pos.mpr hn)))

end PriceGames.Patience
end
end

/- Repair -/
section
noncomputable section
namespace PriceGames.Patience
open Discount (bits bits_pos)
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    {m : ℕ} {A : C → V → ℝ} {b : ℝ → C → ℝ}

def tolerance (n c m : ℕ) := constraints n c m + 1

theorem repair (ha : ∀ j i, Bounded m (fun _ => A j i))
    (hb : ∀ j, Bounded m (fun z => b z j)) (hk : TrivialKernel A)
    (h : ∃ x, Feasible A (b (bits (tolerance (Fintype.card V) (Fintype.card C) m))) x) :
    ∃ y, Feasible A (b 0) y ∧ ∀ i, |y i| ≤ 2^squareBits (Fintype.card V) (Fintype.card C) m := by
  obtain ⟨S,hd,hs⟩ := witness hk h
  let n := Fintype.card V
  let c := Fintype.card C
  let e := squareBits n c m
  have ha' : ∀ j i, Bounded m (fun z => (fun _ : ℝ => A) z j i) := ha
  have hh : Small (2^constraints n c m) (bits (tolerance n c m)) :=
    small_of_bits (bits_pos _) le_rfl
  refine ⟨candidate S A (b 0),valid_slacks hd (fun j => ?_),?_⟩
  · have hl := slack_bound (A:=fun _ => A) ha' hb S j
    exact Expansion.to_zero hl hh (hs j)
  · have hd' := det_bound (A:=fun _ => A) ha' S
    obtain ⟨d,hd'',_⟩ := Expansion.constant hd'
    have hn : d ≠ 0 := fun h => hd (hd''.trans (by simp [h]))
    have hl : 1 ≤ |det S A| := by
      rw [show det S A = d from hd'']
      exact_mod_cast (show 1 ≤ |d| by rw [le_abs]; omega)
    intro i
    obtain ⟨u,hu,hu'⟩ := Expansion.constant (num_bound (A:=fun _ => A) ha' hb S i)
    rw [candidate,abs_div]
    apply (div_le_self (abs_nonneg _) hl).trans
    rw [show num S A (b 0) i = u from hu]
    exact_mod_cast hu'

end PriceGames.Patience
end
end

/- NormalizeRows -/
section
namespace PriceGames.Rescale
open Finset
open Patience (dot)
variable {V : Type*} [Fintype V] {R : ℕ} {a : V → ℤ}

def size (a : V → ℤ) := univ.sup fun i => (a i).natAbs

def normalized (R : ℕ) (a : V → ℤ) (i : V) := (R:ℤ)*a i / (size a:ℤ)

def view (a : V → ℤ) : V → ℝ := fun i => a i

theorem component (a : V → ℤ) (i : V) : |a i| ≤ (size a:ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast le_sup (f:=fun j => (a j).natAbs) (mem_univ i)

theorem nonzero {x : V → ℝ} (h : 0 < dot (view a) x) : 0 < (size a:ℤ) := by
  by_contra! hn
  have e (i : V) := abs_nonpos_iff.mp ((component a i).trans hn)
  simp [dot,view,e] at h

theorem close (R : ℕ) (a : V → ℤ) (i : V) :
    |normalized R a i * (size a:ℤ) - R*a i| ≤ (size a:ℤ) := by
  by_cases h : (size a:ℤ) = 0
  · have he := abs_nonpos_iff.mp ((component a i).trans h.le)
    simp [he,h]
  have hp : (0:ℤ) < size a := by omega
  rw [abs_sub_le_iff,normalized]
  have h1 := Int.ediv_mul_le ((R:ℤ)*a i) hp.ne'
  have h2 := Int.lt_ediv_add_one_mul_self ((R:ℤ)*a i) hp
  rw [add_mul,one_mul] at h2
  omega

theorem small (R : ℕ) (a : V → ℤ) (i : V) : |normalized R a i| ≤ (R:ℤ) := by
  by_cases h : (size a:ℤ) = 0
  · simp [normalized,h]
  have hp : (0:ℤ) < size a := by omega
  obtain ⟨lo,hi⟩ := abs_le.mp (component a i)
  have h1 := Int.ediv_mul_le ((R:ℤ)*a i) hp.ne'
  have h2 := Int.lt_ediv_add_one_mul_self ((R:ℤ)*a i) hp
  have hs : -(R:ℤ) < normalized R a i + 1 := by
    apply lt_of_mul_lt_mul_right _ hp.le
    rw [neg_mul,← mul_neg]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left lo (by positivity)) h2
  rw [abs_le]
  exact ⟨by omega,le_of_mul_le_mul_right
    (h1.trans (mul_le_mul_of_nonneg_left hi (by positivity))) hp⟩

theorem full (R : ℕ) (h : 0 < (size a:ℤ)) :
    ∃ i, |normalized R a i| = (R:ℤ) := by
  have hh : (univ : Finset V).Nonempty := by
    by_contra! hn
    rw [size,not_nonempty_iff_eq_empty.mp hn,sup_empty] at h
    exact (lt_irrefl _ h)
  obtain ⟨i,_,he⟩ := exists_mem_eq_sup _ hh (fun i => (a i).natAbs)
  have h1 : |a i| = (size a:ℤ) := by rw [← Int.natCast_natAbs,size,he]
  refine ⟨i,?_⟩
  by_cases hs : 0 ≤ a i
  · rw [abs_of_nonneg hs] at h1
    rw [normalized,h1,Int.mul_ediv_cancel _ h.ne',abs_of_nonneg (by positivity)]
  · rw [abs_of_neg (not_le.mp hs)] at h1
    rw [normalized,show a i = -(size a:ℤ) by omega,mul_neg,← neg_mul,
      Int.mul_ediv_cancel _ h.ne',abs_neg,abs_of_nonneg (by positivity)]

end PriceGames.Rescale
end

/- Slope -/
section
namespace PriceGames.Rescale
open Finset
open Patience (dot)
variable {V : Type*} [Fintype V] {a : V → ℤ} {x y : V → ℝ} {X Y : ℝ}

def inner (a b : V → ℤ) := ∑ i, a i * b i

theorem inner_eq (a b : V → ℤ) : (inner a b:ℝ) = dot (view a) (view b) := by
  simp [inner,dot,view]

theorem dot_le (hx : ∀ i, |x i| ≤ X) (hy : ∀ i, |y i| ≤ Y) :
    |dot x y| ≤ (Fintype.card V:ℝ)*(X*Y) := by
  have he : ∑ _i : V, X*Y = (Fintype.card V:ℝ)*(X*Y) := by simp
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [abs_mul]; exact mul_le_mul (hx i) (hy i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))

theorem approx (R : ℕ) (a : V → ℤ) (hx : ∀ i, |x i| ≤ X) :
    |(size a:ℝ)*dot (view (normalized R a)) x - R*dot (view a) x| ≤
      (Fintype.card V:ℝ)*(size a*X) := by
  let y := fun i => (size a:ℝ) * view (normalized R a) i - R * view a i
  have hy (i : V) : |y i| ≤ (size a:ℝ) := by
    dsimp [y,view]
    rw [mul_comm (size a:ℝ)]
    exact_mod_cast close R a i
  simpa only [dot,y,mul_sum,sub_mul,sum_sub_distrib,mul_assoc] using dot_le hy hx

theorem upper (R : ℕ) (hx : ∀ i, |x i| ≤ X) (hX : 0 ≤ X) (ha : dot (view a) x ≤ 0) :
    dot (view (normalized R a)) x ≤ Fintype.card V * X := by
  by_cases hs : size a = 0
  · simp [dot,view,normalized,hs]
    positivity
  have hp : (0:ℝ) < size a := by exact_mod_cast Nat.pos_of_ne_zero hs
  apply le_of_mul_le_mul_left _ hp
  have he := (abs_le.mp (approx R a hx)).2
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) R) ha]

theorem lower (R : ℕ) (hx : ∀ i, |x i| ≤ X) (ha : 0 < dot (view a) x) :
    -(Fintype.card V * X) ≤ dot (view (normalized R a)) x := by
  have hp : (0:ℝ) < size a := by exact_mod_cast nonzero ha
  apply le_of_mul_le_mul_left _ hp
  have he := (abs_le.mp (approx R a hx)).1
  linarith only [he,mul_nonneg (Nat.cast_nonneg (α:=ℝ) R) ha.le]

noncomputable def norm2 (x : V → ℝ) := ∑ i, (x i)^2

theorem norm2_eq (x : V → ℝ) : norm2 x = dot x x := by simp [norm2,dot,sq]

theorem term (x : V → ℝ) (i : V) : x i ^ 2 ≤ norm2 x :=
  single_le_sum (s:=univ) (fun i _ => sq_nonneg (x i)) (mem_univ i)

theorem norm2_le (hx : ∀ i, |x i| ≤ X) : norm2 x ≤ Fintype.card V * X^2 := by
  rw [norm2_eq,sq]
  exact (le_abs_self _).trans (dot_le hx hx)

theorem norm2_add (x y : V → ℝ) :
    norm2 (fun i => x i + y i) = norm2 x + 2*dot y x + norm2 y := by
  simp only [norm2,dot,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem norm2_full (R : ℕ) (ha : 0 < dot (view a) x) :
    (R:ℝ)^2 ≤ norm2 (view (normalized R a)) := by
  obtain ⟨i,hi⟩ := full R (nonzero ha)
  have hh : |view (normalized R a) i| = (R:ℝ) := by unfold view; exact_mod_cast hi
  simpa only [← hh,sq_abs] using term (view (normalized R a)) i

end PriceGames.Rescale
end

/- Counts -/
section
namespace PriceGames.Rescale
open Finset
open Patience (dot)
variable {V C : Type*} [Fintype C] [Fintype V] {R : ℕ}

abbrev Rows (C V : Type*) := C → V → ℤ

def total (c : C → ℕ) := ∑ j, c j

def sumRows (R : ℕ) (A : Rows C V) (c : C → ℕ) (i : V) :=
  ∑ j, (c j:ℤ)*normalized R (A j) i

omit [Fintype V] in
theorem total_cast (c : C → ℕ) : (total c:ℝ) = ∑ j, (c j:ℝ) := by simp [total]

theorem sum_bound (R : ℕ) (A : Rows C V) (c : C → ℕ) (i : V) :
    |sumRows R A c i| ≤ (total c:ℤ)*R := by
  rw [total,Nat.cast_sum,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => ?_))
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (c j:ℤ))]
  exact mul_le_mul_of_nonneg_left (small _ _ _) (by positivity)

theorem sum_real (R : ℕ) (A : Rows C V) (c : C → ℕ) (i : V) :
    |view (sumRows R A c) i| ≤ (total c:ℝ)*R := by unfold view; exact_mod_cast sum_bound R A c i

theorem mixed (R : ℕ) (A : Rows C V) (c : C → ℕ) (x : V → ℝ) :
    dot (view (sumRows R A c)) x =
    ∑ j, (c j:ℝ) * dot (view (normalized R (A j))) x := by
  simp only [dot,view,sumRows,Int.cast_sum,Int.cast_mul,Int.cast_natCast,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

variable [DecidableEq C]

def bump (c : C → ℕ) (j : C) := fun k => c k + if k = j then 1 else 0

omit [Fintype V] in
theorem bumped (c : C → ℕ) (j : C) : total (bump c j) = total c + 1 := by
  simp [total,bump,sum_add_distrib]

theorem advance (R : ℕ) (A : Rows C V) (c : C → ℕ) (j : C) :
    view (sumRows R A (bump c j)) =
      fun i => view (sumRows R A c) i + view (normalized R (A j)) i := by
  funext i
  simp [sumRows,bump,add_mul,ite_mul,view,sum_add_distrib]

theorem advance_bound {A : Rows C V} {c : C → ℕ} {j : C}
    (ht : total c ≤ R) (hj : inner (A j) (sumRows R A c) ≤ 0) :
    norm2 (view (sumRows R A (bump c j))) ≤
    norm2 (view (sumRows R A c)) + 3*Fintype.card V*(R:ℝ)^2 := by
  have hb : (total c:ℝ)*R ≤ (R:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
  have h1 := upper (a:=A j) R (fun i => (sum_real R A c i).trans hb) (sq_nonneg _)
    (by rw [← inner_eq]; exact_mod_cast hj)
  have h2 : norm2 (view (normalized R (A j))) ≤ Fintype.card V*(R:ℝ)^2 :=
    norm2_le (fun i => by unfold view; exact_mod_cast small R (A j) i)
  rw [advance,norm2_add]
  linarith only [h1,h2]

end PriceGames.Rescale
end

/- Walk -/
section
namespace PriceGames.Rescale
open Finset
open Patience (dot)
variable {C V : Type*} [Fintype C] [Fintype V] {R t : ℕ} {A : Rows C V}

def Accepts (A : Rows C V) (x : V → ℝ) := ∀ j, 0 < dot (view (A j)) x

def bad [DecidableEq V] (R : ℕ) (A : Rows C V) (c : C → ℕ) :=
  let s := Exec.readAt 0 (Exec.save (sumRows R A c))
  univ.filter fun j => inner (A j) s ≤ 0

variable [DecidableEq V]

theorem faulty {j : C} {c : C → ℕ} (h : j ∈ bad R A c) :
    inner (A j) (sumRows R A c) ≤ 0 := by simpa [bad] using h

theorem accepts {c : C → ℕ} (h : ¬(bad R A c).Nonempty) :
    Accepts A (view (sumRows R A c)) := by
  intro j
  rw [← inner_eq]
  have hp : 0 < inner (A j) (sumRows R A c) := by
    by_contra! he
    exact h ⟨j,by simp [bad,he]⟩
  exact_mod_cast hp

variable [LinearOrder C]

def walk (R : ℕ) (A : Rows C V) : ℕ → C → ℕ
  | 0 => fun _ => 0
  | t+1 =>
    let c := walk R A t
    let S := bad R A c
    if h : S.Nonempty then bump c (S.min' h) else c

theorem walk_bounds (A : Rows C V) (ht : t ≤ R) :
    let c := walk R A t
    total c ≤ t ∧
    norm2 (view (sumRows R A c)) ≤ (t:ℝ)*(3*Fintype.card V*(R:ℝ)^2) ∧
    ((bad R A c).Nonempty → total c = t) := by
  induction t with
  | zero =>
    simp [walk,norm2,sumRows,total,view]
  | succ t ih =>
    let c := walk R A t
    let S := bad R A c
    obtain ⟨h1,h2,h3⟩ := ih (by omega)
    have he : norm2 (view (sumRows R A c)) ≤ (t:ℝ)*(3*Fintype.card V*(R:ℝ)^2) := h2
    by_cases hs : S.Nonempty
    · let j := S.min' hs
      have hi : j ∈ bad R A c := S.min'_mem hs
      have h4 := advance_bound (h1.trans (by omega : t ≤ R)) (faulty hi)
      have h5 : total (bump c j) = t+1 := by rw [bumped,h3 hs]
      rw [walk,dif_pos hs]
      refine ⟨h5.le,?_,fun _ => h5⟩
      push_cast
      exact h4.trans (by rw [add_mul,one_mul]; exact add_le_add_right he _)
    · rw [walk,dif_neg hs]
      refine ⟨h1.trans (by omega),?_,fun h => (hs h).elim⟩
      exact h2.trans (mul_le_mul_of_nonneg_right (by simp) (by positivity))

variable [Nonempty C]

def favorite (c : C → ℕ) : C :=
  let S := univ.filter (fun j => c j = univ.sup' univ_nonempty c)
  S.min' (by
    obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' univ_nonempty c
    exact ⟨i,mem_filter.mpr ⟨hi,he.symm⟩⟩)

theorem frequent (c : C → ℕ) : total c ≤ Fintype.card C * c (favorite c) := by
  have hv : c (favorite c) = univ.sup' univ_nonempty c := (mem_filter.mp
    (min'_mem _ _ : favorite c ∈ univ.filter (fun j => c j = univ.sup' univ_nonempty c))).2
  rw [hv]
  simpa [total] using sum_le_sum (s:=univ) (f:=c) (g:=fun _ => univ.sup' univ_nonempty c)
    (fun i h => le_sup' c h)

end PriceGames.Rescale
end

/- Thin -/
section
namespace PriceGames.Rescale
open Finset
open Patience (dot)
variable {V C : Type*} [Fintype V] [Fintype C] {q R : ℕ}
    {x : V → ℝ} {X : ℝ} {A : Rows C V} {c : C → ℕ}

theorem short_sum (hs : R = q^2) (h : norm2 (view (sumRows R A c)) ≤
    (R:ℝ)*(3*Fintype.card V*(R:ℝ)^2)) (i : V) :
    |view (sumRows R A c) i| ≤ 2*((Fintype.card V:ℝ)+1)*q*R := by
  have e : (R:ℝ) = (q:ℝ)^2 := by exact_mod_cast hs
  have hb : 3*(Fintype.card V:ℝ) ≤ (2*((Fintype.card V:ℝ)+1))^2 := by
    nlinarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  apply (term _ _).trans
  apply h.trans
  rw [mul_pow,mul_pow]
  conv_lhs => lhs; rw [e]
  have hh := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ (q:ℝ)^2 * (R:ℝ)^2 by positivity)
  linarith only [hh]

theorem selected (R : ℕ) (ha : Accepts A x) (hx : ∀ i, |x i| ≤ X)
    (c : C → ℕ) (k : C) :
    (c k:ℝ)*(dot (view (normalized R (A k))) x + Fintype.card V*X) ≤
      dot (view (sumRows R A c)) x + (total c:ℝ)*(Fintype.card V*X) := by
  rw [mixed,total_cast,sum_mul,← sum_add_distrib]
  simp only [← mul_add]
  exact single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg (α:=ℝ) (c j)) (neg_le_iff_add_nonneg.mp
    (lower R hx (ha j)))) (mem_univ k)

variable [LinearOrder C] [Nonempty C]

theorem most (hs : R = q^2) (hp : 1 ≤ q) (ha : Accepts A x) (hx : ∀ i, |x i| ≤ X)
    (hX : 0 ≤ X) (hc : total c = R)
    (hw : norm2 (view (sumRows R A c)) ≤ (R:ℝ)*(3*Fintype.card V*(R:ℝ)^2)) :
    let n := (Fintype.card V:ℝ) + 1
    let m := (Fintype.card C:ℝ) + 1
    |dot (view (normalized R (A (favorite c)))) x| ≤ 3*m*n^2*q*X := by
  let v := (Fintype.card V:ℝ)
  let m := (Fintype.card C:ℝ) + 1
  let n := v+1
  let t := dot (view (normalized R (A (favorite c)))) x
  have vl : 0 ≤ v := Nat.cast_nonneg _
  have ql : (1:ℝ) ≤ q := by exact_mod_cast hp
  have ml : 1 ≤ m := by unfold m; simp
  have nl : 1 ≤ n := by unfold n; linarith
  have rpos : (0:ℝ) < R := by rw [hs]; have : 0 < q := hp; positivity
  have ll : 0 ≤ t+v*X := neg_le_iff_add_nonneg.mp (lower R hx (ha (favorite c)))
  have hr : (R:ℝ) ≤ m*c (favorite c) := by
    have he : (R:ℝ) ≤ (Fintype.card C:ℝ)*c (favorite c) := by
      exact_mod_cast (hc.symm.trans_le (frequent c))
    exact he.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  have hu := selected R ha hx c (favorite c)
  rw [hc] at hu
  have hv := dot_le (short_sum hs hw) hx
  have nv : v ≤ n := le_add_of_nonneg_right zero_le_one
  have nv' : v ≤ n^2*q := nv.trans ((by nlinarith : n ≤ n^2).trans
    (le_mul_of_one_le_right (sq_nonneg _) ql))
  have ht : t+v*X ≤ 3*m*n^2*q*X := by
    apply le_of_mul_le_mul_left _ rpos
    calc
      _ ≤ m * c (favorite c)*(t+v*X) := mul_le_mul_of_nonneg_right hr ll
      _ = m * (c (favorite c)*(t+v*X)) := by ring
      _ ≤ m * (v*(2*n*q*R*X)+(R:ℝ)*(v*X)) :=
        mul_le_mul_of_nonneg_left (hu.trans (add_le_add_right ((le_abs_self _).trans hv) _)) (by linarith)
      _ ≤ m * (n*(2*n*q*R*X)+(R:ℝ)*(n^2*q*X)) := by
        gcongr
      _ = _ := by ring
  have ht' : v*X ≤ 3*m*n^2*q*X := by
    have he := nv'.trans (le_mul_of_one_le_left
      (show (0:ℝ) ≤ n^2*q by positivity) (show 1 ≤ 3*m by linarith only [ml]))
    rw [← mul_assoc] at he
    exact mul_le_mul_of_nonneg_right he hX
  change |t| ≤ 3*m*n^2*q*X
  rw [abs_le]
  constructor <;> linarith only [ht,ht',ll,mul_nonneg vl hX]

end PriceGames.Rescale
end

/- Train -/
section
namespace PriceGames.Rescale
variable {C V : Type*} [Fintype C] [Fintype V] [LinearOrder C] [DecidableEq V]
    {R : ℕ} {A : Rows C V}

def loop (R : ℕ) (A : Rows C V) : ℕ → Exec.Snapshot C ℕ → Exec.Snapshot C ℕ
  | 0,t => t
  | k+1,t =>
    let c := Exec.readAt 0 t
    let S := bad R A c
    if h : S.Nonempty then loop R A k (Exec.save (bump c (S.min' h))) else t

def train (R : ℕ) (A : Rows C V) (t : ℕ) (c : C → ℕ) :=
  Exec.readAt 0 (loop R A t (Exec.save c))

theorem train_step (R : ℕ) (A : Rows C V) (t : ℕ) (c : C → ℕ) :
    train R A (t+1) c =
      if h : (bad R A c).Nonempty then train R A t (bump c ((bad R A c).min' h))
      else c := by
  simp only [train,loop,Exec.saved]
  split <;> simp

theorem stationary {k : ℕ} (h : ¬(bad R A (walk R A k)).Nonempty) (t : ℕ) :
    walk R A (k+t) = walk R A k := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← Nat.add_assoc,walk,ih,dif_neg h]

theorem train_ok (R : ℕ) (A : Rows C V) (k t : ℕ) :
    train R A t (walk R A k) = walk R A (k+t) := by
  induction t generalizing k with
  | zero => simp [train,loop]
  | succ t ih =>
    rw [train_step]
    split
    · rename_i h
      rw [show k+(t+1) = k+1+t by omega,← ih]
      conv_rhs => rw [walk,dif_pos h]
    · rename_i h
      exact (stationary h (t+1)).symm

theorem train_zero (R : ℕ) (A : Rows C V) (t : ℕ) :
    train R A t (fun _ => 0) = walk R A t := by
  simpa only [Nat.zero_add] using train_ok R A 0 t

end PriceGames.Rescale
end

/- Direction -/
section
namespace PriceGames.Rescale
open Patience (dot)
variable {V C : Type*} [Fintype V] [Fintype C]

def scale (m n : ℕ) := 12*(m+1)*(n+1)^3
def radius (m n : ℕ) := (scale m n)^2

theorem scale_pos (m n : ℕ) : 1 ≤ scale m n := by
  change 0 < scale m n; unfold scale; positivity
theorem radius_pos (m n : ℕ) : 0 < radius m n := by unfold radius scale; positivity

def rounds (C V : Type*) [Fintype C] [Fintype V] := radius (Fintype.card C) (Fintype.card V)

structure Thin (A : Rows C V) (u : V → ℤ) : Prop where
  big : ∀ x, Accepts A x → (rounds C V:ℝ)^2 ≤ norm2 (view u)
  small : ∀ x, Accepts A x → ∀ X, 0 ≤ X → (∀ i, |x i| ≤ X) →
    4*((Fintype.card V:ℝ)+1)*|dot (view u) x| ≤ rounds C V * X

variable [DecidableEq V] [LinearOrder C] [Nonempty C]

def direction (A : Rows C V) (c : C → ℕ) :=
  normalized (rounds C V) (A (favorite c))

omit [DecidableEq V] in
theorem direction_bound (A : Rows C V) (c : C → ℕ) (i : V) :
    |direction A c i| ≤ (rounds C V:ℤ) := by
  rw [direction]; exact small _ _ _

def counts (A : Rows C V) := train (rounds C V) A (rounds C V) (fun _ => 0)

omit [Nonempty C] in
theorem counts_eq (A : Rows C V) : counts A = walk (rounds C V) A (rounds C V) := train_zero _ _ _

theorem thin (A : Rows C V)
    (h : (bad (rounds C V) A (counts A)).Nonempty) : Thin A (direction A (counts A)) := by
  rw [counts_eq] at h ⊢
  let n := Fintype.card V
  let m := Fintype.card C
  let q := scale m n
  let R := rounds C V
  obtain ⟨_,hw,hc⟩ := walk_bounds A (le_refl R)
  rw [direction]
  constructor
  · intro x ha
    exact norm2_full _ (ha _)
  · intro x ha X hX hx
    have he := most (q:=q) (R:=R) rfl (scale_pos m n) ha hx hX (hc h) hw
    apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*((n:ℝ)+1))).trans
    change 4*((n:ℝ)+1)*(3*((m:ℝ)+1)*((n:ℝ)+1)^2*q*X) ≤ (R:ℝ)*X
    unfold R rounds radius q scale n m
    push_cast
    exact le_of_eq (by ring)

end PriceGames.Rescale
end

/- Stretch -/
section
namespace PriceGames.Rescale
open Finset
open Patience (dot)
variable {C V : Type*} [Fintype V]

def transform (u a : V → ℤ) (i : V) :=
  2*inner u u*a i - inner a u*u i

noncomputable def stretch (u x : V → ℝ) (i : V) :=
  x i + dot u x / norm2 u * u i

theorem forward (u a : V → ℤ) (x : V → ℝ) :
    dot (view (transform u a)) x =
    2*norm2 (view u)*dot (view a) x - dot (view a) (view u)*dot (view u) x := by
  simp only [dot,view,transform,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,inner_eq,
    sub_mul,sum_sub_distrib,mul_sum,mul_assoc,norm2_eq]
  simp only [← mul_sum,mul_assoc]

theorem reverse (u a : V → ℤ) (x : V → ℝ) :
    dot (view (transform u a)) x =
    dot (view a) (fun i => 2*norm2 (view u)*x i - dot (view u) x * view u i) := by
  rw [forward]
  generalize norm2 (view u) = d
  generalize dot (view u) x = b
  simp only [dot,mul_sub,mul_sum,sum_mul,← sum_sub_distrib]
  exact sum_congr rfl (fun i _ => by ring)

theorem stretched (u a : V → ℤ) (x : V → ℝ) (hd : norm2 (view u) ≠ 0) :
    dot (view (transform u a)) (stretch (view u) x) = 2*norm2 (view u)*dot (view a) x := by
  have h (y) : dot y (stretch (view u) x) = dot y x + (dot (view u) x/norm2 (view u))*dot y (view u) :=
    Patience.dot_move _ _ _ _
  rw [forward,h,h,← norm2_eq]
  field_simp
  ring

theorem length_after (u x : V → ℝ) (hd : norm2 u ≠ 0) :
    norm2 (stretch u x) = norm2 x + 3*(dot u x)^2/norm2 u := by
  let a := dot u x/norm2 u
  have h : dot (fun i => a*u i) x = a*dot u x := by simp [dot,mul_sum,mul_assoc]
  have hs : norm2 (fun i => a*u i) = a^2*norm2 u := by simp [norm2,mul_pow,mul_sum]
  change norm2 (fun i => x i + a*u i) = _
  rw [norm2_add,h,hs]
  dsimp only [a]
  field_simp
  ring

variable [Fintype C] {A : Rows C V} {u : V → ℤ} {x : V → ℝ}

def adjust (A : Rows C V) (u : V → ℤ) :=
  fun j => transform u (A j)

omit [Fintype C] in
@[simp] theorem adjust_eq (A : Rows C V) (u : V → ℤ) :
    adjust A u = fun j => transform u (A j) := rfl

omit [Fintype C] in
theorem backward (h : Accepts (adjust A u) x) :
    ∃ y, Accepts A y := by
  rw [adjust_eq] at h
  exact ⟨_,fun j => (h j).trans_eq (reverse u (A j) x)⟩

theorem Thin.pos (h : Thin A u) (hx : Accepts A x) : 0 < norm2 (view u) := by
  have hp : 0 < rounds C V := radius_pos _ _
  exact lt_of_lt_of_le (by positivity) (h.big x hx)

theorem Thin.next (h : Thin A u) (hx : Accepts A x) :
    Accepts (adjust A u) (stretch (view u) x) := by
  rw [adjust_eq]
  intro j
  rw [stretched _ _ _ (h.pos hx).ne']
  exact mul_pos (mul_pos (by norm_num) (h.pos hx)) (hx j)

end PriceGames.Rescale
end

/- Growth -/
section
noncomputable section
namespace PriceGames.Rescale
open Patience (dot)

def growth (n : ℕ) : ℝ := 1 + 1/(2*((n:ℝ)+1))

theorem growth_pos (n : ℕ) : 0 < growth n := by unfold growth; positivity

theorem growth_bound (n : ℕ) : growth n ^ n ≤ 2 := by
  let a : ℝ := 1/(2*((n:ℝ)+1))
  have hu : a ≤ 1 := by unfold a; rw [div_le_iff₀ (by positivity)]; linarith
  have hl : 1/2 ≤ 1+n*(-a) := by
    have he : (n:ℝ)*a ≤ 1/2 := by
      unfold a
      rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      linarith
    linarith
  have hh := hl.trans (one_add_mul_le_pow (by linarith : -2 ≤ -a) n)
  have he : 0 ≤ (1+a)*(1 + -a) :=
    mul_nonneg (growth_pos n).le (by linarith)
  have ht := pow_le_pow_left₀ he (by linarith only [sq_nonneg a] : (1+a)*(1 + -a) ≤ 1) n
  rw [mul_pow,one_pow] at ht
  change (1+a)^n ≤ 2
  have pp : 0 < 1+a := growth_pos n
  linarith only [ht,mul_le_mul_of_nonneg_left hh (pow_nonneg pp.le n)]

variable {V C : Type*} [Fintype V] [Fintype C]
    {A : Rows C V} {x : V → ℝ} {u : V → ℤ}

theorem Thin.length [Nonempty V] (h : Thin A u) (hx : Accepts A x) :
    norm2 (stretch (view u) x) ≤ growth (Fintype.card V) * norm2 x := by
  let n := (Fintype.card V:ℝ)+1
  let d := norm2 (view u)
  have hd : 0 < d := h.pos hx
  have hn : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hn' : 0 < n := zero_lt_one.trans_le hn
  obtain ⟨k,hk⟩ := topVal_at (fun i => |x i|)
  have hh := h.small _ hx |x k| (abs_nonneg _)
    (fun i => (le_topVal (fun i => |x i|) i).trans_eq hk.symm)
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,sq_abs,mul_pow _ |x k|,sq_abs] at hs
  have hm : (4*n)^2 * (dot (view u) x)^2 ≤ d * norm2 x :=
    hs.trans (mul_le_mul (h.big _ hx) (term x k) (sq_nonneg _) hd.le)
  rw [length_after _ _ hd.ne',growth,add_mul,one_mul]
  apply add_le_add_left
  rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ hd (by positivity)]
  change 3 * dot (view u) x ^2 * (2*n) ≤ norm2 x * d
  have h1 : 6*n ≤ (4*n)^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg (dot (view u) x)),hm]

end PriceGames.Rescale
end
end

/- Volume -/
section
noncomputable section
namespace PriceGames.Rescale
open Finset
open Patience (dot)
variable {V : Type*} [Fintype V] [DecidableEq V]

def plusRank (x y : V → ℝ) : Matrix V V ℝ :=
  1 + Matrix.replicateCol Unit x * Matrix.replicateRow Unit y

omit [Fintype V] in
theorem plusRank_entry (x y : V → ℝ) (i j : V) :
    plusRank x y i j = (if i = j then 1 else 0) + x i*y j := by
  simp [plusRank,Matrix.mul_apply,Matrix.one_apply]

theorem rank_det (x y : V → ℝ) : (plusRank x y).det = 1 + dot y x :=
  Matrix.det_one_add_replicateCol_mul_replicateRow x y

def linear (u : V → ℝ) := plusRank (fun i => u i / norm2 u) u

theorem det_linear (u : V → ℝ) (h : 0 < norm2 u) : (linear u).det = 2 := by
  rw [linear,rank_det]
  have he : dot u (fun i => u i / norm2 u) = dot u u / norm2 u := by
    simp [dot,div_eq_mul_inv,mul_assoc,sum_mul]
  rw [he,← norm2_eq,div_self h.ne']
  norm_num

def col (Z : Matrix V V ℝ) (j i : V) := Z i j

theorem linear_apply (u : V → ℝ) (Z : Matrix V V ℝ) (j : V) :
    col (linear u * Z) j = stretch u (col Z j) := by
  funext i
  simp only [col,linear,Matrix.mul_apply,plusRank_entry,add_mul,sum_add_distrib,ite_mul,one_mul,
    zero_mul,sum_ite_eq,mem_univ,if_true,stretch,dot]
  rw [← mul_div_right_comm]
  simp only [div_eq_mul_inv,sum_mul]
  congr 1
  exact sum_congr rfl (fun k _ => by ring)

theorem leibniz {Z : Matrix V V ℝ} {D : ℝ} (h : ∀ i j, |Z i j| ≤ D) :
    |Z.det| ≤ (Fintype.card V).factorial * D^(Fintype.card V) := by
  have hh (s : Equiv.Perm V) : |((s.sign:ℤ):ℝ) * ∏ i, Z (s i) i| ≤ D^(Fintype.card V) := by
    have hs : |((s.sign:ℤ):ℝ)| = 1 := by rcases Int.units_eq_one_or s.sign with e|e <;> simp [e]
    rw [abs_mul,hs,one_mul,Finset.abs_prod]
    simpa using prod_le_prod (s:=univ) (f:=fun i => |Z (s i) i|) (g:=fun _ => D)
      (fun _ _ => abs_nonneg _) (fun i _ => h (s i) i)
  rw [Matrix.det_apply']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [sum_const,card_univ,Fintype.card_perm,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun s _ => hh s)

end PriceGames.Rescale
end
end

/- Passes -/
section
namespace PriceGames.Rescale
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    [LinearOrder C] [Nonempty C] {A : Rows C V} {t : ℕ}

def storeRows (A : Rows C V) := Exec.save (fun p : C × V => A p.1 p.2)

def rowsAt (T : Exec.Snapshot (C × V) ℤ) : Rows C V :=
  fun j i => Exec.readAt 0 T (j,i)

omit [Nonempty C] in
@[simp] theorem rowsAt_store (A : Rows C V) : rowsAt (storeRows A) = A := by
  unfold rowsAt storeRows; rw [Exec.saved]

def storedPass : ℕ → Exec.Snapshot (C × V) ℤ → Bool
  | 0,_ => false
  | t+1,T =>
    let A := rowsAt T
    let R := rounds C V
    let c := Exec.readAt 0 (loop R A R (Exec.save (fun _ => 0)))
    if (bad R A c).Nonempty then
      let u := Exec.save (direction A c)
      storedPass t (storeRows (adjust A (Exec.readAt 0 u)))
    else true

def passes (t : ℕ) (A : Rows C V) := storedPass t (storeRows A)

theorem passes_step (t : ℕ) (A : Rows C V) :
    passes (t+1) A = if (bad (rounds C V) A (counts A)).Nonempty then
      passes t (adjust A (direction A (counts A))) else true := by
  simp only [passes,storedPass,rowsAt_store,Exec.saved]
  rfl

theorem passes_sound (h : passes t A = true) : ∃ x, Accepts A x := by
  induction t generalizing A with
  | zero => simp [passes,storedPass] at h
  | succ t ih =>
    rw [passes_step] at h
    split at h
    · obtain ⟨x,hx⟩ := ih h
      exact backward hx
    · rename_i hs
      exact ⟨_,accepts hs⟩

structure Frame (A : Rows C V) (B : ℕ) (Z : Matrix V V ℝ) : Prop where
  feasible : ∀ j, Accepts A (col Z j)
  bound : ∀ j, norm2 (col Z j) ≤ ((2:ℝ)^B)^2
  volume : 1 ≤ |Z.det|

variable [Nonempty V]

theorem repeated (h : passes t A = false) {Z : Matrix V V ℝ}
    (hz : ∀ j, Accepts A (col Z j)) :
    ∃ W : Matrix V V ℝ, W.det = 2^t*Z.det ∧
    ∀ j, norm2 (col W j) ≤ growth (Fintype.card V)^t*norm2 (col Z j) := by
  induction t generalizing A Z with
  | zero => exact ⟨Z,by simp,by simp⟩
  | succ t ih =>
    rw [passes_step] at h
    split at h
    · rename_i hs
      let u := direction A (counts A)
      have hu : Thin A u := thin A hs
      let Y := linear (view u) * Z
      have he (j : V) : col Y j = stretch (view u) (col Z j) := linear_apply _ _ _
      have hy (j) : Accepts (adjust A u) (col Y j) := by
        rw [he]; exact hu.next (hz j)
      obtain ⟨W,hW,hw⟩ := ih h hy
      refine ⟨W,?_,fun j => (hw j).trans ?_⟩
      · obtain ⟨j⟩ := ‹Nonempty V›
        rw [hW,Matrix.det_mul,det_linear _ (hu.pos (hz j)),pow_succ,mul_assoc]
      · rw [he,pow_succ,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hu.length (hz j))
          (pow_nonneg (growth_pos _).le _)
    · contradiction

end PriceGames.Rescale
end

/- Iterations -/
section
namespace PriceGames.Rescale
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C]
    [LinearOrder C] [Nonempty C] [Nonempty V] {A : Rows C V} {B : ℕ}

def iterations (n B : ℕ) := n*((width n + B + 1)*2)

theorem envelope (n B k : ℕ) :
    growth n^(n*(k*2))*((2:ℝ)^B)^2 ≤ ((2:ℝ)^(B+k))^2 := by
  rw [pow_mul]
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (pow_nonneg (growth_pos n).le _)
      (growth_bound n) (k*2)) (sq_nonneg _)).trans
  rw [pow_mul,pow_add,mul_pow,mul_comm]

theorem impossible (n B : ℕ) (hn : 0 < n) :
    let k := width n + B + 1
    (n.factorial:ℝ) * ((2:ℝ)^(B+k))^n < (2:ℝ)^iterations n B := by
  let k := width n + B + 1
  have h : (n.factorial:ℝ) ≤ ((2:ℝ)^width n)^n := by
    exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (lt_width n).le n)
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (by positivity))
  rw [← mul_pow,← pow_add,← pow_mul]
  apply pow_lt_pow_right₀ (by norm_num)
  rw [iterations,Nat.mul_comm n]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hn

theorem passes_complete {Z : Matrix V V ℝ} (hf : Frame A B Z) :
    passes (iterations (Fintype.card V) B) A = true := by
  let n := Fintype.card V
  let k := width n + B + 1
  by_contra! hn
  obtain ⟨W,he,hw⟩ := repeated (Bool.eq_false_iff.mpr hn) hf.feasible
  have hh (i j : V) : |W i j| ≤ (2:ℝ)^(B+k) := by
    refine abs_le_of_sq_le_sq ((term (col W j) i).trans ((hw j).trans ?_)) (by positivity)
    apply (mul_le_mul_of_nonneg_left (hf.bound j)
      (pow_nonneg (growth_pos _).le _)).trans
    exact envelope n B k
  have hd := (leibniz hh).trans_lt (impossible n B Fintype.card_pos)
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^iterations n B)] at hd
  exact (not_le.mpr hd) (le_mul_of_one_le_right (by positivity) hf.volume)

end PriceGames.Rescale
end

/- Frame -/
section
namespace PriceGames.Rescale
open Finset
open Patience (dot)
variable {V C : Type*} [Fintype V] [DecidableEq V] {M D : ℕ}

theorem basis (y : V → ℝ) :
    ∃ (Z : Matrix V V ℝ) (s : ℝ), |s| = 1 ∧ 1 ≤ |Z.det| ∧
      ∀ i j, Z i j = (if i = j then s else 0) + y i := by
  rcases le_total 0 (dot (fun _ => 1) y) with h|h
  · refine ⟨plusRank y (fun _ => 1),1,abs_one,?_,fun i j => ?_⟩
    · rw [rank_det]
      exact le_trans (le_add_of_nonneg_right h) (le_abs_self _)
    · simp [plusRank_entry]
  · refine ⟨-plusRank (-y) (fun _ => 1),-1,by simp,?_,fun i j => ?_⟩
    · have hn : dot (fun _ => 1) (-y) = -dot (fun _ => 1) y := by simp [dot]
      rw [Matrix.det_neg,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,rank_det,hn]
      exact le_trans (le_add_of_nonneg_right (neg_nonneg.mpr h)) (le_abs_self _)
    · by_cases e : i = j <;> simp [plusRank_entry,e,add_comm]

def Wide (A : Rows C V) (M : ℕ) := ∀ j i, |A j i| ≤ (2:ℤ)^M
def Slack (A : Rows C V) (D : ℕ) (x : V → ℝ) :=
  (∀ j, 1 ≤ dot (view (A j)) x) ∧ (∀ i, |x i| ≤ (2:ℝ)^D)

def frameBits (n M D : ℕ) := width n + (M+1+D+1)

theorem make_frame {A : Rows C V} {x : V → ℝ} (ha : Wide A M) (hx : Slack A D x) :
    ∃ Z, Frame A (frameBits (Fintype.card V) M D) Z := by
  let w := (2:ℝ)^(M+1)
  obtain ⟨Z,s,hs,hv,hz⟩ := basis (fun i => w*x i)
  have hw : 0 < w := by unfold w; positivity
  refine ⟨Z,?_,?_,hv⟩
  · intro k j
    have he : dot (view (A j)) (col Z k) =
        view (A j) k * s + w*dot (view (A j)) x := by
      simp [dot,col,hz,mul_add,mul_ite,sum_add_distrib,mul_sum,mul_left_comm _ w]
    have hb : |view (A j) k * s| ≤ (2:ℝ)^M := by
      rw [abs_mul,hs,mul_one]; unfold view; exact_mod_cast ha j k
    have hlt : (2:ℝ)^M < w := pow_lt_pow_right₀ (by norm_num) (by omega)
    rw [he]
    linarith only [(abs_le.mp hb).1,hlt,le_mul_of_one_le_right hw.le (hx.1 j)]
  · intro k
    have he : w * 2^D = (2:ℝ)^(M+1+D) := by unfold w; rw [← pow_add]
    have hu : 1 ≤ w * 2^D := he.symm ▸ one_le_pow₀ (by norm_num)
    have hb (i) : |col Z k i| ≤ (2:ℝ)^(M+1+D+1) := by
      rw [col,hz,pow_succ,← he]
      have ho : |if i = k then s else (0:ℝ)| ≤ 1 := by split <;> simp [hs]
      have hi : |w*x i| ≤ w * 2^D := by
        rw [abs_mul,abs_of_pos hw]; exact mul_le_mul_of_nonneg_left (hx.2 i) hw.le
      exact (abs_add_le _ _).trans (by linarith only [ho,hi,hu])
    apply (norm2_le hb).trans
    rw [frameBits,pow_add _ (width _),mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hl : (Fintype.card V:ℝ) ≤ 2^width (Fintype.card V) := by exact_mod_cast (lt_width _).le
    exact hl.trans (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega))

end PriceGames.Rescale
end

/- Orthant -/
section
noncomputable section
namespace PriceGames.Rescale
open Finset Patience
open Discount (bits bits_pos)
variable {V C : Type*} [Fintype V] [DecidableEq V] {m : ℕ} {A : Rows C V} {b : C → ℤ}

def line (x : V → ℝ) (i : V) (j : V) : ℝ :=
  if j = i then (if 0 ≤ x i then 1 else -1) else 0

theorem line_dot (x y : V → ℝ) (i : V) :
    dot (line x i) y = (if 0 ≤ x i then 1 else -1)*y i := by
  simp [line,dot,ite_mul]

def system (A : Rows C V) (x : V → ℝ) : C ⊕ V → V → ℝ :=
  Sum.elim (fun j => view (A j)) (line x)

def rhs (V : Type*) (b : C → ℤ) (t : ℝ) : C ⊕ V → ℝ :=
  Sum.elim (fun j => (b j:ℝ) - t) (fun _ => 0)

theorem injective (A : Rows C V) (x : V → ℝ) : TrivialKernel (system A x) := by
  intro y hy
  funext i
  have e : dot (line x i) y = 0 := hy (.inr i)
  rw [line_dot] at e
  exact (mul_eq_zero.mp e).resolve_left (by split <;> norm_num)

omit [Fintype V] in
theorem bounded (ha : Wide A m) (x : V → ℝ) (j : C ⊕ V) (i : V) :
    Bounded (m+1) (fun _ => system A x j i) := by
  cases j with
  | inl j => exact (Bounded.int (ha j i)).up (Nat.le_succ _)
  | inr j =>
    simp only [system,Sum.elim_inr,line]
    split
    · split
      · exact Bounded.one _
      · exact (Bounded.one _).neg
    · exact Bounded.zero _

omit [Fintype V] [DecidableEq V] in
theorem bounded_rhs (hb : ∀ j, |b j| ≤ (2:ℤ)^m) (j : C ⊕ V) :
    Bounded (m+1) (fun t => rhs V b t j) := by
  cases j with
  | inl j =>
    have h : Bounded 0 (fun t => t) := Expansion.indeterminate
    exact (Bounded.int (hb j)).sub (h.up (Nat.zero_le _))
  | inr j => exact Bounded.zero _

def allow (n c m : ℕ) := tolerance n (c+n) (m+1)
def pointBits (n c m : ℕ) := squareBits n (c+n) (m+1)

def Solves (A : Rows C V) (b : C → ℤ) (x : V → ℝ) :=
  ∀ j, (b j:ℝ) ≤ dot (view (A j)) x

variable [Fintype C]

theorem fix (ha : Wide A m) (hb : ∀ j, |b j| ≤ (2:ℤ)^m) {x : V → ℝ}
    (h : ∀ j, (b j:ℝ) - bits (allow (Fintype.card V) (Fintype.card C) m) ≤ dot (view (A j)) x) :
    ∃ y, Solves A b y ∧ ∀ i, |y i| ≤ 2^pointBits (Fintype.card V) (Fintype.card C) m := by
  have hk : Feasible (system A x)
      (rhs V b (bits (tolerance (Fintype.card V) (Fintype.card (C ⊕ V)) (m+1)))) x := by
    rw [Fintype.card_sum]
    intro j
    cases j with
    | inl j => exact h j
    | inr i =>
      change 0 ≤ dot (line x i) x
      rw [line_dot]
      split <;> linarith
  obtain ⟨y,hy,hs⟩ := repair (b:=rhs V b) (bounded ha x) (bounded_rhs hb)
    (injective A x) ⟨_,hk⟩
  rw [Fintype.card_sum] at hs
  refine ⟨y,fun j => ?_,hs⟩
  simpa [rhs,system] using hy (.inl j)

theorem solution (ha : Wide A m) (hb : ∀ j, |b j| ≤ (2:ℤ)^m) {x : V → ℝ}
    (h : Solves A b x) :
    ∃ y, Solves A b y ∧ ∀ i, |y i| ≤ 2^pointBits (Fintype.card V) (Fintype.card C) m :=
  fix ha hb (x:=x) (fun j => (sub_le_self _ (bits_pos _).le).trans (h j))

end PriceGames.Rescale
end
end

/- Homogeneous -/
section
namespace PriceGames.Rescale
open Finset
open Patience (dot)
open Discount (bits)
variable {V C : Type*} {A : Rows C V} {b : C → ℤ} {m p : ℕ}

def lift (A : Rows C V) (b : C → ℤ) (p : ℕ) : Rows (Option C) (Option V)
  | none,none => 1
  | none,some _ => 0
  | some j,none => 1-2^p*b j
  | some j,some i => 2^p*A j i

theorem lift_wide (ha : Wide A m) (hb : ∀ j, |b j| ≤ (2:ℤ)^m) (p : ℕ) :
    Wide (lift A b p) (p+m+1) := by
  have hp : 0 ≤ (2:ℤ)^p := by positivity
  have hu : (1:ℤ) ≤ 2^(p+m) := one_le_pow₀ (by norm_num)
  intro j i
  cases j <;> cases i
  · simp only [lift,abs_one]; exact one_le_pow₀ (by norm_num)
  · simp only [lift,abs_zero]; positivity
  · rename_i j
    rw [lift,pow_succ]
    have hh := abs_sub (1:ℤ) ((2:ℤ)^p*b j)
    rw [abs_one,abs_mul,abs_of_nonneg hp] at hh
    rw [pow_add] at hu ⊢
    linarith only [hh,hu,mul_le_mul_of_nonneg_left (hb j) hp]
  · rename_i j i
    rw [lift,abs_mul,abs_of_nonneg hp,pow_succ,pow_add]
    apply (mul_le_mul_of_nonneg_left (ha j i) hp).trans
    exact le_mul_of_one_le_right (by positivity) (by norm_num)

variable [Fintype V]

theorem extra (A : Rows C V) (b : C → ℤ) (p : ℕ) (y : Option V → ℝ) :
    dot (view (lift A b p none)) y = y none := by
  simp [dot,Fintype.sum_option,lift,view]

theorem original (A : Rows C V) (b : C → ℤ) (p : ℕ) (y : Option V → ℝ) (j : C) :
    dot (view (lift A b p (some j))) y =
    (1-2^p*(b j:ℝ))*y none + 2^p*dot (view (A j)) (fun i => y (some i)) := by
  simp [dot,Fintype.sum_option,lift,view,mul_sum,mul_assoc]

noncomputable def embed (x : V → ℝ) : Option V → ℝ
  | none => 1
  | some i => x i

theorem lift_slack {x : V → ℝ} {D : ℕ} (hx : Solves A b x)
    (hs : ∀ i, |x i| ≤ (2:ℝ)^D) (p : ℕ) : Slack (lift A b p) D (embed x) := by
  constructor
  · rintro (_|j)
    · rw [extra,embed]
    · rw [original,embed]
      change 1 ≤ (1-2^p*(b j:ℝ))*1+2^p*dot (view (A j)) x
      linarith only [mul_le_mul_of_nonneg_left (hx j) (show (0:ℝ) ≤ 2^p by positivity)]
  · rintro (_|i)
    · rw [embed,abs_one]; exact one_le_pow₀ (by norm_num)
    · exact hs i

theorem lift_recover {y : Option V → ℝ} (h : Accepts (lift A b p) y) (j : C) :
    (b j:ℝ) - bits p ≤ dot (view (A j)) (fun i => y (some i)/y none) := by
  have hp : 0 < y none := (h none).trans_eq (extra _ _ _ _)
  have he := h (some j)
  rw [original] at he
  have eq : dot (view (A j)) (fun i => y (some i)/y none) =
      dot (view (A j)) (fun i => y (some i)) / y none := by
    simp [dot,div_eq_mul_inv,mul_assoc,sum_mul]
  rw [eq,le_div_iff₀ hp,bits]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^p by positivity)
  rw [← mul_assoc,mul_sub,mul_one_div_cancel (by positivity : (2:ℝ)^p ≠ 0)]
  linarith only [he]

end PriceGames.Rescale
end

/- IntegerLP -/
section
namespace PriceGames.Rescale
variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [LinearOrder C]
    {m : ℕ} {A : Rows C V} {b : C → ℤ}

local instance optOrder {T : Type*} [LinearOrder T] : LinearOrder (Option T) :=
  inferInstanceAs (LinearOrder (WithBot T))

def budget (n c m : ℕ) :=
  iterations (n+1) (frameBits (n+1) (allow n c m + m + 1) (pointBits n c m))

def integer (m : ℕ) (A : Rows C V) (b : C → ℤ) : Bool :=
  let n := Fintype.card V
  let c := Fintype.card C
  passes (budget n c m) (lift A b (allow n c m))

theorem integer_ok (ha : Wide A m) (hb : ∀ j, |b j| ≤ (2:ℤ)^m) :
    integer m A b = true ↔ ∃ x, Solves A b x := by
  let n := Fintype.card V
  let c := Fintype.card C
  let p := allow n c m
  constructor
  · intro h
    obtain ⟨y,hy⟩ := passes_sound h
    obtain ⟨x,hx,_⟩ := fix ha hb (lift_recover hy)
    exact ⟨x,hx⟩
  · rintro ⟨x,hx⟩
    obtain ⟨y,hy,hs⟩ := solution ha hb hx
    obtain ⟨Z,hf⟩ := make_frame (lift_wide ha hb p) (lift_slack hy hs p)
    have hh := passes_complete hf
    rw [Fintype.card_option] at hh
    exact hh

end PriceGames.Rescale
end

/- Clear -/
section
namespace PriceGames.LP
open Finset Optimize
variable {V : Type*} [Fintype V] {d : ℕ}

def field (q : ℚ) := max (width q.num.natAbs) (width q.den)

theorem products {w : V → ℚ} (h : ∀ i, field (w i) ≤ d) :
    divisor w ≤ 2^(d*Fintype.card V) := by
  have hd (i) : (w i).den ≤ 2^d :=
    (lt_width _).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((le_max_right _ _).trans (h i)))
  rw [pow_mul]
  simpa [divisor] using prod_le_prod (s:=univ) (f:=fun i => (w i).den) (g:=fun _ => 2^d)
    (fun _ _ => by omega) (fun i _ => hd i)

theorem clears {w : V → ℚ} (h : ∀ i, field (w i) ≤ d) (i : V) :
    |clear w i| ≤ (2:ℤ)^(d + d*Fintype.card V) := by
  have hn : (w i).num.natAbs ≤ 2^d :=
    (lt_width _).le.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      ((le_max_left _ _).trans (h i)))
  have hh := Nat.mul_le_mul hn ((Nat.div_le_self _ (w i).den).trans (products h))
  rw [clear,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ ((divisor w / (w i).den : ℕ):ℤ)),
    ← Int.natCast_natAbs,pow_add]
  exact_mod_cast hh

def fields (c : Clause V) : Option V → ℚ
  | none => c.2
  | some i => c.1 i

def rowBits (c : Clause V) := univ.sup fun i => field (fields c i)
def maxBits (S : System V) := S.sup rowBits
def amount (n d : ℕ) := d + d*(n+1)

def vector (c : Clause V) (i : V) := -clear (fields c) (some i)
def offset (c : Clause V) := -clear (fields c) none

theorem size {c : Clause V} (h : rowBits c ≤ d) :
    (∀ i, |vector c i| ≤ (2:ℤ)^amount (Fintype.card V) d) ∧
    |offset c| ≤ (2:ℤ)^amount (Fintype.card V) d := by
  have he (i) : field (fields c i) ≤ d :=
    (le_sup (f:=fun i => field (fields c i)) (mem_univ i)).trans h
  simp only [vector,offset,abs_neg,amount,← Fintype.card_option]
  exact ⟨fun i => clears he _,clears he _⟩

theorem integer_row (c : Clause V) (x : V → ℝ) :
    (offset c:ℝ) ≤ (∑ i, (vector c i:ℝ) * x i) ↔ Holds c x := by
  have hv (i) : (vector c i:ℝ) = -((divisor (fields c):ℝ)*c.1 i) := by
    rw [vector,Int.cast_neg,clear_eq]; rfl
  simp only [offset,Int.cast_neg,clear_eq,hv,neg_mul,sum_neg_distrib,neg_le_neg_iff,
    mul_assoc,← mul_sum]
  exact ⟨fun h => le_of_mul_le_mul_left h (positive _),
    fun h => mul_le_mul_of_nonneg_left h (positive _).le⟩

end PriceGames.LP
end

/- Perceptron -/
section
namespace PriceGames.LP
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

def run (l : List (Clause V)) :=
  let d := maxBits l.toFinset
  let A := Exec.save (fun p : Fin l.length × V => vector (l.get p.1) p.2)
  let b := Exec.save (fun j => offset (l.get j))
  Rescale.integer (amount (Fintype.card V) d) (fun j i => Exec.readAt 0 A (j,i)) (Exec.readAt 0 b)

theorem run_ok (l : List (Clause V)) :
    run l = true ↔ ∃ x, ∀ c ∈ l, Holds c x := by
  have hb (j : Fin l.length) : rowBits (l.get j) ≤ maxBits l.toFinset :=
    le_sup (f:=rowBits) (List.mem_toFinset.mpr (l.get_mem j))
  simp only [run,Exec.saved]
  rw [Rescale.integer_ok (fun j => (size (hb j)).1) (fun j => (size (hb j)).2)]
  apply exists_congr; intro x
  constructor
  · intro h c hc
    obtain ⟨j,rfl⟩ := List.get_of_mem hc
    exact (integer_row _ x).mp (h j)
  · exact fun h j => (integer_row _ x).mpr (h _ (l.get_mem _))

def decideRows (s : Multiset (Clause V)) :=
  Quotient.liftOn s run (by
    intro l r e
    have h : l.Perm r := e
    apply Bool.eq_iff_iff.mpr
    simp only [run_ok,h.mem_iff])

theorem decide_ok (s : Multiset (Clause V)) :
    decideRows s = true ↔ ∃ x, ∀ c ∈ s, Holds c x := by
  refine Quotient.inductionOn s ?_
  intro l
  rw [Multiset.quot_mk_to_coe]
  simp only [Multiset.mem_coe]
  exact run_ok l

def rescale : Test V := fun S => decideRows S.val

theorem rescale_ok : Correct (rescale (V:=V)) := by
  intro S
  simp [rescale,decide_ok,Sat]

end PriceGames.LP
end

/- Discounted -/
section
namespace PriceGames.Exec.Discounted
open Certificates Rises
open Discount (bits)
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]

/-- Compare absolute values with 2^e using one signed digit for the bound. -/
def fits (U : A → Vec B) (e : ℕ) : Bool :=
  decide (∀ i j, -(Num.pow2 e) ≤ U i j ∧ U i j ≤ Num.pow2 e)

theorem fits_iff (U : A → Vec B) (e : ℕ) :
    fits U e = true ↔ Sign.Height e (fun i => view (U i)) := by
  simp only [fits,decide_eq_true_eq,Num.le_iff,Num.neg_val,Num.pow2_val]
  constructor
  · intro h i j
    refine ⟨abs_le.mpr (h i j),fun hz => (Ratios.tiny_le e).trans ?_⟩
    change 1 ≤ |(U i j).val|
    change (U i j).val ≠ 0 at hz
    obtain ⟨a,ha⟩ := Num.integral (U i j)
    rw [ha] at hz ⊢
    have hn : a ≠ 0 := by exact_mod_cast hz
    exact_mod_cast Int.one_le_abs hn
  · exact fun h i j => abs_le.mp (h i j).upper

/-- Offset the search interval by one so that exponent zero is admissible. -/
def tooSmall (U : A → Vec B) (e : ℕ) : Bool :=
  decide (e = 0) || !(fits U (e-1))

def leastExponent (U : A → Vec B) (E : ℕ) :=
  Scale.bisect (tooSmall U) (width (E+1)) 0 (E+1) - 1

theorem least_le (U : A → Vec B) (E : ℕ) : leastExponent U E ≤ E := by
  suffices ∀ k l u, l ≤ u → Scale.bisect (tooSmall U) k l u ≤ u by
    unfold leastExponent
    exact Nat.sub_le_iff_le_add.mpr (this _ _ _ (Nat.zero_le _))
  intro k
  induction k with
  | zero => intros; rw [Scale.bisect]
  | succ k ih =>
    intro l u hl
    rw [Scale.bisect]
    split
    · exact ih _ _ (by omega)
    · exact (ih l ((l+u)/2) (by omega)).trans (by omega)

variable [Nonempty A] [Nonempty B]

/-- With a valid cap, the numerical result depends only on the matrix,
even if the entries have non-unique signed representations. -/
theorem least_eq (U : A → Vec B) {E : ℕ}
    (h : Sign.Height E (fun i => view (U i))) :
    leastExponent U E = Sign.height (fun i => view (U i)) := by
  let W := fun i => view (U i)
  have ht (e : ℕ) : tooSmall U e = true ↔ e ≤ Sign.height W := by
    simp only [tooSmall,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true',
      ← Bool.not_eq_true,fits_iff]
    constructor
    · rintro (rfl | hbad)
      · exact Nat.zero_le _
      by_contra! less
      apply hbad
      apply (fits_iff U (e-1)).mp
      simp only [fits,decide_eq_true_eq,Num.le_iff,Num.neg_val,Num.pow2_val]
      exact fun a b => abs_le.mp (((Sign.height_spec W a b).upper).trans
        (pow_le_pow_right₀ (by norm_num) (by omega)))
    · intro le
      exact or_iff_not_imp_left.mpr fun hp h' => by
        have he : Sign.height W ≤ e-1 := Sign.height_le h'
        omega
  have hu : tooSmall U (E+1) = false := by
    rw [← Bool.not_eq_true,ht]
    exact Nat.not_succ_le_self E ∘ (fun t => t.trans (Sign.height_le h))
  obtain ⟨hp,_,hl,hr⟩ := Scale.bisect_ok (tooSmall U) (width (E+1)) 0 (E+1)
    (by omega) (by simpa using (lt_width (E+1)).le) ((ht 0).mpr (Nat.zero_le _)) hu
  rw [ht] at hl
  rw [← Bool.not_eq_true,ht] at hr
  change leastExponent U E = Sign.height W
  unfold leastExponent
  omega

variable [DecidableEq A] [LinearOrder B]
variable {g : Data I A B} {G : Game I A B}

omit [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [DecidableEq A] [LinearOrder B] in
theorem cleared (hg : Encodes g G) (M k : ℕ) (p : Vec I) (i : I) :
    (fun a => view (raw g (M+k) 1 (Num.pow2 M) p i a)) =
    fun a b => Rises.Unit.factor g.den M k *
      Rises.matrix G (bits M) (fun j => bits (M+k) * view p j) i a b := by
  funext a b
  simp only [raw_ok hg,Num.one_val,Num.pow2_val]
  rw [Input.clears _ _ _ _ (by positivity)]
  unfold Input.multiplier Rises.Unit.factor Rises.matrix bits
  rw [pow_add _ M (M+k)]
  ring

end PriceGames.Exec.Discounted
end
