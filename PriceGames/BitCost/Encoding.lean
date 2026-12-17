import PriceGames.BitCost.Resources

/-! Binary strings. Counts use unary delimiters. Integer fields are
little-endian, prefixed by their length. The product and vector codecs
are compositional even when a further string follows the input. -/
namespace PriceGames.Tape

abbrev StringBits := List Bool

structure Codec (α : Type) where
  put : α → StringBits
  get : StringBits → Option (α × StringBits)
  read : ∀ x tail, get (put x ++ tail) = some (x,tail)

variable {α β : Type}

def unary : ℕ → StringBits
  | 0 => [false]
  | n+1 => true :: unary n

def takeCount : StringBits → Option (ℕ × StringBits)
  | [] => none
  | false :: t => some (0,t)
  | true :: t => do
    let (n,r) ← takeCount t
    return (n+1,r)

theorem takeCount_unary (n : ℕ) (t : StringBits) : takeCount (unary n ++ t) = some (n,t) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unary,takeCount,ih]

theorem unary_length (n : ℕ) : (unary n).length = n+1 := by
  induction n <;> simp_all [unary]

def tally : Codec ℕ := ⟨unary,takeCount,takeCount_unary⟩

def digit : Codec Bool where
  put b := [b]
  get
    | [] => none
    | b::t => some (b,t)
  read _ _ := rfl

def little : ℕ → ℕ → StringBits
  | 0,_ => []
  | k+1,n => decide (n%2 = 1) :: little k (n/2)

def takeNat : ℕ → StringBits → Option (ℕ × StringBits)
  | 0,t => some (0,t)
  | _+1,[] => none
  | k+1,b::t => do
    let (n,r) ← takeNat k t
    return (2*n + (if b then 1 else 0),r)

theorem little_length (k n : ℕ) : (little k n).length = k := by
  induction k generalizing n <;> simp_all [little]

theorem takeNat_little (k n : ℕ) (t : StringBits) (h : n < 2^k) :
    takeNat k (little k n ++ t) = some (n,t) := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero] at h
    have : n = 0 := by omega
    subst n
    rfl
  | succ k ih =>
    rw [pow_succ] at h
    have he := ih (n/2) (by omega)
    simp [little,takeNat,he]
    split <;> omega

def number : Codec ℕ where
  put n := unary (width n) ++ little (width n) n
  get b := do
    let (k,r) ← takeCount b
    takeNat k r
  read n t := by
    simp [List.append_assoc,takeCount_unary,takeNat_little _ _ _ (lt_width n)]

theorem number_length (n : ℕ) : (number.put n).length = 2*width n + 1 := by
  simp [number,little_length,unary_length]
  omega

def pair (c : Codec α) (d : Codec β) : Codec (α × β) where
  put x := c.put x.1 ++ d.put x.2
  get b := do
    let (x,t) ← c.get b
    let (y,u) ← d.get t
    return ((x,y),u)
  read x t := by simp [List.append_assoc,c.read,d.read]

/-- Read exactly one branch per access. In this toolchain Fin.cases
is implemented by induction. Calling it recursively on the tail can
cause eager evaluation of every shorter prefix of the same vector. -/
def prepend (x : α) (y : Fin n → α) : Fin (n+1) → α
  | ⟨0,_⟩ => x
  | ⟨i+1,h⟩ => y ⟨i,Nat.lt_of_succ_lt_succ h⟩

def vec (c : Codec α) : (n : ℕ) → Codec (Fin n → α)
  | 0 => {
    put := fun _ => []
    get := fun b => some (Fin.elim0,b)
    read := by
      intro x t
      have h : (Fin.elim0 : Fin 0 → α) = x := funext (fun i => Fin.elim0 i)
      dsimp
      rw [h] }
  | n+1 =>
    let d := vec c n
    { put := fun x => c.put (x 0) ++ d.put (fun i => x i.succ)
      get := fun b => do
        let (x,t) ← c.get b
        let (y,u) ← d.get t
        return (prepend x y,u)
      read := by
        intro x t
        simp [List.append_assoc,c.read,d.read]
        funext i
        rcases i with ⟨_|i,h⟩ <;> rfl }

theorem vec_length (c : Codec α) (n : ℕ) {u : ℕ} (x : Fin n → α)
    (h : ∀ i, (c.put (x i)).length ≤ u) :
    ((vec c n).put x).length ≤ n*u := by
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    have hh := ih (fun i => x i.succ) (fun i => h i.succ)
    have he := h 0
    simp only [vec,List.length_append,Nat.succ_mul]
    omega

def dependent (c : Codec α) {P : α → Type} (d : ∀ x, Codec (P x)) :
    Codec (Σ x, P x) where
  put p := c.put p.1 ++ (d p.1).put p.2
  get b := do
    let (x,t) ← c.get b
    let (y,u) ← (d x).get t
    return (⟨x,y⟩,u)
  read x t := by simp [List.append_assoc,c.read,Codec.read]

def finish (c : Codec α) (b : StringBits) : Option α := do
  let (x,t) ← c.get b
  if t.isEmpty then return x else none

theorem finish_put (c : Codec α) (x : α) : finish c (c.put x) = some x := by
  have h := c.read x []
  rw [List.append_nil] at h
  simp [finish,h]

theorem injective (c : Codec α) : Function.Injective c.put :=
  fun x y h => Option.some.inj (by rw [← finish_put c x,← finish_put c y,h])

end PriceGames.Tape

/-!
# Ordinary binary rationals in Theorem 1.1

Each entry can have its own positive denominator. Multiplying these
denominators adds their bit lengths. The discount exponent never takes
part in this product.
-/
namespace PriceGames.RationalInput
open Finset Exec Tape

abbrev Slot (I A B : Type) := I × A × B × Option I
abbrev Table (I A B : Type) := Slot I A B → ℕ × ℕ

section
variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B]

def denominator (t : Table I A B) := ∏ s, (t s).2

def numerator (t : Table I A B) (s : Slot I A B) :=
  (∏ z ∈ univ.erase s, (t z).2) * (t s).1

def compile (t : Table I A B) : Data I A B :=
  ⟨denominator t, fun i a b j => numerator t (i,a,b,some j),
    fun i a b => numerator t (i,a,b,none)⟩

structure Represents (t : Table I A B) (G : Game I A B) : Prop where
  pos : ∀ s, 0 < (t s).2
  jump : ∀ i a b j, ((t (i,a,b,some j)).2 : ℝ) * (G.next i a b).prob j =
    (t (i,a,b,some j)).1
  reward : ∀ i a b, ((t (i,a,b,none)).2 : ℝ) * G.reward i a b = (t (i,a,b,none)).1

variable {t : Table I A B} {G : Game I A B}

theorem clears {s : Slot I A B} {v : ℝ} (h : ((t s).2:ℝ)*v = (t s).1) :
    (denominator t:ℝ) * v = numerator t s := by
  unfold denominator numerator
  rw [← prod_erase_mul univ (fun z => (t z).2) (mem_univ s),
    Nat.cast_mul, Nat.cast_mul, mul_assoc, h]

theorem encoded (h : Represents t G) : Encodes (compile t) G :=
  ⟨prod_pos (fun s _ => h.pos s), fun i a b j => clears (h.jump i a b j),
    fun i a b => clears (h.reward i a b)⟩

theorem valid (h : Represents t G) : Valid (compile t) := by
  have e := encoded h
  refine ⟨e.pos, ?_, ?_⟩
  · intro i a b
    apply Nat.cast_injective (R:=ℝ)
    rw [Nat.cast_sum]
    simp only [← e.jump,← mul_sum,Mix.mass,mul_one]
  · intro i a b
    have bnd := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (compile t).den) (G.range i a b).2
    rw [e.reward] at bnd
    exact_mod_cast bnd

/-- A zero input denominator or an invalid row cannot be hidden by
conversion to a common denominator. -/
theorem recover (h : Valid (compile t)) : Represents t h.game := by
  have pos : 0 < denominator t := h.pos
  have factor (s : Slot I A B) :
      0 < (∏ z ∈ univ.erase s, (t z).2) ∧ 0 < (t s).2 := by
    have hp := pos
    unfold denominator at hp
    rw [← prod_erase_mul univ (fun z => (t z).2) (mem_univ s)] at hp
    exact ⟨Nat.pos_of_mul_pos_right hp, Nat.pos_of_mul_pos_left hp⟩
  have inv (s : Slot I A B) (v : ℝ) (hv : (denominator t:ℝ)*v = numerator t s) :
      ((t s).2:ℝ)*v = (t s).1 := by
    unfold denominator numerator at hv
    rw [← prod_erase_mul univ (fun z => (t z).2) (mem_univ s),
      Nat.cast_mul,Nat.cast_mul,mul_assoc] at hv
    exact mul_left_cancel₀ (Nat.cast_pos.mpr (factor s).1 : (0:ℝ) < _).ne' hv
  exact ⟨fun s => (factor s).2,fun i a b j => inv _ _ (h.encoded.jump i a b j),
    fun i a b => inv _ _ (h.encoded.reward i a b)⟩

/-- Sum of the individual binary lengths. The inequality below charges
only these lengths, irrespective of the numerical sizes. -/
def digits (t : Table I A B) := ∑ s, (width (t s).1 + width (t s).2)

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
theorem partial_den (t : Table I A B) (u : Finset (Slot I A B)) :
    width (∏ j ∈ u, (t j).2) ≤ digits t + 1 := by
  let f := fun j => width (t j).1 + width (t j).2
  have le : (∏ j ∈ u, (t j).2) ≤ ∏ j ∈ u, 2 ^ f j :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => (lt_width _).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
  rw [Finset.prod_pow_eq_pow_sum] at le
  have h : ∑ j ∈ u, f j ≤ digits t := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have top := Count.width_mono (le.trans (Nat.pow_le_pow_right (by decide) h))
  simpa only [width,Nat.log2_two_pow] using top

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
theorem length_den (t : Table I A B) :
    width (denominator t) ≤ digits t + 1 :=
  partial_den t univ

omit [DecidableEq I] [DecidableEq A] [DecidableEq B] in
theorem count_le (t : Table I A B) : Fintype.card (Slot I A B) ≤ digits t := by
  have step : ∀ s ∈ (univ : Finset (Slot I A B)), 1 ≤ width (t s).1 + width (t s).2 :=
    fun _ _ => by unfold width; omega
  simpa only [sum_const,card_univ,smul_eq_mul,mul_one] using sum_le_sum step

/-- Each output numerator is the product of all but one denominator
and one input numerator. The factors can be accumulated in any order. -/
theorem intermediate (t : Table I A B) (s : Slot I A B) (u : Finset (Slot I A B)) :
    width (∏ j ∈ u, if j = s then (t j).1 else (t j).2) ≤ digits t + 1 := by
  let f := fun j => width (t j).1 + width (t j).2
  have le : (∏ j ∈ u, if j = s then (t j).1 else (t j).2) ≤
      ∏ j ∈ u, 2 ^ f j := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro j _
    dsimp only [f]
    split
    · exact (lt_width (t j).1).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    · exact (lt_width (t j).2).le.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  rw [Finset.prod_pow_eq_pow_sum] at le
  have h : ∑ j ∈ u, f j ≤ digits t := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have top := Count.width_mono (le.trans (Nat.pow_le_pow_right (by decide) h))
  simpa only [width,Nat.log2_two_pow] using top

theorem length_num (t : Table I A B) (s : Slot I A B) :
    width (numerator t s) ≤ digits t + 1 := by
  let f := fun j => if j = s then (t j).1 else (t j).2
  have h : numerator t s = ∏ j, f j := by
    rw [← prod_erase_mul univ f (mem_univ s), numerator]
    have he : ∏ j ∈ univ.erase s, f j = ∏ j ∈ univ.erase s, (t j).2 := by
      apply prod_congr rfl
      intro j hj
      exact if_neg (mem_erase.mp hj).1
    rw [he,show f s = (t s).1 by simp [f]]
  rw [h]
  exact intermediate t s _

end

/-- Serialize the three scalar sizes and the exponents exactly as in the
discounted packet. Use one numerator/denominator pair for every entry. -/
structure Header where
  states : ℕ
  rows : ℕ
  cols : ℕ
  precision : ℕ
  exponent : ℕ

def header : Codec Header :=
  let c := pair tally (pair tally (pair tally (pair tally number)))
  { put := fun h => c.put (h.states,h.rows,h.cols,h.precision,h.exponent)
    get := fun s => do
      let ((n,r,q,a,M),t) ← c.get s
      return (⟨n,r,q,a,M⟩,t)
    read := by intro h t; simp [c.read] }

namespace Header
variable (h : Header)
abbrev I := Fin (h.states+1)
abbrev A := Fin (h.rows+1)
abbrev B := Fin (h.cols+1)
abbrev Entries := Table h.I h.A h.B

def row : Codec (Option h.I → ℕ × ℕ) :=
  let c := pair (pair number number) (vec (pair number number) (h.states+1))
  { put := fun f => c.put (f none,fun i => f (some i))
    get := fun s => do
      let ((r,p),t) ← c.get s
      return ((fun i => match i with | none => r | some j => p j),t)
    read := by
      intro x u
      simp [c.read]
      funext j
      cases j <;> rfl }

def fields : Codec h.Entries :=
  let c := vec (vec (vec h.row (h.cols+1)) (h.rows+1)) (h.states+1)
  { put := fun f => c.put (fun i a b j => f (i,a,b,j))
    get := fun s => do
      let (v,t) ← c.get s
      return ((fun z : Slot h.I h.A h.B => v z.1 z.2.1 z.2.2.1 z.2.2.2),t)
    read := by intro x u; simp [c.read] }

theorem header_length : (header.put h).length =
    (h.states+1)+(h.rows+1)+(h.cols+1)+(h.precision+1)+ (2*width h.exponent+1) := by
  simp only [header,pair,List.length_append,number_length,tally,unary_length]
  omega

end Header

abbrev Request := Σ h : Header, h.Entries

def request : Codec Request := dependent header Header.fields

theorem length_vec {α : Type} (c : Codec α) {n : ℕ} (v : Fin n → α) :
    ((vec c n).put v).length = ∑ i, (c.put (v i)).length := by
  induction n with
  | zero => simp [vec]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [vec, List.length_append,ih]

theorem body_size (h : Header) (t : h.Entries) :
    digits t ≤ (h.fields.put t).length := by
  simp only [digits, Slot, Fintype.sum_prod_type, Header.fields, length_vec]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  rw [Fintype.sum_option]
  simp only [Header.row,pair,List.length_append,length_vec,number_length]
  apply Nat.add_le_add
  · omega
  · exact sum_le_sum fun j _ => by omega

theorem body_upper (h : Header) (t : h.Entries) :
    (h.fields.put t).length ≤ 4 * digits t := by
  simp only [digits,Slot,Fintype.sum_prod_type,Header.fields,length_vec,mul_sum]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro b _
  rw [Fintype.sum_option]
  simp only [Header.row,pair,List.length_append,length_vec,number_length]
  apply Nat.add_le_add
  · unfold width; omega
  · exact sum_le_sum fun _ _ => by unfold width; omega

variable (p : Request)
def length := (request.put p).length
theorem small : (p.1.states+1)+(p.1.rows+1)+(p.1.cols+1)+(p.1.precision+1)+
    (2*width p.1.exponent+1)+digits p.2 ≤ length p := by
  simp only [length,request,dependent,List.length_append,Header.header_length]
  exact Nat.add_le_add_left (body_size p.1 p.2) _

theorem slots : (p.1.states+1)*((p.1.rows+1)*((p.1.cols+1)*(p.1.states+1+1))) ≤ digits p.2 := by
  simpa only [Slot, Header.I,Header.A,Header.B,Fintype.card_prod,Fintype.card_option,
    Fintype.card_fin] using count_le p.2

/-- Self-delimiting numbers and explicit dimensions only cost a constant
factor compared with the table digits, the accuracy and the width of M. -/
def size := digits p.2 + p.1.precision + width p.1.exponent + 1

theorem linear_length : size p ≤ length p ∧ length p ≤ 8 * size p := by
  have hs := small p
  have h := slots p
  have hc : p.1.cols+1 ≤ (p.1.cols+1)*(p.1.states+1+1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hr := Nat.le_mul_of_pos_left ((p.1.cols+1)*(p.1.states+1+1)) (Nat.succ_pos p.1.rows)
  have hn := Nat.le_mul_of_pos_left ((p.1.rows+1)*((p.1.cols+1)*(p.1.states+1+1))) (Nat.succ_pos p.1.states)
  have hu : p.1.rows+1 ≤ (p.1.rows+1)*((p.1.cols+1)*(p.1.states+1+1)) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hv : p.1.states+1 ≤ (p.1.states+1)*((p.1.rows+1)*((p.1.cols+1)*(p.1.states+1+1))) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have hs₁ := hv.trans h
  have hs₂ := hu.trans (hn.trans h)
  have hs₃ := hc.trans (hr.trans (hn.trans h))
  have hlen : length p = (header.put p.1).length + (p.1.fields.put p.2).length := by
    simp only [length,request,dependent,List.length_append]
  rw [Header.header_length] at hlen
  have hb := body_upper p.1 p.2
  unfold size
  omega

def check : Bool :=
  decide (0 < (compile p.2).den ∧
    (∀ i a b, ∑ j, (compile p.2).jump i a b j = (compile p.2).den) ∧
    (∀ i a b, (compile p.2).reward i a b ≤ (compile p.2).den))

theorem check_ok : check p = true ↔ Valid (compile p.2) := by
  rw [check,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.pos,h.mass,h.unit⟩⟩

/-- The validator tests mass and reward bounds on the cleared table.
For a represented game the compiled table is accepted automatically. -/
def parse (s : StringBits) : Option Request := do
  let v ← finish request s
  if check v && request.put v == s then some v else none

theorem parse_ok (s : StringBits) :
    parse s = some p ↔ Valid (compile p.2) ∧ request.put p = s := by
  constructor
  · unfold parse
    cases he : finish request s with
    | none => simp
    | some q =>
      by_cases h : check q = true ∧ request.put q = s
      · simp [h.1,h.2]
        rintro rfl
        exact ⟨(check_ok _).mp h.1,h.2⟩
      · simp [h]
  · rintro ⟨h,rfl⟩
    simp [parse,finish_put,(check_ok _).mpr h]

theorem accepts_game (s : StringBits) :
    parse s = some p ↔ (∃ G, Represents p.2 G) ∧ request.put p = s := by
  rw [parse_ok]
  exact and_congr_left' ⟨fun h => ⟨_,recover (t:=p.2) h⟩,fun ⟨_,h⟩ => valid h⟩

/-- Cost allowance for normalization. There is one product per coefficient
and one for the denominator. A product visits at most L entries. Allow
a complete input scan and cubic arithmetic on L+1 bits per factor. -/
def preparation (L : ℕ) := (L+2)^2 * ((L+2) + (L+2)^3) + (L+2)^3

theorem products :
    let L := length p
    let C := Fintype.card (Slot p.1.I p.1.A p.1.B)
    (C+1)*C ≤ (L+2)^2 ∧
    (∀ u : Finset (Slot p.1.I p.1.A p.1.B),
      width (∏ i ∈ u, (p.2 i).2) ≤ L+1) ∧
    (∀ i, width (numerator p.2 i) ≤ L+1) ∧
    width (denominator p.2) ≤ L+1 := by
  intro L C
  have hd : digits p.2 ≤ L := by have := small p; unfold L; omega
  have hc : C ≤ L := (count_le p.2).trans hd
  refine ⟨?_,fun u => (partial_den _ u).trans (Nat.succ_le_succ hd),
    fun i => (length_num _ i).trans (Nat.succ_le_succ hd),
    (length_den _).trans (Nat.succ_le_succ hd)⟩
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

end PriceGames.RationalInput
