import PriceGames.Priority.Region
import PriceGames.Main.Discounting.Leading
import Mathlib.Order.PiLex

/-! The sign argument of Proposition C.2. A monomial with a later
lexicographic exponent is at most 2^(-T) times the leading monomial.
The coefficient norm controls all later monomials together. -/
noncomputable section
namespace PriceGames.Priority
open Finset Discount

variable {n m T : ℕ} {x y : Fin n → ℝ}

def mon (x : Fin n → ℝ) (e : Fin n → ℕ) := ∏ i, x i ^ e i

private theorem tail_bound (h : Region m T 0 x) (i : Fin n) :
    x i ≤ bits T * ∏ l, if i < l then x l ^ m else 1 := by
  by_cases hi : i.val + 1 < n
  · let j : Fin n := ⟨i.val+1,hi⟩
    have hj : j.val = i.val+1 := rfl
    have factor (l : Fin n) :
        (if i < l then x l ^ m else 1) =
          (if l = j then x j ^ m else 1) * (if j < l then x l ^ m else 1) := by
      rcases lt_trichotomy l j with e|e|e
      · rw [if_neg (by omega), if_neg e.ne, if_neg (not_lt_of_ge e.le), one_mul]
      · subst l
        simp [show i < j by omega]
      · rw [if_pos (by omega),if_neg e.ne',if_pos e,one_mul]
    simp_rw [factor]
    rw [prod_mul_distrib]
    have single : (∏ l, if l = j then x j ^ m else 1) = x j ^ m := by simp
    rw [single]
    apply (h i (Nat.zero_le _)).2.2 j hj |>.trans
    rw [pow_succ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (tail_bound h j)
      (pow_nonneg (h j (Nat.zero_le _)).1.1.le _)
  · have e (l : Fin n) : ¬ i < l := by omega
    simpa only [e,if_false,prod_const_one,mul_one] using
      (h i (Nat.zero_le _)).2.1 (by omega)
termination_by n - i.val
decreasing_by omega

theorem mon_ratio (hx : Region m T 0 x) {e f : Fin n → ℕ}
    (bound : ∀ j, e j ≤ m) (less : toLex e < toLex f) :
    mon x f ≤ bits T * mon x e := by
  obtain ⟨j,hbefore,hj⟩ : ∃ j, (∀ i, i < j → e i = f i) ∧ e j < f j := less
  let tail (i : Fin n) := if j < i then x i ^ m else 1
  have hp (i : Fin n) : 0 < x i := (hx i (Nat.zero_le _)).1.1
  have hu (i : Fin n) : x i ≤ 1 := (hx i (Nat.zero_le _)).1.2
  have ht (i : Fin n) : 0 < tail i := by
    unfold tail
    split
    · exact pow_pos (hp i) _
    · exact one_pos
  have entry (i : Fin n) :
      x i ^ f i * tail i ≤ (if i = j then x j else 1) * x i ^ e i := by
    unfold tail
    rcases lt_trichotomy i j with h|h|h
    · rw [if_neg (not_lt_of_ge h.le),if_neg h.ne,one_mul,mul_one,hbefore i h]
    · subst i
      rw [if_neg (lt_irrefl _),if_pos rfl,mul_one,← pow_succ']
      exact pow_le_pow_of_le_one (hp j).le (hu j) hj
    · rw [if_pos h,if_neg h.ne',one_mul,← pow_add]
      exact pow_le_pow_of_le_one (hp i).le (hu i) (by have := bound i; omega)
  have prod := prod_le_prod (s:=univ)
    (fun i _ => mul_nonneg (pow_nonneg (hp i).le _) (ht i).le) (fun i _ => entry i)
  rw [prod_mul_distrib, prod_mul_distrib, show (∏ i, if i = j then x j else 1) = x j by simp] at prod
  apply le_of_mul_le_mul_right _ (prod_pos (s:=univ) (fun i _ => ht i))
  apply prod.trans
  rw [mul_right_comm (bits T)]
  exact mul_le_mul_of_nonneg_right (tail_bound hx j)
    (prod_nonneg (fun i _ => pow_nonneg (hp i).le _))

/-- Integer sums of monomials. The degree bound is per variable and the
norm counts absolute values before collecting equal exponents. -/
def Expansion (d M : ℕ) (f : (Fin n → ℝ) → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℤ) (e : I → Fin n → ℕ),
    (∑ i, (a i).natAbs) ≤ M ∧ (∀ i j, e i j ≤ d) ∧
    ∀ x, f x = ∑ i, (a i:ℝ) * mon x (e i)

variable {M N d b c l : ℕ} {f g : (Fin n → ℝ) → ℝ}

theorem Expansion.up (h : Expansion d M f) (hd : d ≤ l) (hm : M ≤ N) :
    Expansion l N f := by
  obtain ⟨I,u,a,e,ha,he,hf⟩ := h
  exact ⟨I,u,a,e,ha.trans hm,fun i j => (he i j).trans hd,hf⟩

theorem Expansion.nat (n d a : ℕ) :
    Expansion (n:=n) d a (fun _ => (a:ℝ)) := by
  refine ⟨Unit,inferInstance,fun _ => (a:ℤ),fun _ => 0,by simp,
    fun _ _ => Nat.zero_le _,?_⟩
  simp [mon]

theorem Expansion.variable (i : Fin n) : Expansion 1 1 (fun x => x i) := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ j => if j = i then 1 else 0,by simp,
    fun _ j => by dsimp; split <;> omega,?_⟩
  intro x
  simp [mon,apply_ite]

theorem Expansion.add (h : Expansion d M f) (k : Expansion d N g) :
    Expansion d (M+N) (fun x => f x + g x) := by
  obtain ⟨I,u,a,e,h1,h2,h3⟩ := h
  obtain ⟨J,v,b,t,k1,k2,k3⟩ := k
  refine ⟨I ⊕ J,inferInstance,Sum.elim a b,Sum.elim e t,?_,?_,?_⟩
  · rw [Fintype.sum_sum_type]
    exact Nat.add_le_add h1 k1
  · rintro (i|j)
    · exact h2 i
    · exact k2 j
  · intro x
    simp [Fintype.sum_sum_type,h3,k3]

theorem Expansion.neg (h : Expansion d M f) : Expansion d M (fun x => -f x) := by
  obtain ⟨I,u,a,e,h1,h2,h3⟩ := h
  exact ⟨I,u,-a,e,by simpa,h2,by intro x; simp [h3,neg_mul,sum_neg_distrib]⟩

theorem Expansion.mul (h : Expansion d M f) (k : Expansion l N g) :
    Expansion (d+l) (M*N) (fun x => f x * g x) := by
  obtain ⟨I,u,a,e,h1,h2,h3⟩ := h
  obtain ⟨J,v,b,t,k1,k2,k3⟩ := k
  refine ⟨I × J,inferInstance,fun p => a p.1*b p.2,fun p => e p.1+t p.2,?_,?_,?_⟩
  · simpa only [Fintype.sum_prod_type,sum_mul_sum,Int.natAbs_mul] using Nat.mul_le_mul h1 k1
  · exact fun p j => Nat.add_le_add (h2 p.1 j) (k2 p.2 j)
  · intro x
    simp only [Fintype.sum_prod_type,h3,k3,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Int.cast_mul,mon,Pi.add_apply,pow_add,prod_mul_distrib]
    ring

theorem Expansion.sum {I : Type*} (s : Finset I) {f : (Fin n → ℝ) → I → ℝ}
    (h : ∀ i, Expansion d M (fun x => f x i)) :
    Expansion d (s.card*M) (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Expansion.nat n d 0
  | @insert i s hi ih =>
    simp only [card_insert_of_not_mem hi,Nat.succ_mul,sum_insert hi]
    rw [Nat.add_comm]
    exact (h i).add ih

theorem Expansion.prod {I : Type*} (s : Finset I) {f : (Fin n → ℝ) → I → ℝ}
    (h : ∀ i, Expansion d M (fun x => f x i)) :
    Expansion (d*s.card) (M^s.card) (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Expansion.nat n 0 1
  | @insert i s hi ih =>
    simp only [card_insert_of_not_mem hi,pow_succ,prod_insert hi,Nat.mul_succ]
    rw [Nat.mul_comm (M^s.card), Nat.add_comm (d*s.card)]
    exact (h i).mul ih

def Bounded (d b : ℕ) (f : (Fin n → ℝ) → ℝ) := Expansion d (2^b) f

theorem Bounded.up (h : Bounded d b f) (hd : d ≤ l) (hb : b ≤ c) : Bounded l c f :=
  Expansion.up h hd (Nat.pow_le_pow_right (by decide) hb)

theorem Bounded.nat (h : M ≤ 2^b) : Bounded (n:=n) d b (fun _ => (M:ℝ)) :=
  (Expansion.nat n d M).up le_rfl h

theorem Bounded.zero (d b : ℕ) : Bounded (n:=n) d b (fun _ => 0) := by
  simpa using Bounded.nat (n:=n) (d:=d) (Nat.zero_le (2^b))

theorem Bounded.one (d b : ℕ) : Bounded (n:=n) d b (fun _ => 1) := by
  simpa using Bounded.nat (n:=n) (d:=d) (show 1 ≤ 2^b from Nat.one_le_two_pow)

theorem Bounded.neg (h : Bounded d b f) : Bounded d b (fun x => -f x) := Expansion.neg h

theorem Bounded.sub (h : Bounded d b f) (k : Bounded d b g) :
    Bounded d (b+1) (fun x => f x - g x) := by
  unfold Bounded
  rw [pow_succ,mul_two]
  exact Expansion.add h k.neg

theorem Bounded.mul (h : Bounded d b f) (k : Bounded l c g) :
    Bounded (d+l) (b+c) (fun x => f x * g x) := by
  unfold Bounded
  rw [pow_add]
  exact Expansion.mul h k

theorem Bounded.signed (h : Bounded d b f) (u : ℤˣ) :
    Bounded d b (fun x => ((u:ℤ):ℝ) * f x) := by
  rcases Int.units_eq_one_or u with rfl|rfl
  · simpa
  · simpa using h.neg

variable {I : Type*} [Fintype I]

theorem Bounded.total {f : (Fin n → ℝ) → I → ℝ}
    (h : ∀ i, Bounded d b (fun x => f x i)) :
    Bounded d (width (Fintype.card I)+b) (fun x => ∑ i, f x i) := by
  unfold Bounded
  rw [pow_add]
  apply (Expansion.sum (M:=2^b) _ h).up le_rfl
  rw [card_univ]
  exact Nat.mul_le_mul_right _ (lt_width _).le

theorem Bounded.det [DecidableEq I] {A : (Fin n → ℝ) → Matrix I I ℝ}
    (h : ∀ i j, Bounded d b (fun x => A x i j)) :
    Bounded (d * Fintype.card I) (Patience.detBits (Fintype.card I) b)
      (fun x => (A x).det) := by
  let r := Fintype.card I
  have hm (σ : Equiv.Perm I) : Bounded (d*r) (b*r)
      (fun x => ((Equiv.Perm.sign σ:ℤ):ℝ) * ∏ i, A x (σ i) i) := by
    apply Bounded.signed
    unfold Bounded
    rw [pow_mul,show r = (univ : Finset I).card from card_univ.symm]
    exact Expansion.prod _ (fun i => h (σ i) i)
  simp only [Matrix.det_apply']
  unfold Bounded Patience.detBits
  rw [pow_add,pow_mul]
  apply (Expansion.sum (M:=2^(b*r)) _ hm).up le_rfl
  rw [card_univ,Fintype.card_perm]
  exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow r).trans
    (Nat.pow_le_pow_left (lt_width r).le _))

theorem combined (h : Expansion d M f) :
    ∃ (S : Finset (Fin n → ℕ)) (c : (Fin n → ℕ) → ℤ), (∑ j ∈ S, (c j).natAbs) ≤ M ∧
      (∀ j ∈ S, c j ≠ 0) ∧ (∀ e ∈ S, ∀ i, e i ≤ d) ∧ ∀ x, f x = ∑ j ∈ S, (c j:ℝ)*mon x j := by
  obtain ⟨I,u,a,e,ha,hd,hf⟩ := h
  let T := univ.image e
  let c := fun j => ∑ i ∈ univ.filter (fun i => e i = j), a i
  have ht (i : I) (_ : i ∈ univ) : e i ∈ T := mem_image_of_mem e (mem_univ _)
  have hc : (∑ j ∈ T, (c j).natAbs) ≤ M := by
    apply le_trans _ ha
    rw [← sum_fiberwise_of_maps_to ht (fun i => (a i).natAbs)]
    apply sum_le_sum
    intro j _
    rw [← Nat.cast_le (α:=ℤ),Nat.cast_sum,Int.natCast_natAbs]
    simp only [Int.natCast_natAbs,c]
    exact abs_sum_le_sum_abs _ _
  refine ⟨T.filter (fun j => c j ≠ 0),c,
    (sum_le_sum_of_subset (filter_subset _ _)).trans hc,fun _ hh => (mem_filter.mp hh).2,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp hj).1
    exact hd i
  intro x
  rw [hf,← sum_fiberwise_of_maps_to ht (fun i => (a i:ℝ)*mon x (e i)),sum_filter]
  apply sum_congr rfl
  intro j _
  have he : (∑ i ∈ univ.filter (fun i => e i = j), (a i:ℝ)*mon x (e i)) = (c j:ℝ)*mon x j := by
    unfold c
    rw [Int.cast_sum,sum_mul]
    exact sum_congr rfl (fun i hi => by rw [(mem_filter.mp hi).2])
  rw [he]
  split
  · rfl
  · simp_all only [not_not,Int.cast_zero,zero_mul]

theorem leading {S : Finset (Fin n → ℕ)} {c : (Fin n → ℕ) → ℤ} (hc : (∑ j ∈ S, (c j).natAbs) ≤ M)
    {k : Fin n → ℕ} (hk : k ∈ S) (hm : ∀ j ∈ S, toLex k ≤ toLex j) (hn : c k ≠ 0)
    (hd : ∀ i, k i ≤ m) (hx : Region m T 0 x) (hs : (M:ℝ)*bits T < 1) :
    0 < ∑ j ∈ S, (c j:ℝ)*mon x j ↔ 0 < c k := by
  let U := S.erase k
  have pos (e : Fin n → ℕ) : 0 < mon x e :=
    prod_pos (fun i _ => pow_pos (hx i (Nat.zero_le _)).1.1 _)
  have h1 : |∑ j ∈ U, (c j:ℝ)*mon x j| ≤ (M:ℝ)*(bits T * mon x k) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have he : (∑ j ∈ U, |(c j:ℝ)|) ≤ (M:ℝ) := by
      have hl := (sum_le_sum_of_subset (erase_subset k S)).trans hc
      rw [← Nat.cast_le (α:=ℝ),Nat.cast_sum] at hl
      simpa only [Int.cast_natAbs,Int.cast_abs,U] using hl
    apply le_trans _ (mul_le_mul_of_nonneg_right he (mul_pos (bits_pos T) (pos k)).le)
    rw [sum_mul]
    apply sum_le_sum
    intro j hj
    obtain ⟨ha,hb⟩ := mem_erase.mp hj
    have hj' := hm _ hb
    rw [abs_mul,abs_of_pos (pos j)]
    exact mul_le_mul_of_nonneg_left (mon_ratio hx hd (lt_of_le_of_ne hj' (fun e => ha (congrArg ofLex e.symm))))
      (abs_nonneg _)
  have hp : 0 < mon x k := pos k
  have h2 : |∑ j ∈ U, (c j:ℝ)*mon x j| < mon x k := by
    apply h1.trans_lt
    rw [← mul_assoc, mul_comm]
    exact mul_lt_of_lt_one_right hp hs
  rw [← sum_erase_add _ _ hk]
  obtain ⟨lo,hi⟩ := abs_lt.mp h2
  constructor
  · intro h
    by_contra! he
    have hneg : (c k:ℝ) ≤ -1 := by exact_mod_cast (show c k ≤ -1 by omega)
    linarith only [hi,h,mul_le_mul_of_nonneg_right hneg hp.le]
  · intro h
    have hpos : 1 ≤ (c k:ℝ) := by exact_mod_cast (show 1 ≤ c k by omega)
    linarith only [lo,mul_le_mul_of_nonneg_right hpos hp.le]

theorem Bounded.same (h : Bounded d b f) (hd : d ≤ m) (hb : b+1 ≤ T)
    (hx : Region m T 0 x) (hy : Region m T 0 y) : 0 < f x ↔ 0 < f y := by
  obtain ⟨S,c,hc,hn,he,hf⟩ := combined h
  rw [hf,hf]
  by_cases hs : S.Nonempty
  · obtain ⟨k,hk,hm⟩ := S.exists_min_image toLex hs
    have small := (Patience.small_of_bits (bits_pos T) (bits_mono hb)).2.2
    have hk' : ∀ i, k i ≤ m := fun i => (he k hk i).trans hd
    exact (leading hc hk hm (hn k hk) hk' hx small).trans
      (leading hc hk hm (hn k hk) hk' hy small).symm
  · simp [not_nonempty_iff_eq_empty.mp hs]

theorem Bounded.nonneg (h : Bounded d b f) (hd : d ≤ m) (hb : b+1 ≤ T)
    (hx : Region m T 0 x) (hy : Region m T 0 y) : 0 ≤ f x ↔ 0 ≤ f y := by
  simpa only [neg_pos,not_lt] using not_congr (h.neg.same hd hb hx hy)

theorem Bounded.nonzero (h : Bounded d b f) (hd : d ≤ m) (hb : b+1 ≤ T)
    (hx : Region m T 0 x) (hy : Region m T 0 y) (he : f x ≠ 0) : f y ≠ 0 := by
  intro h0
  have hh := (h.nonneg hd hb hx hy).mpr (le_of_eq h0.symm)
  have hl := not_lt.mp fun a => (not_lt.mpr h0.le) ((h.same hd hb hx hy).mp a)
  exact he (le_antisymm hl hh)

end PriceGames.Priority
