import PriceGames.BitCost.Linear

/-! Bounds on intermediate lengths and work for arithmetic, LPs and the price search. -/

/- RescaleBits -/
section
namespace PriceGames.Rescale
open Finset
variable {V C : Type*} [Fintype V] {u a : V → ℤ} {R B : ℤ}

theorem inner_bits (ha : ∀ i, |a i| ≤ B) (hu : ∀ i, |u i| ≤ R) :
    |inner a u| ≤ (Fintype.card V:ℤ)*(B*R) := by
  have h : ∑ _i : V, B*R = (Fintype.card V:ℤ)*(B*R) := by simp
  rw [← h]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [abs_mul]; exact mul_le_mul (ha i) (hu i) (abs_nonneg _) ((abs_nonneg _).trans (ha i))

theorem transform_bits (ha : ∀ i, |a i| ≤ B) (hu : ∀ i, |u i| ≤ R) (i : V) :
    |transform u a i| ≤ (3*(Fintype.card V:ℤ)*R^2)*B := by
  let n := (Fintype.card V:ℤ)
  have hR := (abs_nonneg _).trans (hu i)
  have hB := (abs_nonneg _).trans (ha i)
  have h1 : |2 * inner u u * a i| ≤ 2*(n*(R*R))*B := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)]
    have h := mul_le_mul_of_nonneg_left (inner_bits hu hu) (show (0:ℤ) ≤ 2 by norm_num)
    exact mul_le_mul h (ha i) (abs_nonneg _) (by positivity)
  have h2 : |inner a u * u i| ≤ n*(B*R)*R := by
    rw [abs_mul]
    exact mul_le_mul (inner_bits ha hu) (hu i) (abs_nonneg _) (by positivity)
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  unfold n
  ring

def increment (m n : ℕ) := width (3*n*(radius m n)^2)

variable [Fintype C] [LinearOrder C] [Nonempty C] [DecidableEq V] {A : Rows C V} {b : ℕ}

omit [DecidableEq V] in
theorem adjusted (ha : Wide A b) (c : C → ℕ) :
    Wide (adjust A (direction A c)) (increment (Fintype.card C) (Fintype.card V)+b) := by
  rw [adjust_eq]
  intro j i
  apply (transform_bits (ha j) (direction_bound A c) i).trans
  rw [pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold increment rounds
  exact_mod_cast (lt_width (3 * Fintype.card V *
    radius (Fintype.card C) (Fintype.card V)^2)).le

def state (A : Rows C V) : ℕ → Rows C V
  | 0 => A
  | k+1 =>
    let T := state A k
    adjust T (direction T (counts T))

theorem state_bits (ha : Wide A b) (k : ℕ) : Wide (state A k)
    (b + k * increment (Fintype.card C) (Fintype.card V)) := by
  induction k with
  | zero => simpa [state] using ha
  | succ k ih =>
    rw [state,Nat.succ_mul,← Nat.add_assoc,Nat.add_comm _ (increment _ _)]
    exact adjusted ih _

end PriceGames.Rescale
end

/- Inspections -/
section
namespace PriceGames.Rescale
open Finset
variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [LinearOrder C]
    [Nonempty C] {A : Rows C V} {b t k j : ℕ}

theorem shifted (A : Rows C V) (k : ℕ) :
    state A (k+1) = state (adjust A (direction A (counts A))) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,ih]; rfl

def hit (A : Rows C V) := ¬(bad (rounds C V) A (counts A)).Nonempty

theorem passes_iff (t : ℕ) (A : Rows C V) :
    passes t A = true ↔ ∃ k < t, hit (state A k) := by
  induction t generalizing A with
  | zero => simp [passes,storedPass]
  | succ t ih =>
    rw [passes_step]
    split
    · rename_i h
      rw [ih]
      constructor
      · rintro ⟨k,hk,he⟩; exact ⟨k+1,by omega,by rw [shifted]; exact he⟩
      · rintro ⟨_|k,hk,he⟩
        · exact (he h).elim
        · rw [shifted] at he
          exact ⟨k,by omega,he⟩
    · rename_i h
      exact iff_of_true rfl ⟨0,by omega,h⟩

def span (n c b t : ℕ) := b + (t+1)*increment c n

omit [LinearOrder C] [Nonempty C] in
theorem weight_bound {R : ℕ} {c : C → ℕ} (h : total c ≤ R) (i : C) : c i ≤ R :=
  (single_le_sum (s:=univ) (f:=c) (fun _ _ => by omega) (mem_univ i)).trans h

omit [Nonempty C] in
theorem in_pass (h : Wide A b) (hj : j ≤ rounds C V) :
    let R := rounds C V
    let c := walk R A j
    let s := sumRows R A c
    (∀ i, c i ≤ R) ∧
    (∀ l, |s l| ≤ (R:ℤ)^2) ∧
    (∀ i, |inner (A i) s| ≤ (2:ℤ)^(increment (Fintype.card C) (Fintype.card V) + b)) := by
  let R := rounds C V
  let c := walk R A j
  have hc : total c ≤ R := (walk_bounds A hj).1.trans hj
  have hs (l) : |sumRows R A c l| ≤ (R:ℤ)^2 := by
    rw [sq]
    exact (sum_bound _ _ _ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc)
      (by positivity))
  refine ⟨weight_bound hc,hs,fun i => (inner_bits (h i) hs).trans ?_⟩
  rw [pow_add,mul_left_comm,mul_comm _ ((Fintype.card V:ℤ)*(R:ℤ)^2)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hu : (Fintype.card V:ℤ)*(R:ℤ)^2 ≤ 3*Fintype.card V*(R:ℤ)^2 :=
    mul_le_mul_of_nonneg_right (by linarith [Int.natCast_nonneg (Fintype.card V)]) (by positivity)
  apply hu.trans
  unfold increment
  exact_mod_cast (lt_width (3*Fintype.card V*R^2)).le

structure Controlled (A : Rows C V) (t E : ℕ) : Prop where
  coefficients : ∀ k ≤ t, Wide (state A k) E
  work : ∀ k ≤ t, ∀ j ≤ rounds C V,
    let R := rounds C V
    let T := state A k
    let c := walk R T j
    let s := sumRows R T c
    (∀ i, c i ≤ R) ∧
    (∀ l, |s l| ≤ (R:ℤ)^2) ∧
    (∀ i, |inner (T i) s| ≤ (2:ℤ)^E)

theorem controlled (h : Wide A b) (t : ℕ) :
    Controlled A t (span (Fintype.card V) (Fintype.card C) b t) := by
  have hb (k) (hk : k ≤ t) :
      increment (Fintype.card C) (Fintype.card V) +
       (b + k*increment (Fintype.card C) (Fintype.card V)) ≤
        span (Fintype.card V) (Fintype.card C) b t := by
    rw [span,Nat.succ_mul]
    have := Nat.mul_le_mul_right (increment (Fintype.card C) (Fintype.card V)) hk
    omega
  constructor
  · intro k hk i l
    exact (state_bits h k i l).trans (pow_le_pow_right₀ (by norm_num)
      ((Nat.le_add_left _ _).trans (hb k hk)))
  · intro k hk j hj
    obtain ⟨hc,hs,hi⟩ := in_pass (state_bits h k) hj
    exact ⟨hc,hs,fun i => (hi i).trans (pow_le_pow_right₀ (by norm_num) (hb k hk))⟩

end PriceGames.Rescale
end

/- LPPolynomial -/
section
namespace PriceGames.Cost
open Rescale
variable {X : Type*} {s n c d : X → ℕ}

def lpRows (n c d : ℕ) := budget n c (LP.amount n d)
def lpUpdates (n c d : ℕ) := lpRows n c d * radius (c+1) (n+1)
def lpBits (n c d : ℕ) :=
  let b := LP.amount n d
  span (n+1) (c+1) (allow n c b + b + 1) (lpRows n c d)

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [LinearOrder C]

local instance optOrder {T : Type*} [LinearOrder T] : LinearOrder (Option T) :=
  inferInstanceAs (LinearOrder (WithBot T))

theorem lp_control {A : Rows C V} {b : C → ℤ} {d : ℕ}
    (ha : Wide A (LP.amount (Fintype.card V) d))
    (hb : ∀ j, |b j| ≤ (2:ℤ)^LP.amount (Fintype.card V) d) :
    let n := Fintype.card V
    let c := Fintype.card C
    let m := LP.amount n d
    let L := Rescale.lift A b (allow n c m)
    (integer m A b = true ↔ ∃ k < lpRows n c d, hit (state L k)) ∧
    Controlled L (lpRows n c d) (lpBits n c d) := by
  refine ⟨passes_iff _ _,?_⟩
  have h := controlled (lift_wide ha hb
    (allow (Fintype.card V) (Fintype.card C) (LP.amount (Fintype.card V) d)))
      (lpRows (Fintype.card V) (Fintype.card C) d)
  rw [Fintype.card_option,Fintype.card_option] at h
  exact h

end PriceGames.Cost
end

/- RationalBits -/
section
namespace PriceGames.LP
open Patience (Fits)
variable {q : ℚ} {a : ℤ} {d k : ℕ}

theorem den_le (hd : 0 < d) (h : (q:ℝ) = (a:ℝ)/d) : q.den ≤ d := by
  have he : q = Rat.divInt a (d:ℤ) := by
    apply Rat.cast_injective (α:=ℝ)
    rw [Rat.divInt_eq_div,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,
      Int.cast_natCast,h]
  rw [he]
  apply Nat.le_of_dvd hd
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd a d)

theorem num_le (hd : 0 < d) (h : (q:ℝ) = (a:ℝ)/d) : q.num.natAbs ≤ a.natAbs := by
  have hq : (0:ℝ) < q.den := by exact_mod_cast Rat.den_pos _
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hb : (q.den:ℝ) ≤ d := by exact_mod_cast den_le hd h
  rw [Rat.cast_def,div_eq_div_iff hq.ne' hd'.ne'] at h
  have he := congrArg abs h
  rw [abs_mul,abs_mul,abs_of_pos hq,abs_of_pos hd'] at he
  have hh : |(q.num:ℝ)| ≤ |(a:ℝ)| := le_of_mul_le_mul_right
    (he.trans_le (mul_le_mul_of_nonneg_left hb (abs_nonneg _))) hd'
  rw [← Nat.cast_le (α:=ℝ),Int.cast_natAbs,Int.cast_natAbs]
  simpa

theorem field_le (hd : 0 < d) (h : (q:ℝ) = (a:ℝ)/d)
    (ha : |a| ≤ (2:ℤ)^k) (hb : Fits d k) : field q ≤ k+1 := by
  have hu : Fits a.natAbs k := by
    unfold Fits
    rw [← Nat.cast_le (α:=ℤ),Int.natCast_natAbs]
    simpa
  exact max_le
    (Fits.bound ((num_le hd h).trans hu)) (Fits.bound ((den_le hd h).trans hb))

theorem field_nat (hd : 0 < d) {u : ℕ} (h : (q:ℝ) = (u:ℝ)/d)
    (ha : Fits u k) (hb : Fits d k) : field q ≤ k+1 :=
  field_le (a:=(u:ℤ)) hd (by simpa) (by rw [abs_of_nonneg (by positivity)]; unfold Fits at ha; exact_mod_cast ha) hb

theorem field_int (h : |a| ≤ (2:ℤ)^k) : field (a:ℚ) ≤ k+1 :=
  field_le (show 0 < 1 by decide) (by simp) h (one_le_pow₀ (by decide))

theorem field_small (h : (q:ℝ) = (a:ℝ)) (ha : |a| ≤ (2:ℤ)^k) : field q ≤ k+1 :=
  field_le (show 0 < 1 by decide) (by simpa) ha (one_le_pow₀ (by decide))

end PriceGames.LP
end

/- Sizes -/
section
namespace PriceGames.LP
open Finset Patience
variable {V W : Type*} [Fintype V] {S T : System V} {k l d b : ℕ}

structure Size (S : System V) (k d : ℕ) : Prop where
  rows : S.card ≤ k
  bits : maxBits S ≤ d

theorem Size.mono (hs : Size S k d) (hk : k ≤ l) (hd : d ≤ b) :
    Size S l b := ⟨hs.rows.trans hk,hs.bits.trans hd⟩

theorem Size.union (hs : Size S k d) (ht : Size T l d) :
    Size (S ∪ T) (k+l) d := by
  refine ⟨(card_union_le _ _).trans (Nat.add_le_add hs.rows ht.rows),Finset.sup_le ?_⟩
  intro c h
  rcases mem_union.mp h with h|h
  · exact (le_sup (f:=rowBits) h).trans hs.bits
  · exact (le_sup (f:=rowBits) h).trans ht.bits

theorem Size.one {c : Clause V} (hc : rowBits c ≤ d) :
    Size {c} 1 d := ⟨le_of_eq (card_singleton _),by simpa [maxBits]⟩

theorem Size.group (s : Finset W) {f : W → System V} (hf : ∀ w, Size (f w) k d) :
    Size (s.biUnion f) (s.card*k) d := by
  constructor
  · apply (card_biUnion_le).trans
    simpa using (sum_le_card_nsmul s (fun w => (f w).card) k (fun w _ => (hf w).rows))
  · refine Finset.sup_le (fun c hc => ?_)
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hc
    exact (le_sup (f:=rowBits) hw).trans (hf w).bits

theorem Size.image (s : Finset W) {f : W → Clause V} (hf : ∀ w, rowBits (f w) ≤ d) :
    Size (LP.rows s f) s.card d := by
  refine ⟨card_image_le,Finset.sup_le ?_⟩
  intro c hc
  obtain ⟨w,_,rfl⟩ := mem_image.mp hc
  exact hf w

theorem row_le {a : V → ℚ} {q : ℚ} (ha : ∀ i, field (a i) ≤ d) (hq : field q ≤ d) :
    rowBits (a,q) ≤ d := by
  refine Finset.sup_le ?_
  intro j _
  cases j with
  | none => exact hq
  | some i => exact ha i

theorem simple {q : ℚ} (hq : q = 0 ∨ q = 1 ∨ q = -1) : field q ≤ 1 := by
  rcases hq with rfl|rfl|rfl
  · exact field_small (a:=0) (k:=0) (by norm_num) (by norm_num)
  · exact field_small (a:=1) (k:=0) (by norm_num) (by norm_num)
  · exact field_small (a:=-1) (k:=0) (by norm_num) (by norm_num)

section
variable [DecidableEq V]

omit [Fintype V] in
theorem basis_field (i j : V) : field (basis i j) ≤ 1 := by
  apply simple
  unfold basis; split <;> simp

theorem box_size (i : V) {u v : ℚ} (hd : 1 ≤ d) (hu : field (-u) ≤ d) (hv : field v ≤ d) :
    Size (bounds i u v) 2 d := by
  have H (j : V) : field ((-basis i) j) ≤ d := by
    apply le_trans _ hd
    apply simple
    simp only [Pi.neg_apply,basis]
    split <;> simp
  have h := (Size.one (row_le H hu)).union (Size.one (row_le (fun j => (basis_field i j).trans hd) hv))
  simpa [bounds] using h

end
end PriceGames.LP
end

/- LPSize -/
section
namespace PriceGames.Cost
open Rescale Patience

attribute [local gcongr] Count.width_mono

def lpSize (n c d : ℕ) := n+c+d+lpRows n c d+lpUpdates n c d+lpBits n c d

@[gcongr] theorem lpSize_mono {n n' c c' d d' : ℕ} (hn : n ≤ n') (hc : c ≤ c') (hd : d ≤ d') :
    lpSize n c d ≤ lpSize n' c' d' := by
  have ht : lpRows n c d ≤ lpRows n' c' d' := by
    simp only [lpRows,budget,iterations,frameBits,allow,tolerance,constraints,pointBits,
      squareBits,normalBits,detBits,LP.amount]
    gcongr
  have hb : lpBits n c d ≤ lpBits n' c' d' := by
    simp only [lpBits,span,increment,allow,tolerance,constraints,squareBits,
      normalBits,detBits,LP.amount,radius,Rescale.scale]
    gcongr
  simp only [lpSize,lpUpdates,radius,Rescale.scale]
  gcongr

variable {V : Type*} [Fintype V] {S : LP.System V} {n c d : ℕ}

def systemSize (S : LP.System V) := lpSize (Fintype.card V) S.card (LP.maxBits S)

theorem system_bound (hn : Fintype.card V ≤ n) (hs : LP.Size S c d) :
    systemSize S ≤ lpSize n c d := lpSize_mono hn hs.rows hs.bits

end PriceGames.Cost
end

/- Questions -/
section
namespace PriceGames.Scale

def visits (f : ℕ → Bool) : ℕ → ℕ → ℕ → List ℕ
  | 0,_,_ => []
  | n+1,l,u =>
    let m := (l+u)/2
    m :: if f m then visits f n m u else visits f n l m

theorem visits_size (f : ℕ → Bool) (n l u : ℕ) (hl : l ≤ u) :
    (visits f n l u).length = n ∧ ∀ j ∈ visits f n l u, l ≤ j ∧ j ≤ u := by
  induction n generalizing l u with
  | zero => simp [visits]
  | succ n ih =>
    simp only [visits,List.length_cons,List.mem_cons]
    split
    · obtain ⟨h,t⟩ := ih ((l+u)/2) u (by omega)
      refine ⟨by rw [h],fun j hj => ?_⟩
      rcases hj with hj|hj
      · omega
      · have := t j hj; omega
    · obtain ⟨h,t⟩ := ih l ((l+u)/2) (by omega)
      refine ⟨by rw [h],fun j hj => ?_⟩
      rcases hj with hj|hj
      · omega
      · have := t j hj; omega

end PriceGames.Scale

namespace PriceGames.LP
open Scale Radix
variable {X : Type*} [Fintype X] {S : System X} {a : X → ℚ} {B : ℕ}

def questions (test : Test X) (S : System X) (a : X → ℚ) (B : ℕ) :=
  let f := below B (fun t => test (restrict S a (-t)))
  (visits f (width (2*B+2)) 0 (2*B+2)).map fun (k : ℕ) => restrict S a (-((k:ℤ)-B-1))

theorem questions_length (test : Test X) :
    (questions test S a B).length = width (2*B+2) := by
  simp only [questions,List.length_map]
  exact (visits_size _ _ 0 (2*B+2) (Nat.zero_le _)).1

theorem minimize_bound (test : Test X) : |minimize test S a B| ≤ (B:ℤ)+1 := by
  unfold minimize search
  rw [abs_neg,abs_le]
  let f := below B (fun t => test (restrict S a (-t)))
  have hu := bisect_inside f (width (2*B+2)) (show 0 ≤ 2*B+2 by omega)
  have h0 : below B (fun t => test (restrict S a (-t))) 0 = true := by simp [below]
  have hu' : f (2*B+2) = false := by simp [f,below]
  have hv := (bisect_ok f (width (2*B+2)) 0 (2*B+2) (by omega)
    (by simpa only [Nat.sub_zero] using (lt_width (2*B+2)).le) h0 hu').1
  dsimp only [f] at hu hv
  omega

def Requested (test : Test X) (S : System X) (a : X → ℚ) (B : ℕ) (T : System X) :=
  T = restrict S a (minimize test S a B) ∨ T ∈ questions test S a B

theorem requested_range {T : System X} {test : Test X} (h : Requested test S a B T) :
    ∃ t : ℤ, |t| ≤ (B:ℤ)+1 ∧ T = restrict S a t := by
  rcases h with h|h
  · exact ⟨_,minimize_bound test,h⟩
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    have hu := (visits_size _ _ 0 (2*B+2) (Nat.zero_le _)).2 i hi
    exact ⟨_,by rw [abs_le]; omega,rfl⟩

theorem Size.request {T : System X} {test : Test X} {k d : ℕ}
    (hs : Size S k (d+1)) (ha : ∀ i, field (a i) ≤ d+1) (hb : Patience.Fits (B+1) d)
    (ht : Requested test S a B T) : Size T (k+1) (d+1) := by
  obtain ⟨t,h,rfl⟩ := requested_range ht
  apply hs.union
  apply Size.one
  apply row_le ha
  apply field_int
  exact h.trans (by unfold Patience.Fits at hb; exact_mod_cast hb)

end PriceGames.LP
end

/- PricesSize -/
section
namespace PriceGames.Optimize
open LP Finset Market Local
open Patience (Fits)
variable {I : Type*} [Fintype I] [DecidableEq I] {r d : ℕ}

def entries (n r : ℕ) := ((2*n+1)*(2*r+1))^3

omit [DecidableEq I] in
theorem key_count (I : Type*) [Fintype I] (r : ℕ) :
    Fintype.card (Exec.Key I r) = entries (Fintype.card I) r := by
  simp only [Exec.Key,Key,Bids.Choice,Tag,Fintype.card_fun,Fintype.card_option,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_bool,entries]

def priceBits (e r d : ℕ) := width e + (d+d*e) + width (6*r+2) + 3

theorem radius_fits (e r d : ℕ) : Fits (2*r+1) (priceBits e r d) :=
  (show 2*r+1 ≤ 6*r+2 by omega).trans ((Fits.direct (6*r+2)).trans
    (Nat.pow_le_pow_right (by decide) (by unfold priceBits; omega)))

theorem side_bound (e : Exec.Key I r) (o : Bids.Choice) :
    rowBits (side e o) ≤ priceBits (Fintype.card (Exec.Key I r)) r d + 1 := by
  unfold side
  apply row_le
  · intro j
    apply le_trans _ (Nat.succ_le_succ (Nat.zero_le _))
    apply simple
    cases plane e o <;> cases j <;> simp [axis,basis] <;> split <;> simp [*]
  · have hu := (e o).2.isLt.le.trans (radius_fits (Fintype.card (Exec.Key I r)) r d)
    exact field_small (a:=(e o).2.val) (by simp) (by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast hu)

def baseRows (n e : ℕ) := n*2 + e*3

theorem constraints_size (I : Type*) [Fintype I] [DecidableEq I] (r d : ℕ) :
    Size (constraints I r) (baseRows (Fintype.card I) (Fintype.card (Exec.Key I r)))
      (priceBits (Fintype.card (Exec.Key I r)) r d + 1) := by
  let e := Fintype.card (Exec.Key I r)
  let t := priceBits e r d
  have h : field (r:ℚ) ≤ t+1 := by
    have hr : r ≤ 2^t := (show r ≤ 2*r+1 by omega).trans (radius_fits e r d)
    exact field_small (a:=r) (by simp) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hr)
  have hl : Size (univ.biUnion fun i : I => bounds (X:=Space I r) (.inl i) (-(r:ℚ)) r)
      ((Fintype.card I)*2) (t+1) :=
    Size.group _ (fun _ => box_size _ (by omega) (by simpa) h)
  have hu := Size.group univ (fun j : Exec.Key I r =>
    Size.image univ (side_bound (d:=d) j))
  simpa only [card_univ,Bids.Choice,Fintype.card_option,Fintype.card_bool]
    using hl.union hu

theorem coordinate_bound (i : I) (j : Space I r) :
    field (coordinate r i j) ≤ priceBits (Fintype.card (Exec.Key I r)) r d + 1 := by
  have h : 1 ≤ priceBits (Fintype.card (Exec.Key I r)) r d := by unfold priceBits; omega
  simp only [coordinate,Pi.smul_apply,smul_eq_mul,basis]
  split
  · exact (field_small (a:=2) (k:=1) (by norm_num) (by norm_num)).trans (Nat.succ_le_succ h)
  · exact (simple (by simp)).trans (Nat.succ_le_succ (Nat.zero_le _))

variable {w : Exec.Key I r → ℚ}

omit [DecidableEq I] in
theorem objective_bound (hw : ∀ e, field (w e) ≤ d) (j : Space I r) :
    field (objective w j) ≤ priceBits (Fintype.card (Exec.Key I r)) r d + 1 := by
  cases j with
  | inl i => exact (simple (by simp [objective])).trans (Nat.succ_le_succ (Nat.zero_le _))
  | inr e =>
    apply field_small (a:=2*clear w e)
    · simp [objective,clear_eq,mul_assoc]
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<2)]
    apply (mul_le_mul_of_nonneg_left (clears hw e) (by decide : (0:ℤ) ≤ 2)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by unfold priceBits; omega)

omit [DecidableEq I] in
theorem load_fits (hw : ∀ e, field (w e) ≤ d) :
    Fits (load w (6*r)+1) (priceBits (Fintype.card (Exec.Key I r)) r d) := by
  let E := Fintype.card (Exec.Key I r)
  have hb (e) : (clear w e).natAbs ≤ 2^(d+d*E) := by
    rw [← Nat.cast_le (α:=ℤ),Int.natCast_natAbs]
    push_cast
    exact clears hw _
  have ht : Fits (load w (6*r)) (width E + (d+d*E) + width (6*r+2)) := by
    refine (sum_le_card_nsmul univ _ (2^(d+d*E)*(6*r))
      (fun e _ => Nat.mul_le_mul_right _ (hb e))).trans ?_
    rw [smul_eq_mul,← mul_assoc,card_univ]
    exact ((Fits.direct E).mul (show Fits (2^(d+d*E)) (d+d*E) from le_rfl)).mul
      ((Nat.le_add_right _ 2).trans (Fits.direct _))
  exact (ht.add (show Fits 1 0 from le_rfl)).trans
    (Nat.pow_le_pow_right (by decide) (by unfold priceBits; dsimp [E]; omega))

end PriceGames.Optimize
end

/- MarketTrace -/
section
namespace PriceGames.Optimize
open LP Finset
open Patience (Fits)
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
  {w : Exec.Key I r → ℚ} {f g : Test (Space I r)}

def ties (f : Test (Space I r)) : List I → System (Space I r) → List (System (Space I r))
  | [],_ => []
  | i::l,S =>
    let a := coordinate r i
    let t := minimize f S a (2*r)
    questions f S a (2*r) ++ ties f l (restrict S a t)

def probes (f : Test (Space I r)) (w : Exec.Key I r → ℚ) :=
  questions f (constraints I r) (objective w) (load w (6*r)) ++
    ties f (univ.sort (· ≤ ·)) (face f w)

theorem ties_length (f : Test (Space I r)) (l : List I) (S : System (Space I r)) :
    (ties f l S).length = l.length * width (2*(2*r)+2) := by
  induction l generalizing S with
  | nil => simp [ties]
  | cons i l ih =>
    simp only [ties,List.length_append,questions_length,ih,List.length_cons,Nat.succ_mul]
    omega

theorem probes_length (f : Test (Space I r)) (w : Exec.Key I r → ℚ) :
    (probes f w).length = width (2*load w (6*r)+2) + Fintype.card I * width (2*(2*r)+2) := by
  simp only [probes,List.length_append,questions_length,ties_length,length_sort,card_univ]

theorem ties_size {l : List I} {S T : System (Space I r)} {k d : ℕ}
    (hs : Size S k (priceBits (Fintype.card (Exec.Key I r)) r d+1))
    (ht : T ∈ ties f l S) :
    Size T (k+l.length) (priceBits (Fintype.card (Exec.Key I r)) r d+1) := by
  induction l generalizing k S with
  | nil => simp [ties] at ht
  | cons i l ih =>
    rw [ties] at ht
    rcases List.mem_append.mp ht with h|h
    · exact (hs.request (coordinate_bound i) (radius_fits _ _ _) (test:=f) (Or.inr h)).mono (by simp) le_rfl
    · have h' := ih (hs.request (coordinate_bound i) (radius_fits _ _ _) (test:=f) (Or.inl rfl)) h
      exact h'.mono (by simp; omega) le_rfl

def marketRows (n e : ℕ) := baseRows n e + 1 + n
def searchCount (n e r d : ℕ) := (n+1) * (priceBits e r d+2)

theorem count_queries {d : ℕ} (hw : ∀ e, field (w e) ≤ d) :
    (probes f w).length ≤
      searchCount (Fintype.card I) (Fintype.card (Exec.Key I r)) r d := by
  have step {a b : ℕ} (h : Fits (a+1) b) : width (2*a+2) ≤ b+2 := by
    have hx := h.mul (show Fits 2 1 from le_rfl)
    rw [show (a+1)*2 = 2*a+2 by omega] at hx
    exact hx.bound
  rw [probes_length,searchCount,Nat.succ_mul (Fintype.card I),add_comm _ (Fintype.card I * _)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (step (radius_fits _ _ _))) (step (load_fits hw))

theorem probes_size {T : System (Space I r)} {d : ℕ}
    (hw : ∀ e, field (w e) ≤ d) (ht : T ∈ probes f w) :
    Size T (marketRows (Fintype.card I) (Fintype.card (Exec.Key I r)))
      (priceBits (Fintype.card (Exec.Key I r)) r d+1) := by
  have hc := constraints_size I r d
  rcases List.mem_append.mp ht with h|h
  · exact (hc.request (objective_bound hw) (load_fits hw) (test:=f) (Or.inr h)).mono
      (Nat.le_add_right _ _) le_rfl
  · have hs := hc.request (objective_bound hw) (load_fits hw) (test:=f)
      (T:=face f w) (Or.inl rfl)
    simpa only [length_sort,card_univ] using ties_size hs h

end PriceGames.Optimize
end

/- MarketCost -/
section
namespace PriceGames.Cost
open Optimize
attribute [local gcongr] Count.width_mono

def marketLoad (n r d : ℕ) :=
  let e := entries n r
  let b := priceBits e r d
  e + searchCount n e r d + lpSize (n+e) (marketRows n e) (b+1)

variable {I : Type*} [Fintype I] [LinearOrder I] {r d : ℕ} {w : Exec.Key I r → ℚ}

theorem market_report (f : LP.Test (Space I r)) (hw : ∀ e, LP.field (w e) ≤ d) :
    let z := marketLoad (Fintype.card I) r d
    Fintype.card (Exec.Key I r) ≤ z ∧ (probes f w).length ≤ z ∧
      ∀ S ∈ probes f w, systemSize S ≤ z := by
  let n := Fintype.card I
  let e := Fintype.card (Exec.Key I r)
  have he := key_count I r
  have he' : Fintype.card (Space I r) ≤ n+e := le_of_eq (Fintype.card_sum)
  have ht := count_queries (f:=f) hw
  simp only [marketLoad,← he]
  refine ⟨by omega,by omega,fun S hs => ?_⟩
  exact (system_bound he' (probes_size hw hs)).trans (Nat.le_add_left _ _)

end PriceGames.Cost
end

/- BalanceSize -/
section
namespace PriceGames.Exec
open Ledger Learn Finset
open Patience (Fits)
variable {I : Type*} [Fintype I] {m K D B j t : ℕ}
  {w : Wallet (Pool I m K D)} {H : History I} {p : Vec I}

def purseBits (n m K D t : ℕ) := Program.expertBits n m K D + 22*t + 1
end PriceGames.Exec
end

/- ScalesUsed -/
section
namespace PriceGames.Exec
open Scale
variable {I : Type*} [Fintype I] [DecidableEq I]
  {B J k j bits fuel : ℕ} {p : Vec I} {ask : Ask I} {U : (I → ℝ) → ℕ → I → ℝ}

def scalesUsed (ask : Ask I) (B bits : ℕ) : ℕ → Vec I → ℕ → List (Vec I × ℕ)
  | 0,_,_ => []
  | f+1,p,k =>
    let test := check B k (ask p)
    (p,0) :: if test 0 then
      let j := bisect test bits 0 k
      let y := advance p B j (readAt 0 (ask p j))
      (visits test bits 0 k).map (Prod.mk p) ++ (p,j) ::
        if j-pad B = 0 then [] else scalesUsed ask B bits f y (j-pad B)
    else []

theorem scales_length (ask : Ask I) (B bits f : ℕ) (p : Vec I) (k : ℕ) :
    (scalesUsed ask B bits f p k).length ≤ f*(bits+2) := by
  induction f generalizing p k with
  | zero => simp [scalesUsed]
  | succ f ih =>
    rw [scalesUsed,Nat.succ_mul]
    let t := check B k (ask p)
    have h := (visits_size (check B k (ask p)) bits 0 k (Nat.zero_le _)).1
    change ((_ :: if t 0 then _ else _):List (Vec I × ℕ)).length ≤ _
    split
    · simp only [List.length_cons,List.length_append,List.length_map,h]
      split
      · rw [List.length_nil]; omega
      · have := ih (advance p B (bisect t bits 0 k)
          (readAt 0 (ask p (bisect t bits 0 k)))) (bisect t bits 0 k-pad B)
        dsimp only [t] at this
        omega
    · simp; omega

theorem scales_safe {spent limit : ℕ}
    (eq : ∀ z : Vec I, (∀ i, Sparse J (limit * widthStep B) (view z i)) →
      ∀ j ≤ J, MatchesAt B ask U z j)
    (hk : k ≤ J) (hg : ∀ i, Grid (rad k) (view p i))
    (hs : ∀ i, Sparse J (spent * widthStep B) (view p i))
    (hc : spent + fuel = limit) (bits : ℕ) :
    ∀ x ∈ scalesUsed ask B bits fuel p k,
      x.2 ≤ J ∧ ∀ i, Sparse J (limit * widthStep B) (view x.1 i) := by
  induction fuel generalizing p k spent with
  | zero => simp [scalesUsed]
  | succ f ih =>
    intro x hx
    rw [scalesUsed] at hx
    have hp (i) := (hs i).extend (Nat.mul_le_mul_right (widthStep B) (show spent ≤ limit by omega))
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨Nat.zero_le _,hp⟩
    split at hx
    · let t := check B k (ask p)
      let j := bisect t bits 0 k
      have hj : j ≤ k := bisect_inside _ _ (Nat.zero_le k)
      rcases List.mem_append.mp hx with hx|hx
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hx
        exact ⟨((visits_size t bits 0 k (Nat.zero_le _)).2 l hl).2.trans hk,hp⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨hj.trans hk,hp⟩
      split at hx
      · contradiction
      · let y := advance p B j (readAt 0 (ask p j))
        have hm := eq p hp j (hj.trans hk)
        have he : view y = fun i => nearest (rad (j-pad B)) (lift B U (view p) j i) :=
          advance_eq (fun i => grid_mono (hg i) (by omega)) (fun i => (hm i).1)
        refine ih (p:=y) (k:=j-pad B) (spent:=spent+1) (by omega) ?_ ?_ (by omega) x hx
        · rw [he]
          exact fun i => (nearest_spec (rad_pos _) _).1
        · intro i
          have h := (hs i).add (increment (hg i) (within hm i) hj hk B)
          rw [Nat.succ_mul,he]
          simpa using h
    · contradiction

end PriceGames.Exec
end

/- Nodes -/
section
namespace PriceGames

namespace Exec
variable {I : Type*} {D n m K N c : ℕ}
    {T : ℕ → ℕ} {solve : Solver I} {sh : Bool} {lab : Lab I}

variable [Fintype I] [LinearOrder I]

omit [LinearOrder I] in
theorem represents (lab : Lab I) (m K D : ℕ) : ∃ L, Reflects m K D lab L := by
  have h : Function.Injective (view (I:=I)) := by
    intro a b he
    exact funext (fun i => Num.eq_of_val (congrFun he i))
  exact ⟨fun x => lab (Function.invFun view x),fun z _ =>
    congrArg lab (Function.leftInverse_invFun h z).symm⟩

end Exec
end PriceGames
end

/- PriceCost -/
section
namespace PriceGames.Cost
open Scale Ledger Layout Exec Program
attribute [local gcongr] Count.width_mono

def scales (n m B : ℕ) := (n*B+1) * (width (m+pad B) + 2)
def shapes (n D : ℕ) := 2*(n^2*(D*n+1))
end PriceGames.Cost
end

/- GridReport -/
section
namespace PriceGames.Cost
open Scale Ledger Layout Exec Program
variable {I : Type*} [Fintype I] [LinearOrder I]
    {m K D t B Z : ℕ}

omit [LinearOrder I] in
theorem shape_count (I : Type*) [Fintype I] (D : ℕ) :
    Fintype.card (Shape I D) = shapes (Fintype.card I) D := by
  simp only [shapes,Shape,Fintype.card_prod,Fintype.card_fun,Fintype.card_option,
    Fintype.card_bool,Fintype.card_fin]

end PriceGames.Cost
end

/- ColumnSize -/
section
namespace PriceGames.Exec
open LP Sign Finset
open Patience (Fits)
variable {A B : Type*} [Fintype A] [Fintype B] {Q : ℕ}

variable [DecidableEq A]

variable [Nonempty B]

omit [Fintype A] [DecidableEq A] in
theorem ceilings (Q : ℕ) (x : Vec B) (j : B) :
    |Num.ceiling Q (x j) (rowMax x)| ≤ (Q:ℤ) ∧
    |Num.ceiling Q (mag (x j)) (rowMax x)| ≤ (Q:ℤ) := by
  have h := le_topVal (fun i => |(x i).val|) j
  rw [← rowMax_eq] at h
  have hp := (abs_nonneg _).trans h
  have b : |(x j).val/(rowMax x).val| ≤ 1 := by
    rw [abs_div,abs_of_nonneg hp]; exact div_le_one_of_le₀ h hp
  have u : |(mag (x j)).val/(rowMax x).val| ≤ 1 := by
    rw [mag_eq,abs_div,abs_abs,abs_of_nonneg hp]; exact div_le_one_of_le₀ h hp
  rw [Num.ceiling_ok _ hp b,Num.ceiling_ok _ hp u]
  exact ⟨up_bits b,up_bits u⟩

end PriceGames.Exec
end

/- Standard -/
section
noncomputable section
namespace PriceGames.Exec
open Finset
variable {I A B : Type*} [Fintype I]

def distribution (n : ℕ) (p : I → ℕ) (hn : 0 < n) (hp : ∑ i, p i = n) : Mix I where
  prob i := (p i:ℝ)/n
  pos i := by positivity
  mass := by
    have he : (∑ i, (p i:ℝ)) = n := by exact_mod_cast hp
    rw [show (∑ i, (p i:ℝ)/n) = (∑ i, (p i:ℝ)) / n by simp [div_eq_mul_inv,sum_mul],
      he,div_self (by positivity)]

structure Valid (g : Data I A B) : Prop where
  pos : 0 < g.den
  mass : ∀ i a b, ∑ j, g.jump i a b j = g.den
  unit : ∀ i a b, g.reward i a b ≤ g.den

variable {g : Data I A B}

def Valid.game (h : Valid g) : Game I A B where
  next i a b := distribution g.den (g.jump i a b) h.pos (h.mass i a b)
  reward i a b := (g.reward i a b:ℝ)/g.den
  range i a b := ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast h.unit i a b) (by positivity)⟩

theorem Valid.encoded (h : Valid g) : Encodes g h.game := by
  have hd : (g.den:ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  exact ⟨h.pos,fun _ _ _ _ => mul_div_cancel₀ _ hd,fun _ _ _ => mul_div_cancel₀ _ hd⟩
end PriceGames.Exec
end
end

/- DegreeBase -/
section
namespace PriceGames.Degree
open Patience

class Large (B : ℕ) : Prop where
  big : 2^24 ≤ B

def Lim (B d x : ℕ) := x ≤ B^d

variable {B x y d e : ℕ}

theorem Lim.smaller (h : Lim B d x) (a : y ≤ x) : Lim B d y := a.trans h

theorem Lim.mul (h : Lim B d x) (k : Lim B e y) : Lim B (d+e) (x*y) := by
  unfold Lim
  rw [pow_add]
  exact Nat.mul_le_mul h k

theorem Lim.pow (h : Lim B d x) (k : ℕ) : Lim B (d*k) (x^k) := by
  unfold Lim
  rw [pow_mul]
  exact Nat.pow_le_pow_left h k

variable [Large B]

theorem small (B : ℕ) [Large B] (x : ℕ) (h : x ≤ 2^24 := by decide) : Lim B 1 x := by
  simpa only [Lim,pow_one] using h.trans (Large.big (B:=B))

theorem positive (B : ℕ) [Large B] : 0 < B :=
  lt_of_lt_of_le (by decide) Large.big

theorem Lim.raise (h : Lim B d x) (a : d ≤ e) : Lim B e x :=
  le_trans h (Nat.pow_le_pow_right (positive B) a)

theorem Lim.plusTwo (h : Lim B d x) (k : Lim B e y) :
    Lim B (max d e + 1) (x+y+2) := by
  have hu : 1 ≤ B^max d e := Nat.one_le_pow _ _ (positive B)
  have hx : x ≤ B^max d e := h.raise (le_max_left _ _)
  have hy : y ≤ B^max d e := k.raise (le_max_right _ _)
  have hb : 4 ≤ B := le_trans (by decide) Large.big
  unfold Lim
  rw [pow_succ]
  exact le_trans (by omega) (Nat.mul_le_mul_left _ hb)

theorem Lim.add (h : Lim B d x) (k : Lim B e y) : Lim B (max d e + 1) (x+y) :=
  (h.plusTwo k).smaller (Nat.le_add_right _ _)

theorem Lim.log (h : Lim B d x) (a : d ≤ 65536 := by decide) : Lim B 2 (width x) := by
  have hb : 2^24 ≤ B := Large.big
  have hw : width B ≤ B+1 := Nat.succ_le_succ (Nat.log2_le_self B)
  have hk : width x ≤ width B * d + 1 :=
    (Count.width_mono h).trans (((Fits.direct B).power d).bound)
  unfold Lim
  rw [sq]
  have ha := Nat.mul_le_mul hw a
  exact le_trans (by omega) (Nat.mul_le_mul_left B (show 2^24 ≤ B from hb))

theorem Lim.badd (h : Lim B d (width x)) (k : Lim B e (width y)) :
    Lim B (max d e + 1) (width (x+y)) :=
  (h.plusTwo k).smaller (((Fits.direct x).add (Fits.direct y)).bound)

theorem Lim.bmul (h : Lim B d (width x)) (k : Lim B e (width y)) :
    Lim B (max d e + 1) (width (x*y)) :=
  (h.plusTwo k).smaller ((((Fits.direct x).mul (Fits.direct y)).bound).trans
    (Nat.add_le_add_left (by decide : 1 ≤ 2) _))

theorem Lim.bpow (h : Lim B d (width x)) (k : Lim B e y) :
    Lim B (max (d+e) 1 + 1) (width (x^y)) :=
  ((h.mul k).add (small B 1)).smaller (((Fits.direct x).power y).bound)

end PriceGames.Degree
end

/- Systems -/
section
namespace PriceGames.Cost
open Rescale LP
variable {V : Type*} [Fintype V] [DecidableEq V] {S : System V} {Z : ℕ}

local instance inspectOrder {T : Type*} [LinearOrder T] : LinearOrder (Option T) :=
  inferInstanceAs (LinearOrder (WithBot T))

def lifted (l : List (Clause V)) (d : ℕ) :=
  Rescale.lift (fun j i => vector (l.get j) i) (fun j => offset (l.get j))
    (allow (Fintype.card V) l.length (amount (Fintype.card V) d))

def Inspected (S : System V) (Z : ℕ) : Prop :=
  let n := Fintype.card V
  let c := S.card
  let d := maxBits S
  let t := lpRows n c d
  let B := lpBits n c d
  n ≤ Z ∧ c ≤ Z ∧ d ≤ Z ∧ t ≤ Z ∧ B ≤ Z ∧
  ∀ l : List (Clause V), (l : Multiset (Clause V)) = S.val →
    let A := lifted l d
    t * rounds (Option (Fin l.length)) (Option V) ≤ Z ∧
    (rescale S = true ↔ ∃ k < t, hit (state A k)) ∧ Controlled A t B

theorem inspect (hz : systemSize S ≤ Z) : Inspected S Z := by
  unfold systemSize lpSize at hz
  dsimp only [Inspected]
  refine ⟨by omega,by omega,by omega,by omega,by omega,fun l hl => ?_⟩
  have h1 : S.card = l.length := by rw [← Finset.card_val,← hl]; rfl
  have h2 : l.toFinset = S := by
    ext t
    rw [List.mem_toFinset,← Multiset.mem_coe,hl,Finset.mem_val]
  have h3 : rescale S = run l := by
    change decideRows S.val = _
    rw [← hl]
    rfl
  have hb (j : Fin l.length) : rowBits (l.get j) ≤ maxBits S :=
    Finset.le_sup (f:=rowBits) (h2 ▸ List.mem_toFinset.mpr (l.get_mem j))
  have he := lp_control (A:=fun j i => vector (l.get j) i) (b:=fun j => offset (l.get j))
    (d:=maxBits S) (fun j => (size (hb j)).1) (fun j => (size (hb j)).2)
  simp only [Fintype.card_fin] at he
  rw [h1,h3]
  constructor
  · rw [h1] at hz
    simp only [rounds,Fintype.card_option,Fintype.card_fin]
    unfold lpUpdates at hz
    omega
  · simp only [run,Exec.saved,h2,lifted]
    exact he

end PriceGames.Cost
end

/- Products -/
section
namespace PriceGames.Count
variable {Q C X : Type*} [Fintype Q] [DecidableEq Q]

abbrev ProductStep (Q : Type*) := Table Q × Table Q

def squares (A : Table Q) : ℕ → ℕ → List (ProductStep Q)
  | 0,_ => []
  | m+1,n =>
    let T := (power A m (n/2)).1
    let before := (T,T) :: squares A m (n/2)
    if n%2=0 then before else (A,compose T T) :: before

variable [Fintype X] (δ : Machine Q C X)

def products : Runs C → List (ProductStep Q)
  | [] => []
  | (n,c)::rs =>
    let T := save (edge δ c)
    ((power T (width n) n).1,(process δ rs).1) :: (squares T (width n) n ++ products rs)

end PriceGames.Count
end

/- Intermediate -/
section
namespace PriceGames.Count
open Finset
variable {L F : Type*} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
    {K H m : ℕ} {a : Score L F}

def TableBound {Q : Type*} [Fintype Q] (M : Table Q) (E : ℕ) :=
  M.card = (Fintype.card Q)^2 ∧ ∀ v ∈ M, v.2 ≤ 2^E

def ProductBound {Q : Type*} [Fintype Q] [DecidableEq Q] (p : ProductStep Q) (E : ℕ) :=
  TableBound p.1 E ∧ TableBound p.2 E ∧ TableBound (compose p.1 p.2) E ∧
    ∀ (i j : Q) (s : Finset Q), (∑ k ∈ s, read p.1 i k * read p.2 k j) ≤ 2^E

def BoundedRun (K H : ℕ) (a : Score L F) (rs : Runs (F → ℤ)) (Z : ℕ) :=
  let m := (expand rs).length
  let E := width m*K*Fintype.card L
  let M := reader K H a
  let q := Fintype.card (State L F K H)
  q^2 ≤ Z ∧ E+1 ≤ Z ∧ rs.length ≤ Z ∧ (products M rs).length ≤ Z ∧
    TableBound (process M rs).1 E ∧ ∀ p ∈ products M rs, ProductBound p E

end PriceGames.Count

namespace PriceGames.Cost
open Count Layout Exec
end PriceGames.Cost
end

/- Bill -/
section
namespace PriceGames.Cost

structure Job where
  units : ℕ
  checked : ℕ → Prop

abbrev Bill := Multiset Job

namespace Bill
variable {X : Type*} {Z k l u : ℕ} {b c : Bill}

def total (b : Bill) := (b.map Job.units).sum

def Valid (b : Bill) (Z k : ℕ) :=
  total b ≤ (Z+2)^k ∧ ∀ t ∈ b, t.checked Z

def visits (xs : List X) (f : X → Bill) : Bill := (xs : Multiset X).bind f

def each (X : Type*) [Fintype X] (f : X → Bill) : Bill := Finset.univ.val.bind f

def scan (n : ℕ) : Bill := {⟨1+n, fun Z => n ≤ Z⟩}

theorem valid_one {p : ℕ → Prop} (hu : u ≤ (Z+2)^k) (hp : p Z) :
    Valid {⟨u,p⟩} Z k :=
  ⟨by simpa [total],by intro t ht; rw [Multiset.mem_singleton.mp ht]; exact hp⟩

theorem valid_scan (hu : u ≤ Z) : Valid (scan u) Z 1 :=
  valid_one (by rw [pow_one]; omega) hu

theorem total_add (b c : Bill) : total (b+c) = total b + total c := by
  rw [total,Multiset.map_add,Multiset.sum_add]; rfl

theorem total_bind (s : Multiset X) (f : X → Bill) (U : ℕ)
    (hf : ∀ x ∈ s, total (f x) ≤ U) :
    total (s.bind f) ≤ s.card * U := by
  induction s using Multiset.induction_on with
  | empty => simp [total]
  | cons a s ih =>
    rw [Multiset.cons_bind,total_add,Multiset.card_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih fun x hx => hf x (Multiset.mem_cons_of_mem hx))
      (hf _ (Multiset.mem_cons_self _ _))

end Bill
end PriceGames.Cost
end

/- Invoices -/
section
namespace PriceGames.Cost
open Count
namespace Bill
variable {Z m K W P : ℕ}

def system {V : Type*} [Fintype V] [DecidableEq V] (S : LP.System V) : Bill :=
  let n := Fintype.card V
  let c := S.card
  let d := LP.maxBits S
  {⟨(n+1)*(c+1)*(lpRows n c d+lpUpdates n c d+1),Inspected S⟩}

theorem system_ok {V : Type*} [Fintype V] [DecidableEq V] {S : LP.System V}
    (hz : systemSize S ≤ Z) : Valid (system S) Z 3 := by
  refine valid_one ?_ (inspect hz)
  unfold systemSize lpSize at hz
  rw [pow_succ,sq]
  gcongr <;> omega

variable {L F : Type*} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F] {H : ℕ}

def tally (K H : ℕ) (a : Score L F) (rs : Runs (F → ℤ)) : Bill :=
  let q := Fintype.card (State L F K H)
  let p := (products (reader K H a) rs).length
  {⟨q^2 * (1 + 2^Fintype.card L * rs.length + q*p),BoundedRun K H a rs⟩}

def counter (K W P m : ℕ) (a : Score L F) (w : F → Radix.Word) : Bill :=
  tally K (W+P) a (Radix.prepare m W P w).runs

end Bill
end PriceGames.Cost
end

/- Dialogue -/
section
namespace PriceGames.Route
open Cost Exec
variable {α β γ I : Type}

inductive Request : Type → Type 1 where
  | scan (n : ℕ) : Request Unit
  | lp {V : Type} [Fintype V] [DecidableEq V] (S : LP.System V) : Request Bool
  | count {L F : Type} [Fintype L] [DecidableEq L] [Fintype F] [DecidableEq F]
      (K W P m : ℕ) (a : Count.Score L F) (w : F → Radix.Word) (s : F → Bool) : Request ℕ

def Request.answer : Request α → α
  | .scan _ => ()
  | @Request.lp _V _ _ S => LP.rescale S
  | @Request.count _L _F _ _ _ _ K W P m a w s => Radix.count m K W P a w s

def Request.cost : Request α → Bill
  | .scan n => Bill.scan n
  | @Request.lp _V _ _ S => Bill.system S
  | @Request.count _L _F _ _ _ _ K W P m a w _ => Bill.counter K W P m a w

/-- A finite adaptive procedure. All continuations have access to their
answer and can use that answer in subsequent queries. -/
inductive Plan : Type → Type 1 where
  | stop {α : Type} (x : α) : Plan α
  | step {α β : Type} (q : Request β) (next : β → Plan α) : Plan α
  | many {α I β : Type} [Fintype I] [DecidableEq I] [LinearOrder β] (d : β)
      (tasks : I → Plan β) (next : (I → β) → Plan α) : Plan α

namespace Plan

def chain (p : Plan α) (k : α → Plan β) : Plan β :=
  match p with
  | .stop a => k a
  | .step q next => .step q fun a => chain (next a) k
  | @Plan.many _ _I _β _ _ _ d tasks next => .many d tasks fun a => chain (next a) k

instance : Monad Plan where
  pure := Plan.stop
  bind := Plan.chain

def ask (q : Request α) : Plan α := .step q .stop

def table [Fintype I] [DecidableEq I] [LinearOrder β]
    (d : β) (tasks : I → Plan β) : Plan (I → β) :=
  .many d tasks .stop

/-- Run without recording any cost data. -/
def execute : {α : Type} → Plan α → α
  | _,.stop a => a
  | _,.step q next => execute (next q.answer)
  | _,@Plan.many _ _I _β _ _ _ d tasks next =>
    let t := save fun i => execute (tasks i)
    execute (next (readAt d t))

/-- Semantics with costs. The table rule uses one subexecution per
index. The continuation sees the same table as in execute. -/
inductive Runs : {α : Type} → Plan α → α → Bill → Prop where
  | stop {α : Type} (a : α) : Runs (.stop a) a 0
  | step {α β : Type} {x : α} {b : Bill} (q : Request β) {next : β → Plan α}
      (h : Runs (next q.answer) x b) : Runs (.step q next) x (q.cost + b)
  | many {α β I : Type} [Fintype I] [DecidableEq I] [LinearOrder β]
      {x : α} {b : Bill} (d : β) {tasks : I → Plan β}
      {next : (I → β) → Plan α} {v : I → β} {t : I → Bill}
      (hs : ∀ i, Runs (tasks i) (v i) (t i)) (h : Runs (next v) x b) :
      Runs (.many d tasks next) x (Bill.each I t + b)

variable {p : Plan α} {x : α} {y : β} {b c : Bill}

theorem Runs.value (h : Runs p x b) : execute p = x := by
  induction h with
  | stop => rfl
  | step _ _ ih => exact ih
  | many d _ _ it ih =>
    rw [execute,saved,funext it]
    exact ih

/-- The multiset of jobs on the branch taken. This description is for
analysis. Running the algorithm never requires collecting all the bills. -/
def spent : {α : Type} → Plan α → Bill
  | _,.stop _ => 0
  | _,.step q next => q.cost + spent (next q.answer)
  | _,@Plan.many _ I _β _ _ _ _ tasks next =>
    Bill.each I (fun i => spent (tasks i)) + spent (next fun i => execute (tasks i))

theorem Runs.bind {k : α → Plan β} (hp : Runs p x b) (hk : Runs (k x) y c) :
    Runs (p >>= k) y (b+c) := by
  change Runs (chain p k) y _
  induction hp with
  | stop => rw [zero_add]; exact hk
  | step q _ ih =>
    rw [chain,add_assoc]
    exact .step q (ih hk)
  | many d hs _ _ ih =>
    rw [chain,add_assoc]
    exact .many d hs (ih hk)

theorem ret (a : α) : Runs (pure a) a 0 := .stop a

theorem Runs.thenRet {k : α → β} (hp : Runs p x b) :
    Runs (p >>= fun z => pure (k z)) (k x) b := by
  have h : Runs (p >>= fun z => pure (k z)) (k x) (b+0) := hp.bind (ret _)
  simpa using h

theorem issue (q : Request α) : Runs (ask q) q.answer q.cost := by
  have h : Runs (ask q) q.answer (q.cost + 0) := .step q (.stop _)
  simpa using h

theorem batch [Fintype I] [DecidableEq I] [LinearOrder β]
    {tasks : I → Plan β} {v : I → β} {t : I → Bill} (d : β)
    (h : ∀ i, Runs (tasks i) (v i) (t i)) :
    Runs (table d tasks) v (Bill.each I t) := by
  have hh : Runs (table d tasks) v (Bill.each I t + 0) := .many d h (.stop _)
  simpa using hh

end Plan
end PriceGames.Route
end

/- CountCalls -/
section
namespace PriceGames.Route
open Cost

theorem request_one {α : Type} (q : Request α) :
    q.cost.card = 1 ∧ 1 ≤ Bill.total q.cost := by
  cases q with
  | scan n =>
    simp [Request.cost,Bill.scan,Bill.total]
  | lp S =>
    simp only [Request.cost,Bill.system,Bill.total,Multiset.card_singleton,
      Multiset.map_singleton,Multiset.sum_singleton]
    exact ⟨trivial,by change 0 < _; positivity⟩
  | @count L F _ _ _ _ K W P m a w s =>
    have : Nonempty (Count.State L F K (W+P)) := ⟨Count.start L F _ _⟩
    simp only [Request.cost,Bill.counter,Bill.tally,Bill.total,Multiset.card_singleton,
      Multiset.map_singleton,Multiset.sum_singleton]
    exact ⟨trivial,by change 0 < _; positivity⟩

namespace Plan

def calls : {α : Type} → Plan α → ℕ
  | _,.stop _ => 0
  | _,.step q next => 1 + calls (next q.answer)
  | _,@Plan.many _ _I _β _ _ _ _ tasks next =>
    (∑ i, calls (tasks i)) + calls (next fun i => execute (tasks i))

theorem card_each {I : Type} [Fintype I] (t : I → Bill) :
    (Bill.each I t).card = ∑ i, (t i).card := by
  rw [Bill.each,Multiset.card_bind]; rfl

theorem total_each {I : Type} [Fintype I] (t : I → Bill) :
    Bill.total (Bill.each I t) = ∑ i, Bill.total (t i) := by
  rw [Bill.each,Bill.total,Multiset.map_bind,Multiset.sum_bind]; rfl

theorem Runs.requests {α : Type} {p : Plan α} {x : α} {b : Bill} (h : Runs p x b) :
    calls p = b.card ∧ b.card ≤ Bill.total b := by
  induction h with
  | stop => exact ⟨rfl,le_rfl⟩
  | step q _ ih =>
    rw [calls,Multiset.card_add,Bill.total_add,(request_one q).1,ih.1]
    exact ⟨rfl, Nat.add_le_add (request_one q).2 ih.2⟩
  | many d hs _ it ih =>
    have hv := funext fun i => (hs i).value
    rw [calls,hv,Multiset.card_add,card_each,Bill.total_add,total_each,ih.1]
    refine ⟨?_,Nat.add_le_add (Finset.sum_le_sum fun i _ => (it i).2) ih.2⟩
    exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => (it i).1)

end Plan
end PriceGames.Route
end

/- SignedSize -/
section
namespace PriceGames.Exec.Signed
open LP Finset
open Sign.Threshold (grid threshold)
open Patience (Fits)
variable {A B : Type*} [Fintype A] [Fintype B] {Q : ℕ}

theorem integer_row {z : A → ℤ} {t : ℕ} (hz : ∀ i, |z i| ≤ (Q:ℤ)) (ht : t ≤ Q) :
    rowBits (demand 1 z t) ≤ width (Q+2)+1 := by
  have h : Q ≤ 2^width (Q+2) := (Nat.le_add_right _ _).trans (Fits.direct _)
  have hd : Fits 1 (width (Q+2)) := one_le_pow₀ (by decide)
  unfold demand
  apply row_le
  · intro i
    apply field_le (a:=-z i) (by decide : 0 < 1) _ _ hd
    · simp
    · rw [abs_neg]; exact (hz i).trans (by exact_mod_cast h)
  · apply field_le (a:=-(t:ℤ)) (by decide : 0 < 1) _ _ hd
    · simp
    · rw [abs_neg,abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast ht.trans h

variable [DecidableEq A] [Nonempty B]

def columnSystem (m K D : ℕ) (U : A → Vec B) (k : ℕ) (p : Vec B) (j : B) :=
  let Q := grid A B k
  let x := inflate m K D U p
  let y := readAt 0 (save (fun i => rowMax (x i)))
  system (fun i l => Num.ceiling Q (x i l) (y i)) j

theorem column_size (m K D : ℕ) (U : A → Vec B) (k : ℕ) (p : Vec B) (j : B) :
    Size (columnSystem m K D U k p j) (Fintype.card A*2 + Fintype.card B + 1)
      (width (Sign.denom A B k+2)+1) := by
  let Q := Sign.denom A B k
  have hg : grid A B k ≤ Q := by
    unfold Q Sign.denom grid
    apply Nat.mul_le_mul_right
    rw [mul_assoc 8, mul_comm 8]
    exact Nat.mul_le_mul_left _ (by decide)
  have ht : threshold A B ≤ Q := by
    apply le_trans _ hg
    unfold threshold grid
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8)))
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hz (i : A) (l : B) :=
    (ceilings (grid A B k) (inflate m K D U p i) l).1.trans (Int.ofNat_le.mpr hg)
  have h : 1 ≤ width (Q+2)+1 := by omega
  simp only [columnSystem,saved,system]
  exact ((Size.group univ (fun i => box_size i h ((simple (by simp)).trans h)
    ((simple (by simp)).trans h))).union (Size.image univ (fun l => by
      simpa only [Nat.cast_zero] using integer_row (fun i => hz i l) (Nat.zero_le Q)))).union
        (Size.one (integer_row (fun i => hz i j) ht))

end PriceGames.Exec.Signed
end
