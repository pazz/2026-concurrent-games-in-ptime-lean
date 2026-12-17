import PriceGames.Main.GapRounding.RoundedRises
import Mathlib.Data.Finset.Sort

/-!
The sorted coordinates are witnesses in the proof. The search receives
neither the knots nor the curve. The repeated values in the input share
the same knot, and hence the same prefix of the rounded rises.
-/
noncomputable section
namespace PriceGames.Rises
open Finset

structure Curve (N k : ℕ) (δ : ℝ) where
  prec : Precision N k δ
  q : ℕ
  count : q ≤ N
  x : ℕ → ℝ
  zero : x 0 = 0
  one : x q = 1
  sorted : ∀ i j, i < j → j ≤ q → x i < x j

namespace Curve
variable {N k H : ℕ} {δ g : ℝ} (C : Curve N k δ)

theorem exists_for {I : Type*} [Fintype I] (h : Precision N k δ)
    (hn : Fintype.card I + 1 ≤ N) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    ∃ C : Curve N k δ, ∀ i, ∃ j ≤ C.q, C.x j = w i := by
  classical
  let S := insert (0:ℝ) (insert 1 (univ.image w))
  have h0 : 0 ∈ S := mem_insert_self _ _
  have h1 : 1 ∈ S := mem_insert_of_mem (mem_insert_self _ _)
  have hu (r : S) : 0 ≤ r.val ∧ r.val ≤ 1 := by
    obtain ⟨r,hr⟩ := r
    rcases mem_insert.mp hr with rfl|hr
    · exact ⟨le_rfl,zero_le_one⟩
    rcases mem_insert.mp hr with rfl|hr
    · exact ⟨zero_le_one,le_rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hr
    exact hw i
  let q := S.card - 1
  have hq : S.card = q+1 := by
    have := card_pos.mpr (show S.Nonempty from ⟨0,h0⟩)
    unfold q
    omega
  have hc : q ≤ N := by
    have h2 : S.card ≤ Fintype.card I + 1 + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans
        (Nat.add_le_add_right card_image_le 1)) 1)
    omega
  let e := S.orderIsoOfFin hq
  let x (j : ℕ) := if hj : j ≤ q then (e ⟨j,by omega⟩).val else 1
  have eq (j : Fin (q+1)) : x j = (e j).val := by
    simp only [x, dif_pos (Nat.le_of_lt_succ j.isLt)]
  have hx0 : x 0 = 0 := by
    obtain ⟨i,hi⟩ := e.surjective ⟨0,h0⟩
    rw [show x 0 = _ from eq 0]
    refine le_antisymm ?_ (hu _).1
    exact (show (e 0).val ≤ (e i).val from e.monotone (Fin.zero_le i)).trans (by rw [hi])
  have hx1 : x q = 1 := by
    obtain ⟨i,hi⟩ := e.surjective ⟨1,h1⟩
    rw [show x q = _ from eq (Fin.last q)]
    refine le_antisymm (hu _).2 ?_
    exact le_trans (b := (e i).val) (by rw [hi]) (e.monotone (Fin.le_last i))
  have xs (i j : ℕ) (hij : i < j) (hj : j ≤ q) : x i < x j := by
    unfold x
    rw [dif_pos (by omega : i ≤ q), dif_pos hj]
    exact e.strictMono (show (⟨i,by omega⟩ : Fin (q+1)) < ⟨j,by omega⟩ from hij)
  refine ⟨⟨h,q,hc,x,hx0,hx1,xs⟩,fun i => ?_⟩
  have hi : w i ∈ S := mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)))
  obtain ⟨j,hj⟩ := e.surjective ⟨w i,hi⟩
  exact ⟨j,Nat.le_of_lt_succ j.isLt,(eq j).trans (by rw [hj])⟩

theorem ordered {i j : ℕ} (h : i ≤ j) (hj : j ≤ C.q) : C.x i ≤ C.x j := by
  rcases h.eq_or_lt with rfl | l
  · exact le_rfl
  exact (C.sorted _ _ l hj).le

def gap (j : ℕ) := C.x (j+1) - C.x j
def rise (j : ℕ) := truncate k (target N j δ (C.gap j))

theorem length {j : ℕ} (hj : j < C.q) : 0 < C.gap j ∧ C.gap j ≤ 1 := by
  refine ⟨sub_pos.mpr (C.sorted j (j+1) (by omega) hj),?_⟩
  unfold gap
  linarith only [C.ordered (Nat.zero_le j) hj.le, C.ordered (i:=j+1) hj le_rfl, C.zero,C.one]

/-- At the start take slope 1. Index j+1 records the actual slope of gap j. -/
def slope : ℕ → ℝ
  | 0 => 1
  | j+1 => C.rise j / C.gap j

theorem slope_bounds {j : ℕ} (hj : j < C.q) :
    1 + (j:ℝ)*δ/N ≤ C.slope (j+1) ∧ C.slope (j+1) ≤ 1 + ((j:ℝ)+1)*δ/N :=
  C.prec.slope (hj.trans_le C.count) (C.length hj).1

theorem slope_upper {j : ℕ} (hj : j ≤ C.q) : C.slope j ≤ 1 + (j:ℝ)*δ/N := by
  cases j with
  | zero => simp [slope]
  | succ j => simpa using (C.slope_bounds (j:=j) hj).2

theorem consecutive {j : ℕ} (hj : j < C.q) : C.slope j ≤ C.slope (j+1) :=
  (C.slope_upper hj.le).trans (C.slope_bounds hj).1

def jump (j : ℕ) := C.slope (j+1) - C.slope j

theorem jump_nonneg {j : ℕ} (hj : j < C.q) : 0 ≤ C.jump j :=
  sub_nonneg.mpr (C.consecutive hj)

/-- Each change in slope contributes a positive part. The next two
theorems identify this formula with the polygon in the paper. -/
def Y (v : ℝ) := -2*δ + v + ∑ j ∈ range C.q, C.jump j * max 0 (v-C.x j)

theorem segment {j : ℕ} (hj : j < C.q) {v : ℝ} (lo : C.x j ≤ v) (hi : v ≤ C.x (j+1)) :
    C.Y v = C.Y (C.x j) + C.slope (j+1) * (v-C.x j) := by
  have hs : ∑ i ∈ range C.q, (C.jump i * max 0 (v-C.x i) -
      C.jump i * max 0 (C.x j-C.x i)) =
      ∑ i ∈ range (j+1), C.jump i * (v-C.x j) := by
    have cut : range (j+1) ⊆ range C.q := range_mono hj
    rw [← sum_subset cut (f:=fun i => C.jump i * max 0 (v-C.x i) -
        C.jump i * max 0 (C.x j-C.x i)) (by
          intro i hi' hn
          have l := C.ordered (not_lt.mp (mt mem_range.mpr hn)) (mem_range.mp hi').le
          dsimp only
          rw [max_eq_left (sub_nonpos.mpr (hi.trans l)),
            max_eq_left (sub_nonpos.mpr (lo.trans (hi.trans l))),mul_zero,sub_zero])]
    refine sum_congr rfl fun i hi' => ?_
    have l := C.ordered (Nat.le_of_lt_succ (mem_range.mp hi')) hj.le
    rw [max_eq_right (sub_nonneg.mpr (l.trans lo)),max_eq_right (sub_nonneg.mpr l)]
    ring
  rw [sum_sub_distrib,← sum_mul,show ∑ i ∈ range (j+1), C.jump i = C.slope (j+1)-1 from
    sum_range_sub C.slope (j+1)] at hs
  unfold Y
  linarith only [hs]

theorem at_knot {j : ℕ} (hj : j ≤ C.q) :
    C.Y (C.x j) = -2*δ + ∑ i ∈ range j, C.rise i := by
  induction j with
  | zero =>
    have e : ∑ i ∈ range C.q, C.jump i * max 0 ((0:ℝ)-C.x i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have h := C.ordered (Nat.zero_le i) (mem_range.mp hi).le
      rw [C.zero] at h
      rw [max_eq_left (sub_nonpos.mpr h),mul_zero]
    rw [C.zero,Y,e]
    simp
  | succ j ih =>
    rw [C.segment (j:=j) hj (C.ordered (by omega) hj) le_rfl,ih (by omega),sum_range_succ,
      slope,← gap,div_mul_cancel₀ _ (C.length hj).1.ne',add_assoc]

/-- The supporting line at any point yields Jensen's inequality and
the global bounds without computing a strategy or a distribution. -/
theorem supporting (p : ℝ) :
    ∃ m : ℝ, 1 ≤ m ∧ m ≤ 1+δ ∧ ∀ z, C.Y p + m*(z-p) ≤ C.Y z := by
  let b i := if C.x i ≤ p then C.jump i else 0
  have bn (i : ℕ) (hi : i ∈ range C.q) : 0 ≤ b i ∧ b i ≤ C.jump i := by
    have h := C.jump_nonneg (mem_range.mp hi)
    unfold b
    split <;> simp [h]
  refine ⟨1 + ∑ i ∈ range C.q, b i, le_add_of_nonneg_right (sum_nonneg fun i hi => (bn i hi).1),?_,?_⟩
  · have hd := C.prec.pos
    have hn : (0:ℝ) < N := by exact_mod_cast C.prec.states
    have hq : (C.q:ℝ) ≤ N := by exact_mod_cast C.count
    have he : (C.q:ℝ)*δ/N ≤ δ := (div_le_iff₀ hn).mpr (by rw [mul_comm δ]; gcongr)
    have hs := sum_le_sum (s:=range C.q) fun i hi => (bn i hi).2
    rw [show ∑ i ∈ range C.q, C.jump i = C.slope C.q-1 from sum_range_sub C.slope C.q] at hs
    linarith only [hs,C.slope_upper (le_refl C.q),he]
  · intro z
    have hs (i : ℕ) (hi : i ∈ range C.q) :
        C.jump i * max 0 (p-C.x i) + b i * (z-p) ≤ C.jump i * max 0 (z-C.x i) := by
      have hp := C.jump_nonneg (mem_range.mp hi)
      unfold b
      split
      · next h =>
        rw [max_eq_right (sub_nonneg.mpr h),← mul_add, show p-C.x i+(z-p) = z-C.x i by ring]
        exact mul_le_mul_of_nonneg_left (le_max_right _ _) hp
      · next h =>
        rw [max_eq_left (sub_nonpos.mpr (not_le.mp h).le),mul_zero,zero_mul,add_zero]
        exact mul_nonneg hp (le_max_left _ _)
    have h := sum_le_sum hs
    rw [sum_add_distrib,←sum_mul] at h
    unfold Y
    linarith only [h]

theorem convex (u v a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    C.Y (a*u+b*v) ≤ a*C.Y u + b*C.Y v := by
  let p := a*u+b*v
  obtain ⟨m,_,_,h⟩ := C.supporting p
  calc
    C.Y (a*u+b*v) = (a+b) * C.Y p + m*(a*u+b*v-(a+b)*p) := by rw [hab,one_mul,one_mul]; simp [p]
    _ = a*(C.Y p + m*(u-p)) + b*(C.Y p + m*(v-p)) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (h u) ha) (mul_le_mul_of_nonneg_left (h v) hb)

theorem increasing : StrictMono C.Y := by
  intro u v h
  obtain ⟨m,hm,_,l⟩ := C.supporting u
  exact (lt_add_of_pos_right _ (mul_pos (by linarith : 0 < m) (sub_pos.mpr h))).trans_le (l v)

theorem bounds {v : ℝ} (hv : 0 ≤ v ∧ v ≤ 1) : v-2*δ ≤ C.Y v ∧ C.Y v ≤ v-δ := by
  have ha : C.Y 0 = -2*δ := by simpa [C.zero] using C.at_knot (Nat.zero_le C.q)
  obtain ⟨s,hs,_,l⟩ := C.supporting 0
  obtain ⟨m,_,hm,u⟩ := C.supporting v
  constructor
  · linarith only [ha,l v,mul_le_mul_of_nonneg_right hs hv.1]
  · linarith only [ha,u 0,mul_le_mul_of_nonneg_right hm hv.1,
      mul_le_mul_of_nonneg_left hv.2 C.prec.pos.le]

end Curve
end PriceGames.Rises
