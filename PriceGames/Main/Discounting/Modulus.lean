import PriceGames.Main.Discounting.Abel

/-!
The explicit exponent is affine in the precision, and its own encoding
has polynomial length in the original data. No pure strategy enumeration
is part of its calculation.
-/
noncomputable section
namespace PriceGames.Patience
open Discount (bits bits_pos bits_mono)

theorem affine (n a b N r : ℕ) :
    exponent n a b N r = exponent n a b N 0 + (4*a^n+1)*r := by
  unfold exponent cutoff constraints squareBits normalBits gameBits detBits
  dsimp only
  ring

theorem time_linear {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (G : Game I A B) (N r : ℕ) :
    time G N r ≤ time G N 1 * (r+1) := by
  unfold time
  rw [affine _ _ _ _ r,affine _ _ _ _ 1]
  rw [mul_one,Nat.mul_succ,add_mul (exponent _ _ _ _ _)]
  omega

theorem time_pos {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    (G : Game I A B) (N r : ℕ) : 0 < time G N r := Nat.succ_pos _

def Fits (n k : ℕ) := n ≤ 2^k

namespace Fits
variable {n m a b : ℕ}

theorem add (h : Fits n a) (k : Fits m b) : Fits (n+m) (a+b+1) := by
  unfold Fits at *
  rw [pow_succ,mul_two]
  exact Nat.add_le_add (h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)))
    (k.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))

theorem mul (h : Fits n a) (k : Fits m b) : Fits (n*m) (a+b) := by
  unfold Fits at *
  rw [pow_add]
  exact Nat.mul_le_mul h k

theorem bits (h : Fits n a) : Fits (width n) (a+1) := by
  have one : Fits 1 0 := le_refl 1
  have h' := h.add one
  exact (show width n ≤ n+1 from Nat.succ_le_succ (Nat.log2_le_self n)).trans h'

theorem direct (n : ℕ) : Fits n (width n) := (lt_width _).le

theorem power (h : Fits n a) (m : ℕ) : Fits (n^m) (a*m) := by
  unfold Fits at *
  rw [pow_mul]
  exact Nat.pow_le_pow_left h _

theorem determinant (h : Fits n a) (k : Fits m b) : Fits (detBits n m) ((a+1+a)+(b+a)+1) :=
  (h.bits.mul h).add (k.mul h)

theorem bound (h : Fits n a) : width n ≤ a+1 := by
  have hh : n < 2^(a+1) := lt_of_le_of_lt h
    (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self a))
  by_cases hn : n = 0
  · simp [width,hn]
  exact (Nat.log2_lt hn).mpr hh

end Fits

theorem exponent_bits (n a b N r : ℕ) :
    width (exponent n a b N r) ≤
      64 * (1 + width n + n*(width a + width b) + width N + width r) := by
  have one : Fits 1 0 := le_refl 1
  have s := Fits.direct n
  have u := (Fits.direct a).power n
  have v := (Fits.direct b).power n
  have row := (one.add (Fits.direct N).bits).add one
  have m := ((Fits.direct r).add (s.determinant row)).add one
  have d := u.determinant ((u.add v).bits.add (m.add m))
  have z := (d.add ((u.bits.add (m.add d)).add one)).add one
  apply z.bound.trans
  rw [Nat.mul_add n, Nat.mul_comm n (width a),Nat.mul_comm n (width b)]
  omega

theorem dyadic_floor {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    ∃ r, bits (r+1) < x ∧ x ≤ bits r := by
  simpa only [bits,div_pow,one_pow] using
    exists_nat_pow_near_of_lt_one hx hu (by norm_num : (0:ℝ) < 1/2) (by norm_num)

variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [Nonempty I] [Nonempty A]
  [Nonempty B] [DecidableEq I] {G : Game I A B} {N : ℕ}

theorem holder (h : Input.Common N G) {x e : ℝ} (hp : 0 < e) (hu : e ≤ 1) (hx : 0 < x)
    (hle : x ≤ bits (time G N 1) * e^(time G N 1)) (i : I) :
    |value G x i - abel G i| ≤ 2*e := by
  obtain ⟨r,hr,hr'⟩ := dyadic_floor hp hu
  have ht := time_linear G N r
  have hd : x ≤ bits (time G N r) := by
    apply le_trans _ (bits_mono ht)
    apply (hle.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hr' _) (bits_pos _).le)).trans
    unfold bits
    rw [Nat.mul_succ,Nat.mul_comm _ r,pow_add,pow_mul,div_pow,one_pow]
    exact le_of_eq (by ring)
  apply (rate h r hx hd i).trans
  have he : bits (r+1) = bits r / 2 := by unfold bits; rw [pow_succ]; ring
  linarith

end PriceGames.Patience
