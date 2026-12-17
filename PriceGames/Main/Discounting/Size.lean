import PriceGames.Main.Discounting.DiscountBound

/-!
The discount exponent of Lemma 2.1 has polynomial binary length: it is
below a power of two whose exponent is linear in n·width |A|, n·width |B|
and gameBits n N r = r + n·width n + n·(width N + 2) + 1.
-/
namespace PriceGames.Patience

theorem width_le_succ (m : ℕ) : width m ≤ m + 1 :=
  Nat.succ_le_succ (Nat.log2_le_self m)

theorem pow_le_width (a n : ℕ) : a^n ≤ 2^(n*width a) := by
  rw [mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (lt_width a).le n

theorem exponent_lt (n a b N r : ℕ) :
    exponent n a b N r < 2^(2*(n*width a) + n*width b + gameBits n N r + 5) := by
  set E := 2^(n*width a)
  set F := 2^(n*width b)
  set Q := 2^(gameBits n N r)
  have hE : 1 ≤ E := Nat.one_le_two_pow
  have hF : 1 ≤ F := Nat.one_le_two_pow
  have hQ : gameBits n N r < Q := Nat.lt_two_pow_self
  have hQ1 : 1 ≤ Q := Nat.one_le_two_pow
  have hv : a^n ≤ E := pow_le_width a n
  have hb : b^n ≤ F := pow_le_width b n
  have wv : width (a^n) ≤ E + 1 := (width_le_succ _).trans (by omega)
  have wc : width (a^n + b^n) ≤ E + F + 1 := (width_le_succ _).trans (by omega)
  have target : 2^(2*(n*width a) + n*width b + gameBits n N r + 5) = 32*(E*E*F*Q) := by
    simp only [E, F, Q, ← pow_add]; ring_nf
  rw [target]
  unfold exponent cutoff constraints squareBits normalBits detBits
  have h1 : width (a^n) * a^n ≤ (E+1)*E := Nat.mul_le_mul wv hv
  have h2 : (width (a^n + b^n) + (gameBits n N r + gameBits n N r)) * a^n ≤ (E + F + 1 + 2*Q)*E :=
    Nat.mul_le_mul (by omega) hv
  have p1 : E*E ≤ E*E*F*Q := by
    calc E*E = E*E*1*1 := by ring
      _ ≤ E*E*F*Q := by gcongr
  have p2 : E*F ≤ E*E*F*Q := by
    calc E*F = 1*E*F*1 := by ring
      _ ≤ E*E*F*Q := by gcongr
  have p3 : E*Q ≤ E*E*F*Q := by
    calc E*Q = 1*E*1*Q := by ring
      _ ≤ E*E*F*Q := by gcongr
  have p4 : E ≤ E*E := Nat.le_mul_of_pos_left E (by omega)
  have p5 : Q ≤ E*Q := Nat.le_mul_of_pos_left Q (by omega)
  have e1 : (E+1)*E = E*E + E := by ring
  have e2 : (E + F + 1 + 2*Q)*E = E*E + E*F + E + 2*(E*Q) := by ring
  rw [e1] at h1
  rw [e2] at h2
  nlinarith [h1, h2, p1, p2, p3, p4, p5, hQ, hE, hQ1]

theorem time_lt {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [Nonempty A]
    [Nonempty B] [Nonempty I] (G : Game I A B) (N r : ℕ) :
    time G N r < 2^(2*(Fintype.card I*width (Fintype.card A)) +
      Fintype.card I*width (Fintype.card B) + gameBits (Fintype.card I) N r + 5) :=
  exponent_lt _ _ _ _ _

end PriceGames.Patience
