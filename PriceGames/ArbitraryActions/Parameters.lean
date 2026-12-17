import PriceGames.ArbitraryActions.UnitMean
import PriceGames.Main.Discounting.Size

/-! The parameters of Theorem 1.1 have polynomial size: the discount
exponent M = Patience.time has binary length at most
2·n·width |A| + n·width |B| + gameBits n N (a+1) + 5, and the precision k
is at most a + n + 11, where n is the number of states. -/
namespace PriceGames.Rises

theorem precision_le (I : Type*) [Fintype I] (a : ℕ) :
    precision (Certificates.size I) a ≤ a + Fintype.card I + 11 := by
  have h := Patience.width_le_succ (Fintype.card I + 1)
  unfold precision Certificates.size
  omega

theorem exponent_width {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [Nonempty A]
    [Nonempty B] [Nonempty I] (G : Game I A B) (N a : ℕ) :
    width (Patience.time G N (a+1)) ≤ 2*(Fintype.card I*width (Fintype.card A)) +
      Fintype.card I*width (Fintype.card B) + Patience.gameBits (Fintype.card I) N (a+1) + 5 := by
  have h := Patience.time_lt G N (a+1)
  have : (Patience.time G N (a+1)).log2 < 2*(Fintype.card I*width (Fintype.card A)) +
      Fintype.card I*width (Fintype.card B) + Patience.gameBits (Fintype.card I) N (a+1) + 5 := by
    by_cases h0 : Patience.time G N (a+1) = 0
    · rw [h0]; simp
    · exact (Nat.log2_lt h0).mpr h
  show (Patience.time G N (a+1)).log2 + 1 ≤ _
  omega

end PriceGames.Rises
