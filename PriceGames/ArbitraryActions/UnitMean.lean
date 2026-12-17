import PriceGames.ArbitraryActions.UnitReach
import PriceGames.MeanPayoff.Value.Mean

/-! Theorem 1.1(2): limit-average values. The discounted search at the
exponent of Lemma 2.1 (Patience.time), combined with the rate of
Patience.rate and the identification of the limit with the value. -/
noncomputable section
namespace PriceGames.Rises.Unit
open Certificates
open Discount (bits bits_pos)
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [LinearOrder B] [LinearOrder I] [Nonempty I]

theorem meanPayoff (first : B) {G : Game I A B} {D : ℕ} (h : Input.Common D G)
    (a : ℕ) (i : I) :
    let M := Patience.time G D (a+1)
    |(answer first G D M a i : ℝ) * bits (a+3) - Mean.value G i| ≤ bits a := by
  intro M
  rw [Mean.identification h]
  exact combine first G h.pos M a i (Patience.rate h (a+1) (bits_pos M) le_rfl i)

end PriceGames.Rises.Unit
