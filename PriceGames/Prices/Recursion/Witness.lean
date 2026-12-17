import PriceGames.Prices.Recursion.Engine

/-!
The interface between the market and the learning proof. The active
description identifies experts with the two correct bids. It may change
to a pivot from the current level. The algorithm never needs to know it.
-/

noncomputable section
namespace PriceGames.Learn
open Claim Real Finset
variable {I E U : Type*} [Fintype E]

structure Witness (M : Engine I E) (C : Claim U I) (D : ℕ) where
  base : Pair U E
  future : Future U E
  live : ℕ → History I → Pair U E → ℝ → Prop
  root : ∀ H, live D H base 0
  stay : ∀ n H P t p, live (n+1) H P t → live n (put H n p) P t
  activate : ∀ n, n < D → ∀ H p i, live n (put H n p) (future n i) (C.gap p i)
  inactive : ∀ k H p x j, j < k → k ≤ D → ∀ i u v, M.pay k H p x (future j i u v) = 0
  light : ∀ n H P t p x, live n H P t → 0 ≤ t → C.Fits x t →
    ∀ i j, 0 ≤ M.pay n H p x (P i j)
  hit : ∀ n H P t p x u, live n H P t → 0 ≤ t → t < u → C.Fits x u →
    ∀ i j, u ≤ C.gap p i ∨ u ≤ C.gap p j → M.pay n H p x (P i j) = 1

end PriceGames.Learn
