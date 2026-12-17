import PriceGames.Prices.Recursion.Voting
import PriceGames.Prices.Recursion.Credit

/-! The market oracle, one probe and its iteration. -/
noncomputable section
namespace PriceGames.Learn
open Real Finset Claim

abbrev Wallet (E : Type*) := E → ℝ
def Positive {E : Type*} (w : Wallet E) : Prop := ∀ e, 0 < w e

structure Result (I E : Type*) where
  price : I → ℝ
  funds : Wallet E

variable {I E : Type*} [Fintype E]

/-- One call of the market. 'pay' includes the label query at the child answer. -/
structure Engine (I E : Type*) [Fintype E] where
  quote : ℕ → History I → Wallet E → I → ℝ
  pay : ℕ → History I → (I → ℝ) → (I → ℝ) → E → ℝ
  range : ∀ n H p x e, -1 ≤ pay n H p x e ∧ pay n H p x e ≤ 1
  fair : ∀ n H w, Positive w → ∀ x,
    (∑ e, w e * pay n H (quote n H w) x e) ≤ 0

abbrev Step (I E : Type*) := Wallet E → Result I E
abbrev Call (I E : Type*) := History I → Step I E

def trajectory (step : Step I E) (w : Wallet E) : ℕ → Wallet E
  | 0 => w
  | t+1 => (step (trajectory step w t)).funds

def responses (step : Step I E) (w : Wallet E) (T : ℕ) (j : Fin T) :=
  (step (trajectory step w j.val)).price

def repeatStep (step : Step I E) (w : Wallet E) (T : ℕ) : Result I E :=
  ⟨vote (responses step w T),trajectory step w T⟩

end PriceGames.Learn
