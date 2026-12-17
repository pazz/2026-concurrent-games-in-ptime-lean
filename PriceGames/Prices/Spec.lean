import PriceGames.Foundations.Basic

/-!
The game applications need only hypotheses of one orientation at a time.
For a lower hypothesis the deficit is d-p. For an upper one it is p-d.
Both conclusions concern the very same output of a single search.
-/

namespace PriceGames.Price

variable {I : Type*}
abbrev Label (I : Type*) := (I → ℝ) → I → Bool

noncomputable def diff (positive : Bool) (d p : ℝ) : ℝ :=
  if positive then d-p else p-d

def Consistent (S : Finset I) (positive : Bool) (d : I → ℝ) (L : Label I) : Prop :=
  ∀ p i, i ∈ S → 0 ≤ diff positive (d i) (p i) →
    (∀ j ∈ S, diff positive (d j) (p j) ≤ diff positive (d i) (p i)) →
    L p i = positive

def Meets (code : ℝ → Prop) (L : Label I) (x : I → ℝ) : Prop :=
  ∀ (S : Finset I) (positive : Bool) (d : I → ℝ),
    (∀ i ∈ S, code (d i)) → Consistent S positive d L →
    ∀ i ∈ S, diff positive (d i) (x i) ≤ 0

end PriceGames.Price
