import PriceGames.Prices.Recursion.Boost

/-! Two- and three-draw averages for the progress proof in Appendix B. -/
noncomputable section
open Finset Real
namespace PriceGames.Learn

variable {U E : Type*} [Fintype U]

abbrev Pair (U E : Type*) := U → U → E
abbrev Future (U E : Type*) := ℕ → U → Pair U E

def two (μ : Mix U) (P : Pair U E) (f : E → ℝ) :=
  μ.avg fun i => μ.avg fun j => f (P i j)

def three (μ : Mix U) (F : U → Pair U E) (f : E → ℝ) :=
  μ.avg fun i => two μ (F i) f

section Linear
variable (μ : Mix U) (P : Pair U E) (F : Future U E)

theorem two_add (f g : E → ℝ) :
    two μ P (fun e => f e + g e) = two μ P f + two μ P g := by
  simp only [two,Mix.add]

theorem two_mono {f g : E → ℝ} (h : ∀ e, f e ≤ g e) : two μ P f ≤ two μ P g :=
  μ.mono fun i => μ.mono fun j => h (P i j)

theorem two_pos {f : E → ℝ} (h : ∀ e, 0 ≤ f e) : 0 ≤ two μ P f :=
  μ.lower fun i => μ.lower fun j => h (P i j)

theorem three_pos {f : E → ℝ} (h : ∀ e, 0 ≤ f e) (n : ℕ) : 0 ≤ three μ (F n) f :=
  μ.lower fun i => two_pos μ (F n i) h

end Linear

section Comparison
variable {μ ν : Mix U}

theorem dominated (hd : ∀ i, ν.prob i ≤ 2*μ.prob i) {f : U → ℝ} (hf : ∀ i, 0 ≤ f i) :
    ν.avg f ≤ 2 * μ.avg f := by
  unfold Mix.avg
  rw [mul_sum]
  exact sum_le_sum (fun i _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hd i) (hf i))

theorem dom_two (hd : ∀ i, ν.prob i ≤ 2*μ.prob i) (P : Pair U E)
    {f : E → ℝ} (hf : ∀ e, 0 ≤ f e) : two ν P f ≤ 4*two μ P f := by
  have he := ν.mono (fun i => dominated hd (f:=fun j => f (P i j)) (fun j => hf _))
  rw [Mix.scale] at he
  have h1 := dominated hd (f:=fun i => μ.avg fun j => f (P i j))
    (fun _ => μ.lower fun _ => hf _)
  unfold two
  linarith only [he,h1]

theorem dom_three (hd : ∀ i, ν.prob i ≤ 2*μ.prob i) (F : U → Pair U E)
    {f : E → ℝ} (hf : ∀ e, 0 ≤ f e) : three ν F f ≤ 8*three μ F f := by
  have he := ν.mono (fun i => dom_two hd (F i) hf)
  rw [Mix.scale] at he
  have h1 := dominated hd (fun i => two_pos μ (F i) hf)
  unfold three
  linarith only [he,h1]

end Comparison

end PriceGames.Learn
