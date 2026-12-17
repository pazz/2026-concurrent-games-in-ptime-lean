import PriceGames.Foundations.Horizon

/-! The discounted residual, the dimension bound and the complementary game. -/

noncomputable section
namespace PriceGames.Certificates
variable {I A B : Type*}

def residual [Fintype I] (P : Mix I) (r lam : ℝ) (p : I → ℝ) (i : I) :=
  (1-lam) * P.avg p + lam*r - p i

def size (I : Type*) [Fintype I] := Fintype.card I + 1

variable [Fintype I]

theorem reflect (P : Mix I) (r lam : ℝ) (p : I → ℝ) (i : I) :
    residual P (1-r) lam (fun j => 1-p j) i = -residual P r lam p i := by
  unfold residual
  rw [Mix.sub, Mix.const]
  ring

end PriceGames.Certificates
