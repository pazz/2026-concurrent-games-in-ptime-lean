import PriceGames.Markets.Anchors
import PriceGames.Markets.Bins

/-! A proposal made by the local search agrees with the ideal price
and preserves the bound on the number of terms in each history entry. -/
noncomputable section
namespace PriceGames.Program
open Learn Learn.Claim Bids Price
variable {I C : Type*} [Fintype I] [LinearOrder I] [Fintype C]
variable {J K D n : ℕ} {H : History I} {w : Wallet (Expert I C D)} {d : C → ℝ}

/-- Number of terms allowed in a history entry when n levels remain. -/
def budget (m K D n : ℕ) := (D-n) * (2*K*m)

theorem budget_step (m K : ℕ) (hn : n < D) :
    budget m K D n = budget m K D (n+1) + 2*K*m := by
  unfold budget
  rw [show D-n = D-(n+1)+1 by omega,Nat.succ_mul]

def Ready (J K D n : ℕ) (H : History I) :=
  ShortHistory J (budget (Fintype.card I) K D n) D n H

omit [LinearOrder I] in
theorem start (J K D : ℕ) (H : History I) : Ready J K D D H :=
  fun _ h1 h2 => (not_le.mpr h2 h1).elim

def propose (d : C → ℝ) (J K : ℕ) (n : ℕ) (H : History I)
    (w : Wallet (Expert I C D)) :=
  let B := budget (Fintype.card I) K D n
  Scale.solve (Local.probe (slots d (n+1) H) w (offers d (n+1) H) B) J B

variable [Nonempty C] (hd : ∀ c, Sparse J K (d c))

include hd in
theorem proposal (hn : n < D) (hh : Ready J K D (n+1) H) (hw : Positive w) :
    propose d J K n H w = quote d (n+1) H w ∧
    Ready J K D n (put H n (propose d J K n H w)) := by
  have hp := quote_clears d (n+1) H w hw
  have hs := vertex_bound hd hh hw hp
  rw [← budget_step _ _ hn] at hs
  have eq : propose d J K n H w = quote d (n+1) H w :=
    Local.via_small (fun e => (hw e).le) hp hs
  refine ⟨eq,?_⟩
  intro j hj hj' i
  unfold put
  split
  · rw [eq]; exact hs i
  · exact (hh j (by omega) hj' i).extend (by rw [budget_step _ _ hn]; omega)

end PriceGames.Program
