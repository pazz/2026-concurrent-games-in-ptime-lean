import PriceGames.Markets.Compact
import PriceGames.Prices.Bids

/-!
The no-pivot experts that bid twice on a single coordinate, one per sign,
ensure compact sublevel sets without a numerical bound on prices.
-/
noncomputable section
namespace PriceGames.Bids
open Market Price Learn Learn.Claim Finset

variable {I C : Type*} [Fintype I] [LinearOrder I] [Fintype C] [Nonempty C] {D : ℕ}

def objective (d : C → ℝ) (k : ℕ) (H : History I) (w : Wallet (Expert I C D)) :=
  cost (slots d k H) w (offers d k H)

theorem clears_exists (d : C → ℝ) (k : ℕ) (H : History I)
    (w : Wallet (Expert I C D)) (hw : Positive w) :
    ∃ p, LexMin (fun _ => True) (objective d k H w) p := by
  let F := objective d k H w
  obtain ⟨c⟩ := ‹Nonempty C›
  let anchor := fun (h : Bool) (i : I) => ((h,fun _ => (i,c),none) : Expert I C D)
  have bound (p : I → ℝ) (hp : F p ≤ F 0) (h : Bool) (i : I) :
      diff h (d c) (p i) ≤ F 0 / w (anchor h i) := by
    let e := anchor h i
    have hl : diff h (d c) (p i) - 0 ≤ utility (slots d k H e) (offers d k H e) p :=
      bid_le (d:=d) (k:=k) (H:=H) (e:=e) (t:=0) rfl p true
    rw [sub_zero] at hl
    apply (le_div_iff₀ (hw e)).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hl (hw e).le).trans
      ((single_le_sum (f:=fun a => w a * utility (slots d k H a) (offers d k H a) p)
        (fun a _ => mul_nonneg (hw a).le (cash_le _ _ _ _ p)) (mem_univ e)).trans hp)
  apply global_lex (continuous_cost _ _ _)
  refine ⟨fun i => d c - F 0 / w (anchor true i),fun i => d c + F 0 / w (anchor false i),?_⟩
  intro p hp
  constructor
  · intro i
    have h : d c - p i ≤ F 0 / w (anchor true i) := bound p hp true i
    dsimp only
    linarith
  · intro i
    have h : p i - d c ≤ F 0 / w (anchor false i) := bound p hp false i
    dsimp only
    linarith

open scoped Classical in
def quote (d : C → ℝ) : Quotes I C D := fun k H w =>
  if hw : Positive w then Classical.choose (clears_exists d k H w hw) else 0

theorem quote_clears (d : C → ℝ) : Clears (I:=I) (D:=D) d (quote d) := by
  intro k H w hw
  rw [quote,dif_pos hw]
  exact Classical.choose_spec (clears_exists d k H w hw)

def engine (D : ℕ) (d : C → ℝ) (L : Label I) :=
  market L (quote_clears (D:=D) d)

end PriceGames.Bids
