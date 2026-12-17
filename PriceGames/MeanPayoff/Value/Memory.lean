import PriceGames.MeanPayoff.Value.Ladder
import PriceGames.Foundations.Account

/-! Convert one-step discounted guarantees to a certificate for an entire
strategy. The clock is recomputed from the observed history. -/
noncomputable section
namespace PriceGames.Mean
open Play
variable {I A B : Type*} {e : ℝ} {T : Clock e}
    {v : ℕ → I → ℝ} {u : I → ℝ} {g : Signal I A B}

def recall (ht : Tracks T v u) (hg : UnitPay g) : Hist I A B → Memory T
  | .root _ => T.initial
  | .snoc h z => T.shift ht (recall ht hg h) (hg h z) z.2.2

def Guides (ht : Tracks T v u) (hg : UnitPay g) (p : Policy I A B) :=
  ∀ h,
    let k := (recall ht hg h).k
    v k h.state ≤ (p h).avg (fun z =>
          (1-T.discount k)*v k z.2.2 + T.discount k*g h z)

def certificate (ht : Tracks T v u) (hg : UnitPay g) (hu : UnitVec u) (ha : Apart e u)
    {p : Policy I A B} (hp : Guides ht hg p) : Account p g u e where
  Z h := T.potential v (recall ht hg h) h.state
  balance h := (recall ht hg h).b
  cost h z := T.refund v (recall ht hg h) (g h z) z.2.2
  rate := T.discount 1
  pos := T.lower 1
  ep := T.pos
  small := T.small
  unit := hu
  apart := ha
  nonneg h z := T.refund_nonneg _ _ _ _
  start i := rfl
  safe h := (T.center_nonneg _).trans (recall ht hg h).valid.1
  price h := T.close ht _ _
  flow h z := T.payment ht (recall ht hg h) (hg h z) z.2.2
  drift := by
    intro h
    let d := recall ht hg h
    let f := fun z : Move I A B => (1-T.discount d.k)*v d.k z.2.2 + T.discount d.k*g h z
    have h1 : v d.k h.state ≤ (p h).avg f := hp h
    have h2 := (p h).mono (fun z => T.drift ht d (hg h z) z.2.2)
    rw [Expect.add,Expect.add,Expect.const,Expect.scale] at h2
    apply le_trans _ h2
    apply add_le_add_right _ _
    rw [Clock.potential,add_comm]
    exact add_le_add_left h1 _

theorem Tracks.reverse (h : Tracks T v u) :
    Tracks T (fun k i => 1-v k i) (fun i => 1-u i) where
  unit k i := by
    dsimp only
    have h' := h.unit k i
    constructor <;> linarith only [h']
  error k i := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact h.error k i
  change k i := by
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact h.change k i

theorem apart_reverse (h : Apart e u) : Apart e (fun i => 1-u i) := by
  intro i j hn
  rw [sub_sub_sub_cancel_left,abs_sub_comm]
  exact h i j fun he => hn (congrArg (1-·) he)

theorem unit_reverse (h : UnitVec u) : UnitVec (fun i => 1-u i) :=
  fun i => ⟨sub_nonneg.mpr (h i).2,sub_le_self _ (h i).1⟩

end PriceGames.Mean
