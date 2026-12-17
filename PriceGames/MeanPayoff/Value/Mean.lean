import PriceGames.MeanPayoff.Value.Players
import PriceGames.Main.Discounting.Abel

/-!
The discount limit is the uniform value and gives both players guarantees
for expected liminf and expected limsup. The proof is internal to Lean
for the finite-tree definitions in Payoff.lean.
-/
noncomputable section
namespace PriceGames.Mean
open Play
open Patience (abel)
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    {G : Game I A B} {u : I → ℝ} {N : ℕ}

def Uniform (G : Game I A B) (u : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
  ∃ (σ : Play.Max I A B) (τ : Play.Min I A B) (m : ℕ), 0 < m ∧
    (∀ i y, u i - ε ≤ lower (play G σ y) (gain G) i ∧
      ∀ n ≥ m, u i - ε ≤ Play.horizon (play G σ y) (gain G) i n) ∧
    ∀ i x, upper (play G x τ) (gain G) i ≤ u i + ε ∧
      ∀ n ≥ m, Play.horizon (play G x τ) (gain G) i n ≤ u i + ε

variable [Nonempty I] [Nonempty A] [Nonempty B] [DecidableEq I]

theorem uniform (h : Input.Common N G) : Uniform G (abel G) := by
  intro ε hε
  obtain ⟨e,he,hu,hs,ha⟩ := allowance (abel G) hε
  obtain ⟨T,ht⟩ := choose_clock h he hu
  obtain ⟨σ,τ,hσ,hτ⟩ := players ht
  obtain ⟨m,hm,hn⟩ := many_rounds (T.lower 1) he
  have hg := gain_unit G
  have hw := Patience.abel_unit G
  refine ⟨σ,τ,m,hm,?_,?_⟩
  · intro i y
    let H := certificate ht hg hw ha (hσ y)
    constructor
    · exact (sub_le_sub_left hs _).trans (H.liminf hg i)
    · intro n hn'
      have hb : (3/H.rate)/n ≤ e := hn n hn'
      linarith only [hs,he,hb,H.uniform i (hm.trans_le hn')]
  · intro i x
    let H := certificate ht.reverse hg.flip (unit_reverse hw) (apart_reverse ha) (hτ x)
    constructor
    · have hl := H.liminf hg.flip i
      change 1-abel G i-15*e ≤ _ at hl
      unfold upper
      linarith only [hs,hl]
    · intro n hn'
      have hp := hm.trans_le hn'
      have hb : (3/H.rate)/n ≤ e := hn n hn'
      have hl := H.uniform i hp
      rw [horizon_flip _ _ _ hp] at hl
      change 1-abel G i-13*e-_ ≤ _ at hl
      linarith only [hs,he,hb,hl]

end PriceGames.Mean

namespace PriceGames.Mean
open Play
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B]
    {G : Game I A B} {u : I → ℝ}

abbrev Pay (I A B : Type*) := Policy I A B → Signal I A B → I → ℝ

def Between (f : Pay I A B) (G : Game I A B) := ∀ p i,
  lower p (gain G) i ≤ f p (gain G) i ∧ f p (gain G) i ≤ upper p (gain G) i

def maxmin (G : Game I A B) (f : Pay I A B) (i : I) : ℝ :=
  sSup {t : ℝ | ∃ x, ∀ y, t ≤ f (play G x y) (gain G) i}

def minmax (G : Game I A B) (f : Pay I A B) (i : I) : ℝ :=
  sInf {t : ℝ | ∃ y, ∀ x, f (play G x y) (gain G) i ≤ t}

variable {f : Pay I A B}

theorem Uniform.equal (hu : Uniform G u) (hf : Between f G) (i : I) :
    maxmin G f i = u i ∧ minmax G f i = u i := by
  let L := {t : ℝ | ∃ x, ∀ y, t ≤ f (play G x y) (gain G) i}
  let U := {t : ℝ | ∃ y, ∀ x, f (play G x y) (gain G) i ≤ t}
  have lr {a b : ℝ} (ha : a ∈ L) (hb : b ∈ U) : a ≤ b := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact (hx y).trans (hy x)
  have each (ε : ℝ) (he : 0 < ε) : u i-ε ∈ L ∧ u i+ε ∈ U := by
    obtain ⟨σ,τ,_,_,hσ,hτ⟩ := hu ε he
    exact ⟨⟨σ,fun y => (hσ i y).1.trans (hf _ _).1⟩,⟨τ,fun x => (hf _ _).2.trans (hτ i x).1⟩⟩
  obtain ⟨hl,hr⟩ := each 1 one_pos
  have hL : BddAbove L := ⟨_,fun _ h => lr h hr⟩
  have hU : BddBelow U := ⟨_,fun _ h => lr hl h⟩
  have le : sSup L ≤ sInf U :=
    csSup_le ⟨_,hl⟩ fun _ h => le_csInf ⟨_,hr⟩ fun _ h' => lr h h'
  have h1 : u i ≤ sSup L := le_of_forall_pos_le_add fun ε he =>
    sub_le_iff_le_add.mp (le_csSup hL (each ε he).1)
  have h2 : sInf U ≤ u i := le_of_forall_pos_le_add fun ε he => csInf_le hU (each ε he).2
  exact ⟨le_antisymm (le.trans h2) h1,le_antisymm h2 (h1.trans le)⟩

def value (G : Game I A B) := maxmin G lower

omit [Fintype A] [Fintype B] in
theorem lower_between (G : Game I A B) : Between lower G :=
  fun p i => ⟨le_rfl,ordered (gain_unit G) p i⟩

omit [Fintype A] [Fintype B] in
theorem upper_between (G : Game I A B) : Between upper G :=
  fun p i => ⟨ordered (gain_unit G) p i,le_rfl⟩

variable [Nonempty I] [Nonempty A] [Nonempty B] [DecidableEq I] {N : ℕ}

theorem identification (h : Input.Common N G) : value G = Patience.abel G :=
  funext fun i => ((uniform h).equal (lower_between G) i).1

theorem determined (h : Input.Common N G) (i : I) :
    minmax G lower i = value G i ∧ maxmin G upper i = value G i ∧
    minmax G upper i = value G i := by
  rw [identification h]
  exact ⟨((uniform h).equal (lower_between G) i).2,(uniform h).equal (upper_between G) i⟩

end PriceGames.Mean
