import PriceGames.BitCost.Rescale
import Mathlib.Topology.Algebra.Order.LiminfLimsup

namespace PriceGames.Priority.Signed
open Sorting Unranked Filter
open scoped Topology

/-! A change of units for paths, finite-tree expectations and both
players' guarantees. The increasing affine map preserves the order.
The action sets, transition probabilities and observed histories are fixed. -/

noncomputable section

def limit (k : Kind) (f : ℕ → ℝ) : ℝ :=
  match k with
  | .low => liminf f atTop
  | .high => limsup f atTop

theorem undo_mono (L : ℕ) : Monotone (undo L) := by
  intro x y h
  unfold undo
  gcongr

theorem undo_cont (L : ℕ) : Continuous (undo L) := by
  unfold undo
  fun_prop

theorem path (L : ℕ) (k : Kind) (s : ℕ → Sorting.Field)
    (hs : ∀ t, digits (s t) ≤ L) (hp : ∀ t, 0 < (s t).2)
    {z : ℝ} (hz : (obj k).Spec (word L ∘ s) z) :
    limit k (value ∘ s) = undo L z := by
  let f := Sorting.label ∘ word L ∘ s
  have eq : value ∘ s = undo L ∘ f :=
    funext fun t => (exact_word (hs t) (hp t)).2.symm
  have b (t) : 0 ≤ f t ∧ f t ≤ 1 :=
    Sorting.pay_unit (o:=.liminf) (x:=word L (s t)) (exact_word (hs t) (hp t)).1
  have lo : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0,eventually_map.mpr (Eventually.of_forall fun t => (b t).1)⟩
  have hi : IsBoundedUnder (· ≤ ·) atTop f :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun t => (b t).2)
  rw [eq]
  cases k with
  | low =>
    change liminf f atTop = z at hz
    rw [← hz,limit,liminf_comp]
    exact ((undo_mono L).map_limsInf_of_continuousAt (F:=map f atTop)
      (undo_cont L).continuousAt hi.isCoboundedUnder_ge lo).symm
  | high =>
    change limsup f atTop = z at hz
    rw [← hz,limit,limsup_comp]
    exact ((undo_mono L).map_limsSup_of_continuousAt (F:=map f atTop)
      (undo_cont L).continuousAt hi lo.isCoboundedUnder_le).symm

open Play

variable {q : Packet} {G : Game q.1.1.I q.1.1.A q.1.1.B}
  (k : Kind) (h : Admissible q G)

/-- Read the original state names by undoing the computed permutation. -/
theorem state_realised {i : q.1.1.I} (s : Branch q.1.1.A q.1.1.B i) :
    let S := stateGame (normalized k h)
    let e := stateOrder (obj k) (normalize q)
    ∀ᶠ m : ℕ in atTop, ∀ᶠ t : ℕ in atTop,
      undo (length q) (amount S.pay m (s.hist t)) =
        limit k (value ∘ stateField q ∘ e.symm ∘ s.state) := by
  intro S e
  have eq := path (length q) k (stateField q ∘ e.symm ∘ s.state)
    (fun t => field_size q (e.symm (s.state t),0,0,none))
    (fun t => h.pos (e.symm (s.state t),0,0,none))
    (state_paths (normalized k h) (e.symm ∘ s.state))
  have he : stateOrder (obj k) (normalize q) ∘ (e.symm ∘ s.state) = s.state :=
    funext fun t => e.apply_symm_apply (s.state t)
  rw [he] at eq
  rw [eq]
  exact (Priority.realised S.pay S.range s).mono fun _ hm =>
    hm.mono fun _ ht => congrArg _ ht

/-- For transitions the histories already use the original states. -/
theorem edge_realised {i : q.1.1.I} (s : Branch q.1.1.A q.1.1.B i) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ t : ℕ in atTop,
      undo (length q) (Transfer.amount (labels (normalized k h)) m (s.hist t)) =
        limit k (fun t => value (arcField q (s.state t,(s.step t).choose))) := by
  let p : ℕ → EdgeInput.Arc q.1 := fun t => (s.state t,(s.step t).choose)
  have eq := path (length q) k (arcField q ∘ p)
    (fun t => field_size q ((p t).1,(p t).2.1,(p t).2.2.1,some (p t).2.2.2))
    (fun t => h.pos ((p t).1,(p t).2.1,(p t).2.2.1,some (p t).2.2.2))
    (edge_paths (normalized k h) p)
  exact (Transfer.realised (labels (normalized k h)) s).mono fun _ hm =>
    hm.mono fun _ ht => (congrArg (undo (length q)) ht).trans eq.symm

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B]

/-- Take both limits of the finite-tree expectations in the original units. -/
def score (L : ℕ) (H : Game I A B) (r : ℕ → Hist I A B → ℝ)
    (i : I) (σ : Play.Max I A B) (τ : Play.Min I A B) :=
  limUnder atTop fun m => limUnder atTop fun t =>
    (law (play H σ τ) i t).avg (fun x => undo L (r m x))

theorem score_eq (L : ℕ) (H : Game I A B) (r : ℕ → Hist I A B → ℝ)
    (i : I) (σ : Play.Max I A B) (τ : Play.Min I A B) {v : ℝ}
    (hv : ∃ w : ℕ → ℝ, (∀ m, Tendsto (fun t => (law (play H σ τ) i t).avg (r m))
      atTop (𝓝 (w m))) ∧ Tendsto w atTop (𝓝 v)) :
    score L H r i σ τ = undo L v := by
  obtain ⟨w,hw,hl⟩ := hv
  have eq (m : ℕ) : limUnder atTop (fun t =>
      (law (play H σ τ) i t).avg (fun x => undo L (r m x))) = undo L (w m) := by
    simp only [undo,Expect.sub,Expect.const,Expect.scale]
    exact (((undo_cont L).tendsto _).comp (hw m)).limUnder_eq
  unfold score
  simp only [eq]
  exact (((undo_cont L).tendsto _).comp hl).limUnder_eq

variable {M N : Type}

def HasValue (f : M → N → ℝ) (v : ℝ) : Prop :=
  sSup {t : ℝ | ∃ σ, ∀ τ, t ≤ f σ τ} = v ∧ sInf {t : ℝ | ∃ τ, ∀ σ, f σ τ ≤ t} = v

theorem change_units (L : ℕ) (f g : M → N → ℝ) (v : ℝ)
    (eq : ∀ σ τ, g σ τ = undo L (f σ τ))
    (hv : ∀ ε : ℝ, 0 < ε → (∃ σ, ∀ τ, v - ε ≤ f σ τ) ∧ (∃ τ, ∀ σ, f σ τ ≤ v + ε)) :
    HasValue g (undo L v) := by
  apply game_value
  intro ε he
  have hp : (0:ℝ) < 2^(L+1) := by positivity
  obtain ⟨⟨σ,hσ⟩,⟨τ,hτ⟩⟩ := hv _ (div_pos he hp)
  have mul := mul_div_cancel₀ ε hp.ne'
  refine ⟨⟨σ,fun u => ?_⟩,⟨τ,fun s => ?_⟩⟩
  · rw [eq]
    refine le_trans ?_ (undo_mono L (hσ u))
    unfold undo
    rw [mul_sub,mul]
    linarith
  · rw [eq]
    refine le_trans (undo_mono L (hτ s)) ?_
    unfold undo
    rw [mul_add,mul]
    linarith

variable [Nonempty A] [Nonempty B]

theorem state_game {n : ℕ} (L : ℕ) (S : Stopping (Fin n) A B) (i : Fin n) :
    HasValue (score L S.original (amount S.pay) i)
      (undo L (Priority.lower S.original S.pay i)) := by
  apply change_units L (Priority.payoff S.original S.pay i)
  · exact fun σ τ => score_eq L _ _ _ σ τ (Priority.limits (play S.original σ τ) S.pay S.range i)
  rw [(S.determined i).1]
  intro ε he
  have v := S.guarantees (k:=n) (x:=0) le_rfl (fun _ => ⟨le_rfl,zero_le_one⟩)
  have e : Priority.reward n S.pay 0 = S.pay := funext fun j => if_pos j.isLt
  rw [S.arena_full,e] at v
  obtain ⟨⟨σ,hσ⟩,⟨τ,hτ⟩⟩ := v ε he
  exact ⟨⟨σ,hσ i⟩,⟨τ,hτ i⟩⟩

theorem edge_game {m : ℕ} (L : ℕ) (R : Transfer.Labels I A B m) (H : Game I A B) (i : I) :
    HasValue (score L H (Transfer.amount R) i) (undo L (Transfer.lower R H i)) := by
  apply change_units L (Transfer.payoff R H i)
  · exact fun σ τ => score_eq L _ _ _ σ τ (Transfer.limits R H i σ τ)
  rw [(Transfer.values R H i).1]
  intro ε he
  obtain ⟨⟨σ,hσ⟩,⟨τ,hτ⟩⟩ := Transfer.guarantees R H he
  have d := (Transfer.expanded R H).determined (Transfer.old R i)
  exact ⟨⟨σ,hσ i⟩,⟨τ,fun s => (hτ i s).trans_eq (congrArg (· + ε) (d.2.trans d.1.symm))⟩⟩

end
end PriceGames.Priority.Signed
