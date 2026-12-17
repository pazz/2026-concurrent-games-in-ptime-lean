import PriceGames.BitCost.RationalLabels

/-! State names carry no strategic information. Rename the entire
observed history, keeping both actions, and transport its finite law. -/
noncomputable section
namespace PriceGames.Priority.Rename
open Play Filter Unranked
open scoped Topology

variable {I A B : Type} (e : I ≃ I)

def move (z : Move I A B) : Move I A B := (z.1,z.2.1,e z.2.2)

def history : Hist I A B → Hist I A B
  | .root i => .root (e i)
  | .snoc h z => .snoc (history h) (move e z)

theorem state (h : Hist I A B) : (history e h).state = e h.state := by
  cases h <;> rfl

theorem inverse (h : Hist I A B) : history e.symm (history e h) = h := by
  induction h with
  | root i => simp [history]
  | snoc h z ih => simp [history,move,ih]

/-- Pull back a strategy along the inverse renaming. -/
def strategy {X : Type} : (Hist I A B → X) ≃ (Hist I A B → X) where
  toFun σ := σ ∘ history e.symm
  invFun σ := σ ∘ history e
  left_inv σ := funext fun h => congrArg σ (inverse e h)
  right_inv σ := funext fun h => congrArg σ (inverse e.symm h)

def branch {i : I} (s : Branch A B i) : Branch A B (e i) where
  hist t := history e (s.hist t)
  start := by rw [s.start]; rfl
  step t := by
    obtain ⟨z,hz⟩ := s.step t
    exact ⟨move e z,by rw [hz]; rfl⟩

theorem branch_state {i : I} (s : Branch A B i) : (branch e s).state = e ∘ s.state :=
  funext fun t => state e (s.hist t)

variable [Fintype I] {G H : Game I A B}

def Carries (G H : Game I A B) : Prop :=
  ∀ i a b j, (H.next (e i) a b).prob (e j) = (G.next i a b).prob j

theorem jump (he : Carries e G H) (i : I) (a : A) (b : B) (f : I → ℝ) :
    (H.next (e i) a b).avg f = (G.next i a b).avg (f ∘ e) := by
  unfold Mix.avg
  rw [← e.sum_comp (fun j => (H.next (e i) a b).prob j * f j)]
  simp only [he i a b,Function.comp_apply]

variable [Fintype A] [Fintype B]

theorem step (he : Carries e G H) (σ : Play.Max I A B) (τ : Play.Min I A B)
    (h : Hist I A B) (f : Move I A B → ℝ) :
    (play H (strategy e σ) (strategy e τ) (history e h)).avg f =
      (play G σ τ h).avg (f ∘ move e) := by
  rw [play_eq,play_eq,state]
  simp only [strategy,Equiv.coe_fn_mk,Function.comp_apply,inverse]
  congr 1
  funext a
  congr 1
  funext b
  exact jump e he _ _ _ (fun j => f (a,b,j))

theorem law_eq (he : Carries e G H) (σ : Play.Max I A B) (τ : Play.Min I A B)
    (i : I) (t : ℕ) (f : Hist I A B → ℝ) :
    (law (play H (strategy e σ) (strategy e τ)) (e i) t).avg f =
      (law (play G σ τ) i t).avg (f ∘ history e) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [Play.next,ih,Play.next]
    congr 1
    funext h
    exact step e he σ τ h (fun z => f ((history e h).snoc z))

/-- Payoff preservation for all profiles transfers both strategic values. -/
theorem transfer {M N : Type} (x : M ≃ M) (y : N ≃ N) (f g : M → N → ℝ)
    (ok : ∀ σ τ, g (x σ) (y τ) = f σ τ) {v : ℝ} (h : Signed.HasValue g v) :
    Signed.HasValue f v := by
  have a : {c : ℝ | ∃ σ, ∀ τ, c ≤ f σ τ} = {c : ℝ | ∃ σ, ∀ τ, c ≤ g σ τ} := by
    ext c
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨σ,hσ⟩
      refine ⟨x σ,fun t => ?_⟩
      obtain ⟨τ,rfl⟩ := y.surjective t
      rw [ok]; exact hσ τ
    · rintro ⟨σ,hσ⟩
      obtain ⟨s,rfl⟩ := x.surjective σ
      exact ⟨s,fun τ => (hσ (y τ)).trans_eq (ok s τ)⟩
  have b : {c : ℝ | ∃ τ, ∀ σ, f σ τ ≤ c} = {c : ℝ | ∃ τ, ∀ σ, g σ τ ≤ c} := by
    ext c
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨τ,hτ⟩
      refine ⟨y τ,fun s => ?_⟩
      obtain ⟨σ,rfl⟩ := x.surjective s
      rw [ok]; exact hτ σ
    · rintro ⟨τ,hτ⟩
      obtain ⟨t,rfl⟩ := y.surjective τ
      exact ⟨t,fun σ => (ok σ t).symm.trans_le (hτ (x σ))⟩
  rw [Signed.HasValue,a,b]
  exact h

section Raw

variable {o : Sorting.Objective} {q : Packet}
  {P : Game q.1.1.I q.1.1.A q.1.1.B} (h : Valid o q P)

theorem carries_game : Carries (stateOrder o q) P (stateGame h).original := by
  intro i a b j
  simp only [Stopping.original,stateGame,Equiv.symm_apply_apply]

/-- Evaluate the rank window on an original history. Only its states
are renamed. Strategies and the probability law stay on the input game. -/
def window (m : ℕ) (a : Hist q.1.1.I q.1.1.A q.1.1.B) :=
  amount (stateGame h).pay m (history (stateOrder o q) a)

def original (i : q.1.1.I) (σ : Play.Max q.1.1.I q.1.1.A q.1.1.B)
    (τ : Play.Min q.1.1.I q.1.1.A q.1.1.B) :=
  limUnder atTop fun m => limUnder atTop fun t => (law (play P σ τ) i t).avg (window h m)

theorem realised {i : q.1.1.I} (s : Branch q.1.1.A q.1.1.B i) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ t : ℕ in atTop,
      o.Spec (stateField q ∘ s.state) (window h m (s.hist t)) := by
  have r := Priority.realised (stateGame h).pay (stateGame h).range (branch (stateOrder o q) s)
  rw [branch_state] at r
  refine r.mono (fun m hm => hm.mono (fun t ht => ?_))
  change window h m (s.hist t) = _ at ht
  rw [ht]
  exact state_paths h s.state

theorem payoff_eq (i : q.1.1.I) (σ : Play.Max q.1.1.I q.1.1.A q.1.1.B)
    (τ : Play.Min q.1.1.I q.1.1.A q.1.1.B) :
    let u := stateOrder o q
    let S := stateGame h
    Priority.payoff S.original S.pay (u i) (strategy u σ) (strategy u τ) =
      original h i σ τ := by
  intro u S
  obtain ⟨w,hw,hl⟩ := Priority.limits (play S.original (strategy u σ) (strategy u τ))
    S.pay S.range (u i)
  have eq (m : ℕ) :
      limUnder atTop (fun t => (law (play P σ τ) i t).avg (window h m)) = w m := by
    have r := hw m
    simp only [S,u,law_eq _ (carries_game h)] at r
    exact r.limUnder_eq
  unfold original
  simp only [eq]
  exact hl.limUnder_eq.symm

def lower (i : q.1.1.I) := sSup {c : ℝ | ∃ σ, ∀ τ, c ≤ original h i σ τ}
def upper (i : q.1.1.I) := sInf {c : ℝ | ∃ τ, ∀ σ, original h i σ τ ≤ c}

theorem values (i : q.1.1.I) :
    let S := stateGame h
    let v := Priority.lower S.original S.pay (stateOrder o q i)
    lower h i = v ∧ upper h i = v := by
  intro S v
  have eq := S.determined (stateOrder o q i)
  exact transfer (strategy (stateOrder o q)) (strategy (stateOrder o q)) _ _
    (payoff_eq h i) ⟨rfl,eq.2.trans eq.1.symm⟩

theorem state_value : (Unranked.states o).Solves q (lower h) := by
  rw [funext fun i => (values h i).1]
  exact Unranked.state_value h

end Raw

section SignedLabels

variable {q : Packet} {P : Game q.1.1.I q.1.1.A q.1.1.B}
  (k : Signed.Kind) (h : Signed.Admissible q P)

theorem signed_realised {i : q.1.1.I} (s : Branch q.1.1.A q.1.1.B i) :
    ∀ᶠ m : ℕ in atTop, ∀ᶠ t : ℕ in atTop,
      Signed.undo (length q) (window (q:=Signed.normalize q) (Signed.normalized k h) m (s.hist t)) =
        Signed.limit k (Signed.value ∘ stateField q ∘ s.state) := by
  refine (realised (Signed.normalized k h) s).mono fun m hm => hm.mono fun t ht => ?_
  exact (Signed.path (length q) k (stateField q ∘ s.state)
    (fun t => field_size q (s.state t,0,0,none))
    (fun t => h.pos (s.state t,0,0,none)) ht).symm

theorem signed_value :
    Signed.Solves (Signed.states k) q
      (Signed.score (length q) P (window (q:=Signed.normalize q) (Signed.normalized k h))) := by
  let u := stateOrder (Signed.obj k) (Signed.normalize q)
  let S := stateGame (Signed.normalized k h)
  obtain ⟨bound,a,out,rd,sz,ok⟩ := Signed.state_value k h
  refine ⟨bound,a,out,rd,sz,fun i => ?_⟩
  obtain ⟨v,hv,err⟩ := ok i
  refine ⟨v,transfer (strategy u) (strategy u) _
    (Signed.score (length q) S.original (amount S.pay) (u i)) ?_ hv,err⟩
  intro σ τ
  unfold Signed.score
  simp only [S,u,law_eq _ (carries_game (q:=Signed.normalize q) (Signed.normalized k h))]
  rfl

end SignedLabels
end PriceGames.Priority.Rename
