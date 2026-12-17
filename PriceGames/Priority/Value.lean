import PriceGames.Priority.Strategy
import PriceGames.Priority.Expectation
import PriceGames.Priority.Discount
import PriceGames.Foundations.Saddle

/-!
# The value of a priority game

For the game of Karelović and Zielonka with the first k ranks active,
higher states are absorbing with the specified terminal reward. We prove
the value identity for every k, including the infinite game with k = n.
Strategies can depend on the entire history of states and action pairs.
-/
noncomputable section
namespace PriceGames.Priority
open Play Ordered

variable {n k : ℕ} {A B : Type*} {r x : Fin n → ℝ}

/-- Reward at rank i. Ranks beyond the first k are terminal. -/
def reward (k : ℕ) (r x : Fin n → ℝ) (i : Fin n) := if i.val < k then r i else x i

theorem reward_unit (k : ℕ) (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (i : Fin n) : 0 ≤ reward k r x i ∧ reward k r x i ≤ 1 := by
  unfold reward; split
  · exact hr i
  · exact hx i

namespace Strategy
variable {F : (Fin n → ℝ) → Fin n → ℝ} {a : Plan n}

/-- Certificates use just the states preceding the current state. -/
def past : Hist (Fin n) A B → List (Fin n)
  | .root _ => []
  | .snoc h _ => h.state :: past h

def quote (a : Plan n) (k : ℕ) (x : Fin n → ℝ) (h : List (Fin n)) : Fin n → ℝ :=
  reward k (a.promise h) x

def process (a : Plan n) (k : ℕ) (x : Fin n → ℝ) : Window.Process (Fin n) A B :=
  fun h => quote a k x (past h) h.state

theorem Valid.raise (va : Valid F r k x a) (h : List (Fin n)) (i : Fin n) :
    a.promise h i ≤ quote a k x h i := by
  unfold quote reward
  split
  · exact le_rfl
  · exact va.stop h i (by omega)

theorem Valid.local_bound (va : Valid F r k x a) (H : Hyp F r)
    (h : List (Fin n)) (i : Fin n) (hi : i.val < k) :
    quote a k x h i ≤ F (quote a k x (i :: h)) i := by
  have le := H.stable (a.promise (i :: h)) (quote a k x (i :: h)) 0 le_rfl
    (fun j => by rw [add_zero]; exact va.raise _ _) i
  rw [add_zero] at le
  simp only [quote,reward,if_pos hi]
  exact (va.move h i hi).trans le

/-- Once higher states no longer occur, the counter at the highest
recurring rank is nonincreasing. At a visit after it has reached its
minimum the promised value cannot exceed the reward. -/
theorem Valid.sound (va : Valid F r k x a) {i : Fin n} (s : Branch A B i) (m : ℕ) :
    ∃ t ≥ m, process a k x (s.hist t) ≤ Path.payoff (reward k r x) s.state := by
  classical
  let j := Path.last s.state
  have last := Path.last_spec s.state
  by_cases hj : j.val < k
  · obtain ⟨l,tail⟩ := Path.tail s.state
    let fuel := fun t => a.left (past (s.hist t)) j
    have step (t : ℕ) (ht : l ≤ t) : fuel (t+1) ≤ fuel t := by
      obtain ⟨z,eq⟩ := s.step t
      unfold fuel
      rw [eq,past]
      exact va.low _ j (s.state t) hj (last.2 (tail t ht))
    let P := fun q : ℕ => ∃ t ≥ max m l, fuel t = q
    have ex : ∃ q, P q := ⟨fuel (max m l),max m l,le_rfl,rfl⟩
    obtain ⟨u,hu,eu⟩ := Nat.find_spec ex
    obtain ⟨t,ht,ej⟩ := last.1 u
    have le : fuel t ≤ fuel u := by
      clear ej
      induction t,ht using Nat.le_induction with
      | base => exact le_rfl
      | succ t ht ih => exact (step t ((le_max_right _ _).trans (hu.trans ht))).trans ih
    have stop : fuel t ≤ fuel (t+1) := by
      rw [eu] at le
      exact le.trans (Nat.find_min' ex (show P (fuel (t+1)) from
        ⟨t+1,(hu.trans ht).trans (Nat.le_succ t),rfl⟩))
    have e : (s.hist t).state = j := ej
    refine ⟨t,(le_max_left _ _).trans (hu.trans ht),?_⟩
    change quote a k x (past (s.hist t)) (s.hist t).state ≤ reward k r x j
    simp only [e,quote,reward,if_pos hj]
    by_contra! bad
    obtain ⟨z,eq⟩ := s.step t
    unfold fuel at stop
    rw [eq,past,e] at stop
    exact (not_lt_of_ge stop) (va.spend _ _ hj bad)
  · obtain ⟨t,ht,ej⟩ := last.1 m
    refine ⟨t,ht,?_⟩
    have e : (s.hist t).state = j := ej
    change quote a k x (past (s.hist t)) (s.hist t).state ≤ reward k r x j
    simp only [e,quote,reward,if_neg hj,le_refl]

end Strategy

section Local
variable [Fintype A] [Fintype B]

private def matrix (G : Game (Fin n) A B) (X : Window.Process (Fin n) A B)
    (h : Hist (Fin n) A B) (a : A) (b : B) :=
  (G.next h.state a b).avg fun j => X (h.snoc (a,b,j))

variable [Nonempty A] [Nonempty B] {G : Game (Fin n) A B} {X : Window.Process (Fin n) A B}

private theorem use_row (ok : ∀ h, X h ≤ Matrix.val (matrix G X h)) :
    ∃ σ, ∀ τ, Window.Sub (play G σ τ) X := by
  choose σ hσ using fun h => Matrix.optimal_row (matrix G X h)
  refine ⟨σ,fun τ h => (ok h).trans ?_⟩
  change _ ≤ (σ h).avg (fun a => (τ h).avg (matrix G X h a))
  rw [Mix.comm]
  exact (τ h).lower (hσ h)

private theorem use_column (ok : ∀ h, Matrix.val (matrix G (fun u => 1-X u) h) ≤ 1-X h) :
    ∃ τ, ∀ σ, Window.Sub (play G σ τ) X := by
  choose τ hτ using fun h => Matrix.optimal_column (matrix G (fun u => 1-X u) h)
  refine ⟨τ,fun σ h => ?_⟩
  have upper := (σ h).upper (hτ h)
  have le : (play G σ τ h).avg (fun z => 1-X (h.snoc z)) ≤ 1-X h := upper.trans (ok h)
  rw [Expect.sub (play G σ τ h) (fun _ => 1) (fun z => X (h.snoc z)),Expect.const] at le
  unfold Window.next
  linarith

end Local

namespace Stopping
open Strategy

variable (S : Stopping (Fin n) A B)

/-- The first k states are active. Reaching any other state gives a
constant continuation, represented by an absorbing self-loop. -/
def arena (k : ℕ) : Game (Fin n) A B where
  next i a b := if i.val < k then S.next i a b else Mix.pure i
  reward i _ _ := S.pay i
  range i _ _ := S.range i

theorem arena_full : S.arena n = S.original := by
  simp only [arena,Fin.isLt,if_true,original]

variable [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

private theorem one_step (h : Hist (Fin n) A B) (X : Window.Process (Fin n) A B)
    (w : Fin n → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1)
    (e : ∀ a b j, X (h.snoc (a,b,j)) = w j) :
    Matrix.val (matrix (S.arena k) X h) =
      if h.state.val < k then S.Fc w h.state else w h.state := by
  have cl : (fun j => max 0 (min 1 (w j))) = w := funext fun j => by
    rw [min_eq_right (hw j).2,max_eq_right (hw j).1]
  unfold matrix
  by_cases lt : h.state.val < k
  · simp only [arena,if_pos lt,e,Fc,cl,F]
  · simp only [arena,if_neg lt,e,Mix.avg_pure,Matrix.constant]

private theorem lower_plan (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) {a : Plan n}
    (va : Valid S.Fc S.pay k x a) :
    ∃ σ, ∀ τ, Window.Sub (play (S.arena k) σ τ) (process a k x) := by
  apply use_row
  intro h
  let l := past h
  let w := quote a k x (h.state :: l)
  have hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1 := reward_unit _ (va.unit _) hx
  rw [S.one_step h _ w hw (fun _ _ _ => rfl)]
  split
  · rename_i lt
    exact va.local_bound S.hyp l h.state lt
  · rename_i ge
    simp only [process,w,quote,reward,if_neg ge,le_refl]

private theorem upper_plan (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) {a : Plan n}
    (va : Valid (dual S.Fc) (Strategy.flip S.pay) k (Strategy.flip x) a) :
    ∃ τ, ∀ σ, Window.Sub (play (S.arena k) σ τ) (process a k (Strategy.flip x)) := by
  apply use_column
  intro h
  let l := past h
  let w := quote a k (Strategy.flip x) (h.state :: l)
  have hu : ∀ j, 0 ≤ w j ∧ w j ≤ 1 :=
    reward_unit _ (va.unit _) (fun j => by unfold Strategy.flip; constructor <;> linarith [hx j])
  have hw : ∀ j, 0 ≤ Strategy.flip w j ∧ Strategy.flip w j ≤ 1 :=
    fun j => by unfold Strategy.flip; constructor <;> linarith [hu j]
  rw [S.one_step h _ (Strategy.flip w) hw (fun _ _ _ => rfl)]
  split
  · rename_i lt
    have le := va.local_bound (dual_hyp S.hyp) l h.state lt
    change quote a k (Strategy.flip x) l h.state ≤ 1 - S.Fc (Strategy.flip w) h.state at le
    change _ ≤ 1 - quote a k (Strategy.flip x) l h.state
    linarith
  · rename_i ge
    simp only [process,Strategy.flip,w,quote,reward,if_neg ge,le_refl]

end Stopping

variable [Fintype A] [Fintype B]

/-- Payoff of a pair of unrestricted behavioural strategies. -/
def payoff (G : Game (Fin n) A B) (r : Fin n → ℝ) (i : Fin n)
    (σ : Play.Max (Fin n) A B) (τ : Play.Min (Fin n) A B) :=
  expected (play G σ τ) r i

def lower (G : Game (Fin n) A B) (r : Fin n → ℝ) (i : Fin n) :=
  sSup {t : ℝ | ∃ σ, ∀ τ, t ≤ payoff G r i σ τ}

def upper (G : Game (Fin n) A B) (r : Fin n → ℝ) (i : Fin n) :=
  sInf {t : ℝ | ∃ τ, ∀ σ, payoff G r i σ τ ≤ t}

def Guarantees (G : Game (Fin n) A B) (r v : Fin n → ℝ) :=
  ∀ ε : ℝ, 0 < ε →
    (∃ σ, ∀ i τ, v i - ε ≤ payoff G r i σ τ) ∧
    (∃ τ, ∀ i σ, payoff G r i σ τ ≤ v i + ε)

/-- The same order argument applies to state and transition payoffs. -/
theorem game_value {M N : Type*} (f : M → N → ℝ) {v : ℝ}
    (hv : ∀ ε : ℝ, 0 < ε → (∃ σ, ∀ τ, v - ε ≤ f σ τ) ∧ (∃ τ, ∀ σ, f σ τ ≤ v + ε)) :
    sSup {t : ℝ | ∃ σ, ∀ τ, t ≤ f σ τ} = v ∧ sInf {t : ℝ | ∃ τ, ∀ σ, f σ τ ≤ t} = v := by
  let L := {t : ℝ | ∃ σ, ∀ τ, t ≤ f σ τ}
  let U := {t : ℝ | ∃ τ, ∀ σ, f σ τ ≤ t}
  have both (ε : ℝ) (he : 0 < ε) : v - ε ∈ L ∧ v + ε ∈ U := hv ε he
  have le {a b : ℝ} (x : a ∈ L) (y : b ∈ U) : a ≤ b := by
    obtain ⟨σ,s⟩ := x
    obtain ⟨τ,t⟩ := y
    exact (s τ).trans (t σ)
  obtain ⟨a,b⟩ := both 1 one_pos
  have hL : BddAbove L := ⟨_,fun _ h => le h b⟩
  have hU : BddBelow U := ⟨_,fun _ h => le a h⟩
  have join : sSup L ≤ sInf U := csSup_le ⟨_,a⟩ fun _ l => le_csInf ⟨_,b⟩ fun _ u => le l u
  have l : v ≤ sSup L := le_of_forall_pos_le_add fun ε he =>
    sub_le_iff_le_add.mp (le_csSup hL (both ε he).1)
  have u : sInf U ≤ v := le_of_forall_pos_le_add fun ε he =>
    csInf_le hU (both ε he).2
  exact ⟨le_antisymm (join.trans u) l,le_antisymm u (l.trans join)⟩

theorem Guarantees.values {G : Game (Fin n) A B} {v : Fin n → ℝ}
    (hv : Guarantees G r v) (i : Fin n) :
    lower G r i = v i ∧ upper G r i = v i := by
  apply game_value (payoff G r i)
  intro ε he
  obtain ⟨⟨σ,hσ⟩,⟨τ,hτ⟩⟩ := hv ε he
  exact ⟨⟨σ,hσ i⟩,⟨τ,hτ i⟩⟩

/-- Action pairs give the same successor law. The actions themselves
are still recorded in histories. -/
def Inert (G : Game (Fin n) A B) (i : Fin n) :=
  ∀ a b c d, G.next i a b = G.next i c d

open Classical in
private def force {C : Type*} [Fintype C] (G : Game (Fin n) A B) (d : C)
    (σ : Hist (Fin n) A B → Mix C) (h : Hist (Fin n) A B) : Mix C :=
  if Inert G h.state then Mix.pure d else σ h

namespace Stopping
open Strategy
variable [Nonempty A] [Nonempty B] (S : Stopping (Fin n) A B)

/-- The certificate looks only at states, so the one-step estimate at
an inert state holds for every pair of mixed actions. -/
private theorem same_next {G : Game (Fin n) A B} {p : Plan n} {l : ℕ} {y : Fin n → ℝ}
    {h : Hist (Fin n) A B} (H : Inert G h.state)
    {σ σ' : Play.Max (Fin n) A B} {τ τ' : Play.Min (Fin n) A B} :
    Window.next (play G σ τ) (process p l y) h =
    Window.next (play G σ' τ') (process p l y) h := by
  have eq (a b) := H a b (Classical.arbitrary A) (Classical.arbitrary B)
  simp only [Window.next,play_eq,eq]
  simp only [process,past,Hist.state,Mix.const]

/-- Each player can prescribe a fixed move at every inert state and
still secure the same bound against an unrestricted opponent. -/
theorem forced (d : A) (e : B) (hk : k ≤ n) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    (∃ σ : Play.Max (Fin n) A B, (∀ h : Hist (Fin n) A B, Inert (S.arena k) h.state → σ h = Mix.pure d) ∧
      ∀ i τ, V S.Fc S.pay k x i - ε ≤ payoff (S.arena k) (reward k S.pay x) i σ τ) ∧
    (∃ τ : Play.Min (Fin n) A B, (∀ h : Hist (Fin n) A B, Inert (S.arena k) h.state → τ h = Mix.pure e) ∧
      ∀ i σ, payoff (S.arena k) (reward k S.pay x) i σ τ ≤ V S.Fc S.pay k x i + ε) := by
  let R := reward k S.pay x
  have hr : ∀ i, 0 ≤ R i ∧ R i ≤ 1 := reward_unit k S.range hx
  constructor
  · obtain ⟨a,va,sa⟩ := Strategy.build S.hyp hk hx he
    obtain ⟨σ,hs⟩ := S.lower_plan hx va
    let σ' := force (S.arena k) d σ
    have hs' (τ) : Window.Sub (play (S.arena k) σ' τ) (process a k x) := by
      intro h
      refine (hs τ h).trans_eq ?_
      by_cases H : Inert (S.arena k) h.state
      · exact same_next H
      · simp only [Window.next,play_eq,σ',force,if_neg H]
    refine ⟨σ',fun h H => if_pos H,fun i τ => ?_⟩
    have sound (s : Branch A B i) (m : ℕ) : ∃ t ≥ m,
        process a k x (s.hist t) ≤ 0 + label R (Path.last s.state) - rank (Path.last s.state) := by
      obtain ⟨t,ht,le⟩ := va.sound s m
      refine ⟨t,ht,?_⟩
      change _ ≤ R (Path.last s.state) at le
      unfold label
      linarith
    have le := Priority.compare (play (S.arena k) σ' τ) i (label_bounds R hr) rank_bounds
      rank_mono (hs' τ) sound
    rw [zero_add] at le
    exact ((sub_le_iff_le_add.mpr (sa i)).trans (va.raise [] i)).trans le
  · have hu : ∀ i, 0 ≤ Strategy.flip x i ∧ Strategy.flip x i ≤ 1 :=
      fun i => by unfold Strategy.flip; constructor <;> linarith [hx i]
    obtain ⟨a,va,sa⟩ := Strategy.build (dual_hyp S.hyp) hk hu he
    obtain ⟨τ,ht⟩ := S.upper_plan hx va
    let τ' := force (S.arena k) e τ
    have ht' (σ) : Window.Sub (play (S.arena k) σ τ') (process a k (Strategy.flip x)) := by
      intro h
      refine (ht σ h).trans_eq ?_
      by_cases H : Inert (S.arena k) h.state
      · exact same_next H
      · simp only [Window.next,play_eq,τ',force,if_neg H]
    refine ⟨τ',fun h H => if_pos H,fun i σ => ?_⟩
    have sound (s : Branch A B i) (m : ℕ) : ∃ t ≥ m,
        process a k (Strategy.flip x) (s.hist t) ≤
          1 + rank (Path.last s.state) - label R (Path.last s.state) := by
      obtain ⟨t,ht',le⟩ := va.sound s m
      refine ⟨t,ht',le.trans_eq ?_⟩
      simp only [Path.payoff,label,R,reward,Strategy.flip]
      split <;> ring
    let p := play (S.arena k) σ τ'
    have le := Priority.compare p i rank_bounds (label_bounds R hr) (label_mono R hr)
      (ht' σ) sound
    have boot := (sa i).trans (add_le_add (va.raise [] i) (le_refl ε))
    rw [dual_V S.hyp] at boot
    change 1 - V S.Fc S.pay k x i ≤ process a k (Strategy.flip x) (A:=A) (B:=B) (.root i) + ε at boot
    change Window.value p (label R) (.root i) - Window.value p rank (.root i) ≤ _
    linarith only [boot,le]

/-- Both players have a strategy for the whole vector of initial states.
Neither player needs the opponent's strategy or an end time. -/
theorem guarantees (hk : k ≤ n) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    Guarantees (S.arena k) (reward k S.pay x) (V S.Fc S.pay k x) := by
  intro ε he
  obtain ⟨⟨σ,_,hσ⟩,⟨τ,_,hτ⟩⟩ := S.forced (Classical.arbitrary A) (Classical.arbitrary B) hk hx he
  exact ⟨⟨σ,hσ⟩,⟨τ,hτ⟩⟩

/-- Karelović and Zielonka, Theorem 11, with ranks numbered from zero. -/
theorem identification (hk : k ≤ n) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (i : Fin n) :
    lower (S.arena k) (reward k S.pay x) i = V S.Fc S.pay k x i ∧
    upper (S.arena k) (reward k S.pay x) i = V S.Fc S.pay k x i :=
  (S.guarantees hk hx).values i

/-- In the unstopped game the lower value, upper value and the nested
nearest fixed point recursion coincide. -/
theorem determined (i : Fin n) :
    lower S.original S.pay i = V S.Fc S.pay n 0 i ∧
    upper S.original S.pay i = V S.Fc S.pay n 0 i := by
  have h := S.identification (k:=n) (x:=0) le_rfl (fun _ => ⟨le_rfl,zero_le_one⟩) i
  have eq : reward n S.pay 0 = S.pay := funext fun j => if_pos j.isLt
  rwa [S.arena_full,eq] at h

end Stopping

namespace Stopping
open Discount
variable [Nonempty A] [Nonempty B] [NeZero n] (S : Stopping (Fin n) A B)

/-- The end-to-end error bound with the actual game value as the target. -/
theorem approximate_value [LinearOrder (Fin n ⊕ Fin n)] [LinearOrder B]
    (first : B) {N : ℕ} (h : Input.Common N S.original) (a : ℕ) (i : Fin n) :
    let m := degree n (Fintype.card A)
    let T := threshold n (Fintype.card A) N (a+1)
    let M := exponent m T n
    let G := (S.scheduled m T).game
    |(Rises.Unit.answer first G (N*2^M) M (a+1) (.inl i) : ℝ) * bits (a+1+3)
      - lower S.original S.pay i| ≤ bits a := by
  rw [(S.determined i).1]
  exact S.approximate first h a i

end Stopping

end PriceGames.Priority
