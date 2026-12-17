import PriceGames.Priority.Value

/-!
# Transition labels (Appendix C.1)

An edge records the source, both actions and the destination. A ranking
of the edges breaks ties in the objective. We number the original states
first, followed by the edges. The finite law at time 2t is the image of
the original law at time t under insertion of the t intermediate steps.

The common action sets in Game make even the intermediate moves visible.
We compare profiles that take specified pure actions on those steps.
Stopping.forced lets each player enforce its bound under that restriction,
even when the other player is unrestricted.
-/
noncomputable section
namespace PriceGames.Priority.Transfer
open Play Filter Topology

variable {I A B : Type*} {m : ℕ}

abbrev Edge (I A B : Type*) := I × A × B × I

/-- The ranking and the bounded reward of each transition. -/
structure Labels (I A B : Type*) (m : ℕ) [Fintype I] where
  order : Edge I A B ≃ Fin m
  pay : Edge I A B → ℝ
  range : ∀ z, 0 ≤ pay z ∧ pay z ≤ 1
  /-- Original states lie below all edge ranks. A table can use its own numbering. -/
  number : I ≃ Fin (Fintype.card I) := Fintype.equivFin I

variable [Fintype I] (L : Labels I A B m)

abbrev State (I : Type*) [Fintype I] (m : ℕ) := Fin (Fintype.card I + m)

def code : I ⊕ Edge I A B ≃ State I m :=
  (L.number.sumCongr L.order).trans finSumFinEquiv

def old (i : I) := code L (.inl i)
def tag (z : Edge I A B) := code L (.inr z)

@[simp] theorem decode_old (i : I) : (code L).symm (old L i) = .inl i :=
  (code L).symm_apply_apply _

@[simp] theorem decode_tag (z : Edge I A B) : (code L).symm (tag L z) = .inr z :=
  (code L).symm_apply_apply _

theorem below (i : I) (z : Edge I A B) : old L i < tag L z := by
  simp only [old,tag,code,Equiv.trans_apply,Equiv.sumCongr_apply,
    Sum.map_inl,Sum.map_inr,finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,
    Fin.lt_def]
  exact (L.number i).isLt.trans_le (Nat.le_add_right _ (L.order z).val)

def prizes (j : State I m) : ℝ := Sum.elim (fun _ => 0) L.pay ((code L).symm j)

theorem prizes_unit (j : State I m) : 0 ≤ prizes L j ∧ prizes L j ≤ 1 := by
  unfold prizes
  cases (code L).symm j with
  | inl _ => exact ⟨le_rfl,zero_le_one⟩
  | inr z => exact L.range z

private def push {n : ℕ} (x : Mix I) (f : I → Fin n) : Mix (Fin n) where
  prob s := ∑ j, if f j = s then x.prob j else 0
  pos _ := Finset.sum_nonneg fun j _ => by split <;> simp [x.pos j]
  mass := by rw [Finset.sum_comm]; simpa using x.mass

private theorem avg_push {n : ℕ} (x : Mix I) (f : I → Fin n) (g : Fin n → ℝ) :
    (push x f).avg g = x.avg fun j => g (f j) := by
  simp only [push,Mix.avg,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

variable (G : Game I A B)

/-- First sample the successor, then move deterministically to it. -/
def expanded : Stopping (State I m) A B where
  next s a b := match (code L).symm s with
    | .inl i => push (G.next i a b) (fun j => tag L (i,a,b,j))
    | .inr z => Mix.pure (old L z.2.2.2)
  pay := prizes L
  range := prizes_unit L
  jump _ := 0
  jump_range _ := ⟨le_rfl,zero_le_one⟩

private theorem from_old (i : I) (a : A) (b : B) :
    (expanded L G).original.next (old L i) a b =
      push (G.next i a b) (fun j => tag L (i,a,b,j)) := by
  simp [Stopping.original,expanded]

private theorem from_tag (z : Edge I A B) (a : A) (b : B) :
    (expanded L G).original.next (tag L z) a b = Mix.pure (old L z.2.2.2) := by
  simp [Stopping.original,expanded]

theorem inert (z : Edge I A B) : Inert (expanded L G).original (tag L z) := by
  intro a b c d
  rw [from_tag,from_tag]

section Denominator
variable {N : ℕ}

private theorem push_common {n : ℕ} (x : Mix I) (f : I → Fin n)
    (h : ∀ j, ∃ c : ℕ, (N:ℝ) * x.prob j = c) (s : Fin n) :
    ∃ c : ℕ, (N:ℝ) * (push x f).prob s = c := by
  choose c hc using h
  refine ⟨∑ j, if f j = s then c j else 0, ?_⟩
  simp only [push,Finset.mul_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp [hc]

/-- The same denominator works after insertion. Only the original
transition probabilities and the edge rewards matter. -/
theorem common (pos : 0 < N)
    (hn : ∀ i a b j, ∃ c : ℕ, (N:ℝ) * (G.next i a b).prob j = c)
    (hr : ∀ z, ∃ c : ℕ, (N:ℝ) * L.pay z = c) :
    Input.Common N (expanded L G).original := by
  refine ⟨pos,?_,?_⟩
  · intro s a b j
    obtain ⟨i|z,rfl⟩ := (code L).surjective s
    · change ∃ c : ℕ, (N:ℝ) * ((expanded L G).original.next (old L i) a b).prob j = c
      rw [from_old]
      exact push_common _ _ (hn i a b) j
    · change ∃ c : ℕ, (N:ℝ) * ((expanded L G).original.next (tag L z) a b).prob j = c
      rw [from_tag]
      simp only [Mix.pure]
      split
      · exact ⟨N,mul_one _⟩
      · exact ⟨0,by simp⟩
  · intro s _ _
    change ∃ c : ℕ, (N:ℝ) * prizes L s = c
    unfold prizes
    cases (code L).symm s with
    | inl _ => exact ⟨0,by simp⟩
    | inr z => exact hr z

end Denominator

variable (d : A) (e : B)

/-- Insert a state and a fixed pair of moves after each transition. -/
def insert : Hist I A B → Hist (State I m) A B
  | .root i => .root (old L i)
  | .snoc h (a,b,j) =>
    ((insert h).snoc (a,b,tag L (h.state,a,b,j))).snoc (d,e,old L j)

/-- At a transition state the observed actions and the sampled successor
are already known. The following deterministic step adds no information. -/
def erase : Hist (State I m) A B → Hist I A B
  | .root i => .root (Sum.elim id Prod.fst ((code L).symm i))
  | .snoc h (a,b,j) => match (code L).symm j with
    | .inl _ => erase h
    | .inr z => (erase h).snoc (a,b,z.2.2.2)

theorem erase_insert (h : Hist I A B) : erase L (insert L d e h) = h := by
  induction h with
  | root i => simp [insert,erase]
  | snoc h z ih => rcases z with ⟨a,b,j⟩; simp [insert,erase,ih]

private theorem state (h : Hist I A B) : (insert L d e h).state = old L h.state := by
  cases h <;> rfl

private theorem len (h : Hist I A B) : (insert L d e h).len = 2*h.len := by
  induction h with
  | root _ => rfl
  | snoc h z ih => rcases z with ⟨a,b,j⟩; simp [insert,Hist.len,ih,Nat.mul_succ]

section Strategies
variable {C : Type*} [Fintype C]

def restrictTo (σ : Hist (State I m) A B → Mix C) (h : Hist I A B) :=
  σ (insert L d e h)

def extend (c : C) (σ : Hist I A B → Mix C) (h : Hist (State I m) A B) :=
  Sum.elim (fun _ => σ (erase L h)) (fun _ => Mix.pure c) ((code L).symm h.state)

def Fixed (c : C) (σ : Hist (State I m) A B → Mix C) :=
  ∀ h : Hist (State I m) A B, ∀ z, h.state = tag L z → σ h = Mix.pure c

theorem fixed_extend (c : C) (σ : Hist I A B → Mix C) : Fixed L c (extend L c σ) := by
  intro h z hz
  simp [extend,hz]

theorem restrict_extend (c : C) (σ : Hist I A B → Mix C) :
    restrictTo L d e (extend L c σ) = σ := by
  funext h
  simp [restrictTo,extend,state,erase_insert]

end Strategies

section Laws
variable [Fintype A] [Fintype B]
    {σ : Play.Max (State I m) A B} {τ : Play.Min (State I m) A B}

/-- Equality against every test on finite histories, including tests
that observe actions. The horizon counts original transitions. -/
theorem law_insert (hs : Fixed L d σ) (ht : Fixed L e τ) (i : I) (t : ℕ)
    (f : Hist (State I m) A B → ℝ) :
    (law (play (expanded L G).original σ τ) (old L i) (2*t)).avg f =
    (law (play G (restrictTo L d e σ) (restrictTo L d e τ)) i t).avg
      (fun h => f (insert L d e h)) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [Nat.mul_succ,Play.next,Play.next,ih,Play.next]
    congr 1
    funext h
    have sd (a b z) := hs ((insert L d e h).snoc (a,b,tag L z)) z rfl
    have te (a b z) := ht ((insert L d e h).snoc (a,b,tag L z)) z rfl
    simp only [play_eq,state,from_old,avg_push,sd,te,Mix.avg_pure,restrictTo,insert]
    simp only [Hist.state,from_tag,Mix.avg_pure]

end Laws

/-- Maximum over original transitions with indices k,...,t-1 in a history
of length t. There is no initial-state term. -/
def high (v : State I m → ℝ) (k : ℕ) : Hist I A B → ℝ
  | .root _ => 0
  | .snoc h (a,b,j) =>
    if k ≤ h.len then max (high v k h) (v (tag L (h.state,a,b,j))) else high v k h

def amount (k : ℕ) (h : Hist I A B) :=
  high L (label (prizes L)) k h - high L rank k h

/-- Window [2k+1,2t] on the expanded history contains exactly the
required edge states. Each following original state is lower ranked. -/
private theorem high_insert {v : State I m → ℝ} (hv : Monotone v) (k : ℕ)
    (h : Hist I A B) :
    Window.high v (2*k+1) (insert L d e h) = high L v k h := by
  induction h with
  | root i => simp [insert,Window.high,high]
  | snoc h z ih =>
    rcases z with ⟨a,b,j⟩
    have dom := hv (below L j (h.state,a,b,j)).le
    simp only [insert,Window.high,Hist.len,len,ih,high]
    split_ifs <;> first | rfl | omega | exact max_eq_left (dom.trans (le_max_right _ _))

theorem amount_insert (k : ℕ) (h : Hist I A B) :
    Priority.amount (prizes L) (2*k+1) (insert L d e h) = amount L k h := by
  rw [Priority.amount,high_insert L d e (label_mono _ (prizes_unit L)),
    high_insert L d e rank_mono,amount]

/-- The rank at date t records the actual pair of actions and destination
of step t. This path is indexed by transitions, starting with step zero. -/
def ranks {i : I} (s : Branch A B i) (t : ℕ) : Fin m :=
  L.order (s.state t, (s.step t).choose)

private theorem high_step {i : I} (s : Branch A B i) (v : State I m → ℝ) (k t : ℕ) :
    high L v k (s.hist (t+1)) =
      if k ≤ t then max (high L v k (s.hist t))
        (v (Fin.natAdd (Fintype.card I) (ranks L s t))) else high L v k (s.hist t) := by
  rw [(s.step t).choose_spec]
  simp only [high,s.len,tag,code,Equiv.trans_apply,Equiv.sumCongr_apply,
    Sum.map_inr,finSumFinEquiv_apply_right,ranks,Branch.state]

/-- The original finite windows eventually pay the reward of the
highest recurring edge rank. This connects the original expectation
to the parity, liminf and limsup identities in Priority.Path. -/
theorem realised {i : I} (s : Branch A B i) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ t : ℕ in atTop, amount L k (s.hist t) =
      Path.payoff (L.pay ∘ L.order.symm) (ranks L s) := by
  let j := Path.last (ranks L s)
  let q := Fin.natAdd (Fintype.card I) j
  obtain ⟨l,tail⟩ := Path.tail (ranks L s)
  have last := Path.last_spec (ranks L s)
  filter_upwards [eventually_ge_atTop l] with k hk
  obtain ⟨u,hu,eq⟩ := last.1 k
  filter_upwards [eventually_ge_atTop (u+1)] with t ht
  have exactAt (v : State I m → ℝ) (up : Monotone v) (nn : 0 ≤ v q) :
      high L v k (s.hist t) = v q := by
    have upper (b : ℕ) : high L v k (s.hist b) ≤ v q := by
      induction b with
      | zero => rw [s.start,high]; exact nn
      | succ b ih =>
        rw [high_step]
        split
        · rename_i hb
          refine max_le ih (up ?_)
          exact Nat.add_le_add_left (show (ranks L s b).val ≤ j.val from
            last.2 (tail b (hk.trans hb))) _
        · exact ih
    refine le_antisymm (upper t) ?_
    induction t, ht using Nat.le_induction with
    | base =>
      rw [high_step,if_pos hu,eq]
      exact le_max_right _ _
    | succ b hb ih =>
      rw [high_step,if_pos (by omega)]
      exact ih.trans (le_max_left _ _)
  have price : prizes L q = L.pay (L.order.symm j) := by
    have hq : q = tag L (L.order.symm j) := by
      simp [tag,code,q]
    rw [hq,prizes,decode_tag]
    rfl
  rw [amount,exactAt _ (label_mono _ (prizes_unit L)) (label_bounds _ (prizes_unit L) q).1,
    exactAt _ rank_mono (rank_bounds q).1,label,add_sub_cancel_left,price]
  rfl

variable [Fintype A] [Fintype B]
    {σ : Play.Max (State I m) A B} {τ : Play.Min (State I m) A B}

/-- Expected transition reward, defined directly on the original game.
Both limits exist by the finite law identity and Priority.limits. -/
def payoff (i : I) (s : Play.Max I A B) (u : Play.Min I A B) :=
  limUnder atTop fun k => limUnder atTop fun t => (law (play G s u) i t).avg (amount L k)

private theorem paired_limits (hs : Fixed L d σ) (ht : Fixed L e τ) (i : I) :
    ∃ w : ℕ → ℝ, (∀ k, Tendsto (fun t =>
      (law (play G (restrictTo L d e σ) (restrictTo L d e τ)) i t).avg (amount L k))
      atTop (𝓝 (w k))) ∧ Tendsto w atTop
        (𝓝 (Priority.payoff (expanded L G).original (prizes L) (old L i) σ τ)) := by
  obtain ⟨u,hu,lim⟩ := Priority.limits (play (expanded L G).original σ τ)
    (prizes L) (prizes_unit L) (old L i)
  have even : Tendsto (fun t : ℕ => 2*t) atTop atTop :=
    tendsto_atTop_mono (fun t => show id t ≤ 2*t by change t ≤ 2*t; omega) tendsto_id
  have odd : Tendsto (fun k : ℕ => 2*k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ (2*k)) even
  refine ⟨fun k => u (2*k+1),?_,lim.comp odd⟩
  intro k
  simpa only [Function.comp_def,law_insert L G d e hs ht,amount_insert] using
    (hu (2*k+1)).comp even

/-- Restricting any pair of strategies with singleton inserted moves
preserves its expected payoff, at every initial state. -/
theorem restrict_payoff (hs : Fixed L d σ) (ht : Fixed L e τ) (i : I) :
    payoff L G i (restrictTo L d e σ) (restrictTo L d e τ) =
    Priority.payoff (expanded L G).original (prizes L) (old L i) σ τ := by
  obtain ⟨w,hw,lim⟩ := paired_limits L G d e hs ht i
  unfold payoff
  simp only [fun k => (hw k).limUnder_eq]
  exact lim.limUnder_eq

theorem extend_payoff (i : I) (s : Play.Max I A B) (u : Play.Min I A B) :
    payoff L G i s u =
    Priority.payoff (expanded L G).original (prizes L) (old L i)
      (extend L d s) (extend L e u) := by
  simpa only [restrict_extend] using
    restrict_payoff L G d e (fixed_extend L d s) (fixed_extend L e u) i

def lower (i : I) :=
  sSup {t : ℝ | ∃ s, ∀ u, t ≤ payoff L G i s u}

def upper (i : I) :=
  sInf {t : ℝ | ∃ u, ∀ s, payoff L G i s u ≤ t}

variable [Nonempty A] [Nonempty B]

/-- Both limits defining the original payoff exist for every pair of
behavioural strategies. In particular no default value of limUnder is used. -/
theorem limits (i : I) (s : Play.Max I A B) (u : Play.Min I A B) :
    ∃ w : ℕ → ℝ, (∀ k, Tendsto (fun t => (law (play G s u) i t).avg (amount L k))
      atTop (𝓝 (w k))) ∧ Tendsto w atTop (𝓝 (payoff L G i s u)) := by
  let a := Classical.arbitrary A
  let b := Classical.arbitrary B
  rw [extend_payoff L G a b]
  simpa only [restrict_extend] using
    paired_limits L G a b (fixed_extend L a s) (fixed_extend L b u) i

/-- Restrict the guaranteeing strategy, and extend an arbitrary opponent
by the prescribed actions. Neither player needs to know the opponent. -/
theorem guarantees {ε : ℝ} (he : 0 < ε) :
    (∃ s, ∀ i u, Priority.lower (expanded L G).original (prizes L) (old L i) - ε ≤
      payoff L G i s u) ∧
    (∃ u, ∀ i s, payoff L G i s u ≤
      Priority.upper (expanded L G).original (prizes L) (old L i) + ε) := by
  let S := expanded L G
  let a := Classical.arbitrary A
  let b := Classical.arbitrary B
  have h := S.forced a b (k:=Fintype.card I + m) (x:=0) le_rfl
    (fun _ => ⟨le_rfl,zero_le_one⟩) he
  have eq : reward (Fintype.card I + m) S.pay 0 = S.pay :=
    funext fun j => if_pos j.isLt
  rw [S.arena_full,eq] at h
  obtain ⟨⟨s,fs,hs⟩,⟨u,fu,hu⟩⟩ := h
  have sc : Fixed L a s := fun h z hz => fs h (hz.symm ▸ inert L G z)
  have uc : Fixed L b u := fun h z hz => fu h (hz.symm ▸ inert L G z)
  constructor
  · refine ⟨restrictTo L a b s, fun i t => ?_⟩
    have same := restrict_payoff L G a b sc (fixed_extend L b t) i
    rw [restrict_extend] at same
    rw [same]
    exact (congrArg (· - ε) (S.determined (old L i)).1).trans_le (hs (old L i) _)
  · refine ⟨restrictTo L a b u, fun i t => ?_⟩
    have same := restrict_payoff L G a b (fixed_extend L a t) uc i
    rw [restrict_extend] at same
    rw [same]
    exact (hu (old L i) _).trans_eq (congrArg (· + ε) (S.determined (old L i)).2.symm)

/-- Both original values coincide with the value in the expanded game,
even though its strategies can observe actions at inserted states. -/
theorem values (i : I) :
    lower L G i = Priority.lower (expanded L G).original (prizes L) (old L i) ∧
    upper L G i = Priority.upper (expanded L G).original (prizes L) (old L i) := by
  let S := expanded L G
  have eq : Priority.upper S.original S.pay (old L i) = Priority.lower S.original S.pay (old L i) :=
    (S.determined _).2.trans (S.determined _).1.symm
  change _ ∧ _ = Priority.upper S.original S.pay (old L i)
  rw [eq]
  apply game_value (payoff L G i)
  intro ε he
  obtain ⟨⟨s,hs⟩,⟨u,hu⟩⟩ := guarantees L G he
  exact ⟨⟨s,hs i⟩,⟨u,fun t => (hu i t).trans_eq (congrArg (· + ε) eq)⟩⟩

open Discount

/-- The dyadic approximation theorem with a transition-labelled target
and hypotheses on the unexpanded input. -/
theorem approximate_value [NeZero (Fintype.card I + m)]
    [LinearOrder (State I m ⊕ State I m)] [LinearOrder B] (first : B)
    {N : ℕ} (pos : 0 < N)
    (hn : ∀ i a b j, ∃ c : ℕ, (N:ℝ) * (G.next i a b).prob j = c)
    (hr : ∀ z, ∃ c : ℕ, (N:ℝ) * L.pay z = c) (a : ℕ) (i : I) :
    let n := Fintype.card I + m
    let l := degree n (Fintype.card A)
    let T := threshold n (Fintype.card A) N (a+1)
    let M := exponent l T n
    let H := ((expanded L G).scheduled l T).game
    |(Rises.Unit.answer first H (N*2^M) M (a+1) (.inl (old L i)) : ℝ) * bits (a+1+3)
      - lower L G i| ≤ bits a := by
  rw [(values L G i).1]
  exact (expanded L G).approximate_value first (common L G pos hn hr) a (old L i)

end PriceGames.Priority.Transfer
