import PriceGames.Foundations.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Sum.Order
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The objective encodings in Appendix C.1

These are identities of payoffs on individual infinite plays. The order on
states is a ranking. Monotone and antitone label maps allow arbitrary ties.
-/
noncomputable section
namespace PriceGames.Priority.Path
open Filter

variable {I E : Type*}

def recurs (s : ℕ → I) (x : I) : Prop :=
  ∀ k : ℕ, ∃ t, k ≤ t ∧ s t = x

variable [Fintype I]

/-- Beyond some point only recurrent states occur. -/
theorem tail (s : ℕ → I) : ∃ k, ∀ t ≥ k, recurs s (s t) := by
  have h (i : I) : ∃ k, ∀ t ≥ k, s t = i → recurs s i := by
    by_cases hi : recurs s i
    · exact ⟨0,fun _ _ _ => hi⟩
    simp only [recurs,not_forall,not_exists,not_and] at hi
    obtain ⟨k,hk⟩ := hi
    exact ⟨k,fun t ht h => (hk t ht h).elim⟩
  choose f hf using h
  refine ⟨Finset.univ.sup f,fun t ht => hf (s t) t ?_ rfl⟩
  exact (Finset.le_sup (f:=f) (Finset.mem_univ (s t))).trans ht

theorem recurs_map (s : ℕ → I) (a : I → E) (x : E) :
    recurs (a ∘ s) x ↔ ∃ i, recurs s i ∧ a i = x := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := tail s
    obtain ⟨t,ht,he⟩ := h k
    exact ⟨s t,hk t ht,he⟩
  · rintro ⟨i,hi,rfl⟩ k
    obtain ⟨t,ht,he⟩ := hi k
    exact ⟨t,ht,congrArg a he⟩

variable [LinearOrder I]

theorem last_exists (s : ℕ → I) : ∃ i, IsGreatest {j | recurs s j} i := by
  classical
  let S := Finset.univ.filter (recurs s)
  obtain ⟨k,hk⟩ := tail s
  have ne : S.Nonempty := ⟨s k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk k le_rfl⟩⟩
  exact ⟨S.max' ne,(Finset.mem_filter.mp (S.max'_mem ne)).2,
    fun j hj => S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩

def last (s : ℕ → I) := (last_exists s).choose
theorem last_spec (s : ℕ → I) : IsGreatest {j | recurs s j} (last s) :=
  (last_exists s).choose_spec

def payoff (r : I → ℝ) (s : ℕ → I) := r (last s)

theorem minimum [LinearOrder E] (s : ℕ → I) {a : I → E} (ha : Antitone a) :
    IsLeast {q | recurs (a ∘ s) q} (a (last s)) := by
  refine ⟨(recurs_map _ _ _).mpr ⟨_,(last_spec s).1,rfl⟩,?_⟩
  intro q hq
  obtain ⟨i,hi,rfl⟩ := (recurs_map s a q).mp hq
  exact ha ((last_spec s).2 hi)

/-- The least recurrent integer priority is even exactly when the ranked
play pays one. -/
theorem parity (s : ℕ → I) {p : I → ℤ} (hp : Antitone p) :
    payoff (fun i => if Even (p i) then 1 else 0) s = 1 ↔
      ∃ q, IsLeast {k | recurs (p ∘ s) k} q ∧ Even q := by
  have m := minimum s hp
  simp only [payoff,ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  constructor
  · intro h
    exact ⟨_,m,h⟩
  · rintro ⟨q,hq,he⟩
    rw [m.unique hq]
    exact he

theorem liminf_eq (s : ℕ → I) {r : I → ℝ} (hr : Antitone r) :
    liminf (r ∘ s) atTop = payoff r s := by
  rw [Filter.liminf_eq]
  apply IsGreatest.csSup_eq
  obtain ⟨k,hk⟩ := tail s
  refine ⟨eventually_atTop.mpr ⟨k,fun t ht => hr ((last_spec s).2 (hk t ht))⟩,?_⟩
  intro a ha
  obtain ⟨n,hn⟩ := eventually_atTop.mp ha
  obtain ⟨t,ht,he⟩ := (show recurs s (last s) from (last_spec s).1) n
  simpa only [Function.comp_apply,he,payoff] using hn t ht

theorem limsup_eq (s : ℕ → I) {r : I → ℝ} (hr : Monotone r) :
    limsup (r ∘ s) atTop = payoff r s := by
  rw [Filter.limsup_eq]
  apply IsLeast.csInf_eq
  obtain ⟨k,hk⟩ := tail s
  refine ⟨eventually_atTop.mpr ⟨k,fun t ht => hr ((last_spec s).2 (hk t ht))⟩,?_⟩
  intro a ha
  obtain ⟨n,hn⟩ := eventually_atTop.mp ha
  obtain ⟨t,ht,he⟩ := (show recurs s (last s) from (last_spec s).1) n
  simpa only [Function.comp_apply,he,payoff] using hn t ht

/-- The graph transformation inserts the realised transition (including
its actions and successor) as a state between consecutive old states.
The lexicographic sum ranks every inserted state above every old state. -/
def insert (s : ℕ → I) (e : ℕ → E) (t : ℕ) : I ⊕ₗ E :=
  toLex (if t%2 = 0 then Sum.inl (s (t/2)) else Sum.inr (e (t/2)))

omit [Fintype I] [LinearOrder I] in
theorem even (s : ℕ → I) (e : ℕ → E) (k : ℕ) :
    insert s e (2*k) = toLex (Sum.inl (s k)) := by simp [insert]

omit [Fintype I] [LinearOrder I] in
theorem odd (s : ℕ → I) (e : ℕ → E) (k : ℕ) :
    insert s e (2*k+1) = toLex (Sum.inr (e k)) := by
  simp [insert,show (2*k+1)/2 = k by omega]

omit [Fintype I] [LinearOrder I] in
theorem recurs_insert (s : ℕ → I) (e : ℕ → E) (j : E) :
    recurs (insert s e) (toLex (Sum.inr j)) ↔ recurs e j := by
  constructor
  · intro h k
    obtain ⟨t,ht,he⟩ := h (2*k)
    unfold insert at he
    split at he
    · change Sum.inl _ = (Sum.inr j : I ⊕ E) at he
      contradiction
    · exact ⟨t/2,by omega,Sum.inr.inj (show (Sum.inr (e (t/2)) : I ⊕ E) = Sum.inr j from he)⟩
  · intro h k
    obtain ⟨t,ht,he⟩ := h k
    exact ⟨2*t+1,by omega,by rw [odd,he]⟩

variable [Fintype E] [LinearOrder E]

/-- The old states may be given arbitrary rewards. -/
theorem transition (s : ℕ → I) (e : ℕ → E) (r : E → ℝ) (u : I → ℝ) :
    payoff (fun x => Sum.elim u r (ofLex x)) (insert s e) = payoff r e := by
  have h : IsGreatest {x | recurs (insert s e) x} (toLex (Sum.inr (last e))) := by
    refine ⟨(recurs_insert _ _ _).mpr (last_spec e).1,?_⟩
    intro j hj
    cases he : ofLex j with
    | inl i =>
      rw [← toLex_ofLex j,he]
      exact (Sum.Lex.inl_lt_inr _ _).le
    | inr i =>
      have hi : recurs (insert s e) (toLex (Sum.inr i)) := by
        rw [← he,toLex_ofLex]
        exact hj
      rw [← toLex_ofLex j,he]
      exact Sum.Lex.inr_le_inr_iff.mpr ((last_spec e).2 ((recurs_insert _ _ _).mp hi))
  unfold payoff
  rw [(last_spec _).unique h]
  rfl

end PriceGames.Priority.Path
