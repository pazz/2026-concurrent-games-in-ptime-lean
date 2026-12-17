import PriceGames.Main.Reach

/-!
The Bellman least fixed point equals the max-min probability of ever
hitting the target. The upper strategy is stationary. The lower strategy
for a chosen finite horizon counts the remaining rounds.
-/
noncomputable section
namespace PriceGames.Arena
open Play (Hist Move play law)
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] (G : Arena I A B)

def seen : Hist I A B → Bool
  | .root i => G.goal i
  | .snoc h z => seen h || G.goal z.2.2

def indicator (h : Hist I A B) : ℝ := if G.seen h then 1 else 0

def stop (x : I → ℝ) (h : Hist I A B) := if G.seen h then 1 else x h.state

def probability (x : Play.Max I A B) (y : Play.Min I A B) (i : I) :=
  sSup (Set.range fun n => (law (play G.raw x y) i n).avg G.indicator)

def lower (i : I) := sSup {r : ℝ | ∃ x, ∀ y, r ≤ G.probability x y i}
def upper (i : I) := sInf {r : ℝ | ∃ y, ∀ x, G.probability x y i ≤ r}

theorem finite_le (x : Play.Max I A B) (y : Play.Min I A B) (i : I) (n : ℕ) :
    (law (play G.raw x y) i n).avg G.indicator ≤ G.probability x y i := by
  refine le_csSup ⟨1,?_⟩ ⟨n,rfl⟩
  rintro _ ⟨t,rfl⟩
  exact (law _ _ _).upper fun h => by unfold indicator; split <;> simp

omit [Fintype A] [Fintype B] in
theorem missed {h : Hist I A B} (hm : G.seen h = false) : G.goal h.state = false := by
  cases h with
  | root _ => exact hm
  | snoc h z => exact (Bool.or_eq_false_iff.mp hm).2

theorem stage (x : Play.Max I A B) (y : Play.Min I A B) (v : I → ℝ) (h : Hist I A B) :
    (play G.raw x y h).avg (fun z => v z.2.2) =
      (x h).avg (fun a => (y h).avg (G.move v h.state a)) := rfl

variable [Nonempty A] [Nonempty B]

theorem from_above : ∃ y, ∀ i x, G.probability x y i ≤ G.value i := by
  choose Y hy using fun i => Matrix.optimal_column (G.move G.value i)
  let y : Play.Min I A B := fun h => Y h.state
  refine ⟨y,fun i x => ?_⟩
  let p := play G.raw x y
  have hh (h : Hist I A B) : (p h).avg (fun z => G.stop G.value (h.snoc z)) ≤ G.stop G.value h := by
    cases he : G.seen h with
    | true =>
      have he' (z : Move I A B) : G.seen (h.snoc z) = true := by rw [seen,he]; rfl
      simp [stop,he,he',Play.Expect.const]
    | false =>
      have eq : (fun z => G.stop G.value (h.snoc z)) = (fun z => G.value z.2.2) := by
        funext z
        cases hz : G.goal z.2.2
        · simp [stop,seen,he,hz,Hist.state]
        · simp [stop,seen,he,hz,G.goal_one hz]
      rw [eq,G.stage,stop,if_neg (by simp [he])]
      conv_rhs => rw [← G.fixed h.state,op,if_neg (by simp [G.missed he])]
      exact (x h).upper (hy h.state)
  have hb (n : ℕ) : (law p i n).avg (G.stop G.value) ≤ G.value i := by
    induction n with
    | zero =>
      cases he : G.goal i
      · simp [Play.initial,stop,seen,he,Hist.state]
      · simp [Play.initial,stop,seen,he,G.goal_one he]
    | succ n ih =>
      rw [Play.next]
      exact ((law p i n).mono hh).trans ih
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  apply le_trans _ (hb n)
  exact (law _ _ _).mono fun h => by
    unfold indicator stop
    split
    · exact le_rfl
    · exact (G.unit _).1

theorem from_below (N : ℕ) : ∃ x, ∀ i y, horizon G.op N i ≤ G.probability x y i := by
  let v := horizon G.op
  choose X hx using fun n i => Matrix.optimal_row (G.move (v n) i)
  let x : Play.Max I A B := fun h => X (N-(h.len+1)) h.state
  refine ⟨x,fun i y => ?_⟩
  let p := play G.raw x y
  have hh (n : ℕ) (hn : n < N) (h : Hist I A B) (hl : h.len = n) :
      G.stop (v (N-n)) h ≤ (p h).avg (fun z => G.stop (v (N-(n+1))) (h.snoc z)) := by
    cases he : G.seen h with
    | true =>
      have he' (z : Move I A B) : G.seen (h.snoc z) = true := by rw [seen,he]; rfl
      simp [stop,he,he',Play.Expect.const]
    | false =>
      let k := N-(n+1)
      have hl' : N-n = k+1 := by unfold k; omega
      rw [stop,if_neg (by simp [he]),hl']
      change horizon G.op (k+1) _ ≤ _
      rw [horizon,op,if_neg (by simp [G.missed he])]
      have eq : x h = X k h.state := by simp [x,k,hl]
      apply le_trans _ ((p h).mono (f:=fun z => v k z.2.2) ?_)
      · rw [G.stage,eq,Mix.comm]
        exact (y h).lower (hx k h.state)
      · intro z
        unfold stop
        split
        · exact (horizon_unit G.preserves _ _).2
        · exact le_rfl
  have hb (n : ℕ) (hn : n ≤ N) : v N i ≤ (law p i n).avg (G.stop (v (N-n))) := by
    induction n with
    | zero =>
      rw [Play.initial,Nat.sub_zero,stop]
      split
      · exact (horizon_unit G.preserves _ _).2
      · exact le_rfl
    | succ n ih =>
      rw [Play.next]
      exact (ih (by omega)).trans (Play.restrict p i n (hh n hn))
  apply le_trans _ (G.finite_le x y i N)
  have h0 : G.stop (v (N-N)) = G.indicator := by funext h; simp [stop,v,horizon,indicator]
  have ha := hb N le_rfl
  rw [h0] at ha
  exact ha

theorem hitting (i : I) : G.lower i = G.value i ∧ G.upper i = G.value i := by
  let L := {r : ℝ | ∃ x, ∀ y, r ≤ G.probability x y i}
  let U := {r : ℝ | ∃ y, ∀ x, G.probability x y i ≤ r}
  have hl (n) : horizon G.op n i ∈ L := (G.from_below n).imp (fun _ h => h i)
  have hu : G.value i ∈ U := G.from_above.imp (fun _ h => h i)
  have lr {a b : ℝ} (ha : a ∈ L) (hb : b ∈ U) : a ≤ b := by
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact (hx y).trans (hy x)
  have hL : BddAbove L := ⟨_,fun _ h => lr h hu⟩
  have hU : BddBelow U := ⟨_,fun _ h => lr (hl 0) h⟩
  have h1 : G.value i ≤ sSup L := by
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact le_csSup hL (hl n)
  have h2 : sSup L ≤ sInf U :=
    csSup_le ⟨_,hl 0⟩ fun _ h => le_csInf ⟨_,hu⟩ fun _ h' => lr h h'
  have h3 := csInf_le hU hu
  exact ⟨le_antisymm (h2.trans h3) h1,le_antisymm h3 (h1.trans h2)⟩

end PriceGames.Arena
