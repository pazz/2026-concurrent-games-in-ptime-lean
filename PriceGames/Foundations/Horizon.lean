import PriceGames.Foundations.Values

/-!
Finite-horizon semantics. Each round can also stand for a bounded acyclic
network of simultaneous decisions ending at the next return or a terminal.
-/

noncomputable section
namespace PriceGames
variable {I : Type*}

def UnitVec (x : I → ℝ) := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Preserves (S : (I → ℝ) → I → ℝ) := ∀ x, UnitVec x → UnitVec (S x)

def horizon (S : (I → ℝ) → I → ℝ) : ℕ → I → ℝ
  | 0 => fun _ => 0
  | k+1 => S (horizon S k)

def limitValue (S : (I → ℝ) → I → ℝ) (i : I) :=
  sSup (Set.range fun k => horizon S k i)

variable {S : (I → ℝ) → I → ℝ}

theorem horizon_unit (hs : Preserves S) (n : ℕ) : UnitVec (horizon S n) := by
  induction n with
  | zero => intro i; simp [horizon]
  | succ n ih => exact hs _ ih

theorem below_limit (hs : Preserves S) (n : ℕ) (i : I) : horizon S n i ≤ limitValue S i := by
  have hb : BddAbove (Set.range fun k => horizon S k i) := by
    refine ⟨1,?_⟩
    rintro x ⟨k,rfl⟩
    exact (horizon_unit hs k i).2
  exact le_csSup hb ⟨n,rfl⟩

theorem limit_unit (hs : Preserves S) : UnitVec (limitValue S) := by
  intro i
  refine ⟨below_limit hs 0 i, csSup_le (Set.range_nonempty _) ?_⟩
  rintro x ⟨n,rfl⟩
  exact (horizon_unit hs n i).2

theorem stable_mono (h : Stable S) {x y : I → ℝ} (hxy : ∀ i, x i ≤ y i) :
    ∀ i, S x i ≤ S y i := by
  simpa using h x y 0 le_rfl (by simpa)

theorem horizon_mono (h : Stable S) (hs : Preserves S) : Monotone (horizon S) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun i => (horizon_unit hs 1 i).1
  | succ n ih => exact stable_mono h ih

theorem limit_fixed [Fintype I] (h : Stable S) (hs : Preserves S) (i : I) :
    S (limitValue S) i = limitValue S i := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    have ex : ∀ j, ∃ n, limitValue S j - ε < horizon S n j := by
      intro j
      have hlt : limitValue S j - ε < limitValue S j := sub_lt_self _ hε
      obtain ⟨a,⟨n,rfl⟩,hb⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _) hlt
      exact ⟨n,hb⟩
    choose n hn using ex
    let k := Finset.univ.sup n
    have hh : ∀ j, limitValue S j ≤ horizon S k j + ε := by
      intro j
      have hj : n j ≤ k := Finset.le_sup (f:=n) (Finset.mem_univ j)
      have h1 := horizon_mono h hs hj j
      linarith [hn j]
    apply le_trans (h _ _ ε hε.le hh i)
    exact add_le_add_right (below_limit hs (k+1) i) _
  · apply csSup_le (Set.range_nonempty _)
    rintro a ⟨n,rfl⟩
    cases n with
    | zero => exact (hs _ (limit_unit hs) i).1
    | succ n => exact stable_mono h (below_limit hs n) i

theorem limit_le {v : I → ℝ} (h : Stable S) (hv : ∀ i, 0 ≤ v i)
    (hpre : ∀ i, S v i ≤ v i) (i : I) : limitValue S i ≤ v i := by
  have hh : ∀ k j, horizon S k j ≤ v j := by
    intro k
    induction k with
    | zero => exact hv
    | succ k ih => exact fun j => (stable_mono h ih j).trans (hpre j)
  apply csSup_le (Set.range_nonempty _)
  rintro a ⟨k,rfl⟩
  exact hh k i

theorem Mix.avg_unit [Fintype I] {z : I → ℝ} (P : Mix I) (hz : UnitVec z) :
    0 ≤ P.avg z ∧ P.avg z ≤ 1 :=
  ⟨P.lower (fun i => (hz i).1), P.upper (fun i => (hz i).2)⟩

theorem Matrix.val_unit {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {U : A → B → ℝ} (h : ∀ a b, 0 ≤ U a b ∧ U a b ≤ 1) :
    0 ≤ Matrix.val U ∧ Matrix.val U ≤ 1 :=
  ⟨Matrix.lower (Mix.pure (Classical.arbitrary A)) (fun j => Mix.lower _ (fun i => (h i j).1)),
   Matrix.upper (Mix.pure (Classical.arbitrary B)) (fun i => Mix.upper _ (fun j => (h i j).2))⟩

namespace Game
variable {A B : Type*} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    (G : Game I A B) {lam : ℝ}

theorem op_unit (hl : 0 ≤ lam) (hu : lam ≤ 1) : Preserves (G.op lam) := by
  intro z hz i
  apply Matrix.val_unit
  intro a b
  have h := (G.next i a b).avg_unit hz
  have r := G.range i a b
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) h.1) (mul_nonneg hl r.1)
  · linarith [mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hu), mul_le_mul_of_nonneg_left r.2 hl]

theorem op_bound (hu : lam ≤ 1) {x y : I → ℝ} {c : ℝ}
    (h : ∀ i, x i ≤ y i + c) (i : I) :
    G.op lam x i ≤ G.op lam y i + (1-lam)*c := by
  apply Matrix.le_add
  intro a b
  have e := (G.next i a b).mono h
  rw [Mix.shift] at e
  linarith [mul_le_mul_of_nonneg_left e (sub_nonneg.mpr hu)]

theorem op_stable (hl : 0 ≤ lam) (hu : lam ≤ 1) : Stable (G.op lam) := by
  intro x y c hc h i
  linarith [G.op_bound hu h i, mul_nonneg hl hc]

theorem op_unique [Nonempty I] (hl : 0 < lam) (hu : lam ≤ 1)
    {x y : I → ℝ} (hx : ∀ i, G.op lam x i = x i) (hy : ∀ i, G.op lam y i = y i) :
    x = y := by
  have aux (x y : I → ℝ) (h1 : ∀ i, G.op lam x i = x i)
      (h2 : ∀ i, G.op lam y i = y i) : ∀ i, x i ≤ y i := by
    obtain ⟨i,hi⟩ := topVal_at (fun j => x j - y j)
    have bound : ∀ j, x j ≤ y j + (x i-y i) :=
      fun j => by linarith [le_topVal (fun j => x j - y j) j]
    have h0 := G.op_bound hu bound i
    rw [h1,h2] at h0
    have hle : x i - y i ≤ 0 := by
      by_contra! hpos
      linarith [mul_pos hl hpos]
    intro j
    linarith [bound j]
  exact funext fun j => le_antisymm (aux x y hx hy j) (aux y x hy hx j)

end Game
end PriceGames
