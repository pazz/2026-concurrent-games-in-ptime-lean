import PriceGames.Counting.Counter

/-!
For each fixed linear form store only the last crossed boundary. A long
list of comparisons is thus reduced to one lower and one upper test per
form, including equality at the lower end.
-/
noncomputable section
namespace PriceGames.Cells
open Finset
open scoped Classical
variable {F L : Type*} {S T : Finset ℝ}

abbrev Bin (S : Finset ℝ) := Option ↥S
abbrev Cell (F : Type*) (S : Finset ℝ) := F → Bin S

def Same (S : Finset ℝ) (u v : F → ℝ) :=
  ∀ f t, t ∈ S → (t ≤ u f ↔ t ≤ v f)

theorem Same.restrict {u v : F → ℝ} (h : Same T u v) (sub : S ⊆ T) :
    Same S u v := fun f t ht => h f t (sub ht)

def seen (r : Bin S) (t : ℝ) : Prop :=
  match r with
  | none => False
  | some b => t ≤ (b:ℝ)

def InBin (r : Bin S) (u : ℝ) := ∀ t ∈ S, (t ≤ u ↔ seen r t)

def bucket (S : Finset ℝ) (u : ℝ) : Bin S :=
  let T := S.filter (· ≤ u)
  if h : T.Nonempty then some ⟨T.max' h,(mem_filter.mp (max'_mem T h)).1⟩ else none

theorem at_in (S : Finset ℝ) (u : ℝ) : InBin (bucket S u) u := by
  intro t ht
  unfold bucket
  dsimp
  split
  · rename_i h
    exact ⟨fun hu => le_max' _ t (mem_filter.mpr ⟨ht,hu⟩),
      fun hl => le_trans hl (mem_filter.mp (max'_mem _ h)).2⟩
  · rename_i h
    exact ⟨fun hu => (h ⟨t,mem_filter.mpr ⟨ht,hu⟩⟩).elim,fun h => h.elim⟩

theorem unique {r s : Bin S} (h : ∀ t ∈ S, seen r t ↔ seen s t) : r = s := by
  cases r with
  | none =>
    cases s with
    | none => rfl
    | some j => exact ((h j.val j.property).mpr (le_refl _)).elim
  | some i =>
    cases s with
    | none => exact ((h i.val i.property).mp (le_refl _)).elim
    | some j =>
      exact congrArg some (Subtype.ext (le_antisymm ((h i.val i.property).mp (le_refl _))
        ((h j.val j.property).mpr (le_refl _))))

theorem bin_iff (r : Bin S) (u : ℝ) : bucket S u = r ↔ InBin r u := by
  constructor
  · rintro rfl; exact at_in S u
  · exact fun h => unique fun t ht => ((at_in S u) t ht).symm.trans (h t ht)

def upper (r : Bin S) : Bin S :=
  let T := S.filter (fun t => ¬seen r t)
  if h : T.Nonempty then some ⟨T.min' h,(mem_filter.mp (min'_mem T h)).1⟩ else none

def optional (r : Bin S) (u : ℝ) (lo : Bool) : Prop :=
  match r with
  | none => True
  | some i => decide (i.val ≤ u) = lo

theorem two_tests (r : Bin S) (u : ℝ) :
    InBin r u ↔ optional r u true ∧ optional (upper r) u false := by
  have hlo : optional r u true ↔ ∀ t ∈ S, seen r t → t ≤ u := by
    cases r with
    | none => simp [optional,seen]
    | some i =>
      simp only [optional,decide_eq_true_eq,seen]
      exact ⟨fun h _ _ hh => hh.trans h,fun h => h _ i.property le_rfl⟩
  have hhi : optional (upper r) u false ↔ ∀ t ∈ S, ¬seen r t → ¬t ≤ u := by
    unfold upper
    dsimp
    split
    · rename_i h
      have ht := mem_filter.mp (min'_mem _ h)
      simp only [optional,decide_eq_false_iff_not]
      exact ⟨fun hm t ht h' hh => hm ((min'_le _ t (mem_filter.mpr ⟨ht,h'⟩)).trans hh),
        fun he => he _ ht.1 ht.2⟩
    · rename_i h
      exact ⟨fun _ t ht he => (h ⟨t,mem_filter.mpr ⟨ht,he⟩⟩).elim,fun _ => trivial⟩
  rw [hlo,hhi]
  exact ⟨fun h => ⟨fun t ht => (h t ht).mpr,fun t ht => mt (h t ht).mp⟩,
    fun ⟨h1,h2⟩ t ht => ⟨fun h => by_contra fun hn => h2 t ht hn h,h1 t ht⟩⟩

def locate (S : Finset ℝ) (v : F → ℝ) : Cell F S := fun f => bucket S (v f)

theorem locate_iff (S : Finset ℝ) (u v : F → ℝ) :
    locate S u = locate S v ↔ Same S u v := by
  constructor
  · intro h f t ht
    have e := congrFun h f
    exact ((at_in S _ ) t ht).trans
      (by rw [show bucket S (u f) = bucket S (v f) from e]; exact ((at_in S _) t ht).symm)
  · intro h
    funext f
    apply unique
    intro t ht
    exact ((at_in S _) t ht).symm.trans ((h f t ht).trans ((at_in S _) t ht))

theorem card (F : Type*) [Fintype F] [DecidableEq F] (S : Finset ℝ) :
    Fintype.card (Cell F S) = (S.card+1)^Fintype.card F := by
  simp [Cell,Bin,Fintype.card_fun]

end PriceGames.Cells
