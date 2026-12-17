import PriceGames.Markets.Clearing
import PriceGames.Counting.SparseWords.Sparse

/-!
Start with coordinates known to admit short expansions. A cash tie can pin
a new coordinate, and a bid tie propagates from one coordinate to another.
If neither happens we can move the complement while preserving all ties.
-/
noncomputable section
namespace PriceGames.Bids
open Market Learn Learn.Claim Price Finset
open scoped Classical
variable {I C : Type*} {J K B D k : ℕ}

/-- An expanding sequence of predicates either fills the set or grows
strictly in cardinality. -/
theorem fills [Fintype I] (P : ℕ → I → Prop)
    (inc : ∀ n i, P n i → P (n+1) i)
    (full : ∀ n, (∀ i, P (n+1) i → P n i) → ∀ i, P n i) :
    ∀ i, P (Fintype.card I) i := by
  let S := fun n => univ.filter (P n)
  have stop : ∀ n, (∀ i, P n i) ∨ n < (S n).card + 1 := by
    intro n
    induction n with
    | zero => right; omega
    | succ n ih =>
      rcases ih with h|h
      · exact .inl fun i => inc n i (h i)
      by_cases hl : ∀ i, P (n+1) i → P n i
      · exact .inl fun i => inc n i (full n hl i)
      right
      have hsub : S n ⊂ S (n+1) := by
        rw [ssubset_def]
        refine ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,inc n i (mem_filter.mp hi).2⟩,?_⟩
        exact fun hh => hl fun i hi => (mem_filter.mp (hh (mem_filter.mpr ⟨mem_univ i,hi⟩))).2
      have hc := card_lt_card hsub
      omega
  rcases stop (Fintype.card I) with h|h
  · exact h
  · have he : S (Fintype.card I) = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ]; omega)
    exact fun i => (mem_filter.mp (show i ∈ S _ by rw [he]; simp)).2

def ShortHistory (J B D k : ℕ) (H : History I) : Prop :=
  ∀ j, k ≤ j → j < D → ∀ i, Sparse J B (H j i)

variable {d : C → ℝ} {H : History I} {e : Expert I C D} {p : I → ℝ} {t : ℝ}

theorem short_priceOf (hd : ∀ c, Sparse J K (d c)) (hh : ShortHistory J B D k H)
    (he : priceOf d k H e = some t) : Sparse J (B+K) t := by
  unfold priceOf at he
  rcases hr : e.2.2 with _|⟨j,i,c⟩ <;> rw [hr,threshold] at he
  · obtain rfl := Option.some.inj he
    exact Sparse.zero _ _
  · split at he
    · rename_i hj
      obtain rfl := Option.some.inj he
      have hi := hh j.val hj j.isLt i
      unfold diff
      split
      · rw [Nat.add_comm]; exact (hd c).sub hi
      · exact hi.sub (hd c)
    · contradiction

theorem tie_bound (hd : ∀ c, Sparse J K (d c))
    (he : priceOf d k H e = some t) {i j : Bool}
    (hi : Active (slots d k H e) (offers d k H e) p (some i))
    (hj : Active (slots d k H e) (offers d k H e) p (some j)) :
    Sparse J (2*K) (p (e.2.1 i).1 - p (e.2.1 j).1) := by
  unfold Active at hi hj
  rw [at_bid he] at hi hj
  have h : p (e.2.1 i).1 - p (e.2.1 j).1 = d (e.2.1 i).2 - d (e.2.1 j).2 := by
    unfold diff at *
    split_ifs at hi hj <;> linarith
  rw [h,two_mul]
  exact (hd _).sub (hd _)

theorem pin_bound (hd : ∀ c, Sparse J K (d c)) (hh : ShortHistory J B D k H)
    (he : priceOf d k H e = some t) {i : Bool}
    (hi : Active (slots d k H e) (offers d k H e) p (some i))
    (hc : Active (slots d k H e) (offers d k H e) p none) :
    Sparse J (B+2*K) (p (e.2.1 i).1) := by
  have ht := short_priceOf hd hh he
  unfold Active at hi hc
  rw [at_bid he] at hi
  rw [at_cash] at hc
  unfold diff at hi
  split at hi
  · rw [show p (e.2.1 i).1 = d (e.2.1 i).2 - t by linarith,show B+2*K = K+(B+K) by omega]
    exact (hd _).sub ht
  · rw [show p (e.2.1 i).1 = d (e.2.1 i).2 + t by linarith,show B+2*K = K+(B+K) by omega]
    exact (hd _).add ht

variable [Fintype I] [LinearOrder I] [Fintype C]

theorem vertex_bound (hd : ∀ c, Sparse J K (d c)) (hh : ShortHistory J B D k H)
    {w : Wallet (Expert I C D)} (hw : Positive w)
    (hp : LexMin (fun _ => True) (objective d k H w) p) :
    ∀ i, Sparse J (B+2*K*Fintype.card I) (p i) := by
  let P := fun n i => Sparse J (B+2*K*n) (p i)
  apply fills P
  · intro n i h
    exact h.extend (by rw [Nat.mul_succ]; omega)
  intro n stuck
  let v := fun i => if P n i then (0:ℝ) else 1
  have hv : UnitDir v := by intro i; unfold v; split <;> norm_num
  suffices ∀ i, v i = 0 by
    intro i
    by_contra h
    have h0 := this i
    simp [v,h] at h0
  unfold objective at hp
  apply Market.flat (fun e => (hw e).le) hp hv
  intro e i j hi hj
  cases he : priceOf d k H e with
  | none => cases i <;> cases j <;> simp [slots,he]
  | some t =>
    have pin (o : Bool) (ha : Active (slots d k H e) (offers d k H e) p (some o))
        (hc : Active (slots d k H e) (offers d k H e) p none) :
        (slots d k H e (some o)).read v = (slots d k H e none).read v := by
      have ha' : P n (e.2.1 o).1 := stuck _ ((pin_bound hd hh he ha hc).extend
        (by rw [Nat.mul_succ]; omega))
      cases hh' : e.1 <;> simp [slots,he,slope,Slot.read,v,ha',hh']
    have transfer (o l : Bool)
        (ho : Active (slots d k H e) (offers d k H e) p (some o))
        (hl : Active (slots d k H e) (offers d k H e) p (some l))
        (hs : P n (e.2.1 o).1) : P n (e.2.1 l).1 := by
      apply stuck
      have h := hs.add (tie_bound hd he hl ho)
      unfold P
      rw [Nat.mul_succ,← Nat.add_assoc]
      simpa using h
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact (pin j hj hi).symm
    | some i =>
      cases j with
      | none => exact pin i hi hj
      | some j =>
        have ht : P n (e.2.1 i).1 ↔ P n (e.2.1 j).1 :=
          ⟨transfer i j hi hj,transfer j i hj hi⟩
        cases hh' : e.1 <;> simp [slots,he,slope,Slot.read,v,ht,hh']

end PriceGames.Bids
