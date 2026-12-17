import PriceGames.Counting.SparseWords.Sparse
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-! A code is the difference of two masks with at most K set bits each.
Overlapping masks are allowed. This makes the counting alphabet constant. -/
noncomputable section
namespace PriceGames.Binary
open Finset

abbrev Mask (n K : ℕ) := {s : Finset (Fin n) // s.card ≤ K}
abbrev Code (n K : ℕ) := Mask n K × Mask n K

variable {n J K : ℕ}

instance : Nonempty (Mask n K) := ⟨⟨∅,by simp⟩⟩

def value (s : Finset (Fin n)) : ℝ := ∑ i ∈ s, 2^i.val
def decode (c : Code n K) := value c.1.val - value c.2.val

theorem carry (S : Finset (Fin n)) (i : Fin n) (room : i.val + S.card < n) :
    ∃ T : Finset (Fin n), T.card ≤ S.card + 1 ∧ value T = value S + 2^i.val := by
  induction S using Finset.strongInductionOn generalizing i with
  | _ S ih =>
    by_cases h : i ∈ S
    · have hc := card_erase_add_one h
      let j : Fin n := ⟨i.val+1,by omega⟩
      obtain ⟨T,ht,he⟩ := ih _ (erase_ssubset h) j (by dsimp [j]; omega)
      refine ⟨T,by omega,?_⟩
      have e : value (S.erase i) + (2:ℝ)^i.val = value S :=
        sum_erase_add S (fun k => (2:ℝ)^k.val) h
      dsimp only [j] at he
      rw [pow_succ] at he
      linarith
    · exact ⟨insert i S,card_insert_le _ _,by simp [value,sum_insert h,add_comm]⟩

theorem masks (l : List ℝ) (room : J + l.length ≤ n) (hd : ∀ x ∈ l, Digit J x) :
    ∃ S T : Finset (Fin n), S.card + T.card ≤ l.length ∧ value S - value T = l.sum := by
  induction l with
  | nil => exact ⟨∅,∅, by simp, by simp⟩
  | cons x l ih =>
    rw [List.length_cons] at room ⊢
    obtain ⟨S,T,hc,he⟩ := ih (by omega) (fun y hy => hd y (List.mem_cons_of_mem _ hy))
    rw [List.sum_cons]
    rcases hd x (by simp) with rfl|⟨j,hj,e⟩
    · exact ⟨S,T,by omega,by simpa⟩
    let i : Fin n := ⟨j,by omega⟩
    rcases (abs_eq (by positivity : 0 ≤ (2:ℝ)^j)).mp e with hp|hp
    · obtain ⟨R,hr,eq⟩ := carry S i (by dsimp [i]; omega)
      dsimp [i] at eq
      exact ⟨R,T,by omega,by linarith⟩
    · obtain ⟨R,hr,eq⟩ := carry T i (by dsimp [i]; omega)
      dsimp [i] at eq
      exact ⟨S,R,by omega,by linarith⟩

theorem cover (x : ℝ) (hx : Sparse J K x) : ∃ c : Code (J+K) K, decode c = x := by
  obtain ⟨l,hl,rfl,hd⟩ := hx
  obtain ⟨S,T,hc,he⟩ := masks (n:=J+K) l (by omega) hd
  exact ⟨(⟨S,by omega⟩,⟨T,by omega⟩),he⟩

theorem short_mask (S : Finset (Fin n)) : Sparse n S.card (value S) := by
  induction S using Finset.induction_on with
  | empty => simpa [value] using Sparse.zero n 0
  | @insert i S hi ih =>
    rw [card_insert_of_not_mem hi,show value (insert i S) = value S + 2^i.val by
      simp [value,sum_insert hi,add_comm]]
    exact ih.add (Sparse.power i.isLt.le)

theorem short (c : Code n K) : Sparse n (2*K) (decode c) := by
  rw [two_mul]
  exact ((short_mask _).extend c.1.property).sub ((short_mask _).extend c.2.property)

theorem list_mask (S : Finset (Fin n)) (hk : S.card ≤ K) :
    ∃ v : Fin K → Option (Fin n), ∀ i, i ∈ S ↔ ∃ j, v j = some i := by
  induction K generalizing S with
  | zero =>
    have he : S = ∅ := card_eq_zero.mp (by omega)
    exact ⟨fun _ => none, by simp [he]⟩
  | succ K ih =>
    by_cases h : S.Nonempty
    · obtain ⟨i,hi⟩ := h
      obtain ⟨v,hv⟩ := ih (S.erase i) (by have := card_erase_add_one hi; omega)
      refine ⟨Fin.cons (some i) v, ?_⟩
      intro j
      rw [Fin.exists_fin_succ, Fin.cons_zero]
      simp only [Fin.cons_succ,← hv,mem_erase,Option.some.injEq]
      by_cases e : i = j
      · subst j; simp [hi]
      · simp [e,Ne.symm e]
    · have he := not_nonempty_iff_eq_empty.mp h
      exact ⟨fun _ => none,by simp [he]⟩

theorem card_mask (n K : ℕ) : Fintype.card (Mask n K) ≤ (n+1)^K := by
  choose f hf using fun a : Mask n K => list_mask a.val a.property
  have inj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    ext i
    rw [hf,hf,hab]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f inj

theorem card_code (n K : ℕ) : Fintype.card (Code n K) ≤ (n+1)^(2*K) := by
  rw [Fintype.card_prod,two_mul,pow_add]
  exact Nat.mul_le_mul (card_mask n K) (card_mask n K)

end PriceGames.Binary
