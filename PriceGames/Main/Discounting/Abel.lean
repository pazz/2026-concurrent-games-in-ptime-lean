import PriceGames.Main.Discounting.DiscountBound

/-!
The limit at zero with its explicit rate, and the accuracy of the entire
table algorithm for this limit. Only suprema and infima of bounded sets
are needed to define the limit.
-/
noncomputable section
namespace PriceGames.Patience
open Discount (bits bits_pos bits_mono)
variable {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {G : Game I A B} {x y t : ℝ} {N r : ℕ}

def ceiling (G : Game I A B) (k : I) (t : ℝ) :=
  sSup ((fun z => value G z k) '' Set.Ioc 0 t)

def abel (G : Game I A B) (k : I) := sInf (ceiling G k '' Set.Ioc 0 1)

theorem unit (G : Game I A B) (hx : 0 < x) (hu : x ≤ 1) :
    UnitVec (value G x) := limit_unit (G.op_unit hx.le hu)

theorem below_ceiling (G : Game I A B) (k : I) (hx : 0 < x) (hu : x ≤ t) (ht : t ≤ 1) :
    value G x k ≤ ceiling G k t := by
  have h : BddAbove ((fun z => value G z k) '' Set.Ioc 0 t) := by
    refine ⟨1,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (unit G hz.1 (hz.2.trans ht) k).2
  exact le_csSup h ⟨x,⟨hx,hu⟩,rfl⟩

theorem abel_le (G : Game I A B) (k : I) (ht : 0 < t) (hu : t ≤ 1)
    (hh : ∀ x : ℝ, 0 < x → x ≤ t → value G x k ≤ y) : abel G k ≤ y := by
  have bb : BddBelow (ceiling G k '' Set.Ioc 0 1) := by
    refine ⟨0,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (unit G hz.1 hz.2 k).1.trans (below_ceiling G k hz.1 le_rfl hz.2)
  refine (csInf_le bb ⟨t,⟨ht,hu⟩,rfl⟩).trans (csSup_le ?_ ?_)
  · exact ⟨_,t,⟨ht,le_rfl⟩,rfl⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact hh _ hz.1 hz.2

theorem le_abel (G : Game I A B) (k : I) (ht : 0 < t)
    (hh : ∀ x : ℝ, 0 < x → x ≤ t → y ≤ value G x k) : y ≤ abel G k := by
  refine le_csInf ⟨_,1,⟨one_pos,le_rfl⟩,rfl⟩ ?_
  rintro _ ⟨z,hz,rfl⟩
  have hp := lt_min ht hz.1
  exact (hh _ hp (min_le_left _ _)).trans (below_ceiling _ _ hp (min_le_right _ _) hz.2)

theorem abel_unit (G : Game I A B) : UnitVec (abel G) := fun k =>
  ⟨le_abel G k one_pos fun _ hl hu => (unit G hl hu k).1,
    abel_le G k one_pos le_rfl fun _ hl hu => (unit G hl hu k).2⟩

variable [DecidableEq I] [Nonempty I]

theorem rate (h : Input.Common N G) (r : ℕ) (hx : 0 < x)
    (hu : x ≤ bits (time G N r)) (k : I) :
    |value G x k - abel G k| ≤ bits r := by
  have hi : bits (time G N r) ≤ 1 := Ratios.tiny_le _
  have l : value G x k - bits r ≤ abel G k := by
    apply le_abel G k (bits_pos (time G N r))
    intro y hy hy'
    linarith only [(abs_le.mp (small_discounts h r hx hy hu hy' k)).2]
  have u : abel G k ≤ value G x k + bits r := by
    apply abel_le G k (bits_pos (time G N r)) hi
    intro y hy hy'
    linarith only [(abs_le.mp (small_discounts h r hx hy hu hy' k)).1]
  rw [abs_le]
  constructor <;> linarith

end PriceGames.Patience
