import PriceGames.Foundations.Tree
import PriceGames.Foundations.Horizon

/-!
Evaluate expected liminf using only finite distributions. For a fixed
cutoff m, take the infimum in n of the expected minimum of the averages
at times m+1 through n. Next take the supremum in m. These are the two
bounded monotone limits in the usual expected liminf. We also keep the
uniform expected n-stage guarantee as a separate conclusion.
-/
noncomputable section
namespace PriceGames.Play
variable {I A B : Type*} {p : Policy I A B} {i : I} {m n : ℕ}
  {g : Signal I A B} {h : Hist I A B}

def UnitPay (g : Signal I A B) := ∀ h z, 0 ≤ g h z ∧ g h z ≤ 1

def flip (g : Signal I A B) : Signal I A B := fun h z => 1-g h z

theorem UnitPay.flip (hg : UnitPay g) : UnitPay (Play.flip g) := by
  intro h z
  unfold Play.flip
  constructor <;> linarith [hg h z]

theorem gain_unit [Fintype I] (G : Game I A B) : UnitPay (gain G) :=
  fun _ _ => G.range _ _ _

theorem total_flip (g : Signal I A B) (h : Hist I A B) :
    total (flip g) h = h.len - total g h := by
  induction h with
  | root _ => simp [total,Hist.len]
  | snoc h z ih => simp only [flip,total,Hist.len,Nat.cast_succ] at *; rw [ih]; ring

theorem UnitPay.total (hg : UnitPay g) (h : Hist I A B) :
    0 ≤ total g h ∧ total g h ≤ (h.len:ℝ) := by
  induction h with
  | root _ => simp [Play.total,Hist.len]
  | snoc h z ih =>
    simp only [Play.total,Hist.len,Nat.cast_succ]
    exact ⟨add_nonneg ih.1 (hg _ _).1,add_le_add ih.2 (hg _ _).2⟩

def average (g : Signal I A B) (h : Hist I A B) := total g h / h.len

theorem UnitPay.avg (hg : UnitPay g) (h : Hist I A B) :
    0 ≤ average g h ∧ average g h ≤ 1 :=
  ⟨div_nonneg (hg.total h).1 (by positivity),div_le_one_of_le₀ (hg.total h).2 (by positivity)⟩

theorem avg_flip (g : Signal I A B) (h : Hist I A B) (hn : 0 < h.len) :
    average (flip g) h = 1 - average g h := by
  rw [average,average,total_flip,sub_div,div_self (by positivity : (h.len:ℝ) ≠ 0)]

def minimum (g : Signal I A B) (m : ℕ) : Hist I A B → ℝ
  | .root _ => 1
  | .snoc h z =>
    if m ≤ h.len then min (minimum g m h) (average g (h.snoc z)) else 1

theorem UnitPay.minimum (hg : UnitPay g) (m : ℕ) (h : Hist I A B) :
    0 ≤ minimum g m h ∧ minimum g m h ≤ 1 := by
  induction h with
  | root _ => simp [Play.minimum]
  | snoc h z ih =>
    rw [Play.minimum]
    split
    · exact ⟨le_min ih.1 (hg.avg _).1,(min_le_left _ _).trans ih.2⟩
    · exact ⟨zero_le_one,le_rfl⟩

theorem min_le_avg (g : Signal I A B) (hm : m < h.len) : minimum g m h ≤ average g h := by
  cases h with
  | root i => simp [Hist.len] at hm
  | snoc h z =>
    rw [minimum,if_pos (Nat.lt_succ_iff.mp hm)]
    exact min_le_right _ _

def horizon (p : Policy I A B) (g : Signal I A B) (i : I) (n : ℕ) :=
  (law p i n).avg (average g)

theorem horizon_flip (p : Policy I A B) (g : Signal I A B) (i : I) (hn : 0 < n) :
    horizon p (flip g) i n = 1-horizon p g i n := by
  have he := at_len p i n (f:=average (flip g)) (g:=fun h => 1-average g h)
    (fun h hh => avg_flip g h (hh.symm ▸ hn))
  rw [horizon,horizon,he,Expect.sub,Expect.const]

def tail (p : Policy I A B) (g : Signal I A B) (i : I) (m : ℕ) :=
  sInf (Set.range fun n => (law p i n).avg (minimum g m))

def lower (p : Policy I A B) (g : Signal I A B) (i : I) :=
  sSup (Set.range (tail p g i))

def upper (p : Policy I A B) (g : Signal I A B) (i : I) := 1 - lower p (flip g) i

theorem tail_le (hg : UnitPay g) (p : Policy I A B) (i : I) (m n : ℕ) :
    tail p g i m ≤ (law p i n).avg (minimum g m) := by
  refine csInf_le ⟨0,?_⟩ ⟨n,rfl⟩
  rintro _ ⟨t,rfl⟩
  exact (law p i t).lower fun h => (hg.minimum _ h).1

theorem tail_avg (hg : UnitPay g) (p : Policy I A B) (i : I) (hn : m < n) :
    tail p g i m ≤ horizon p g i n :=
  (tail_le hg p i m n).trans (restrict p i n fun _ h => min_le_avg _ (by rwa [h]))

theorem tail_best (hg : UnitPay g) (p : Policy I A B) (i : I) (m : ℕ) :
    tail p g i m ≤ lower p g i := by
  refine le_csSup ⟨1,?_⟩ ⟨m,rfl⟩
  rintro _ ⟨t,rfl⟩
  exact (tail_le hg p i t 0).trans ((law p i 0).upper fun h => (hg.minimum _ h).2)

theorem lower_unit (hg : UnitPay g) (p : Policy I A B) (i : I) :
    0 ≤ lower p g i ∧ lower p g i ≤ 1 := by
  constructor
  · apply le_trans _ (tail_best hg p i 0)
    apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨n,rfl⟩
    exact (law p i n).lower fun h => (hg.minimum _ h).1
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨m,rfl⟩
    exact (tail_le hg p i m 0).trans ((law p i 0).upper fun h => (hg.minimum _ h).2)

theorem ordered (hg : UnitPay g) (p : Policy I A B) (i : I) :
    lower p g i ≤ upper p g i := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨m,rfl⟩
  rw [upper,le_sub_comm]
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨k,rfl⟩
  let n := m+k+1
  have hm := tail_avg hg p i (by dsimp [n]; omega : m < n)
  have hk := tail_avg hg.flip p i (by dsimp [n]; omega : k < n)
  rw [horizon_flip p g i (Nat.succ_pos _)] at hk
  exact hk.trans (sub_le_sub_left hm 1)

end PriceGames.Play
