import PriceGames.Priority.Ordered

/-!
# Strategies for the nested priority recursion

This is the strategy step of Karelović and Zielonka, Theorem 11. The
construction works directly with the one-step operator. A history is
stored with the most recent state first, excluding the current state.
For each rank keep a natural number. A visit with a promised value above
the reward consumes one unit, and only a higher rank can refill it.
-/
noncomputable section
namespace PriceGames.Priority.Strategy
open Function Ordered Nearest

variable {n : ℕ} {F : (Fin n → ℝ) → Fin n → ℝ} {r x : Fin n → ℝ} {k : ℕ}

/-- A strategy certificate for the first k ranks. The second component
records the remaining exceptions at each rank. -/
structure Plan (n : ℕ) where
  promise : List (Fin n) → Fin n → ℝ
  left : List (Fin n) → Fin n → ℕ

structure Valid (F : (Fin n → ℝ) → Fin n → ℝ) (r : Fin n → ℝ)
    (k : ℕ) (x : Fin n → ℝ) (a : Plan n) : Prop where
  unit : ∀ h i, 0 ≤ a.promise h i ∧ a.promise h i ≤ 1
  stop : ∀ h i, k ≤ i.val → a.promise h i ≤ x i
  move : ∀ h i, i.val < k → a.promise h i ≤ F (a.promise (i :: h)) i
  low : ∀ h i j, i.val < k → j ≤ i → a.left (j :: h) i ≤ a.left h i
  spend : ∀ h i, i.val < k → r i < a.promise h i → a.left (i :: h) i < a.left h i

/-- Work just below the nearest fixed point. If this promise still
exceeds the reward, the one-step inequality has strict slack. -/
theorem slack {f : ℝ → ℝ} (hf : Good f) {c ε : ℝ} (hc : 0 ≤ c ∧ c ≤ 1) (he : 0 < ε) :
    ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ nearest f c ≤ t+ε ∧ t ≤ f t ∧ (c < t → t < f t) := by
  let w := nearest f c
  have hw := nearest_fixed (c:=c) hf
  have u : w ≤ 1 := max_le (lo_range hf).2 ((min_le_left _ _).trans (hi_range hf).2)
  let t := max 0 (w-ε)
  have ht : 0 ≤ t := le_max_left _ _
  have htw : t ≤ w := max_le ((lo_range hf).1.trans (le_max_left _ _)) (by linarith)
  have b : t ≤ 1 := htw.trans u
  refine ⟨t,⟨ht,b⟩,?_,?_,?_⟩
  · exact sub_le_iff_le_add.mp (le_max_right _ _)
  · have g := gap_anti hf htw
    change f w = w at hw
    linarith
  · intro h
    have lt : t < w := by
      apply max_lt <;> linarith [hc.1]
    apply lt_of_not_ge
    intro ge
    have ll := lo_le hf (t:=t) ⟨ht,b,ge⟩
    exact (not_le_of_gt lt) (max_le ll ((min_le_right _ _).trans h.le))

private def count (j : Fin n) : List (Fin n) → ℕ
  | [] => 0
  | i :: h => if i = j then count j h + 1 else count j h

private def suffix (j : Fin n) : List (Fin n) → List (Fin n)
  | [] => []
  | i :: h => if i = j then [] else i :: suffix j h

/-- On visit m the child works to accuracy d m. Deduct d m plus m
times the available slack, so a new child is affordable at each return. -/
private def join (j : Fin n) (a : ℕ → Plan n) (fee : ℕ → ℝ) (b : ℕ) : Plan n where
  promise h i := max 0 ((a (count j h)).promise (suffix j h) i - fee (count j h))
  left h i := if i = j then b - count j h else (a (count j h)).left (suffix j h) i

private theorem extend {j : Fin n} (H : Hyp F r) (hj : j.val = k)
    {a : ℕ → Plan n} {d fee : ℕ → ℝ} {t : ℝ} {b : ℕ}
    (valid : ∀ m, Valid F r k (update x j t) (a m))
    (start : ∀ m i, V F r k (update x j t) i ≤ (a m).promise [] i + d m)
    (nonneg : ∀ m, 0 ≤ d m) (cost : ∀ m, 0 ≤ fee m)
    (budget : ∀ m, t + d (m+1) + fee (m+1) ≤ F (V F r k (update x j t)) j + fee m)
    (last : ∀ m ≥ b, t ≤ r j + fee m) :
    Valid F r (k+1) x (join j a fee b) := by
  constructor
  · intro h i
    exact ⟨le_max_left _ _,max_le zero_le_one
      (sub_le_self _ (cost _) |>.trans ((valid _).unit _ _).2)⟩
  · intro h i hi
    have ne : i ≠ j := by intro eq; subst i; omega
    have le := (valid (count j h)).stop (suffix j h) i (by omega)
    rw [update_of_ne ne] at le
    exact max_le (((valid _).unit _ _).1.trans le)
      ((sub_le_self _ (cost _)).trans le)
  · intro h i hi
    let m := count j h
    let l := suffix j h
    refine max_le (H.unit _ _).1 ?_
    by_cases e : i = j
    · subst i
      have old : (a m).promise l j ≤ t := by
        simpa only [update_self] using (valid m).stop l j hj.ge
      have st := H.stable (V F r k (update x j t)) ((join j a fee b).promise (j :: h))
        (d (m+1) + fee (m+1)) (add_nonneg (nonneg _) (cost _)) (by
          intro i
          simp only [join,count,suffix,if_true]
          change V F r k _ i ≤ max 0 ((a (m+1)).promise [] i - fee (m+1)) + _
          linarith [start (m+1) i, le_max_right (0:ℝ) ((a (m+1)).promise [] i - fee (m+1))]) j
      change (a m).promise l j - fee m ≤ _
      linarith [budget m]
    · have sm : (join j a fee b).promise (i :: h) =
          fun u => max 0 ((a m).promise (i :: l) u - fee m) := by
        funext u
        simp only [join,count,suffix,if_neg e,m,l]
      rw [sm]
      have st := H.stable ((a m).promise (i :: l))
        (fun u => max 0 ((a m).promise (i :: l) u - fee m)) (fee m) (cost m)
        (fun u => sub_le_iff_le_add.mp (le_max_right _ _)) i
      have lt : i.val < k := by
        have : i.val ≠ j.val := fun q => e (Fin.ext q)
        omega
      exact sub_le_iff_le_add.mpr (((valid m).move l i lt).trans st)
  · intro h i y hi hy
    by_cases e : i = j
    · subst i
      simp only [join,count,if_true]
      split <;> omega
    · have yi : y ≠ j := by
        intro eq
        subst y
        exact e (le_antisymm (show i ≤ j from (by omega)) hy)
      have lt : i.val < k := by
        have : i.val ≠ j.val := fun q => e (Fin.ext q)
        omega
      simp only [join,count,suffix,if_neg e,if_neg yi]
      exact (valid _).low _ _ _ lt hy
  · intro h i hi high
    simp only [join,lt_max_iff] at high
    have gt := high.resolve_left (not_lt.mpr (H.range i).1)
    by_cases e : i = j
    · subst i
      have old := (valid (count j h)).stop (suffix j h) j hj.ge
      rw [update_self] at old
      have lt : count j h < b := lt_of_not_ge fun ge => by linarith [last _ ge]
      simp only [join,count,if_true]
      omega
    · have lt : i.val < k := by
        have : i.val ≠ j.val := fun q => e (Fin.ext q)
        omega
      simp only [join,count,suffix,if_neg e]
      exact (valid _).spend _ _ lt (gt.trans_le (sub_le_self _ (cost _)))

/-- Lower certificates exist for every intermediate stopping game.
The initial promise works for all starting states simultaneously. -/
theorem build (H : Hyp F r) (hk : k ≤ n) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    {ε : ℝ} (he : 0 < ε) :
    ∃ a, Valid F r k x a ∧ ∀ i, V F r k x i ≤ a.promise [] i + ε := by
  induction k generalizing x ε with
  | zero =>
    refine ⟨⟨fun _ => x,fun _ _ => 0⟩, ⟨fun _ => hx,fun _ _ _ => le_rfl,?_,?_,?_⟩,
      fun i => le_add_of_nonneg_right he.le⟩
    · intro h i hi; omega
    · intro h i j hi; omega
    · intro h i hi; omega
  | succ k ih =>
    let j : Fin n := ⟨k,hk⟩
    let f := loc F r k hk x
    let w := nearest f (r j)
    have hf : Good f := good_loc H hk (stable_V H k) x
    obtain ⟨t,ut,near,weak,strong⟩ := slack hf (H.range j) (half_pos he)
    let d : ℕ → ℝ := fun m => ε/4/2^m
    let gap := f t - t
    let fee := fun m => d m + (m:ℝ) * gap
    have dp (m : ℕ) : 0 < d m := by unfold d; positivity
    have gp : 0 ≤ gap := sub_nonneg.mpr weak
    have cost (m : ℕ) : 0 ≤ fee m := add_nonneg (dp m).le (mul_nonneg (by positivity) gp)
    have budget (m : ℕ) : t + d (m+1) + fee (m+1) ≤ f t + fee m := by
      simp only [fee,d,gap,Nat.cast_succ,pow_succ]
      exact le_of_eq (by ring)
    have last : ∃ b : ℕ, ∀ m ≥ b, t ≤ r j + fee m := by
      by_cases hr : t ≤ r j
      · exact ⟨0,fun m _ => hr.trans (le_add_of_nonneg_right (cost m))⟩
      have g : 0 < gap := sub_pos.mpr (strong (lt_of_not_ge hr))
      obtain ⟨b,hb⟩ := exists_nat_gt ((t - r j)/gap)
      refine ⟨b,fun m hm => ?_⟩
      have e := (div_lt_iff₀ g).mp (hb.trans_le (Nat.cast_le.mpr hm))
      dsimp only [fee]
      linarith [dp m]
    obtain ⟨b,hb⟩ := last
    have hu (i : Fin n) : 0 ≤ update x j t i ∧ update x j t i ≤ 1 := by
      rcases eq_or_ne i j with rfl | ne
      · simpa only [update_self] using ut
      · simpa only [update_of_ne ne] using hx i
    choose a va sa using fun m => ih (Nat.le_of_succ_le hk) hu (dp m)
    refine ⟨join j a fee b,extend H (j:=j) rfl va sa (fun m => (dp m).le) cost budget hb,?_⟩
    intro i
    rw [V_succ F r hk]
    have step := stable_V H k (update x j w) (update x j t) (ε/2) (half_pos he).le
      (upd_le (fun _ => le_add_of_nonneg_right (half_pos he).le) near) i
    have d0 : d 0 = ε/4 := by simp [d]
    have c0 : fee 0 = ε/4 := by simp [fee,d0]
    change V F r k (update x j w) i ≤ max 0 ((a 0).promise [] i - fee 0) + ε
    let v := max 0 ((a 0).promise [] i - fee 0)
    have h0 : (a 0).promise [] i ≤ v + fee 0 := sub_le_iff_le_add.mp (le_max_right _ _)
    refine step.trans ?_
    calc
      _ ≤ ((a 0).promise [] i + d 0) + ε/2 := add_le_add (sa 0 i) le_rfl
      _ ≤ ((v + fee 0) + d 0) + ε/2 := add_le_add (add_le_add h0 le_rfl) le_rfl
      _ = v + ε := by rw [c0,d0]; ring

/-! Complementing rewards lets the same construction handle Min. -/

def flip (x : Fin n → ℝ) := fun i => 1 - x i
def dual (F : (Fin n → ℝ) → Fin n → ℝ) := fun x => flip (F (flip x))

theorem flip_flip (x : Fin n → ℝ) : flip (flip x) = x := by
  funext i; simp [flip]

theorem dual_hyp (H : Hyp F r) : Hyp (dual F) (flip r) where
  stable x y c hc le i := by
    have h := H.stable (flip y) (flip x) c hc (fun j => by
      simp only [flip]; linarith [le j]) i
    change 1 - F (flip x) i ≤ 1 - F (flip y) i + c
    linarith
  unit x i := by
    change 0 ≤ 1 - F (flip x) i ∧ 1 - F (flip x) i ≤ 1
    constructor <;> linarith [H.unit (flip x) i]
  range i := by unfold flip; constructor <;> linarith [H.range i]

private theorem low_high {f g : ℝ → ℝ} (hf : Good f) (hg : Good g)
    (eq : ∀ t, g (1-t) = 1-f t) : lo g = 1-hi f := by
  have a := hi_range hf
  have b := lo_range hg
  apply le_antisymm
  · exact lo_le hg ⟨by linarith,by linarith,by rw [eq,hi_fixed hf]⟩
  · have e : 1 - lo g ≤ hi f := by
      refine le_hi hf ⟨by linarith,by linarith,?_⟩
      have h := eq (1-lo g)
      rw [sub_sub_cancel,lo_fixed hg] at h
      linarith
    linarith

private theorem complement {f g : ℝ → ℝ} (hf : Good f) (hg : Good g)
    (eq : ∀ t, g (1-t) = 1-f t) (c : ℝ) : nearest g (1-c) = 1-nearest f c := by
  have e : ∀ t, f (1-t) = 1-g t := by
    intro t
    have h := eq (1-t)
    rw [sub_sub_cancel] at h
    linarith
  have a := low_high hf hg eq
  have b := low_high hg hf e
  have h := lo_le_hi hf
  simp only [nearest,min_def,max_def]
  split_ifs <;> linarith

private theorem flip_update (x : Fin n → ℝ) (j : Fin n) (t : ℝ) :
    update (flip x) j (1-t) = flip (update x j t) := by
  funext i
  rcases eq_or_ne i j with rfl | ne
  · simp [flip]
  · simp [flip,update_of_ne ne]

theorem dual_V (H : Hyp F r) (k : ℕ) (x : Fin n → ℝ) :
    V (dual F) (flip r) k (flip x) = flip (V F r k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    by_cases h : k < n
    · let j : Fin n := ⟨k,h⟩
      have D := dual_hyp H
      have e : ∀ t, loc (dual F) (flip r) k h (flip x) (1-t) = 1 - loc F r k h x t := by
        intro t
        unfold loc
        rw [flip_update,ih]
        unfold dual
        rw [flip_flip]
        rfl
      have m := complement (good_loc H h (stable_V H k) x)
        (good_loc D h (stable_V D k) (flip x)) e (r j)
      rw [V_succ _ _ h,V_succ _ _ h]
      change V _ _ _ (update (flip x) j (nearest _ (1-r j))) = _
      rw [m,flip_update,ih]
    · rw [V_out _ _ h,V_out _ _ h,ih]

end PriceGames.Priority.Strategy
