import PriceGames.Foundations.Variation

/-!
A single deterministic estimate holds simultaneously for all averages
past a given horizon. This avoids interchanging a liminf and expectation.
-/
noncomputable section
namespace PriceGames.Play
variable {I A B : Type*} {p : Policy I A B} {g : Signal I A B} {u : I → ℝ} {e : ℝ}
    {m K : ℕ}

def floorValue (u : I → ℝ) (m : ℕ) (h : Hist I A B) :=
  anchor m u h - total (after m (inc u)) h

theorem total_nonneg (hg : ∀ h z, 0 ≤ g h z) (h : Hist I A B) :
    0 ≤ total g h := by
  induction h with
  | root _ => exact le_rfl
  | snoc h z ih => exact add_nonneg ih (hg _ _)

theorem floor_next (u : I → ℝ) {h : Hist I A B} (hm : m ≤ h.len) (z : Move I A B) :
    floorValue u m (h.snoc z) = floorValue u m h - inc u h z := by
  simp only [floorValue,anchor,total,after,if_pos hm,sub_sub]

theorem floor_now (u : I → ℝ) (m : ℕ) (h : Hist I A B) :
    floorValue u m h ≤ u h.state := by
  induction h with
  | root i => simp [floorValue,anchor,total,Hist.state]
  | snoc h z ih =>
    by_cases he : m ≤ h.len
    · rw [floor_next u he]
      unfold inc
      linarith only [ih,neg_le_abs (u (h.snoc z).state - u h.state)]
    · rw [floorValue,anchor,if_neg he,after_zero _ (by simp [Hist.len]; omega),sub_zero]

theorem earned_floor (hu : UnitVec u) (m : ℕ) (h : Hist I A B) :
    (h.len:ℝ)*floorValue u m h - m ≤ total (earned u) h := by
  induction h with
  | root i => simp [Hist.len,total]
  | snoc h z ih =>
    by_cases he : m ≤ h.len
    · have hl : floorValue u m (h.snoc z) ≤ floorValue u m h := by
        rw [floor_next u he]
        exact sub_le_self _ (abs_nonneg _)
      rw [Hist.len,Nat.cast_succ,total,earned]
      linarith only [ih,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) h.len),
        floor_now u m (h.snoc z)]
    · have hb : ((h.snoc z).len:ℝ) ≤ m := by
        exact_mod_cast (show h.len+1 ≤ m by omega)
      have hl := (floor_now u m (h.snoc z)).trans (hu _).2
      apply le_trans _ (total_nonneg (fun a t => (hu (a.snoc t).state).1) _)
      exact sub_nonpos.mpr ((mul_le_of_le_one_right (by positivity) hl).trans hb)

namespace Account
variable (H : Account p g u e)

def floor (m K : ℕ) (h : Hist I A B) :=
  floorValue u m h - 5*e - ((m:ℝ)+total H.cost h)/K

theorem floor_le (m K : ℕ) (h : Hist I A B) : H.floor m K h ≤ 1 := by
  have he := (floor_now u m h).trans (H.unit _).2
  unfold floor
  exact (sub_le_self _ (div_nonneg (add_nonneg (by positivity) (total_nonneg H.nonneg h))
    (by positivity))).trans (by linarith [H.ep])

theorem floor_mono {h : Hist I A B} (hm : m ≤ h.len) (K : ℕ) (z : Move I A B) :
    H.floor m K (h.snoc z) ≤ H.floor m K h := by
  unfold floor
  rw [floor_next _ hm,total]
  exact sub_le_sub (sub_le_sub_right
      (sub_le_self _ (show 0 ≤ inc u h z from abs_nonneg _)) _)
    (div_le_div_of_nonneg_right (add_le_add_left (le_add_of_nonneg_right (H.nonneg h z)) _)
      (Nat.cast_nonneg _))

theorem floor_avg (m : ℕ) {h : Hist I A B} (hk : 0 < K) (hn : K ≤ h.len) :
    H.floor m K h ≤ average g h := by
  let c := (m:ℝ) + total H.cost h
  have hc : 0 ≤ c := add_nonneg (Nat.cast_nonneg _) (total_nonneg H.nonneg h)
  have hl : (K:ℝ) ≤ h.len := by exact_mod_cast hn
  have hd : c ≤ (c / K)*h.len := by
    have hh : 0 < (K:ℝ) := by exact_mod_cast hk
    exact (div_mul_cancel₀ c hh.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hl (div_nonneg hc hh.le))
  rw [average,le_div_iff₀ (by exact_mod_cast hk.trans_le hn : (0:ℝ) < h.len)]
  unfold floor
  unfold c at hd
  linarith only [H.score h,earned_floor H.unit m h,hd]

theorem floor_min (hm : m ≤ K) (h : Hist I A B) :
    H.floor m (K+1) h ≤ minimum g K h := by
  induction h with
  | root i => exact H.floor_le _ _ _
  | snoc h z ih =>
    rw [minimum]
    split
    · rename_i he
      exact le_min ((H.floor_mono (hm.trans he) _ z).trans ih)
        (H.floor_avg _ (Nat.succ_pos K) (Nat.succ_le_succ he))
    · exact H.floor_le _ _ _

theorem mean_min (i : I) (hm : m ≤ K)
    (hc : ((m:ℝ)+3/H.rate)/(K+1) ≤ e) (n : ℕ) (hn : m ≤ n)
    (ht : (law p i n).avg (total (after m (inc u))) ≤ e) :
    u i - 15*e ≤ (law p i n).avg (minimum g K) := by
  apply le_trans _ ((law p i n).mono (H.floor_min hm))
  unfold floor
  simp only [floorValue,Expect.sub,Expect.div,Expect.add,Expect.const,Nat.cast_succ]
  rw [anchor_eq p u i hn]
  have hb := (div_le_div_of_nonneg_right (add_le_add_left (H.cost_bound i n) (m:ℝ))
    (by positivity : (0:ℝ) ≤ K+1)).trans hc
  linarith only [H.expected_u i m,hb,ht]

include H in
theorem liminf (hg : UnitPay g) (i : I) : u i - 15*e ≤ lower p g i := by
  obtain ⟨m,hm⟩ := H.late i
  obtain ⟨k,hk⟩ := exists_nat_gt (((m:ℝ) + 3/H.rate)/e)
  let K := max m k
  have hm' : m ≤ K := le_max_left _ _
  have hk' : (k:ℝ) ≤ K := by exact_mod_cast (le_max_right m k)
  have hc : ((m:ℝ)+3/H.rate)/(K+1) ≤ e := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < K+1)]
    have he : (m:ℝ)+3/H.rate < k*e := (div_lt_iff₀ H.ep).mp hk
    linarith only [he,H.ep,mul_le_mul_of_nonneg_right hk' H.ep.le]
  apply le_trans _ (tail_best hg p i K)
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨n,rfl⟩
  rcases le_or_gt m n with hn|hn
  · exact H.mean_min i hm' hc n hn (hm n hn)
  · apply le_trans (show u i - 15*e ≤ 1 by linarith only [H.ep,(H.unit i).2])
    rw [← (law p i n).const 1]
    apply restrict
    rintro (_|⟨h,z⟩) he
    · exact le_rfl
    · change h.len+1 = n at he
      rw [minimum,if_neg (by omega)]

end Account
end PriceGames.Play
