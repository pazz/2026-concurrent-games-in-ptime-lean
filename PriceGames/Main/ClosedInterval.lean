import PriceGames.Foundations.Saddle

/-! Closed intervals, including a singleton at a tie. -/
noncomputable section
namespace PriceGames.Rises.Interval
variable {B : Type*}

/-- The feasible prefix is [L,R]. An empty interval remains empty. -/
def scan (U : Bool → B → ℝ) : List B → ℝ → ℝ → Bool
  | [], L, R => decide (L ≤ R)
  | j :: js, L, R =>
    let b := U false j
    let D := U true j - b
    if 0 < D then scan U js (max L (-b/D)) R
    else if D < 0 then scan U js L (min R (-b/D))
    else if 0 ≤ b then scan U js L R else false

theorem scan_iff (U : Bool → B → ℝ) (js : List B) (L R : ℝ) :
    scan U js L R = true ↔ ∃ t, L ≤ t ∧ t ≤ R ∧
      ∀ j ∈ js, 0 ≤ U false j + t*(U true j-U false j) := by
  induction js generalizing L R with
  | nil =>
    simp only [scan,decide_eq_true_eq,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨fun h => ⟨L,le_rfl,h⟩,fun ⟨_,l,r⟩ => l.trans r⟩
  | cons j js ih =>
    simp only [scan,List.forall_mem_cons]
    split
    · next h =>
      rw [ih]
      apply exists_congr
      intro t
      rw [max_le_iff,div_le_iff₀ h,neg_le_iff_add_nonneg,add_comm (t*_) (U false j)]
      tauto
    · next h =>
      split
      · next h' =>
        rw [ih]
        apply exists_congr
        intro t
        rw [le_min_iff,le_div_iff_of_neg h',neg_le_iff_add_nonneg,add_comm (t*_) (U false j)]
        tauto
      · next h' =>
        have e : U true j - U false j = 0 := by linarith
        simp only [e,mul_zero,add_zero]
        split
        · next hb => simp [ih,hb]
        · next hb => simp [hb]

variable [Fintype B] [Nonempty B]

def test (U : Bool → B → ℝ) := scan U Finset.univ.toList 0 1

theorem exact_sign (U : Bool → B → ℝ) : test U = true ↔ 0 ≤ Matrix.val U := by
  rw [test,scan_iff]
  simp only [Finset.mem_toList,Finset.mem_univ,forall_true_left]
  constructor
  · rintro ⟨t,hl,hu,h⟩
    let x : Mix Bool := ⟨fun i => if i then t else 1-t,
      by intro i; cases i <;> simp [hl,hu],by simp [Fintype.sum_bool]⟩
    apply Matrix.lower x
    intro j
    simp only [Mix.avg,Fintype.sum_bool,x,if_true,Bool.false_eq_true,if_false]
    linarith only [h j]
  · intro h
    obtain ⟨x,hx⟩ := Matrix.optimal_row U
    have hm := x.mass
    rw [Fintype.sum_bool] at hm
    refine ⟨x.prob true,x.pos _,by linarith [x.pos false],fun j => ?_⟩
    have e := h.trans (hx j)
    simp only [Mix.avg,Fintype.sum_bool] at e
    linarith only [e,congrArg (fun t : ℝ => t * U false j) hm]

/-- Comparing a lower endpoint with an upper endpoint needs just a minor. -/
theorem cross {a b c d : ℝ} (hp : 0 < a-b) (hn : c-d < 0) :
    -b/(a-b) ≤ -d/(c-d) ↔ a*d-c*b ≥ 0 := by
  rw [div_le_iff₀ hp,div_mul_eq_mul_div,le_div_iff_of_neg hn]
  constructor <;> intro h <;> linarith only [h]

end PriceGames.Rises.Interval
