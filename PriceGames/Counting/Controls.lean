import PriceGames.Counting.CellCount

/-!
An explicit interface between data encoded as signed powers and the
integer matrix computation. The real-valued specification permits any
representation of a threshold within the length bound. Its choice does
not affect the answer.
-/
noncomputable section
namespace PriceGames.Count
open Finset Binary
open scoped Classical
variable {L F : Type*} {K H n J B P : ℕ}

structure Input (F : Type*) where
  runs : Runs (F → ℤ)
  final : F → ℤ

instance : Nonempty (Input F) := ⟨⟨[],0⟩⟩

def Represents [Fintype F] (n J B P : ℕ) (b : F → ℝ) (u : Input F) : Prop :=
  ∃ (c : Tape F n) (top : F → ℤ), Cuts J B b c top ∧
    expand u.runs = List.ofFn c ∧ u.runs.length ≤ 2 * (Fintype.card F * B) + 1 ∧
    u.final = fun f => clip (B+P) (top f)

variable [Fintype F] {b : F → ℝ} {u : Input F}

def controls (n J B P : ℕ) (b : F → ℝ) : Input F :=
  Classical.epsilon (Represents n J B P b)

theorem exists_manual (hb : ∀ f, Sparse J B (b f)) (n P : ℕ) :
    ∃ u : Input F, Represents n J B P b u := by
  obtain ⟨c,z,hc⟩ := cut_exists hb n
  exact ⟨⟨pack 0 0 (List.ofFn c),_⟩,c,z,hc,by simp [unpack],hc.runs,rfl⟩

theorem controls_ok (hb : ∀ f, Sparse J B (b f)) (n P : ℕ) :
    Represents n J B P b (controls n J B P b) := Classical.epsilon_spec (exists_manual hb n P)

theorem Represents.size (h : Represents n J B P b u) :
    u.runs.length ≤ 2 * (Fintype.card F * B) + 1 ∧ (expand u.runs).length = n ∧
    (∀ f, |u.final f| ≤ ((B+P:ℕ):ℤ)+1) ∧
    cost u.runs ≤ (2 * (Fintype.card F * B) + 1) * (1+2*width n) := by
  obtain ⟨c,z,_,he,hr,hz⟩ := h
  have hl : (expand u.runs).length = n := by simp [he]
  refine ⟨hr,hl,fun f => by rw [hz]; apply clip_bound,?_⟩
  have ht := cost_le u.runs
  rw [hl] at ht
  exact ht.trans (Nat.mul_le_mul_right _ hr)

variable [DecidableEq F] [Fintype L] [DecidableEq L] {a : Score L F}

def compute (n K J B P : ℕ) (a : Score L F) (b : F → ℝ) (s : F → Bool) : ℕ :=
  let u := controls n J B P b
  solve K (B+P) a u.runs u.final s

theorem Represents.correct (h : Represents n J B P b u)
    (ha : ∀ x f, |a x f| ≤ (P:ℤ)) (K : ℕ) (s : F → Bool) :
    solve K (B+P) a u.runs u.final s =
      ∑ x : L → Mask n K, if allowed a b s x then 1 else 0 := by
  obtain ⟨_,_,hc,he,_,hz⟩ := h
  rw [hz]
  exact compressed_count ha hc s K he

theorem compute_eq (ha : ∀ x f, |a x f| ≤ (P:ℤ)) (hb : ∀ f, Sparse J B (b f))
    (n K : ℕ) (s : F → Bool) :
    compute n K J B P a b s = ∑ x : L → Mask n K, if allowed a b s x then 1 else 0 :=
  (controls_ok hb n P).correct ha K s

def histogram (n K J B P : ℕ) (a : Score L F) {S : Finset ℝ} (r : Cells.Cell F S) : ℕ :=
  compute n K J B P (Cells.compare r a) (Cells.threshold r) (Cells.sense r)

theorem histogram_ok {S : Finset ℝ} (ha : ∀ x f, |a x f| ≤ (P:ℤ))
    (hs : ∀ t ∈ S, Sparse J B t) (n K : ℕ) (r : Cells.Cell F S) :
    histogram n K J B P a r = Cells.count n K a r := by
  rw [histogram,compute_eq (Cells.bounded r ha) (Cells.small r hs),Cells.count,card_filter]
  apply sum_congr rfl
  intro x _
  simp only [Cells.tests]

def codeCount (m K : ℕ) :=
  compute (F:=Empty) (L:=Bool) m K 0 0 0 (fun _ _ => 0) (fun _ => 0) (fun _ => true)

theorem codeCount_ok (m K : ℕ) : codeCount m K = Fintype.card (Code m K) := by
  unfold codeCount
  rw [compute_eq (fun _ _ => by simp) (fun _ => Sparse.zero _ _)]
  simp [allowed, Code, Fintype.card_fun,sq]

end PriceGames.Count
