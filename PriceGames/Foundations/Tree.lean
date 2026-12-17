import PriceGames.Foundations.Values

/-!
Histories record the initial state followed by the observed action pair
and successor at each stage. A strategy is an unrestricted function of
this entire history. Expectations here only use finite trees.
-/
noncomputable section
namespace PriceGames.Play

structure Expect (X : Type*) where
  avg : (X → ℝ) → ℝ
  const (c : ℝ) : avg (fun _ => c) = c
  mono {f g : X → ℝ} : (∀ i, f i ≤ g i) → avg f ≤ avg g
  add (f g : X → ℝ) : avg (fun i => f i + g i) = avg f + avg g
  scale (f : X → ℝ) (r : ℝ) : avg (fun i => r * f i) = r * avg f

namespace Expect
variable {X Y : Type*} (E : Expect X)

def pure (x : X) : Expect X :=
  ⟨fun f => f x,fun _ => rfl,fun h => h x,fun _ _ => rfl,fun _ _ => rfl⟩

def mix [Fintype X] (x : Mix X) : Expect X :=
  ⟨x.avg,x.const,fun h => x.mono h,x.add,x.scale⟩

def map (f : X → Y) : Expect Y :=
  ⟨fun g => E.avg (fun x => g (f x)), E.const,fun h => E.mono fun x => h (f x),
    fun a b => E.add (fun x => a (f x)) (fun x => b (f x)),
    fun a r => E.scale (fun x => a (f x)) r⟩

def bind (Q : X → Expect Y) : Expect Y :=
  ⟨fun f => E.avg (fun x => (Q x).avg f),
    by intro r; simp only [const],
    fun h => E.mono fun x => (Q x).mono h,
    by intro f g; simp only [add],
    by intro f r; simp only [scale]⟩

theorem lower {c : ℝ} {f : X → ℝ} (h : ∀ i, c ≤ f i) : c ≤ E.avg f :=
  (E.const c).symm.trans_le (E.mono h)

theorem upper {c : ℝ} {f : X → ℝ} (h : ∀ i, f i ≤ c) : E.avg f ≤ c :=
  (E.mono h).trans_eq (E.const c)

theorem sub (f g : X → ℝ) : E.avg (fun i => f i - g i) = E.avg f - E.avg g := by
  simpa using E.add f (fun i => -g i) |>.trans
    (congrArg (E.avg f + ·) (by simpa using E.scale g (-1) : E.avg (fun i => -g i) = -E.avg g))

theorem div (f : X → ℝ) (a : ℝ) : E.avg (fun i => f i / a) = E.avg f / a := by
  simpa only [div_eq_inv_mul] using E.scale f a⁻¹

theorem right (f : X → ℝ) (r : ℝ) : E.avg (fun i => f i * r) = E.avg f * r := by
  simpa only [mul_comm _ r] using E.scale f r

end Expect

abbrev Move (I A B : Type*) := A × B × I

inductive Hist (I A B : Type*) where
  | root (i : I)
  | snoc (h : Hist I A B) (z : Move I A B)

variable {I A B : Type*}

def Hist.state : Hist I A B → I
  | root i => i
  | snoc _ z => z.2.2

def Hist.len : Hist I A B → ℕ
  | root _ => 0
  | snoc h _ => h.len+1

abbrev Signal (I A B : Type*) := Hist I A B → Move I A B → ℝ
abbrev Policy (I A B : Type*) := Hist I A B → Expect (Move I A B)

def total (g : Signal I A B) : Hist I A B → ℝ
  | .root _ => 0
  | .snoc h z => total g h + g h z

def law (p : Policy I A B) (i : I) : ℕ → Expect (Hist I A B)
  | 0 => Expect.pure (.root i)
  | t+1 => (law p i t).bind fun h => (p h).map h.snoc

theorem next (p : Policy I A B) (i : I) (n : ℕ) (f : Hist I A B → ℝ) :
    (law p i (n+1)).avg f = (law p i n).avg (fun h => (p h).avg fun z => f (h.snoc z)) := rfl

theorem restrict (p : Policy I A B) (i : I) (n : ℕ) {f g : Hist I A B → ℝ}
    (h : ∀ a, Hist.len a = n → f a ≤ g a) :
    (law p i n).avg f ≤ (law p i n).avg g := by
  induction n generalizing f g with
  | zero => exact h (.root i) rfl
  | succ n ih =>
    rw [next,next]
    exact ih (fun a ha => (p a).mono fun z => h _ (by simp [Hist.len,ha]))

theorem at_len (p : Policy I A B) (i : I) (n : ℕ) {f g : Hist I A B → ℝ}
    (h : ∀ a, Hist.len a = n → f a = g a) :
    (law p i n).avg f = (law p i n).avg g :=
  le_antisymm (restrict p i n fun a ha => (h a ha).le) (restrict p i n fun a ha => (h a ha).ge)

theorem initial (p : Policy I A B) (i : I) (f : Hist I A B → ℝ) :
    (law p i 0).avg f = f (.root i) := rfl

theorem total_succ (p : Policy I A B) (i : I) (n : ℕ) (g : Signal I A B) :
    (law p i (n+1)).avg (total g) = (law p i n).avg (total g) +
      (law p i n).avg (fun h => (p h).avg (g h)) := by
  rw [next]
  simp only [total,Expect.add,Expect.const]

abbrev Max (I A B : Type*) [Fintype A] := Hist I A B → Mix A
abbrev Min (I A B : Type*) [Fintype B] := Hist I A B → Mix B

variable [Fintype I] [Fintype A] [Fintype B]

def play (G : Game I A B) (σ : Max I A B) (τ : Min I A B) : Policy I A B :=
  fun h => (Expect.mix (σ h)).bind fun a => (Expect.mix (τ h)).bind fun b =>
    (Expect.mix (G.next h.state a b)).map fun j => (a,b,j)

theorem play_eq (G : Game I A B) (σ : Max I A B) (τ : Min I A B)
    (h : Hist I A B) (f : Move I A B → ℝ) :
    (play G σ τ h).avg f =
      (σ h).avg fun a => (τ h).avg fun b => (G.next h.state a b).avg fun j => f (a,b,j) := rfl

def gain (G : Game I A B) : Signal I A B := fun h z => G.reward h.state z.1 z.2.1

end PriceGames.Play
