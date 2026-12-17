import PriceGames.ArbitraryActions.Columns.MatrixSearch
import PriceGames.Counting.SparseWords.Sums
import PriceGames.Main.Labels
import PriceGames.MeanPayoff.Discount.Precision

/-!
Clear the common denominator in an outer label. All entries are signed
integer sums. No expansion of the stopping probability or the price grid
is needed. The fraction permits either convention used for discounting.
-/
noncomputable section
namespace PriceGames.Input
open Finset Certificates
open Discount (bits bits_pos)

variable {I A B : Type*} [Fintype I] {G : Game I A B} {N J K H m t : ℕ}

structure Common (N : ℕ) (G : Game I A B) : Prop where
  pos : 0 < N
  next : ∀ i a b j, ∃ c : ℕ, (N:ℝ)*(G.next i a b).prob j = c
  reward : ∀ i a b, ∃ c : ℕ, (N:ℝ)*G.reward i a b = c

theorem word {x : ℝ} (hx : ∃ c : ℕ, x = c) (h : x ≤ N) :
    Sparse (width N) (width N) x := by
  obtain ⟨c,rfl⟩ := hx
  exact Sparse.natural (lt_of_le_of_lt (by exact_mod_cast h) (lt_width N))

theorem Common.p (h : Common N G) (i : I) (a : A) (b : B) (j : I) :
    Sparse (width N) (width N) ((N:ℝ)*(G.next i a b).prob j) := by
  let hm := G.next i a b
  have hs : hm.prob j ≤ 1 := (single_le_sum (s:=univ) (fun i _ => hm.pos i)
    (mem_univ j)).trans_eq hm.mass
  exact word (h.next i a b j) (mul_le_of_le_one_right (by positivity) hs)

theorem Common.r (h : Common N G) (i : I) (a : A) (b : B) :
    Sparse (width N) (width N) ((N:ℝ)*G.reward i a b) :=
  word (h.reward i a b) (mul_le_of_le_one_right (by positivity) (G.range _ _ _).2)

structure Fraction (J K : ℕ) (a d : ℝ) : Prop where
  num : Sparse J K a
  den : Sparse J K d
  pos : 0 < d

theorem dyadic (M : ℕ) : Fraction M 1 1 (2^M) :=
  ⟨by simpa using (Sparse.power (Nat.zero_le M)),Sparse.power le_rfl,by positivity⟩

theorem odds (M : ℕ) : Fraction M 2 1 (2^M+1) := by
  have h := dyadic M
  exact ⟨h.num.extend (by decide),h.den.add h.num,by positivity⟩

def raw (G : Game I A B) (N H : ℕ) (a d : ℝ) (p : I → ℝ) (i : I) (u : A) (v : B) : ℝ :=
  (d-a)*(∑ j, ((N:ℝ)*(G.next i u v).prob j)*p j) +
  2^H*(a*((N:ℝ)*G.reward i u v)) - d*((N:ℝ)*p i)

def multiplier (N H : ℕ) (d : ℝ) : ℝ := d*((N:ℝ)*2^H)

theorem multiplier_pos {d : ℝ} (hp : 0 < N) (hd : 0 < d) (H : ℕ) :
    0 < multiplier N H d := by unfold multiplier; positivity

theorem clears (N H : ℕ) (G : Game I A B) (a : ℝ) {d : ℝ} (hd : 0 < d)
    (p : I → ℝ) (i : I) (u : A) (v : B) :
    raw G N H a d p i u v = multiplier N H d *
      residual (G.next i u v) (G.reward i u v) (a/d) (fun j => bits H*p j) i := by
  have e : (∑ j, ((N:ℝ)*(G.next i u v).prob j)*p j) = N*(G.next i u v).avg p := by
    simp only [Mix.avg,mul_sum,mul_assoc]
  rw [raw,e,residual,Mix.scale]
  unfold multiplier bits
  field_simp
  ring

def exponent (d J m H : ℕ) := J+(d+m)+H
def length (n d K t : ℕ) := (K+K)*(n*(d*t)) + K*d + K*(d*t)

/-- Only the number of terms needed for each cleared input contributes
to the length of the sum. The exponent bound is a separate parameter. -/
theorem short_of_words {a d : ℝ} {p : I → ℝ} {c e : ℕ}
    (hn : Sparse c e (N:ℝ))
    (hnext : ∀ i u v j, Sparse c e ((N:ℝ)*(G.next i u v).prob j))
    (hpay : ∀ i u v, Sparse c e ((N:ℝ)*G.reward i u v))
    (hd : Fraction J K a d) (hp : ∀ i, Sparse m t (p i)) (H : ℕ) (i : I) (u : A) (v : B) :
    Sparse (exponent c J m H) (length (Fintype.card I) e K t)
      (raw G N H a d p i u v) := by
  have hs := Sparse.total (fun j => (hnext i u v j).product (hp j))
  have lo := (hd.den.sub hd.num).product hs
  have mi := (hd.num.product (hpay i u v)).shift H
  have hi := hd.den.product (hn.product (hp i))
  exact ((lo.enlarge (Nat.le_add_right _ H) le_rfl).add
    (mi.enlarge (by omega) le_rfl)).sub
    (hi.enlarge (Nat.le_add_right _ H) le_rfl)

theorem short {a d : ℝ} {p : I → ℝ} (h : Common N G) (hd : Fraction J K a d)
    (hp : ∀ i, Sparse m t (p i)) (H : ℕ) (i : I) (u : A) (v : B) :
    Sparse (exponent (width N) J m H) (length (Fintype.card I) (width N) K t)
      (raw G N H a d p i u v) :=
  short_of_words (Sparse.natural (lt_width N)) h.p h.r hd hp H i u v

def height (n N J K m t H : ℕ) :=
  width (length n (width N) K t) + exponent (width N) J m H

theorem within {a d : ℝ} {p : I → ℝ} (h : Common N G) (hd : Fraction J K a d)
    (hp : ∀ i, Sparse m t (p i)) (H : ℕ) (i : I) :
    Sign.Height (height (Fintype.card I) N J K m t H) (raw G N H a d p i) :=
  fun u v => (short h hd hp H i u v).envelope

end PriceGames.Input
