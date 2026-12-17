import PriceGames.Foundations.Basic
import Mathlib.Data.Fintype.BigOperators

/-! A *data* result for materialization. A curried function with a let
binding may move work under its last argument at compilation. The
recurrence carries a finite table as a first-order value instead. -/
namespace PriceGames.Exec
open Finset
variable {I V : Type*}

def table (I : Type*) [Fintype I] {V : Type*} (f : I → V) : Finset (I × V) :=
  univ.map ⟨fun i => (i,f i), fun _ _ h => congrArg Prod.fst h⟩

structure Snapshot (I V : Type*) where
  data : Finset (I × V)

@[noinline] def save [Fintype I] (f : I → V) : Snapshot I V := ⟨table I f⟩

def readAt [DecidableEq I] [LinearOrder V] (v : V) (t : Snapshot I V) (i : I) :=
  let A := t.data.filter (fun p => p.1 = i)
  if h : A.Nonempty then A.sup' h Prod.snd else v

@[simp] theorem saved [Fintype I] [DecidableEq I] [LinearOrder V] (v : V) (f : I → V) :
    readAt v (save f) = f := by
  funext i
  have e : (table I f).filter (fun p => p.1 = i) = {(i,f i)} := by
    ext ⟨a,b⟩
    simp [table]
    aesop
  simp [save,readAt,e]

theorem save_card [Fintype I] (f : I → V) : (save f).data.card = Fintype.card I := by
  simp [save,table]

/-- Retain one finite table inside a pair before returning a function. -/
@[noinline] def bundle [Fintype I] [DecidableEq I] [LinearOrder V]
    (v : V) (f : I → V) (x : X) : (I → V) × X :=
  (readAt v (save f),x)

@[simp] theorem bundle_eq [Fintype I] [DecidableEq I] [LinearOrder V]
    (v : V) (f : I → V) (x : X) : bundle v f x = (f,x) := by rw [bundle,saved]

end PriceGames.Exec
