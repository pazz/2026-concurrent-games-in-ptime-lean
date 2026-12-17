import Lean
import Lean.Replay

/-! Replay all safe project declarations and their transitive external
dependencies, beginning with an empty, trust-level-zero environment.
The imported environment supplies proposed declarations only. -/
open Lean

namespace FromAxioms
def axiomType (n : Name) (params : List Name) : Option Expr := Id.run do
  let prop := mkSort .zero
  let arr (A B : Expr) := mkForall .anonymous .default A B
  let imp (id : Name) (A B : Expr) := mkForall id .implicit A B
  if n == `propext && params.isEmpty then
    return some (imp `a prop (imp `b prop
      (arr (mkApp2 (mkConst `Iff) (mkBVar 1) (mkBVar 0))
        (mkApp3 (mkConst `Eq [.succ .zero]) prop (mkBVar 2) (mkBVar 1)))))
  let [p] := params | return none
  let u := Level.param p
  if n == `Classical.choice then
    return some (imp `α (mkSort u) (arr
      (mkApp (mkConst `Nonempty [u]) (mkBVar 0)) (mkBVar 1)))
  if n == `Quot.sound then
    let R := arr (mkBVar 0) (arr (mkBVar 1) prop)
    let H := mkApp2 (mkBVar 2) (mkBVar 1) (mkBVar 0)
    let q := mkApp2 (mkConst `Quot [u]) (mkBVar 4) (mkBVar 3)
    let into := mkApp2 (mkConst `Quot.mk [u]) (mkBVar 4) (mkBVar 3)
    let eq := mkApp3 (mkConst `Eq [u]) q (mkApp into (mkBVar 2)) (mkApp into (mkBVar 1))
    return some (imp `α (mkSort u) (imp `r R (imp `a (mkBVar 1) (imp `b (mkBVar 2) (arr H eq)))))
  return none

def checkAxiom (ci : ConstantInfo) : IO Unit := do
  let some t := axiomType ci.name ci.levelParams |
    throw (IO.userError s!"Unexpected axiom {ci.name}")
  unless t.eqv ci.type do
    throw (IO.userError s!"Unexpected axiom type for {ci.name}\n{ci.type}\nExpected {t}")

structure Inventory where
  seen : NameSet := {}
  axioms : NameSet := {}
  byModule : Std.HashMap Nat (Array Name) := {}
  project : Nat := 0
  thms : Nat := 0
  projectThms : Nat := 0

def permitted (n : Name) : Bool :=
  [`propext,`Classical.choice,`Quot.sound].contains n

partial def collect (src : Environment) (name : Name) : StateT Inventory IO Unit := do
  if (← get).seen.contains name then return
  let some c := src.find? name | throw (IO.userError s!"Missing dependency {name}")
  unless c.name == name do throw (IO.userError s!"Wrong name for {name}")
  if c.isUnsafe || c.isPartial then throw (IO.userError s!"Non-safe dependency {name}")
  let some k := src.getModuleIdxFor? name | throw (IO.userError s!"No module for {name}")
  let localDecl := (`PriceGames).isPrefixOf src.header.moduleNames[k]!
  if let .axiomInfo _ := c then
    checkAxiom c
    modify fun s => { s with axioms := s.axioms.insert name }
  if [`sorryAx,`Lean.ofReduceBool,`Lean.ofReduceNat,`Lean.trustCompiler].contains name then
    throw (IO.userError s!"Invalid dependency {name}")
  modify fun s => { s with
    seen := s.seen.insert name
    project := s.project + (if localDecl then 1 else 0)
    thms := s.thms + (if c.isTheorem then 1 else 0)
    projectThms := s.projectThms + (if localDecl && c.isTheorem then 1 else 0)
    byModule := s.byModule.insert k (((s.byModule.get? k).getD #[]).push name) }
  for m in c.getUsedConstantsAsSet do collect src m
  if let .inductInfo info := c then
    for n in info.all do collect src n

def gather (src : Environment) (roots : Array Name) : StateT Inventory IO Unit := do
  if roots.isEmpty then
    for mod in src.header.moduleNames, md in src.header.moduleData do
      if (`PriceGames).isPrefixOf mod then
        for c in md.constants do
          unless c.isUnsafe || c.isPartial do collect src c.name
  else
    for n in roots do collect src n
  -- Quot is a kernel primitive. Its four entries are added together.
  for n in [`Eq,`Quot,`Quot.mk,`Quot.lift,`Quot.ind] do collect src n

def status (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

def batch (env src : Environment) (names : Array Name) (mod : Name) : IO Environment := do
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for n in names do
    if (env.find? n).isSome then continue
    let some c := src.find? n | throw (IO.userError s!"No source entry for {n}")
    decls := decls.insert n c
  try
    return ← (Environment.ofKernelEnv env.toKernelEnv).replay decls
  catch e =>
    throw (IO.userError s!"While replaying {mod} from {decls.size} entries\n{e}")

def audit (src : Environment) (r : Inventory) : IO Unit := do
  let mut env ← mkEmptyEnvironment 0
  unless env.constants.toList.isEmpty && env.header.moduleNames.isEmpty &&
      env.header.trustLevel == 0 do throw (IO.userError "The initial environment was not empty")
  status "PASS  Empty initial environment, zero constants and zero imported modules, trust level zero"
  status s!"Closure of {r.seen.size} names from {r.byModule.size} modules"
  status s!"Project {r.project} declarations of which {r.projectThms} are theorems"
  status s!"External {r.seen.size - r.project} declarations of which {r.thms - r.projectThms} are theorems"
  for a in r.axioms do
    let some ci := src.find? a | throw (IO.userError s!"Missing axiom {a}")
    status s!"Assumption {a}  {ci.type}"
  -- Establish equality first. Replay the primitive quotient declaration once.
  env ← batch env src #[`Eq,`Eq.refl] `Eq
  env ← batch env src #[`Quot] `Quot
  let mut done := 0
  for mod in src.header.moduleNames, i in [:src.header.moduleNames.size] do
    if let some names := r.byModule[i]? then
      env ← batch env src names mod
      done := done + 1
      if done % 250 == 0 then status s!"Replayed {done} modules"
  let finalEnv := env.toKernelEnv
  for n in r.seen do
    let some proposed := src.find? n | throw (IO.userError s!"Source lost {n}")
    let some checked := finalEnv.find? n | throw (IO.userError s!"Kernel did not produce {n}")
    if checked.type != proposed.type then throw (IO.userError s!"Type mismatch for {n}")
    if let .thmInfo th := proposed then
      let .thmInfo cr := checked | throw (IO.userError s!"No theorem proof for {n}")
      unless cr.value == th.value do throw (IO.userError s!"Proof body mismatch for {n}")
  let mut actual := 0
  for (n,c) in finalEnv.constants.toList do
    if let .axiomInfo _ := c then
      checkAxiom c
      unless permitted n && r.axioms.contains n do throw (IO.userError s!"Unauthorized axiom {n}")
    actual := actual + 1
  unless actual ≥ r.seen.size do throw (IO.userError "Incomplete replay")
  status s!"PASS  All {r.seen.size} requested entries checked against kernel output"
  status s!"PASS  {actual} kernel entries including generated recursors, {r.axioms.size} allowed axioms"

def saveTerms (src : Environment) (r : Inventory) (folder : System.FilePath) : IO Unit := do
  IO.FS.createDirAll folder
  let mut cs := #[]
  let mut chunks := ""
  let index ← IO.FS.Handle.mk (folder / "Declarations.tsv") .write
  index.putStrLn "Module\tKind\tDeclaration"
  for mod in src.header.moduleNames, i in [:src.header.moduleNames.size] do
    if let some names := r.byModule[i]? then
      chunks := chunks ++ s!"{names.size} {mod}\n"
      for n in names do
        let some ci := src.find? n | throw (IO.userError s!"Missing {n}")
        let kind := match ci with
          | .axiomInfo _ => "axiom"
          | .thmInfo _ => "theorem"
          | .defnInfo _ => "definition"
          | .opaqueInfo _ => "opaque"
          | .ctorInfo _ => "constructor"
          | .recInfo _ => "recursor"
          | .quotInfo _ => "quotient"
          | .inductInfo _ => "inductive"
        index.putStrLn s!"{mod}\t{kind}\t{n}"
        cs := cs.push ci
  index.flush
  IO.FS.writeFile (folder / "Blocks.txt") chunks
  let data : ModuleData := ⟨#[],cs.map ConstantInfo.name,cs,#[],#[]⟩
  saveModuleData (folder / "ProofTerms.olean") `ProofTerms data
  status s!"Wrote {cs.size} kernel entries in {r.byModule.size} blocks"

end FromAxioms

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let src ← importModules #[{module := `PriceGames}] {}
  match args with
  | ["export-proof-data",folder] =>
    let (_,r) ← (FromAxioms.gather src #[]).run {}
    FromAxioms.saveTerms src r folder
  | _ =>
    let (_,r) ← (FromAxioms.gather src (args.map String.toName).toArray).run {}
    FromAxioms.audit src r
