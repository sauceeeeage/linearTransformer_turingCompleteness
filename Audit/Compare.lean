import Lean

/-!
# The comparator: is the theorem we proved the theorem we stated?

Run from the project root, after `lake build` and `lake build Audit`:

    lake env lean --run Audit/Compare.lean            # all checks
    lake env lean --run Audit/Compare.lean --no-replay  # skip the (slower) kernel replay

(or just `Audit/run.sh`, which also builds everything first).

This is a small re-implementation of the checks of
[leanprover/comparator](https://github.com/leanprover/comparator). That tool became
`lake comparator` in Lean v4.35.0, but this project is pinned to v4.33.0, and the standalone
version needs the Linux-only `landrun` sandbox. This script runs anywhere and imports only Lean.

It loads two environments side by side from the compiled `.olean` files:

* the **challenge** `Audit.Challenge`: it imports only Mathlib, copies the definitions the
  headline statements need, and states the headline theorems with `sorry`;
* the **solution**: the project's libraries `LinAttnTC` and `Minsky`.

It then checks:

1. **Imports.** The challenge imports only Mathlib modules, and no project module is in its
   import closure. The project does not import the challenge.
2. **Same statements.** Every theorem that the challenge states with `sorry` is a theorem in
   the project with the same name, the same universe parameters and the same type. Types are
   compared up to the names of bound variables.
3. **Same definitions.** We collect every constant these statements depend on, transitively:
   types, definition bodies, inductive types with their constructors and recursors, and the
   types (not proofs) of theorems used inside definitions.
   * A constant defined in the challenge must be defined by the project, identically.
   * A constant from a library (Mathlib, core) must come from the same module in both
     environments.

   So a definition that differs from its challenge copy (a changed body, an extra hypothesis,
   a `fun _ => True`) fails the check, wherever it is used.
4. **Axioms.** The project's proofs of these theorems use only `propext`, `Classical.choice` and
   `Quot.sound`. We find these by walking every type and every proof reached, independently of
   `#print axioms`.
5. **Kernel replay** (skip with `--no-replay`). Every declaration of the project is sent to the
   Lean kernel again. The replay starts from a fresh environment with only the project's
   external imports, as `lean4checker` does (`Lean.Environment.replay`).

The exit code is 0 iff every check passes.

What this does **not** check is whether the definitions in `Audit/Challenge.lean` are the right
definitions. That is for a human to judge, by reading that one file.
-/

open Lean

namespace Audit

/-- The challenge's root module. The challenge consists of it and the modules below it
(`Audit.Challenge.*`). -/
def challengeModule : Name := `Audit.Challenge

def isChallengeModule (m : Name) : Bool := challengeModule.isPrefixOf m

/-- The modules whose import closure is the solution. -/
def solutionModules : Array Name := #[`LinAttnTC, `Minsky]

/-- A module belongs to the project iff its root is one of these. -/
def projectRoots : List Name := [`LinAttnTC, `Minsky]

/-- The axioms a proof may use. -/
def permittedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def isProjectModule (m : Name) : Bool := projectRoots.contains m.getRoot

/-- The module in which `n` is declared, if `n` is imported. -/
def moduleOf? (env : Environment) (n : Name) : Option Name :=
  (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!

/-- The module data of an imported module. -/
def moduleData? (env : Environment) (m : Name) : Option ModuleData := do
  let idx ← env.header.moduleNames.findIdx? (· == m)
  env.header.moduleData[idx]?

/-- What a declaration refers to *as a statement*: types and definition bodies, never proofs. -/
def statementDeps : ConstantInfo → Array Name
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants
  | .axiomInfo v => v.type.getUsedConstants
  | .quotInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => v.type.getUsedConstants.push v.induct
  | .recInfo v => v.rules.foldl (fun acc r => acc ++ r.rhs.getUsedConstants)
      (v.type.getUsedConstants ++ v.all.toArray)

/-- Everything a declaration refers to, proofs included (to collect axioms). -/
def allDeps : ConstantInfo → Array Name
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | ci => statementDeps ci

def kindName : ConstantInfo → String
  | .defnInfo _ => "a definition"
  | .thmInfo _ => "a theorem"
  | .opaqueInfo _ => "an opaque constant"
  | .axiomInfo _ => "an axiom"
  | .quotInfo _ => "a quotient primitive"
  | .inductInfo _ => "an inductive type"
  | .ctorInfo _ => "a constructor"
  | .recInfo _ => "a recursor"

def quotKindId : QuotKind → Nat
  | .type => 0
  | .ctor => 1
  | .lift => 2
  | .ind => 3

/-- `none` if the two declarations are the same, otherwise the first difference found.
For theorems only the statement counts (proof irrelevance). `Expr` equality `==` is
α-equivalence: bound-variable names and binder annotations are ignored. -/
def difference? (a b : ConstantInfo) : Option String :=
  if kindName a != kindName b then
    some s!"it is {kindName a} in the challenge but {kindName b} in the project"
  else if a.levelParams != b.levelParams then some "the universe parameters differ"
  else if !(a.type == b.type) then some "the types differ"
  else match a, b with
    | .defnInfo x, .defnInfo y =>
      if !(x.value == y.value) then some "the definition bodies differ"
      else if x.safety != y.safety then some "the safety levels (safe/unsafe/partial) differ"
      else none
    | .opaqueInfo x, .opaqueInfo y =>
      if !(x.value == y.value) || x.isUnsafe != y.isUnsafe then some "the opaque bodies differ"
      else none
    | .inductInfo x, .inductInfo y =>
      if x.numParams != y.numParams || x.numIndices != y.numIndices || x.all != y.all ||
          x.ctors != y.ctors || x.numNested != y.numNested || x.isRec != y.isRec ||
          x.isUnsafe != y.isUnsafe || x.isReflexive != y.isReflexive then
        some "the inductive types differ"
      else none
    | .ctorInfo x, .ctorInfo y =>
      if x.induct != y.induct || x.cidx != y.cidx || x.numParams != y.numParams ||
          x.numFields != y.numFields || x.isUnsafe != y.isUnsafe then
        some "the constructors differ"
      else none
    | .recInfo x, .recInfo y =>
      let sameRules := x.rules.length == y.rules.length &&
        (x.rules.zip y.rules).all fun (r, s) =>
          r.ctor == s.ctor && r.nfields == s.nfields && r.rhs == s.rhs
      if x.all != y.all || x.numParams != y.numParams || x.numIndices != y.numIndices ||
          x.numMotives != y.numMotives || x.numMinors != y.numMinors || x.k != y.k ||
          x.isUnsafe != y.isUnsafe || !sameRules then
        some "the recursors differ"
      else none
    | .quotInfo x, .quotInfo y =>
      if quotKindId x.kind != quotKindId y.kind then some "the quotient kinds differ" else none
    | .axiomInfo x, .axiomInfo y =>
      if x.isUnsafe != y.isUnsafe then some "the axioms differ" else none
    | _, _ => none

/-- The result of walking the statements' dependencies. -/
structure Closure where
  /-- Constants defined in the challenge, each checked identical in the project. -/
  defined : Array Name := #[]
  /-- Library constants reached from those, each checked to come from the same module. -/
  library : NameSet := {}
  errors : Array String := #[]

/-- Walk everything the statements `roots` depend on, comparing each constant across the
challenge environment `chal` and the solution environment `sol`. Library constants are compared
but not walked into: both environments load the very same Mathlib `.olean` files. -/
def compareClosure (chal sol : Environment) (roots : Array Name) : Closure := Id.run do
  let mut defined : Array Name := #[]
  let mut library : NameSet := {}
  let mut errors : Array String := #[]
  let mut seen : NameSet := {}
  let mut work := roots
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    match chal.find? n, sol.find? n with
    | none, _ => errors := errors.push s!"{n}: not found in the challenge"
    | some _, none => errors := errors.push s!"{n}: used by the challenge but missing from the project"
    | some c, some s =>
      let mc := moduleOf? chal n
      let ms := moduleOf? sol n
      if (mc.map isChallengeModule).getD false then
        unless (ms.map isProjectModule).getD false do
          errors := errors.push s!"{n}: defined in the challenge, but in the project it comes from {ms}"
        if let some d := difference? c s then
          errors := errors.push s!"{n}: {d}"
        defined := defined.push n
        work := work ++ statementDeps c
      else
        if mc != ms then
          errors := errors.push s!"{n}: comes from {mc} in the challenge but from {ms} in the project"
        else if let some d := difference? c s then
          errors := errors.push s!"{n}: {d}"
        library := library.insert n
  return { defined, library, errors }

/-- The axioms that `roots` depend on in `env`: walk every type, body and proof reached.
Also returns any referenced constant that is missing from `env` (there should be none). -/
def axiomsOf (env : Environment) (roots : Array Name) : NameSet × Array Name := Id.run do
  let mut axs : NameSet := {}
  let mut missing : Array Name := #[]
  let mut seen : NameSet := {}
  let mut work := roots
  while !work.isEmpty do
    let n := work.back!
    work := work.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => missing := missing.push n
    | some ci =>
      if ci matches .axiomInfo _ then axs := axs.insert n
      work := work ++ allDeps ci
  return (axs, missing)

/-- Does the declaration's proof or body mention `sorryAx`? -/
def usesSorry (ci : ConstantInfo) : Bool :=
  match ci.value? (allowOpaque := true) with
  | some v => v.getUsedConstants.contains ``sorryAx
  | none => false

/-- Re-check every declaration of the project's modules with the kernel, on top of a fresh
environment importing only the project's non-project imports. Returns the number of project
modules, of declarations, and of those `replay` skips because they are `unsafe` or `partial`
(compiler-only code, which theorems cannot use). Throws if the kernel rejects anything. -/
def replayProject (sol : Environment) : IO (Nat × Nat × Nat) := do
  let names := sol.header.moduleNames
  let data := sol.header.moduleData
  let mut imports : Array Import := #[]
  let mut seenImports : NameSet := {}
  let mut consts : Std.HashMap Name ConstantInfo := {}
  let mut nMods := 0
  for i in [0:names.size] do
    if isProjectModule names[i]! then
      nMods := nMods + 1
      let d := data[i]!
      for imp in d.imports do
        if !isProjectModule imp.module && !seenImports.contains imp.module then
          seenImports := seenImports.insert imp.module
          imports := imports.push { module := imp.module }
      for n in d.constNames, ci in d.constants do
        consts := consts.insert n ci
  let base ← importModules imports {}
  discard <| Lean.Environment.replay consts base
  let skipped := consts.fold (init := 0) fun k _ ci => if ci.isUnsafe || ci.isPartial then k + 1 else k
  return (nMods, consts.size, skipped)

/-- The "main" constants, for display: not constructors, recursors, `casesOn`, structure
projections or other auto-generated helpers. (All of them are compared regardless.) -/
def isMain (env : Environment) (n : Name) : Bool :=
  !n.isInternalDetail && !env.isProjectionFn n && !isAuxRecursor env n &&
    match env.find? n with
    | some (.ctorInfo _) | some (.recInfo _) => false
    | _ => true

def ok (msg : String) : IO Unit := IO.println s!"  [ok]   {msg}"

def fail (msg : String) : IO Unit := IO.println s!"  [FAIL] {msg}"

def names (ns : Array Name) : String := ", ".intercalate (ns.toList.map toString)

end Audit

open Audit in
def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let t0 ← IO.monoMsNow
  IO.println s!"Comparator: challenge {challengeModule}  vs  solution {names solutionModules}"
  let chal ← importModules #[{ module := challengeModule }] {}
  let sol ← importModules (solutionModules.map fun m => { module := m }) {}
  let mut failures : Nat := 0

  -- 1. Imports. Every challenge module imports only Mathlib (or another challenge module; `Init`,
  -- the prelude, is imported implicitly by every file).
  let chalMods := chal.header.moduleNames.filter isChallengeModule
  let chalData := chalMods.filterMap (moduleData? chal ·)
  if chalMods.isEmpty || chalData.size != chalMods.size then
    fail s!"cannot find the challenge modules"; return 1
  let direct := chalData.flatMap fun d =>
    (d.imports.map (·.module)).filter fun m => !isChallengeModule m && m != `Init
  let nonMathlib := direct.filter (·.getRoot != `Mathlib)
  let projInClosure := chal.header.moduleNames.filter isProjectModule
  if nonMathlib.isEmpty && projInClosure.isEmpty then
    ok s!"the challenge ({names chalMods}) imports only Mathlib ({direct.size} imports); \
      no project module is in its import closure ({chal.header.moduleNames.size} modules)"
  else
    failures := failures + 1
    fail s!"the challenge imports non-Mathlib modules [{names nonMathlib}], \
      or has project modules [{names projInClosure}] in its import closure"
  let chalInSol := sol.header.moduleNames.filter isChallengeModule
  unless chalInSol.isEmpty do
    failures := failures + 1
    fail s!"the project imports the challenge modules {names chalInSol}"

  -- 2. The statements: the theorems that the challenge states with `sorry`.
  let stated := (chalData.flatMap fun d => (d.constNames.zip d.constants).filterMap fun (n, ci) =>
    if ci matches .thmInfo _ && usesSorry ci then some n else none).qsort Name.lt
  if stated.isEmpty then
    failures := failures + 1
    fail "the challenge states no theorem"
  let mut statementsOk := true
  for t in stated do
    match sol.find? t with
    | some (.thmInfo _) =>
      unless (moduleOf? sol t |>.map isProjectModule).getD false do
        statementsOk := false
        fail s!"{t} is not a theorem of the project"
    | _ =>
      statementsOk := false
      fail s!"{t} is not proved in the project (missing, or not a theorem)"
  if !statementsOk then failures := failures + 1

  -- 3. Same statements and same definitions, transitively.
  let cl := compareClosure chal sol stated
  let verbose := args.contains "--verbose"
  if cl.errors.isEmpty && statementsOk then
    ok s!"{stated.size} theorems have identical statements in the project: {names stated}"
    let defs := cl.defined.filter fun n => !stated.contains n
    let main := (defs.filter (isMain chal)).qsort Name.lt
    ok s!"{defs.size} constants defined in the challenge are identical, term for term, in the \
      project: {main.size} definitions and types ({names main}), plus {defs.size - main.size} \
      constructors, projections, recursors and other auto-generated helpers"
    ok s!"{cl.library.size} library constants used by them come from the same Mathlib/core \
      modules in both environments{if verbose then ": " ++ names (cl.library.toArray.qsort Name.lt) else " (--verbose lists them)"}"
  else
    failures := failures + 1
    for e in cl.errors do fail e

  -- 4. Axioms of the project's proofs of these theorems.
  let mut allAxioms : NameSet := {}
  let mut axiomsOk := true
  for t in stated do
    let (axs, missing) := axiomsOf sol #[t]
    unless missing.isEmpty do
      axiomsOk := false
      fail s!"{t}: refers to missing constants {names missing}"
    for a in axs do
      allAxioms := allAxioms.insert a
      unless permittedAxioms.contains a do
        axiomsOk := false
        fail s!"{t} depends on the axiom {a}"
  if axiomsOk then
    ok s!"the project's proofs use only the axioms {names (allAxioms.toArray.qsort Name.lt)}"
  else
    failures := failures + 1

  -- 5. Kernel replay of the whole project.
  if args.contains "--no-replay" then
    IO.println "  [skip] kernel replay (--no-replay)"
  else
    let t1 ← IO.monoMsNow
    try
      let (nMods, nConsts, nSkipped) ← replayProject sol
      ok s!"kernel replay: the kernel accepted again all {nConsts - nSkipped} declarations of the \
        {nMods} project modules, replayed on top of Mathlib alone ({(← IO.monoMsNow) - t1} ms; \
        {nSkipped} compiler-only `unsafe` helpers skipped, as lean4checker does)"
    catch e =>
      failures := failures + 1
      fail s!"kernel replay: {e}"

  let dt := (← IO.monoMsNow) - t0
  if failures == 0 then
    IO.println s!"All checks passed ({dt} ms)."
    return 0
  else
    IO.eprintln s!"{failures} check(s) FAILED ({dt} ms)."
    return 1
