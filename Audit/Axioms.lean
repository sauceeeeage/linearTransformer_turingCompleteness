import LinAttnTC
import Minsky

/-!
# Axiom audit of every declaration in the project

Run from the project root, after `lake build`:

    lake env lean Audit/Axioms.lean

(or `Audit/run.sh`). `lean` exits with status 1 if a check fails.

The `#guard_msgs in #print axioms` lines in `LinAttnTC/Statements.lean` and
`Minsky/Unconditional.lean` check the headline results, and the comparator
(`Audit/Compare.lean`) checks the theorems stated in the challenge. This file checks *every*
declaration defined in a `LinAttnTC.*` or `Minsky.*` module, in any namespace: helpers,
auxiliary and private declarations, and the whole results ladder (S1–S7, D1–D4, D7, D8). For
each one:

* it depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`. A `sorry`
  would show up as `sorryAx`, and `native_decide` as `Lean.ofReduceBool`;
* it is not an `axiom` or an `opaque` constant, and it is not an `unsafe` or `partial`
  definition. The only exceptions are the `…._unsafe_rec` helpers that the compiler generates
  for executable code. No theorem can use them, because the kernel does not let safe
  declarations refer to unsafe ones.

It also prints which packages are in the project's import closure.
-/

open Lean Elab Command

-- Which packages are in the import closure, by number of modules.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut counts : Std.HashMap Name Nat := {}
  for m in mods do
    counts := counts.insert m.getRoot (counts.getD m.getRoot 0 + 1)
  let rows := counts.toArray.qsort (fun a b => a.2 > b.2)
  logInfo m!"modules in the import closure of LinAttnTC + Minsky: {mods.size}\n\
    by package (root namespace): {rows.toList}"

-- The audit itself.
#eval show CommandElabM Unit from do
  let env ← getEnv
  let isOurs : Name → Bool := fun n =>
    match env.getModuleIdxFor? n with
    | some idx =>
      let root := (env.header.moduleNames[idx.toNat]!).getRoot
      root == `LinAttnTC || root == `Minsky
    | none => false
  let compilerHelper : Name → Bool
    | .str _ "_unsafe_rec" => true
    | _ => false
  let names := env.constants.map₁.fold (init := #[]) fun acc n _ =>
    if isOurs n then acc.push n else acc
  let standard := [``propext, ``Classical.choice, ``Quot.sound]
  let mut union : NameSet := {}
  let mut offenders : Array (Name × Array Name) := #[]
  let mut nThm : Nat := 0
  let mut nDef : Nat := 0
  let mut odd : Array Name := #[]
  let mut helpers : Array Name := #[]
  for n in names do
    let axs ← collectAxioms n
    for a in axs do union := union.insert a
    if axs.any (fun a => !standard.contains a) then offenders := offenders.push (n, axs)
    match env.find? n with
    | some (.thmInfo _) => nThm := nThm + 1
    | some (.defnInfo d) =>
      nDef := nDef + 1
      if d.safety != .safe then
        if compilerHelper n then helpers := helpers.push n else odd := odd.push n
    | some (.axiomInfo _) => odd := odd.push n
    | some (.opaqueInfo _) => odd := odd.push n
    | _ => pure ()
  let summary := m!"declarations from LinAttnTC/Minsky modules: {names.size} \
    ({nThm} theorems, {nDef} definitions, the rest inductive types and their constructors \
    and recursors)\n\
    axioms used by any of them (union): {union.toList}\n\
    compiler-generated `_unsafe_rec` helpers (not usable by proofs): {helpers.size}"
  unless offenders.isEmpty && odd.isEmpty do
    throwError m!"AXIOM AUDIT FAILED\n{summary}\n\
      declarations using a non-standard axiom: {offenders.toList}\n\
      axiom / opaque / unsafe / partial declarations: {odd.toList}"
  logInfo m!"axiom audit passed\n{summary}\n\
    declarations using a non-standard axiom: none\n\
    axiom / opaque / unsafe / partial declarations (other than those helpers): none"
