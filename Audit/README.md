# Audit: machine checks of what is proved

Lean's kernel guarantees that every proof proves *its own* statement. This directory checks
the rest:

- the statements are the ones we claim;
- nothing beyond the three standard axioms is used anywhere;
- the checks themselves can tell a changed statement from an unchanged one.

| # | Check | Command | What it guarantees |
|---|---|---|---|
| 1 | Build | `lake build` | Lean accepts every proof. The `#guard_msgs in #print axioms` lines in [`LinAttnTC/Statements.lean`](../LinAttnTC/Statements.lean) and [`Minsky/Unconditional.lean`](../Minsky/Unconditional.lean) pin the axioms of every headline result. |
| 2 | Comparator | `lake build Audit`, then `lake env lean --run Audit/Compare.lean` | The theorems proved in the project are exactly the ones stated in [`Challenge.lean`](Challenge.lean). It also re-checks the whole project with the kernel. See below. |
| 3 | Axiom audit | `lake env lean Audit/Axioms.lean` | All 2,212 declarations of the project use only `propext`, `Classical.choice` and `Quot.sound`. None is an `axiom`, an `opaque` constant, or an `unsafe` or `partial` definition (apart from 16 compiler-generated `_unsafe_rec` helpers that proofs cannot use). |
| 4 | Comparator test | `Audit/mutation-test.sh` | The comparator rejects each of 7 small changes to a statement, such as `stop := fun _ => true`, a vanilla head that may be a delta head, or a weaker conclusion. |

`Audit/run.sh` runs checks 1–3 in order, in about two minutes once everything is built. The
comparator test takes about three minutes.

## The challenge: the one place to read

[`Challenge.lean`](Challenge.lean) and [`Challenge/CounterMachine.lean`](Challenge/CounterMachine.lean)
import **only Mathlib**. Together they contain three things:

- every definition that the headline statements depend on, copied verbatim from the project;
- the 13 headline theorems, stated with `sorry`: `D5`, `D5_delta`, `D5_normalized`, `D6`,
  `D6_delta`, `D6_normalized`, their six conditional versions, and Minsky's theorem
  `Minsky.minskyUniversality`;
- nothing else: no lemma, no construction, no compiler.

The `sorry`s are deliberate: this is the *challenge*, and the project holds the proofs. To know
what has been proved, read these two files plus the Mathlib definitions they use (`Nat.Partrec`,
`StateTransition.eval`, `ComputablePred`, `Matrix.mulVec`, …).
[`docs/formal-statement.md`](../docs/formal-statement.md) explains every definition.

The counter-machine definitions are in a separate file so they can be elaborated with exactly the
imports of their source, [`LinAttnTC/Machine/Counter.lean`](../LinAttnTC/Machine/Counter.lean).
The reason: Lean fills in hidden instance arguments according to what is imported. With more
imports, the `Zero ℕ` inside `[NeZero k]` comes out as a different (definitionally equal) term,
and the comparator rejects anything that is not identical.

## What the comparator checks

[`Compare.lean`](Compare.lean) imports only `Lean`. It loads the challenge and the project as
two separate environments, from the compiled `.olean` files, and checks:

1. **Imports.** The challenge imports only Mathlib (plus the implicit `Init`), and no project
   module is in its import closure. The project does not import the challenge.
2. **Statements.** Every theorem the challenge states with `sorry` is a theorem of the project
   with the same name, the same universe parameters and the same type. Bound-variable names
   are ignored.
3. **Definitions.** It walks everything those statements depend on: types, definition bodies,
   structures, inductive types with their constructors and recursors, and the types (not the
   proofs) of theorems used inside definitions. Every constant the challenge defines must be
   defined *identically, term for term*, in the project. Every library constant must come
   from the same Mathlib or core module in both. Today: 13 statements, 123 constants of
   ours (60 definitions and types, plus their constructors, projections and auto-generated
   helpers), and 123 library constants.
4. **Axioms.** The project's proofs of those theorems use only `propext`, `Classical.choice`
   and `Quot.sound`. It finds them by walking every proof term itself, not through
   `#print axioms`.
5. **Kernel replay.** It sends every declaration of the project to the Lean kernel again, in a
   fresh environment that holds only the project's Mathlib imports, as `lean4checker` does
   (`Lean.Environment.replay`). Use `--no-replay` to skip this step, and `--verbose` to list
   the library constants.

It is a small version of [leanprover/comparator](https://github.com/leanprover/comparator),
which became `lake comparator` in Lean v4.35.0. We are pinned to v4.33.0, and the standalone
tool needs the Linux-only `landrun` sandbox. If the project moves to Lean ≥ v4.35, the
official `lake comparator` can replace `Compare.lean` and use the same challenge files.

## What these checks do not cover

- **Whether the definitions are the right ones.** If a definition in the challenge were wrong,
  for example too permissive, the comparator would confirm that the project proves *that*
  wrong statement. Only a human reading the challenge can judge whether `Transformer`,
  `toRecLM`, `RecLM.run` and `LinAttnComputable` capture "a linear-attention transformer
  computes `f`". That is why the challenge is short and self-contained.
- **The trusted base.** That is Lean's kernel, the three axioms, and Mathlib's definitions
  (`Nat.Partrec` above all).
- **A hostile build machine.** `Compare.lean` runs in an ordinary Lean process, with no sandbox
  and no second, independent kernel. It protects against mistakes and drift. It does not
  protect against an adversary who controls the computer.

## When a statement changes on purpose

Change the project and the challenge in the same commit, after the change has been reviewed.
The comparator fails until the two agree. That is the point: it enforces CLAUDE.md §2's "keep
approved statements fixed" mechanically.
