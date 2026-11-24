# Linear-attention transformers are Turing complete (Lean 4)

A Lean 4 / Mathlib formalization, written as a joint final project for CSCI 1715 and PHIL 1835.

**Main theorem.** For every counter machine `M` there is an explicit one-layer transformer with
linear attention that simulates `M` one generated token per machine step, given exact rational
arithmetic and greedy chain-of-thought decoding. This is proved for three kinds of attention:

| Route | Attention | Compiler | Theorem |
|---|---|---|---|
| A | vanilla, unnormalized (one head) | `compileA` | `routeA_run` (D4) |
| B | delta rule / DeltaNet (two heads, `α = 1`) | `compileB` | `routeB_run` (D7) |
| C | normalized, Katharopoulos-style (one head) | `compileC` | `routeC_run` (D8) |

Counter machines are universal (Minsky 1967), so each of these architectures computes every
partial recursive function. This last step can be read in two ways:

- **Citing Minsky.** The main library `LinAttnTC` states it with Minsky's theorem as an explicit
  hypothesis (`D5_conditional`).
- **Fully in Lean.** The sub-project `Minsky/` proves Minsky's theorem with its own compiler
  (Mathlib's `Nat.Partrec'` → structured counter programs → flat counter machines), and
  `Minsky/Unconditional.lean` plugs it in: `LinAttnTC.D5`, `D5_delta`, `D5_normalized`.

Around the main theorem sits a ladder of smaller results (S1–S7, D1–D3) showing what breaks
without unbounded time or unbounded precision.

## Where to look

- `Audit/Challenge.lean`: **what is proved, in one place.** The headline theorems, stated with
  every definition they depend on, importing only Mathlib. A comparator checks that the project
  proves exactly these statements (see "Checking the result" below).
- `docs/formal-statement.md`: a guide to those definitions (how the project states "linear
  transformer" and "computes `f`"), with links into the source.
- `LinAttnTC/Statements.lean`: every result of the ladder in one place, with an axiom audit.
- `LinAttnTC/Model/`: the definitions (recurrent LM and decoding loop, attention heads,
  transformers).
- `LinAttnTC/Machine/Counter.lean`: counter machines.
- `LinAttnTC/Simulation/`: the simulation interface and the three routes.
- `LinAttnTC/Results/`: the smaller results and universality.
- `LinAttnTC/Examples.lean`: `#eval` tests that run the compiled transformers.
- `Minsky/`: the sub-project proving Minsky's theorem; start at `Minsky/Unconditional.lean`.
- `CLAUDE.md`: the project plan, modelling decisions and status log.
- `docs/ai-log.md`: record of AI-assisted work.

## Building

Requires [elan](https://github.com/leanprover/elan). The toolchain (`leanprover/lean4:v4.33.0`)
and Mathlib (`v4.33.0`) are pinned.

```
lake exe cache get   # download prebuilt Mathlib
lake build
```

Every result is `sorry`-free and depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`; `Statements.lean` checks this at build time.

## Checking the result

```
Audit/run.sh            # build, comparator, axiom audit (about two minutes once built)
Audit/mutation-test.sh  # optional: checks that the comparator rejects changed statements
```

The comparator (`Audit/Compare.lean`) checks three things against `Audit/Challenge.lean`:

- the theorems proved in the project have exactly the statements given there, with every
  definition they depend on identical term for term;
- the proofs use only the three standard axioms;
- every declaration of the project passes the Lean kernel again.

So reading `Audit/Challenge.lean` (and the Mathlib definitions it uses) tells you what has been
proved. See `Audit/README.md` for the details, and for what the checks do not cover.
