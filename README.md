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

- `LinAttnTC/Statements.lean`: every headline statement in one place, with an axiom audit.
  Start here.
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
