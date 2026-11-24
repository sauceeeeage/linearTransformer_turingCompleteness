# AI log

Record of substantial AI-assisted work, for the course write-up's AI-use disclosure
(CLAUDE.md §2). Newest entries last.

## 2026-11-15 — Claude Code (Claude Fable 5.2)

**Phase 0 (setup).**
- Created the Lake project `LinAttnTC`, pinned to `leanprover/lean4:v4.33.0` with Mathlib tag
  `v4.33.0` (commit `db584cd`), the same versions as the CSCI 1715 course repo `fpv2026`.
- Created the directory layout from CLAUDE.md §5, this log, and `Scratch/`.
- Audited LeanBF (github.com/bangyen/leanbf) for Phase 5; findings are in CLAUDE.md §11.

**Phase 1 (definitions; drafted by Claude, pending student approval).**
- `LinAttnTC/Basic.lean`: `relu`, `clamp01`, `gate`, `tent`, `StrictWinner`, `argmax`.
- `LinAttnTC/Model/RecLM.lean`: generic recurrent LM, decoding loop (`step`, `run`, `trace`).
- `LinAttnTC/Model/LinearAttention.lean`: `linUpdate`, `HeadMem`, `LinHead`.
- `LinAttnTC/Model/DeltaNet.lean`: `deltaUpdate`, `Gate`, `DeltaHead`.
- `LinAttnTC/Model/Transformer.lean`: `Head`, `FFN`, `Layer`, `Transformer`, `toRecLM`.
- `LinAttnTC/Machine/Counter.lean`: `Instr`, `CounterMachine`, `Cfg`, `step`, `run`, `Computes`.

**Phase 4 (main theorem).**
- `LinAttnTC/Simulation/Interface.lean`: tokens `Op`/`Tok`, the `Simulates` interface, and the
  run-level theorem (`Simulates.respects`, `Simulates.start`, `Simulates.run_eq`), proved once
  for any `RecLM`.
- `LinAttnTC/Simulation/RouteA.lean`: the compiler `compileA` and the proof of D4
  (`routeA_respects`, `routeA_run`). Claude wrote the construction and the proofs.

**Phases 2–3 and conditional D5.**
- `Results/Warmups.lean` (S4), `Results/Contrast.lean` (S5, S6, D1, D2), `Results/AnBn.lean`
  (S7, D3, with the models `eqT` and `anbnT`), `Results/Universality.lean` (D5 conditional on
  `MinskyUniversality`), `Statements.lean` (all headline statements plus the axiom audit),
  `Examples.lean` (`#eval` tests).
- Fast evaluation (`Tab`, `toRecLMFast`, `toRecLMFast_eq`) in `Model/Transformer.lean`.

All statements, definitions and proofs above were drafted by Claude; the student reviews and
approves definitions and statements (CLAUDE.md §2).

## 2026-11-15 (second session) — Claude Code (Claude Fable 5.2)

**Phases 6 and 7 (Routes B and C).**
- `Simulation/Scoring.lean`: the shared scoring layer (`DimG`, `ffnG`, `unembedG`,
  `score_strictWinner`, `decideG`).
- `Simulation/RouteC.lean`: `compileC` (one normalized head) and the proof of D8.
- `Simulation/RouteB.lean`: `compileB` (two delta-rule heads) and the proof of D7. Claude checked
  the CLAUDE.md §4.5 sketch on paper first, then wrote the construction and proof.
- `Results/Universality.lean`: `DeltaComputable`, `NormAttnComputable` and their conditional
  universality theorems. `Statements.lean`: D7, D8 and their axiom audit.

**S7 non-regularity, README.** `eqLang_not_regular` (pumping lemma) in `Results/AnBn.lean`.

**Phase 5 (Minsky's theorem), as the sub-project `Minsky/`.** The student chose "own compiler as
a sub-project, keep D5 conditional in the main library". Claude designed and wrote all of it:
- `Minsky/Prog.lean`: the structured language, `Exec`, determinism, the macros `clear`,
  `transfer`, `copy`, `clearBlock`.
- `Minsky/Partrec.lean`: the calling convention (`Frame`, `Spec`, `TSpec`), the programs
  `zeroProg`, `succProg`, `getProg`, `compProg`, `precProg`, `rfindProg`, their correctness, and
  `exists_spec_of_partrec'`.
- `Minsky/Flatten.lean`: program points `Pt`, `entry`, `code`, `reaches_of_exec`,
  `exec_of_stepsTo`.
- `Minsky/Universality.lean`: `machine`, `machine_computes`, `minskyUniversality`.
- `Minsky/Unconditional.lean`: `LinAttnTC.D5`, `D5_delta`, `D5_normalized` and the axiom audit.
- `Minsky/Examples.lean`: `#eval` tests.

**D6 (halting is undecidable).** `LinAttnTC/Results/Halting.lean` (`universalFn`,
`universalFn_dom_not_computable`, `D6_conditional` and its delta/normalized versions) and the
unconditional `LinAttnTC.D6*` in `Minsky/Unconditional.lean`. Written by Claude.

## 2026-11-23/24 — Claude Code (Claude Opus 5.5)

**Questions answered.** The student asked four questions:

- which theorem the project proves against (`Nat.Partrec`, not a Mathlib Turing-machine
  theorem);
- which libraries it uses (only Mathlib, directly);
- whether there are `sorry`s or axioms (none);
- how a linear transformer is stated.

Claude answered them by inspecting the code and Mathlib, using two throwaway audit scripts.

**Audit (`Audit/`), at the student's request.** Claude wrote:

- `Audit/Challenge.lean` and `Audit/Challenge/CounterMachine.lean`: the 13 headline statements
  and the 60 definitions and types they depend on, copied from the project, importing only
  Mathlib.
- `Audit/Compare.lean`: a comparator in the style of leanprover/comparator. It checks that the
  statements and all their definitions are identical, that only the standard axioms are used,
  and replays the kernel.
- `Audit/Axioms.lean`: an axiom and `unsafe` audit of all 2,212 declarations, from one of the
  earlier scripts.
- `Audit/run.sh`, `Audit/mutation-test.sh` (7 mutations, all rejected), `Audit/README.md`, and a
  `lean_lib Audit` entry in `lakefile.toml`.

The student proposed the comparator idea; Claude designed and wrote the implementation.

**Constant-function review.** The student worried that the `fun _ => true` in some definitions
might be why the proofs work. Claude reviewed every constant function in the source; the table
is in `docs/formal-statement.md` §7. Claude added the lemma `Transformer.recognizes_toRecLM_iff`
(`Results/Contrast.lean`), which shows that S7 and D3 do not depend on `stop` or `isOut`.

**Documentation.** `docs/formal-statement.md` is a definition-by-definition guide to the formal
statement, with source links. Claude also made a shareable web page with the same content.
