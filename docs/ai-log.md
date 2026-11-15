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
