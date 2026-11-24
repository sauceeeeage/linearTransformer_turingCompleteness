# CLAUDE.md: linear-attention transformers are Turing complete (Lean 4)

This is the project guide for Claude Code and for me, the student. Claude Code loads it automatically at the start of every session; treat it as the plan of record. It records what we are proving, what is already decided, and the roadmap. Anything marked *Decided* changes only after asking me.

**Current phase:** Phases 0–7 are proved and axiom-clean, including the unconditional D5 and D6 (via the `Minsky` sub-project). The definitions are Claude Code drafts that still need my review; see §11 "Awaiting my approval". Remaining: Phase 8 (stretch), Phase 9 (write-ups). See §7. A comparator (`Audit/`) checks that the proved theorems are exactly the ones stated in `Audit/Challenge.lean`.

---

## 1. The project in brief

- **Courses.** This is a joint final project for **CSCI 1715** and **PHIL 1835**.
  - CSCI 1715 is a Lean 4 course; its final project is "prove something in Lean".
  - PHIL 1835 needs a paper on the symbolic vs. sub-symbolic AI debate.
- **Main goal.** A Lean 4 proof that linear-attention transformers are Turing complete when they have exact rational ("unbounded") precision and chain-of-thought (CoT) decoding. Around it sit a ladder of smaller results, plus contrast results that show what breaks without each ingredient.
- **The idea in one line.** A linear-attention state is a running sum, so it can hold counters. Counter machines are universal (Minsky). So a transformer that simulates any counter machine, one generated token per machine step, is Turing complete.
- **Why counters and not a Turing machine tape.** A tape stored as numbers needs multiplying and dividing by the alphabet size to read and write it. A one-layer linear-attention state can only add a token-chosen amount per step. Minsky's construction already turns tapes into counters, and it stays on the machine side.

## 2. Working agreement (Claude Code: follow these)

- **Who writes what.** We write everything together, definitions and theorem statements included; my professor encourages getting help from online resources and LLMs. Help me draft and refine definitions and statements, as well as proofs, splitting them into lemmas, finding Mathlib lemmas, and debugging. I review and approve definitions and statements before they count as final.
- **Keep approved statements fixed.** You may edit `LinAttnTC/Model/`, `LinAttnTC/Machine/` and `LinAttnTC/Statements.lean`. Once I've approved a definition or statement, don't change what it means without asking, and never weaken a statement to make a proof go through.
- **No axioms.** `sorry` is fine in work in progress. A result is **done** only when `#print axioms` on it shows nothing beyond `propext`, `Classical.choice` and `Quot.sound`.
- **Computable constructions.** Keep constructions computable where possible, and add `#eval` sanity checks for them.
- **AI log.** Record substantial AI-assisted work in `docs/ai-log.md`: the date, and what you wrote or proved. The course write-up will disclose AI use.
- **Versions.** Don't change the Lean toolchain or the Mathlib version without asking.
- **Check every Lean name.** The names in this file come from memory and from a literature survey, and may be wrong or outdated; Mathlib moved its Turing machine files in 2026. Check each name in the actual library before relying on it.
- **Keep the log current.** When a decision in this file changes, update §11.

## 3. Decided modelling choices

| Choice | Decision | Why |
|---|---|---|
| Numbers | `ℚ` everywhere | "Unbounded precision" means exact, finite rationals. Real weights give super-Turing power and aren't computable. |
| Unbounded time | Autoregressive CoT: one discrete token per step from a finite vocabulary, greedy argmax, stop on a stop token | If continuous vectors were fed back, or a block were looped, the FFN alone could act as a Siegelmann–Sontag RNN, and attention would be irrelevant. With discrete tokens, all unbounded memory has to live in the attention state. |
| Architecture | Residual stream, ReLU FFN, no layer norm, no positional encoding (NoPE), feature map φ = id | Simple and standard enough. Each one is listed as a modelling choice in the write-up. |
| Simulated machine | k-counter machines with `inc`, `jzdec`, `out`, `halt` | Counters are what an additive state holds naturally. |
| Input / output | Prompt `bos aⁿ` (unary). The output is the number of `emit` tokens generated before stopping. | This matches `Nat.Partrec`. A one-layer NoPE model only sees token counts (S5), so binary input is out of scope. |
| Uniformity | One fixed transformer per machine; weights never depend on n | Otherwise it is a non-uniform family, which proves much less. |
| Decoding loop | It only computes logits, takes the argmax (fixed tie-break), appends, and stops on a stop token | No hidden computation happens outside the model. |
| Constructions | An explicit `def compileA : CounterMachine → Transformer`, not just `∃` | This allows `#eval` tests and a later halting-undecidability corollary. |
| Variants | Route A (vanilla, unnormalized) first, then B (delta rule), then C (vanilla, normalized) | A is the quickest route to a complete theorem. B is the most novel. |
| Libraries | Mathlib first: `Turing.eval`, `Turing.Respects`, `Turing.tr_eval`, `Nat.Partrec`. CSLib only if we need its URM (Phase 5). | Fewer version conflicts. |

## 4. Proof strategy

### 4.1 The correspondence: one machine step is one token

| Counter machine | Transformer |
|---|---|
| Current instruction ℓ | Label of the last token |
| Counters c₀ … c₍ₖ₋₁₎ | The attention state |
| An instruction's effect (+1, −1 or nothing on one counter) | The key/value write of the token that names the move |
| "Is c_r zero?" | Attention readout (the query picks counter r) plus a ReLU gadget in the FFN |
| Choosing the next instruction | FFN, then unembedding, then argmax |
| One machine step | One generated token |
| Input n | Prompt `bos aⁿ`; each `a` is `inc 0` |
| `out` / `halt` | `emit` tokens / stop tokens |

### 4.2 Tokens

```lean
inductive Op (k : ℕ) where
  | noop | inc (r : Fin k) | dec (r : Fin k) | emit

inductive Tok (k : ℕ) (L : Type) where
  | bos | a | step (ℓ : L) (op : Op k)
```

`step ℓ op` means "the machine has just moved to instruction ℓ, and the move did `op`". `bos` and `a` count as label `start`, with ops `noop` and `inc 0`.

From instruction ℓ with counters c, the next token is:
- `inc r ℓ'` gives `step ℓ' (inc r)`.
- `jzdec r z p` gives `step z noop` if `c r = 0`, and `step p (dec r)` otherwise.
- `out ℓ'` gives `step ℓ' emit`.
- `halt` gives no next token. Tokens whose label is a `halt` instruction are stop tokens.

So every machine move is exactly one token, and the machine halting is the same event as the transformer stopping.

### 4.3 The proof in five steps

1. Define `compile M` explicitly.
2. Define the relation `R cfg st`. It says three things:
   - the label of `st.last` is `cfg.label`;
   - the attention state represents `cfg.regs` (how it does depends on the route);
   - the output counts agree.
3. Prove the **one-step lemma**. Assuming `R cfg st`:
   - (a) **feed spec:** appending token τ updates the represented counters by τ's op;
   - (b) **decide spec:** the logits have a strict winner, and it is the machine's next token;
   - (c) **stop spec:** the model stops exactly when the machine halts.
4. Lift to whole runs.
   - Step 3 gives `Turing.Respects M.step T.step R`.
   - `Turing.tr_eval` and `tr_eval_dom` then give: T halts on `bos aⁿ` exactly when M halts on n, and the outputs match.
5. Prove universality: every `Nat.Partrec` function has a counter machine (Phase 5).

### 4.4 The counter-layer interface: prove the run-level theorem once

Prove "feed, decide and stop specs imply `Respects`, the same halting behaviour and the same output" **once**, for any model. After that, each route only has to prove its own feed and decide specs.

**Shared scoring trick.** For each `jzdec` label ℓ, the FFN computes a *gated signed value* u_ℓ:
- u_ℓ = 0 when ℓ is not the current label.
- Otherwise, u_ℓ < 0 if the tested counter is 0, and u_ℓ > 0 if it isn't.

The logits are linear in the label indicators I_ℓ (which come from the embedding) and in u_ℓ:
- the zero-branch successor of ℓ gets I_ℓ − u_ℓ;
- the nonzero-branch successor gets I_ℓ + u_ℓ;
- the successor of an `inc` or `out` instruction ℓ gets I_ℓ;
- every other token gets 0.

The correct token then scores 1 + |u_ℓ|, the other branch scores 1 − |u_ℓ|, and everything else scores 0. So the correct token is the strict winner **even when |u_ℓ| is tiny**, because argmax only compares logits and doesn't care about their scale. This one lemma serves all three routes.

**Gating gadget.** For I ∈ {0, 1} and |d| ≤ 2, define
`gate d I := relu (d − 2(1 − I)) − relu (−d − 2(1 − I))`. It equals `I * d`.

### 4.5 The three routes

**Route A: vanilla, unnormalized (main).** One layer, one head.
- **Keys** are one-hot per counter: k = e_r for `inc r`, `dec r` and `a`, and k = 0 for every other token.
- **Values** are v = +1 for `inc` and `a`, and v = −1 for `dec`. So slot r of the state S = Σ v kᵀ is exactly c_r, an integer.
- **Query.** It is e_r, where r is the counter tested by the current instruction, so the readout is o = c_r.
- **FFN.** h_ℓ = relu(I_ℓ − o) is 1 exactly when ℓ is current and c_r = 0; this uses o ≥ 0. Set u_ℓ = I_ℓ − 2h_ℓ. No gating is needed.
- **Precision.** The integers never exceed the number of steps, so about log t bits.

**Route B: delta rule (Gated DeltaNet with gate α = 1, as in Qwenputer). UNVERIFIED SKETCH: check it on paper first.**
- **Update rule:** `S' = α S (I − β k kᵀ) + β v kᵀ`.
- **Setup.** One layer and two heads, "up" and "down".
  - Keys are one-hot per counter, and values are v = 1.
  - The write strength is β = ½ when the head writes, and β = 0 otherwise. (Alternatively, keep β = ½ and write to a spare "dummy" slot.)
- **What a write does.** A write to slot r gives s_r ← (s_r + 1)/2, so after a writes, s_r = 1 − 2^(−a).
- **Inc and dec.** `inc r` and `a` write slot r (slot 0 for `a`) of the up head; `dec r` writes slot r of the down head. So up_r = 1 − 2^(−a_r) and down_r = 1 − 2^(−b_r), with c_r = a_r − b_r.
- **Reading.** The query e_r reads both heads.
- **Decision value.** d := (3/2)·up_r − down_r − 1/2 = 2^(−b_r) − (3/2)·2^(−a_r).
  - If c_r = 0, then d = −½·2^(−a_r) < 0.
  - If c_r > 0, then d ≥ ½·2^(−a_r) > 0.
  - |d| < 2, so u_ℓ = gate d I_ℓ.
- **Precision.** About t bits. The gap that decides "zero or not" is exponentially small, and that is exactly where argmax ignoring scale is needed.
- **Why it matters.** If this holds, it is probably the most novel result: the literature survey found no Turing-completeness proof for pure (Gated) DeltaNet.
- **Modelling choice for α and β.** Treat them as `clamp01` of an affine map of the input. This is a rational stand-in for the sigmoid.

**Route C: vanilla, normalized (Katharopoulos-style).** One layer, one head.
- **Key** is constant (k = 1), so the normalizer is z = t, the number of tokens so far.
- **Values** are the counter-increment vector plus a `bos` flag coordinate.
- **Readout.** It gives c_r/t for each r, plus 1/t from the `bos` flag.
- **Decision value.** d := c_r/t − ½·(1/t) is negative exactly when c_r = 0, and |d| ≤ 1 because c_r ≤ t. Set u_ℓ = gate d I_ℓ.
- **Denominator.** It is positive thanks to `bos`. Remember that Lean defines x/0 = 0.
- **Precision.** About log t bits.

## 5. Lean architecture (sketch; we'll finalize the definitions together)

Every architecture compiles to one generic autoregressive model. That way decoding and the simulation theorem are written only once.

```lean
def relu (x : ℚ) : ℚ := max x 0

/-- Generic autoregressive recurrent LM. All numbers are ℚ; tokens are discrete. -/
structure RecLM (V : Type) where
  State  : Type
  init   : State                 -- before any token
  feed   : State → V → State     -- process one token through all layers
  logits : State → V → V → ℚ     -- from the state (which already includes the last token) and the last token
  stop   : V → Bool
  isOut  : V → Bool

structure DecState {V : Type} (M : RecLM V) where
  s    : M.State
  last : V
  nOut : ℕ

-- step st := if M.stop st.last then none
--            else let τ := argmax (M.logits st.s st.last)
--                 some ⟨M.feed st.s τ, τ, st.nOut + (if M.isOut τ then 1 else 0)⟩
-- run n   := Turing.eval step (start (bos :: List.replicate n a))
-- argmax  : computable with a fixed tie-break, e.g. List.argmax over an explicit token list (FinEnum)
```

**Concrete architectures.** Each provides a `toRecLM`; that is where "it really is a transformer" lives.
- `LinHead D K Vd`
  - Weights: `WQ WK : Matrix K D ℚ`, `WV : Matrix Vd D ℚ`, `WO : Matrix D Vd ℚ`, plus `normalized : Bool`.
  - State: `S : Matrix Vd K ℚ`, plus `z : K → ℚ` if normalized.
  - Update: `S + vecMulVec v k` (and `z + k`).
  - Readout: `S *ᵥ q`, divided by `z ⬝ᵥ q` if normalized.
- `DeltaHead D K Vd`
  - Weights: the same matrices, plus `α β : (D → ℚ) → ℚ`.
  - Update: `α • (S * (1 - β • vecMulVec k k)) + β • vecMulVec v k`.
- `Layer`: heads plus a residual ReLU FFN.
- `Transformer`: an embedding, a list of layers, and an unembedding (`Matrix V D ℚ`). The constructions use one layer, but the definition allows several.
- **Dimensions.** Use `Fintype` index types such as `D := Tok k L ⊕ L ⊕ Unit`, not `Fin n` numerals. Proofs get much easier.

Counter machines go in `Machine/Counter.lean`:

```lean
inductive Instr (k : ℕ) (L : Type) where
  | inc (r : Fin k) (next : L)
  | jzdec (r : Fin k) (ifZero ifPos : L)
  | out (next : L)
  | halt

structure CounterMachine (k : ℕ) (L : Type) where
  prog  : L → Instr k L
  start : L

structure Cfg (k : ℕ) (L : Type) where
  label    : L
  regs     : Fin k → ℕ
  outCount : ℕ

-- step : Cfg k L → Option (Cfg k L)
-- run n := Turing.eval step ⟨start, Pi.single 0 n, 0⟩      -- needs k ≥ 1
-- Computes f := ∀ n, (run n).map Cfg.outCount = f n
```

Suggested layout:

```
LinAttnTC/
  Basic.lean                    relu, gadgets, argmax + strict-winner lemma
  Model/RecLM.lean              generic decoder: step, run
  Model/LinearAttention.lean
  Model/DeltaNet.lean
  Model/Transformer.lean        layers, FFN, embedding, unembedding, toRecLM
  Machine/Counter.lean
  Simulation/Interface.lean     specs ⇒ Respects ⇒ halting/output agreement
  Simulation/RouteA.lean
  Simulation/RouteB.lean
  Simulation/RouteC.lean
  Results/Warmups.lean
  Results/Contrast.lean
  Results/AnBn.lean
  Results/Universality.lean
  Statements.lean               every headline statement in one place
docs/ai-log.md
Scratch/
CLAUDE.md
```

Files added since this sketch: `Simulation/Scoring.lean` (shared by Routes B and C), `Examples.lean`, the sub-project below, and the audit directory `Audit/` (end of this section).

**Sub-project `Minsky/`** (a second `lean_lib` in the same package). It proves Minsky's theorem with our own compiler. `LinAttnTC` does not import it.

```
Minsky/
  Prog.lean            structured counter programs (skip, inc, ;;, loop), big-step semantics, macros
  Partrec.lean         Mathlib's Nat.Partrec' compiles to programs (calling convention Spec)
  Flatten.lean         programs compile to flat counter machines (both directions)
  Universality.lean    minskyUniversality : LinAttnTC.MinskyUniversality
  Unconditional.lean   the plug-in: LinAttnTC.D5, D5_delta, D5_normalized, with axiom audit
  Examples.lean        #eval tests of the compiled machines
```

**Audit `Audit/`** (machine checks; see `Audit/README.md`). Nothing imports it.

```
Audit/
  Challenge.lean                 the 13 headline statements (with `sorry`) and every definition
                                 they use, verbatim; imports only Mathlib (lean_lib `Audit`)
  Challenge/CounterMachine.lean  the counter-machine part, with its source's exact imports
  Compare.lean                   comparator: challenge vs. project, axioms, kernel replay
  Axioms.lean                    axiom / unsafe audit of every declaration of the project
  run.sh                         runs every check
  mutation-test.sh               checks that the comparator rejects changed statements
docs/formal-statement.md         the statement's definitions explained, with source links
```

## 6. Results ladder: the partial results for the professor

**Status key:**
- **known**: published.
- **standard**: folklore, or easy.
- **ours**: our own construction, believed correct.
- **unverified**: needs a paper check first.

| ID | Result | Status | Difficulty |
|---|---|---|---|
| S1 | Causal linear attention: the parallel form equals the recurrent form, Σ_{i≤t} (q·kᵢ) vᵢ = (Σ_{i≤t} vᵢ kᵢᵀ) q | known (Katharopoulos et al. 2020) | easy |
| S2 | Delta rule with a one-hot key and α = β = 1: a write sets that slot to v and leaves the other slots unchanged. This is Qwenputer's core trick. | known | easy |
| S3 | Gadgets: relu zero test on ℕ; `gate d I = I * d`; a strict winner is what argmax returns | standard | easy |
| S4 | Without CoT (one pass), the model computes a total function, so it can't compute a properly partial one. Unbounded time is necessary. | standard | easy |
| S5 | One layer, NoPE, vanilla: the state after a prompt depends only on the token counts | standard | easy |
| S6 | So a one-layer NoPE model can't recognize aⁿbⁿ: `aabb` and `abab` have the same counts and the same last token | ours | easy |
| S7 | A one-layer NoPE model recognizes the non-regular language {w : #a(w) = #b(w)} in one pass | standard | easy–medium |
| D1 | A delta-rule RAM (α = β = 1, one-hot keys, values from a finite set) has finitely many reachable states. So Qwenputer as built is a finite automaton. | standard | medium |
| D2 | If a model's reachable states form a finite set (finite precision), the prompts it accepts form a regular language (Mathlib `DFA`) | known in spirit (Pérez et al.; Merrill et al.) | medium |
| D3 | Two layers, one pass, NoPE, recognizes aⁿbⁿ. Layer 1 counts a's and b's. Layer 2 uses key = [token is a] and value = (#b so far), so its state counts "b before a" pairs. Accept iff #a = #b and that count is 0. | ours | medium |
| D4 | **Main (Route A):** for every counter machine M, `compileA M` simulates M one token per step (`Turing.Respects`) | ours; the linear-attention analogue of Jiang et al. 2026 (softmax, via counter machines) | hard |
| D5 | **Headline:** every `Nat.Partrec` f is computed by some Route-A transformer with unary input and output | D4 + universality | depends on Phase 5 |
| D6 | Corollary: halting for these transformers is undecidable | standard | medium–hard (optional) |
| D7 | Route B is an instance of the interface, so the delta rule is Turing complete | unverified | medium–hard |
| D8 | Route C is an instance of the interface (normalized) | ours | medium |
| X1 | Siegelmann–Sontag stack-encoding lemmas in ℚ, showing why a tape needs × and ÷ | known | medium (paper only, optional) |

This answers the professor's "partial results" question: S1–S7 are the very simple ones, D1–D3 are the deeper ones, and D4/D5 is the main theorem.

## 7. Roadmap

The **MVP** is Phases 0–4 plus the conditional D5 (the first item of Phase 5). Everything after that is stretch.

**Phase 0: setup and go/no-go**
- [x] Run `lake new` with Mathlib, pin the toolchain, and make sure `lake build` passes.
- [x] Create the layout from §5, plus `docs/ai-log.md` and `Scratch/`.
- [x] Check LeanBF (github.com/bangyen/leanbf). Findings are in §11; the go/no-go call is mine to make.
  - It reportedly proves `Nat.Partrec.Code` → register machine → two counters → Minsky.
  - Does it build on our toolchain? Run `#print axioms` on its main theorems, and check its license.
  - Record go or no-go in §11.

**Phase 1: definitions and statements (we draft together; I approve)**
- [x] `Basic`, `Model/*`, `Machine/Counter`. Drafted; **not yet approved by me**.
- [x] `Statements.lean`: S1–S7 and D1–D5 stated (and now proved, D5 conditionally). This answers the professor's question "what objects do you need to *state* the theorem?"
- [x] `#eval` a tiny hand-built model on a short prompt (`LinAttnTC/Examples.lean`).

**Phase 2: warm-ups.** S1–S4. Done.

**Phase 3: structure and contrast.** S5–S7, then D1, D2 and D3. Done.

**Phase 4: main theorem, Route A (D4)**
- [x] `Simulation/Interface.lean`: the specs imply `StateTransition.Respects`, which gives halting and output agreement via `tr_eval`, `tr_eval_rev` and `tr_eval_dom`.
- [x] `compileA`. `#eval` it on a toy machine (doubling, say) and compare its trace with `M.step`.
- [x] The feed and decide specs for Route A. D4 is `sorry`-free and axiom-clean (audited in `Statements.lean`).

**Phase 5: universality (D5)**
- [x] Do the conditional version first. Assume, as an explicit hypothesis, that every `Nat.Partrec` f has a counter machine computing it, and derive D5. This is quick. (`MinskyUniversality`, `D5_conditional`.)
- [x] Then discharge the hypothesis. Done with our own compiler, as the sub-project `Minsky/` (see §5 and §11). LeanBF and CSLib are not used.
  - `LinAttnTC.D5_conditional` still takes Minsky's theorem as a hypothesis, so the main library can be read with a citation to Minsky (1967) instead.
  - `Minsky/Unconditional.lean` plugs `Minsky.minskyUniversality` into it and gives the unconditional `LinAttnTC.D5`.
- [x] Optional: D6. Done: `Results/Halting.lean` (conditional) and `Minsky/Unconditional.lean` (unconditional). Stated as: for one fixed transformer, "decoding from `bos aⁿ` halts" is not a `ComputablePred` of `n`.

**Phase 6: Route B (delta rule).** Check the §4.5 sketch on paper, then prove D7. Done: the sketch is correct (see §11), and D7 is proved in `Simulation/RouteB.lean`.

**Phase 7: Route C (normalized).** D8. Done, in `Simulation/RouteC.lean`.

**Phase 8: stretch and open questions**
- The delta rule with α < 1.
- Binary input. It needs positional information or gating; how much is unknown.
- Does Route B's trick extend to other gated linear RNNs (Mamba, GLA)?
- X1.

**Phase 9: write-ups**
- CSCI 1715 report: definitions, the §3 table, results, axiom audit.
- PHIL 1835 paper: see §9.

## 8. Pitfalls checklist

- **No continuous feedback, no loops.** Never feed continuous vectors back and never loop a block; it trivializes the theorem (§3).
- **Uniformity.** Weights must not depend on n. All work happens inside the model; the decoding loop only does argmax, append and stop.
- **`ℚ` division.** x/0 = 0 in Lean, so make sure normalizers are positive.
- **`ℕ` subtraction truncates.** The machine decrements only when c > 0; use `Nat.cast_sub` with that hypothesis.
- **Ties.** Prove a strict winner every time, so the argmax tie-break never matters.
- **Counter 0 holds the input,** so k ≥ 1. Use `Fin (k+1)` or `[NeZero k]`.
- **`universal-lean`** is a Lean repo that claims transformer Turing completeness. Don't rely on it without auditing it; axioms and sorries were reported in the author's other repos.

## 9. Notes for the PHIL 1835 paper

- **Both ingredients are needed.** Without unbounded time, the model always halts (S4). Without unbounded precision, it is a finite automaton (D1, D2). The "symbolic machine" lives entirely in idealized unbounded state.
- **The precision objection gets sharper.** Route A needs about log t bits; Route B needs about t bits, because its decisions ride on exponentially small differences.
- **Qwenputer** compiles a symbolic machine into a sub-symbolic substrate, but a finite one (D1).
- **Discrete vs. continuous feedback** decides where the memory lives, and whether attention matters at all.

## 10. References

**Papers**
- Jiang, Hahn, Zetzsche, Lin. *Softmax Transformers are Turing-Complete.* ICLR 2026. https://arxiv.org/abs/2511.20038. The closest analogue: CoT simulates counter machines via counting.
- Pérez, Barceló, Marinković. *Attention is Turing-Complete.* JMLR 22(75), 2021.
- Siegelmann & Sontag. *On the Computational Power of Neural Nets.* 1995.
- Minsky. *Computation: Finite and Infinite Machines.* 1967. Shows counter machines are universal.
- Katharopoulos et al. *Transformers are RNNs.* 2020. https://arxiv.org/abs/2006.16236
- Schlag, Irie, Schmidhuber. *Linear Transformers Are Secretly Fast Weight Programmers.* 2021. The delta rule.
- Yang, Kautz, Hatamizadeh. *Gated Delta Networks.* ICLR 2025.
- Irie, Csordás, Schmidhuber. *Practical Computational Power of Linear Transformers and Their Recurrent and Self-Referential Extensions.* EMNLP 2023. https://arxiv.org/abs/2310.16076
- Li, Svete, Sabharwal, Merrill. *Efficiently Representing Algorithms with Chain-of-Thought Transformers.* 2026. https://arxiv.org/abs/2606.19697. A transformer plus one linear-RNN layer, so not pure linear attention.
- Grazzi et al. *Unlocking State-Tracking in Linear RNNs Through Negative Eigenvalues.* ICLR 2025. https://arxiv.org/abs/2411.12537
- Steifer. *Provably Shorter Scratchpads in Hybrid DeltaNet-Attention Decoders.* 2026. https://arxiv.org/abs/2605.16640
- Agrawal. *Qwenputer.* Blog post, Oct 2026: https://divagr.com/blog/qwenputer. Repo: https://github.com/divagr18/qwenputer

**Lean libraries**
- Mathlib, `Mathlib/Computability/`: TM0/TM1/TM2, `Turing.eval`, `Turing.Respects`, `Turing.tr_eval`, `PartrecToTM2`, `Nat.Partrec`, `DFA`.
- CSLib: https://github.com/leanprover/cslib (URM, Turing machines, LTS simulation).
- LeanBF: https://github.com/bangyen/leanbf (Minsky universality; unaudited).
- LangLib: https://github.com/ilyasergey/langlib. Its `TuringComplete` predicate is a template for ours.

## 11. Decisions log and open questions

**Decided (2026-11-15)**
- Everything in §3.
- The three routes and their order, A → B → C.
- The counter-layer interface (§4.4).
- Route A uses one-hot keys, with the query selecting the counter.
- Mathlib first.
- Claude Code helps write definitions and theorem statements as well as proofs, since my professor encourages help from online resources and LLMs. I approve the final versions.

**Status after the first Claude Code session (2026-11-15)**
- **Versions.** Lean `v4.33.0`, Mathlib tag `v4.33.0` (commit `db584cd`): the same as the CSCI 1715 repo `fpv2026`.
- **Proved, `sorry`-free, axioms = `propext`, `Classical.choice`, `Quot.sound`:** S1–S7, D1–D4, and D5 conditional on `MinskyUniversality`. `LinAttnTC/Statements.lean` restates each one and checks its axioms with `#guard_msgs`.
- **Name corrections (§2 "check every Lean name").**
  - `Turing.eval`, `Turing.Respects`, `Turing.tr_eval` are now `StateTransition.eval`, `StateTransition.Respects`, `StateTransition.tr_eval` (also `tr_eval_rev`, `tr_eval_dom`), in `Mathlib/Computability/StateTransition.lean`. Read §3, §4.3 and §10 with that substitution.
  - `Nat.Partrec` is in `Mathlib/Computability/Partrec.lean`. `Nat.Partrec'` (the vector form, handy for compiling to counter machines) is in `PartrecBasis.lean`.
- **Imports.** Files import specific Mathlib modules, not `import Mathlib`: on this laptop the full import costs about 90 s per file, the selective one about 10 s.

**Awaiting my approval (Claude Code drafts; §2 says I approve definitions and statements)**

What to review: exactly the definitions in `Audit/Challenge.lean` and `Audit/Challenge/CounterMachine.lean`. The comparator guarantees that nothing else enters the headline statements. `docs/formal-statement.md` explains each one. *Proposed* (Claude, not yet decided by me): once approved, treat those two files as frozen. A statement would then change only by changing the project and the challenge together, after I approve.

Places where the draft differs from the sketch in §4–§5:
- **`RecLM.logits : State → V → ℚ`**, not `State → V → V → ℚ`. A transformer's `RecLM` state is `(attention memory, output vector of the last token)`. `logits` only unembeds that vector, and `feed` ignores it (`Transformer.feed_out_irrelevant`), so nothing continuous is fed back.
- **Route A logits.** The unembedding makes the logit of τ′ exactly `1` if τ′ is the machine's next token and `0` otherwise (`unembedA_outA`). This replaces the `I_ℓ ± u_ℓ` scoring of §4.4 for Route A only; it is the same idea with `u_ℓ = I_ℓ − 2h_ℓ` folded into the unembedding. Routes B and C will need the `I_ℓ ± u_ℓ` form.
- **Interface.** `Simulates M T Rep` has `rep_bos`, `feed_spec`, `decide_spec`, `stop_spec`, `out_spec`. `Rep s τ c` reads "state `s`, whose last token is τ, represents counters `c`". `feed_spec` covers every legal non-`bos` token, so it also handles the prompt.
- **Label type.** Machines need `[FinEnum L]` (an enumerated finite label type), because the vocabulary `Tok k L` needs an enumeration for the argmax tie-break.
- **k ≥ 1** is `[NeZero k]`, required only by `init`, `run` and the token op of `a`.
- **All heads in a transformer share** the key type `K`, the value type `Vd`, and the number of heads per layer `H`. Head memory is `(S, z)`; `z` (the key sum) is read only by normalized heads.
- **One-pass recognition** (S6, S7, D3): the model accepts `w` when its greedy next token after `bos :: w` is `yes` (`RecLM.Accepts`).
- **S4** is stated for decoding with any fixed token budget (`RecLM.runBounded`): the result is total and at most the budget.
- **D1** is stated for the attention state (`RamReachable`), and D2 for any `RecLM` with finitely many reachable states. There is no end-to-end "this delta-rule transformer is a DFA" theorem yet.
- **Fast `#eval`.** `Transformer.toRecLMFast` tabulates vectors into arrays and is proved equal to `toRecLM` (`toRecLMFast_eq`). No proof depends on it.

**Routes B and C (2026-11-15)**
- **Route B is valid.** The §4.5 sketch checks out and is now a theorem (`routeB_run`, `routeB_respects`; D7 in `Statements.lean`). Details of what was built:
  - One layer, two `DeltaHead`s (`headUp`, `headDn`), decay gate `α = 1` (constant gate), write gate `β = clamp01(½ · [op is inc])` (resp. `dec`): so `β = ½` when the head writes and `β = 0` otherwise, as in the sketch. Keys are one-hot, values are `1`.
  - Invariant: `up_r = 1 − 2^(−a_r)`, `down_r = 1 − 2^(−b_r)`, `a_r = c_r + b_r`.
  - Decision value `d = (3/2)·up_r − down_r − 1/2`. `decB_bounds` proves `d < 0` iff `c_r = 0`, and `|d| ≤ 2`. The lower bound when `c_r > 0` is `d ≥ ¼·2^(−b_r)` (the sketch's `½·2^(−a_r)` is also true).
- **Route C** is a theorem too (`routeC_run`; D8). One normalized head, value dimension `Fin k ⊕ Unit` (counters plus the `bos` flag). The FFN, not the query, selects the tested counter, since the constant query reads the whole state.
- **Shared scoring layer** (`Simulation/Scoring.lean`): `DimG`, `ffnG`, `unembedG`, `score_strictWinner`, `decideG`. This is the §4.4 trick, proved once and used by both B and C.
- Both are also packaged as `DeltaComputable` / `NormAttnComputable` with conditional universality theorems.
- Still open, as before: whether Route B is already known somewhere; `α < 1`.

**LeanBF audit (Phase 0)**
- **License:** Apache-2.0 (relicensed in commit `60859a1`). Fine to vendor with attribution.
- **Source hygiene:** no `sorry`, `axiom`, `native_decide`, `implemented_by` or custom elaborators in `LeanBF/`. About 16k lines.
- **Toolchain:** pinned to Lean `v4.28.0` / Mathlib `v4.28.0`. On our `v4.33.0` it does **not** build as is: 16 modules build, 3 fail (`Theory/Loop/Basics`, `Theory/Packing/Support`, `Theory/Universal/Builder`) with small porting errors (changed simp normal forms, one renamed lemma), and everything downstream of them is blocked. So `#print axioms` on its main theorems could not be run yet.
- **What it proves:** `Nat.Primrec f → RegComputable f` (register-machine fragments with a calling convention), and `Register.universal_machine`: one register machine `U` that *halts* on `Nat.pair c n` iff code `c` halts on `n`. The headline theorem is about halting only; the output value is available in internal lemmas (`probe_stop`), not in the final statement.
- **Gap to our `MinskyUniversality`:** (1) port to v4.33.0; (2) restate the search loop with its output; (3) adapter from its `List Instruction` / `ℕ`-indexed registers to our `CounterMachine k L`; (4) input convention (it expects `Nat.pair c n`, we give `n`); (5) the output loop.
- **Recommendation: no-go as a dependency, go as a reference.** The alternative is our own compiler from Mathlib's `Nat.Partrec'` (zero, succ, projections, composition, primitive recursion, μ) to our counter machines, which avoids pairing and Gödel numbering entirely because we allow any number of counters. Decision is mine.

**Decided (2026-11-15, second session)**
- **LeanBF: no-go as a dependency.** I chose: write our own compiler as a sub-project, *and* keep D5 conditional on Minsky's theorem in the main library, so that either reading is available.
- **How Minsky's theorem is proved** (`Minsky/`, about 1,300 lines):
  - Source: Mathlib's `Nat.Partrec'` (zero, successor, projections, composition, primitive recursion, `rfind`). Link to `Nat.Partrec`: `Nat.Partrec'.part_iff₁` and `Partrec.nat_iff`.
  - Intermediate language: structured programs `skip | inc r | p ;; q | loop r p` over registers named by `ℕ`, with an inductive big-step semantics `Exec`.
  - Calling convention `Spec`: arguments are read non-destructively, the output register and all registers `≥ free` start at `0`, scratch is cleared afterwards, and "the program terminates in σ′ **iff** f is defined with value y and σ′ = σ[out ↦ y]". The iff covers divergence.
  - Flattening: labels are the program points `Pt p` (a sum type that mirrors the syntax tree), so there is no address arithmetic. Proved in both directions (`reaches_of_exec`, `exec_of_stepsTo`).
  - The final machine appends an output loop: `while r₁ ≠ 0 do (r₁ := r₁ − 1; out)`.
  - No pairing function and no Gödel numbering anywhere: programs just use more registers.
- **GitHub.** Private repo: https://github.com/sauceeeeage/linearTransformer_turingCompleteness

**Audit (2026-11-24)**
- **Comparator.** `Audit/Challenge.lean` (with `Challenge/CounterMachine.lean`) imports only Mathlib. It contains the 13 headline statements (D5, D6 and their delta/normalized/conditional versions, plus `Minsky.minskyUniversality`) and the 60 definitions and types they depend on. `Audit/Compare.lean` checks that the project proves exactly these:
  - the types are identical;
  - every definition the statements reach is identical term for term (123 constants of ours), and every library constant comes from the same Mathlib module;
  - the proofs use only the three axioms;
  - all 2,212 declarations of the project pass a kernel replay.
- **Why our own.** It re-implements leanprover/comparator, which exists as `lake comparator` only from Lean v4.35.0, and whose standalone version needs Linux `landrun`. `Audit/mutation-test.sh` checks that it rejects 7 kinds of changed statement, including `stop := fun _ => true`.
- **Elaboration depends on imports.** The counter-machine copy needs exactly the imports of `Machine/Counter.lean`, because the `Zero ℕ` inside `[NeZero k]` elaborates to a different term otherwise. `deriving Repr` on `Instr` must stay, because `CounterMachine.step` reuses its `match` helper.
- **Constant functions.** Every occurrence of a constant function in the source was reviewed; the table is in `docs/formal-statement.md` §7. New lemma `Transformer.recognizes_toRecLM_iff` (`Results/Contrast.lean`): one-pass recognition (S7, D3) does not depend on `stop` or `isOut`, so the `fun _ => true` there is immaterial.

**Pending**
- The output convention. The default is `emit` tokens; the fallback is reading the output counter at the stop step.

**Open**
- The delta rule with α < 1.
- Binary input.
- Whether Route B is already known somewhere.
