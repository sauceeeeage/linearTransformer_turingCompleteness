# What the formal statement says

This guide explains how the project states, in Lean 4, that linear-attention transformers are
Turing complete. It covers every definition the headline theorem depends on, what each one
means, and why it is set up that way. Each heading links to the Lean source.

The definitions described here, and nothing else, are collected in one self-contained file that
imports only Mathlib: [`Audit/Challenge.lean`](../Audit/Challenge.lean), together with
[`Audit/Challenge/CounterMachine.lean`](../Audit/Challenge/CounterMachine.lean).
A comparator checks mechanically that the proved theorems use exactly those definitions
(§2). So this guide, plus that file, is everything you need to read to know what has been
proved.

Contents: §1 the theorem · §2 how to check it · §3 the definitions, bottom up · §4 modelling
choices · §5 what the statement leaves out · §6 the supporting results · §7 trust and audit.

---

## 1. The headline theorem

[`Minsky/Unconditional.lean:23`](../Minsky/Unconditional.lean#L20-L24)

```lean
theorem LinAttnTC.D5 (f : ℕ →. ℕ) (hf : Nat.Partrec f) : LinAttnComputable f
```

**In words.** Every partial recursive function `f : ℕ →. ℕ` is computed by a transformer with
these properties:

- it is one fixed transformer, with one layer, and all of its attention heads are vanilla
  linear attention;
- all its weights are exact rationals;
- it uses greedy chain-of-thought decoding, with unary input and unary output.

On the prompt `bos aⁿ`, decoding halts exactly when `f n` is defined, and it has then produced
exactly `f n` output tokens.

**What it is measured against.** The reference notion is Mathlib's
[`Nat.Partrec`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Computability/Partrec.html#Nat.Partrec),
the standard definition of the partial recursive functions `ℕ →. ℕ`. Mathlib has no single
"Turing complete" predicate to prove against:

- Its `TuringEquivalent` is about Turing *degrees*, that is, two functions that are each
  computable from the other with an oracle. It says nothing about whether a model of
  computation is universal.
- The Mathlib theorem shaped most like ours is "partial recursive ⇒ computable by a TM2
  Turing machine" (`Turing.ToPartrec.Code.exists_code` with `Turing.PartrecToTM2.tr_eval`).
  `D5` is the same statement, with transformers in place of TM2 machines.

**Direction.** Only partial recursive ⊆ transformer-computable is claimed. That is what
"Turing complete" means in the transformer literature (Pérez et al. 2021; Jiang et al. 2026).
The converse would say that these transformers compute nothing more. It is true, since
everything is exact rational arithmetic, but it is not proved here. It would be needed to
say "Turing *equivalent*".

**All the headline theorems.** The comparator checks exactly these 13.

| Theorem | Says | Proof |
|---|---|---|
| `D5` | every `Nat.Partrec` function is `LinAttnComputable` (one layer, vanilla linear attention) | [`Minsky/Unconditional.lean:23`](../Minsky/Unconditional.lean#L20-L24) |
| `D5_delta` | … is `DeltaComputable` (one layer, all heads delta-rule heads) | [`:27`](../Minsky/Unconditional.lean#L26-L28) |
| `D5_normalized` | … is `NormAttnComputable` (one layer, all heads normalized linear attention) | [`:31`](../Minsky/Unconditional.lean#L30-L32) |
| `D6` | there is one fixed one-layer vanilla transformer for which "does decoding from `bos aⁿ` halt?" is not a computable predicate of `n` | [`:36`](../Minsky/Unconditional.lean#L34-L43) |
| `D6_delta`, `D6_normalized` | the same for the two other kinds of attention | [`:46`](../Minsky/Unconditional.lean#L45-L53), [`:56`](../Minsky/Unconditional.lean#L55-L63) |
| `D5_conditional` (and `_delta`, `_normalized`) | `D5`, assuming Minsky's theorem (`MinskyUniversality`) as a hypothesis | [`LinAttnTC/Results/Universality.lean:96`](../LinAttnTC/Results/Universality.lean#L94-L108) |
| `D6_conditional` (and `_delta`, `_normalized`) | `D6`, assuming Minsky's theorem | [`LinAttnTC/Results/Halting.lean:46`](../LinAttnTC/Results/Halting.lean#L44-L85) |
| `Minsky.minskyUniversality` | Minsky's theorem: counter machines compute every partial recursive function | [`Minsky/Universality.lean:152`](../Minsky/Universality.lean#L151-L153) |

There are two ways to read the result. The main library `LinAttnTC` proves the conditional
versions, so you can read it with a citation to Minsky (1967) instead of our proof of his
theorem. The sub-project `Minsky/` proves Minsky's theorem, and
[`Minsky/Unconditional.lean`](../Minsky/Unconditional.lean) plugs it in.

`D6` also shows the model is not vacuous. If decoding always halted, or never halted, its
halting set would be decidable.

---

## 2. How to check it yourself

1. **Read** [`Audit/Challenge.lean`](../Audit/Challenge.lean) (about 600 lines, mostly comments)
   and [`Audit/Challenge/CounterMachine.lean`](../Audit/Challenge/CounterMachine.lean)
   (about 90 lines). They import only Mathlib. They contain every definition below, verbatim,
   and the 13 theorems with `sorry` in place of the proofs.
2. **Run** `Audit/run.sh`, which takes about two minutes once everything is built:
   - `lake build` builds the project, including the `#guard_msgs` axiom checks of every
     headline result;
   - `Audit/Compare.lean`, the comparator, checks that each of the 13 theorems is proved in
     the project with an identical statement. Every definition the statements depend on must
     be identical term for term (123 of ours, 60 of them named definitions and types), and
     every Mathlib constant must come from the same Mathlib module. It also checks that the
     proofs use only the three standard axioms, and re-checks all 2,212 declarations of the
     project with the Lean kernel;
   - `Audit/Axioms.lean` checks every declaration of the project for axioms and for
     `unsafe`, `opaque` or `partial` declarations.
3. **Optionally**, run `Audit/mutation-test.sh`. It makes seven small changes to the challenge
   and checks that the comparator rejects each one. Among them: `stop := fun _ => true`, a
   head kind that lets delta-rule heads count as vanilla, an FFN without its ReLU, and a
   weaker conclusion.

What you still have to trust: Lean's kernel, the axioms `propext`, `Classical.choice` and
`Quot.sound`, Mathlib's definitions (`Nat.Partrec` and the others listed in §7), and your own
reading of the definitions below. [`Audit/README.md`](../Audit/README.md) has the details.

---

## 3. The definitions, bottom up

Notation used throughout: `ℚ` is the rationals. `Matrix m n ℚ` is Mathlib's matrix type. In
the code, `M *ᵥ x` is the matrix–vector product `Matrix.mulVec`, `x ⬝ᵥ y` is the dot product,
and `vecMulVec v k` is the outer product `v kᵀ`. The shape letters are:

- `V`: the vocabulary;
- `D`: the residual stream;
- `H`: the heads in a layer;
- `K`: the key/query dimension;
- `Vd`: the value dimension;
- `Hid`: the FFN's hidden layer.

Shapes are arbitrary finite types (`Fintype`) rather than numbers `Fin n`, which makes the
constructions easier to write and to prove things about.

### 3.1 Numbers and the two nonlinearities

[`LinAttnTC/Basic.lean:26`](../LinAttnTC/Basic.lean#L23-L29),
[`LinAttnTC/Model/LinearAttention.lean:19`](../LinAttnTC/Model/LinearAttention.lean#L18-L19)

```lean
abbrev Vec (ι : Type) := ι → ℚ
def relu (x : ℚ) : ℚ := max x 0
def clamp01 (x : ℚ) : ℚ := max 0 (min x 1)
```

Every number in the model is an exact rational. A vector is a function from a finite index type
to `ℚ`. `relu` is the only activation in the feed-forward networks. `clamp01` is used only in
delta-rule gates, as a rational stand-in for the sigmoid.

### 3.2 Greedy argmax

[`LinAttnTC/Basic.lean:105`](../LinAttnTC/Basic.lean#L102-L106)

```lean
def argmax {V : Type} [FinEnum V] (f : V → ℚ) (default : V) : V :=
  ((FinEnum.toList V).argmax f).getD default
```

This picks the highest-scoring token. Ties go to the token that comes first in the
vocabulary's fixed enumeration (`FinEnum`). `default` is returned only for an empty
vocabulary, which cannot happen, since a token `default` exists. Every construction in the
project produces a strict winner at every step, so the tie-break never matters
([`argmax_eq_of_strictWinner`](../LinAttnTC/Basic.lean#L108-L120)).

### 3.3 Linear-attention heads

[`LinAttnTC/Model/LinearAttention.lean:24–76`](../LinAttnTC/Model/LinearAttention.lean#L23-L76)

```lean
def linUpdate (S : Matrix Vd K ℚ) (k : Vec K) (v : Vec Vd) : Matrix Vd K ℚ :=
  S + vecMulVec v k

structure HeadMem (K Vd : Type) where
  S : Matrix Vd K ℚ
  z : Vec K

structure LinHead (D K Vd : Type) where
  WQ : Matrix K D ℚ
  WK : Matrix K D ℚ
  WV : Matrix Vd D ℚ
  WO : Matrix D Vd ℚ
  normalized : Bool

def write (h : LinHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : HeadMem K Vd :=
  ⟨linUpdate m.S (h.WK *ᵥ x) (h.WV *ᵥ x), m.z + h.WK *ᵥ x⟩

def readout (h : LinHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : Vec Vd :=
  let q := h.WQ *ᵥ x
  if h.normalized then (m.z ⬝ᵥ q)⁻¹ • (m.S *ᵥ q) else m.S *ᵥ q

def read (h : LinHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : Vec D :=
  h.WO *ᵥ h.readout m x
```

A head's memory is the running sum `S = Σᵢ vᵢ kᵢᵀ` and the running key sum `z = Σᵢ kᵢ`. Both
start at zero ([`instance : Zero (HeadMem K Vd)`](../LinAttnTC/Model/LinearAttention.lean#L39)).
For the residual vector `x` of the current token, the head works as follows:

- **Write:** `k = W_K x`, `v = W_V x`, then `S ← S + v kᵀ` and `z ← z + k`.
- **Read:** `q = W_Q x`. A *vanilla* head (`normalized = false`) returns `S q`. A *normalized*
  (Katharopoulos-style) head returns `S q / (z · q)`. Lean defines `x⁻¹ = 0` at `x = 0`, so a
  construction using normalized heads must keep `z · q` positive. Route C does this with its
  `bos` token.
- The result is projected back into the residual stream by `W_O`.

The feature map is the identity (`φ = id`), and there is no softmax. This recurrent form
computes ordinary causal linear attention: result S1,
[`parallel_eq_recurrent`](../LinAttnTC/Model/LinearAttention.lean#L106-L111), proves
`S q = Σᵢ (q · kᵢ) vᵢ`.

### 3.4 Delta-rule heads

[`LinAttnTC/Model/DeltaNet.lean:21–71`](../LinAttnTC/Model/DeltaNet.lean#L20-L71)

```lean
def deltaUpdate [Fintype K] [DecidableEq K] (α β : ℚ) (S : Matrix Vd K ℚ) (k : Vec K)
    (v : Vec Vd) : Matrix Vd K ℚ :=
  α • (S * (1 - β • vecMulVec k k)) + β • vecMulVec v k

structure Gate (D : Type) where
  w : Vec D
  b : ℚ

def Gate.eval [Fintype D] (g : Gate D) (x : Vec D) : ℚ := clamp01 (g.w ⬝ᵥ x + g.b)

structure DeltaHead (D K Vd : Type) where
  WQ : Matrix K D ℚ
  WK : Matrix K D ℚ
  WV : Matrix Vd D ℚ
  WO : Matrix D Vd ℚ
  α : Gate D
  β : Gate D

def write (h : DeltaHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : HeadMem K Vd :=
  ⟨deltaUpdate (h.α.eval x) (h.β.eval x) m.S (h.WK *ᵥ x) (h.WV *ᵥ x), m.z⟩
```

This is the Gated DeltaNet update `S ← α S (I − β k kᵀ) + β v kᵀ` (Schlag et al. 2021; Yang et
al. 2025). The decay gate `α` and the write strength `β` are `clamp01` of an affine function of
the current residual vector. `α = 1` gives the plain delta rule. A delta head reads `W_O (S q)`,
with no normalization. These heads appear only in the `_delta` theorems. In `D5` itself they are
excluded by `IsVanilla` (§3.5).

### 3.5 Heads and their kinds

[`LinAttnTC/Model/Transformer.lean:31–69`](../LinAttnTC/Model/Transformer.lean#L30-L69)

```lean
inductive Head (D K Vd : Type) where
  | lin (h : LinHead D K Vd)
  | delta (h : DeltaHead D K Vd)

def IsVanilla : Head D K Vd → Prop
  | lin h => h.normalized = false
  | delta _ => False

def IsNormalized : Head D K Vd → Prop
  | lin h => h.normalized = true
  | delta _ => False

def IsDelta : Head D K Vd → Prop
  | lin _ => False
  | delta _ => True
```

A layer may contain any mix of head kinds. The theorems then say which kind they require.
`IsVanilla` is the restriction used by `D5`. The constant branches (`=> False`, `=> True`) *are*
the definition: a delta-rule head is not vanilla, and every delta-rule head is a delta-rule
head. `Head.write` and `Head.read` just dispatch to the two kinds
([lines 62–69](../LinAttnTC/Model/Transformer.lean#L61-L69)).

### 3.6 Feed-forward networks and layers

[`LinAttnTC/Model/Transformer.lean:76–132`](../LinAttnTC/Model/Transformer.lean#L75-L132)

```lean
structure FFN (D Hid : Type) where
  W1 : Matrix Hid D ℚ
  b1 : Vec Hid
  W2 : Matrix D Hid ℚ
  b2 : Vec D

def FFN.hidden [Fintype D] (f : FFN D Hid) (x : Vec D) : Vec Hid :=
  fun i => relu ((f.W1 *ᵥ x) i + f.b1 i)

def FFN.apply [Fintype D] [Fintype Hid] (f : FFN D Hid) (x : Vec D) : Vec D :=
  f.W2 *ᵥ f.hidden x + f.b2

structure Layer (D H K Vd Hid : Type) where
  heads : H → Head D K Vd
  ffn : FFN D Hid

def Layer.attend (ℓ : Layer D H K Vd Hid) (m : LayerMem H K Vd) (x : Vec D) : Vec D :=
  x + ∑ h, (ℓ.heads h).read (m h) x

def Layer.forward (ℓ : Layer D H K Vd Hid) (m : LayerMem H K Vd) (x : Vec D) :
    LayerMem H K Vd × Vec D :=
  let m' : LayerMem H K Vd := fun h => (ℓ.heads h).write (m h) x
  let y := ℓ.attend m' x
  (m', y + ℓ.ffn.apply y)
```

One token goes through one layer in three steps:

1. Every head writes the token's residual vector `x` into its memory. Attention is causal and
   includes the current position.
2. Every head reads from its updated memory, and the readouts are added to `x`. This is the
   residual connection: `y = x + Σₕ readₕ`.
3. The one-hidden-layer ReLU network is applied, again residually: `out = y + FFN(y)`.

There is no layer norm. [`stackForward`](../LinAttnTC/Model/Transformer.lean#L124-L132) runs
the layers in order, and the memory is a list with one entry per layer.

### 3.7 The transformer

[`LinAttnTC/Model/Transformer.lean:140–184`](../LinAttnTC/Model/Transformer.lean#L138-L184)

```lean
structure Transformer (V D H K Vd Hid : Type) where
  embed : V → Vec D
  layers : List (Layer D H K Vd Hid)
  unembed : Matrix V D ℚ

def IsVanilla (T : Transformer V D H K Vd Hid) : Prop :=
  ∀ ℓ ∈ T.layers, ∀ h, (ℓ.heads h).IsVanilla

def initMem (T : Transformer V D H K Vd Hid) : T.Mem := T.layers.map fun _ => 0

def forward (T : Transformer V D H K Vd Hid) (m : T.Mem) (τ : V) : T.Mem × Vec D :=
  stackForward T.layers m (T.embed τ)
```

- The embedding sees the token only. There is no positional encoding (NoPE), so everything
  the model knows about order has to come from its attention state.
- `initMem` is the empty attention state: every head of every layer starts at `S = 0`, `z = 0`.
  The `fun _ => 0` there is "zero memory for each layer", not a shortcut.
- `IsNormalized` and `IsDelta` are defined like `IsVanilla`
  ([lines 159–164](../LinAttnTC/Model/Transformer.lean#L158-L164)).

### 3.8 From transformer to language model

[`LinAttnTC/Model/Transformer.lean:191`](../LinAttnTC/Model/Transformer.lean#L186-L203)

```lean
def toRecLM (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) : RecLM V where
  State := T.Mem × Vec D
  init := (T.initMem, 0)
  feed s τ := T.forward s.1 τ
  logits s := T.unembed *ᵥ s.2
  stop := stop
  isOut := isOut
```

A transformer becomes a recurrent language model:

- The **state** is the attention memory plus the final residual vector of the last token.
- **Feeding** a token runs the forward pass on the memory and the new token only. It never
  looks at the previous output vector `s.2`. This is proved as
  [`feed_out_irrelevant`](../LinAttnTC/Model/Transformer.lean#L199-L203), by `rfl`. So only
  discrete tokens are fed back, and all the unbounded memory must live in the attention state.
  If continuous vectors were fed back, the FFN alone could act as a recurrent network, and
  attention would be beside the point.
- The **logits** are the unembedding of the last output vector.
- `stop` and `isOut` are the decoding convention. Each is a function of a token alone.

### 3.9 The decoding loop

[`LinAttnTC/Model/RecLM.lean:18–85`](../LinAttnTC/Model/RecLM.lean#L16-L85)

```lean
structure RecLM (V : Type) where
  State : Type
  init : State
  feed : State → V → State
  logits : State → V → ℚ
  stop : V → Bool
  isOut : V → Bool

structure DecState where
  s : M.State
  last : V
  nOut : ℕ

def start (b : V) (rest : List V) : M.DecState :=
  ⟨M.read (b :: rest), (b :: rest).getLast (List.cons_ne_nil _ _), 0⟩

def next (s : M.State) (default : V) : V := argmax (M.logits s) default

def step (st : M.DecState) : Option M.DecState :=
  if M.stop st.last then none
  else
    let τ := M.next st.s st.last
    some ⟨M.feed st.s τ, τ, st.nOut + if M.isOut τ then 1 else 0⟩

def run (b : V) (rest : List V) : Part ℕ :=
  (StateTransition.eval M.step (M.start b rest)).map DecState.nOut
```

Decoding does exactly three things per step:

1. If the last token is a stop token, it halts.
2. Otherwise it generates the argmax token `τ` and feeds it back.
3. It counts `τ` if it is an output token.

No other computation happens outside the model. `run` iterates `step` with Mathlib's
`StateTransition.eval` and returns the number of output tokens generated. It is `Part.none`
(undefined) if decoding never stops. `read` feeds the prompt left to right from `init`
([lines 38–41](../LinAttnTC/Model/RecLM.lean#L37-L41)).

### 3.10 What "a transformer computes `f`" means

[`LinAttnTC/Results/Universality.lean:37`](../LinAttnTC/Results/Universality.lean#L30-L42)

```lean
def LinAttnComputable (f : ℕ →. ℕ) : Prop :=
  ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
    (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
    (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
    T.IsVanilla ∧ T.layers.length = 1 ∧
      ∀ n, (T.toRecLM stop isOut).run bos (List.replicate n a) = f n
```

Clause by clause:

| Clause | Meaning |
|---|---|
| `V D H K Vd Hid` with `FinEnum`/`Fintype` | The vocabulary and every dimension are finite. With exact rational weights, the transformer is a finite object. |
| `∃ T … ∀ n` | **Uniformity**: one transformer is chosen first and must work for every input `n`. Its weights cannot depend on `n`. |
| `stop isOut : V → Bool` | The decoding convention: which tokens end decoding, and which count as output. Each is a lookup table on the finite vocabulary, so it cannot see `n` or the state. |
| `bos a : V` | The prompt is `bos aⁿ`: the input `n` is written in unary. |
| `T.IsVanilla ∧ T.layers.length = 1` | One layer (with any number of heads), all of them vanilla linear attention. |
| `run … = f n` | An equality in `Part ℕ`, so it says two things: decoding halts if and only if `f n` is defined, and the number of output tokens generated is then `f n`. |

[`DeltaComputable`](../LinAttnTC/Results/Universality.lean#L53-L60) and
[`NormAttnComputable`](../LinAttnTC/Results/Universality.lean#L62-L69) are the same, with
`IsDelta` or `IsNormalized` in place of `IsVanilla`.

### 3.11 Counter machines (conditional theorems only)

[`LinAttnTC/Machine/Counter.lean`](../LinAttnTC/Machine/Counter.lean#L25-L79),
[`LinAttnTC/Results/Universality.lean:27, 91`](../LinAttnTC/Results/Universality.lean#L25-L28)

```lean
inductive Instr (k : ℕ) (L : Type) where
  | inc (r : Fin k) (next : L)
  | jzdec (r : Fin k) (ifZero ifPos : L)
  | out (next : L)
  | halt

def CounterComputable (f : ℕ →. ℕ) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (L : Type) (_ : FinEnum L) (M : CounterMachine k L), M.Computes f

def MinskyUniversality : Prop :=
  ∀ f : ℕ →. ℕ, Nat.Partrec f → CounterComputable f
```

These are needed only to *state* Minsky's theorem, which the conditional theorems take as
their hypothesis. A machine has finitely many labels, `k` counters, and one instruction per
label. The input starts in counter 0, the output is the number of `out` instructions executed,
and `run` is again `StateTransition.eval` ([lines 59–79](../LinAttnTC/Machine/Counter.lean#L58-L79)).
The unconditional `D5` and `D6` do not mention counter machines at all.

---

## 4. Modelling choices

These idealizations are deliberate. CLAUDE.md §3 records why each one was made.

| Choice | Where | Why |
|---|---|---|
| Exact rationals, unbounded precision | `ℚ` everywhere | Real-valued weights give super-Turing power and are not computable. Finite precision gives a finite automaton (D1, D2). |
| Linear attention, `φ = id`, no softmax | §3.3 | That is the architecture being studied. |
| No positional encoding | `embed : V → Vec D` | Order information has to come from the attention state. A one-layer NoPE model sees only token counts (S5). |
| No layer norm; ReLU FFN; residual connections | §3.6 | Simple and standard. |
| Discrete chain of thought | `toRecLM`, `feed_out_irrelevant` | With continuous feedback, the FFN alone would be an RNN and attention would be irrelevant. |
| Greedy argmax, fixed tie-break | `argmax` | Deterministic decoding. The constructions always have a strict winner. |
| Unary input and output | prompt `bos aⁿ`, output counted by `isOut` | Matches `Nat.Partrec` on `ℕ`. Binary input is an open question (CLAUDE.md §7, Phase 8). |
| `stop`, `isOut` chosen with the model | `LinAttnComputable` | The usual "stop on an end-of-sequence token" convention. Each is a finite table on tokens. |
| Uniformity | `∃ T` before `∀ n` | Otherwise it would be a non-uniform family, which proves much less. |
| One layer | `layers.length = 1` | The constructions need only one. The definition of `Transformer` allows any number. |

---

## 5. What the statement leaves out

The theorem says *there exists* a transformer. The transformers the proofs actually build are
witnesses, and they are not part of the statement:

- [`compileA`](../LinAttnTC/Simulation/RouteA.lean#L146-L150) (Route A, used for `D5`),
  [`compileB`](../LinAttnTC/Simulation/RouteB.lean#L236) and
  [`compileC`](../LinAttnTC/Simulation/RouteC.lean#L170) compile a counter machine to a
  transformer.
- The vocabulary is [`Tok k L`](../LinAttnTC/Simulation/Interface.lean#L39-L47): `bos`, `a`,
  and one token `step ℓ op` per (instruction, move) pair.
- The decoding convention is [`M.stopTok`](../LinAttnTC/Simulation/Interface.lean#L371-L373)
  (the tokens that stand at a `halt` instruction) and
  [`outTok`](../LinAttnTC/Simulation/Interface.lean#L375-L376) (the tokens whose move is
  `emit`).

The kernel checks that these witnesses satisfy `LinAttnComputable`. A mistake inside them
could make a proof fail, but it could never make a false statement provable. Their correctness
theorems D4, D7 and D8 (§6) are separate results, and those do mention them.

---

## 6. The supporting results

All of them are restated in [`LinAttnTC/Statements.lean`](../LinAttnTC/Statements.lean), each
with a build-time axiom check.

| ID | Result | Lean |
|---|---|---|
| S1 | Causal linear attention: the parallel form equals the recurrent form | [`S1`](../LinAttnTC/Statements.lean#L43) |
| S2 | A one-hot delta-rule write with `α = β = 1` overwrites one slot | [`S2`](../LinAttnTC/Statements.lean#L49) |
| S3 | ReLU gadgets; a strict winner is what argmax returns | [`S3a`–`S3c`](../LinAttnTC/Statements.lean#L55-L66) |
| S4 | Without chain of thought, decoding is total, so unbounded time is needed | [`S4a`, `S4b`](../LinAttnTC/Statements.lean#L69-L80) |
| S5 | One layer, NoPE: the state after a prompt depends only on the token counts | [`S5`](../LinAttnTC/Statements.lean#L87) |
| S6 | So one layer, NoPE, one pass cannot recognize `aⁿbⁿ` | [`S6`](../LinAttnTC/Statements.lean#L94) |
| S7 | One layer recognizes `{w : #a(w) = #b(w)}` in one pass, and that language is not regular | [`S7`](../LinAttnTC/Statements.lean#L104-L111) |
| D1 | A delta-rule RAM (Qwenputer-style) has finitely many reachable states | [`D1`](../LinAttnTC/Statements.lean#L117) |
| D2 | Finitely many reachable states ⇒ the accepted prompts form a regular language | [`D2`](../LinAttnTC/Statements.lean#L123) |
| D3 | Two layers recognize `aⁿbⁿ` in one pass | [`D3`](../LinAttnTC/Statements.lean#L130) |
| D4 | Route A: `compileA M` simulates any counter machine `M`, one token per machine step | [`D4_step`, `D4_run`, `D4_shape`](../LinAttnTC/Statements.lean#L141-L155) |
| D7 | Route B: the same with delta-rule heads | [`D7_*`](../LinAttnTC/Statements.lean#L160-L172) |
| D8 | Route C: the same with normalized heads | [`D8_*`](../LinAttnTC/Statements.lean#L177-L190) |

---

## 7. Trust and audit

**Libraries.** The only direct dependency is Mathlib `v4.33.0` ([`lakefile.toml`](../lakefile.toml)),
and every external import is a `Mathlib.*` module. Mathlib brings in Batteries, Aesop, Qq,
ProofWidgets, Plausible, ImportGraph and LeanSearchClient, besides Lean's own `Init`, `Std` and
`Lean`. The import closure has 4,561 modules, 26 of them ours. Tactics from these packages do
not need to be trusted, because the kernel re-checks every proof term they produce.

**No `sorry`, no extra axioms.** All 2,212 declarations of the project use only `propext`,
`Classical.choice` and `Quot.sound`, the standard axioms that Mathlib also uses. A `sorry`
would show up as `sorryAx`, and `native_decide` as `Lean.ofReduceBool`. Neither appears. No
declaration is an `axiom` or `opaque`, and none is `unsafe` or `partial`, apart from 16
`_unsafe_rec` helpers the compiler generates for executable code, which proofs cannot use.
Checked by [`Audit/Axioms.lean`](../Audit/Axioms.lean). The only `sorry`s in the repository are
the 13 in the challenge, which by design has no proofs.

**The statement is the one proved.** Checked by the comparator,
[`Audit/Compare.lean`](../Audit/Compare.lean) (§2), and its own test,
[`Audit/mutation-test.sh`](../Audit/mutation-test.sh).

**Kernel replay.** The comparator sends every declaration of the project to the kernel again,
starting from Mathlib alone (`Lean.Environment.replay`, the mechanism behind `lean4checker`).

**Constant functions such as `fun _ => true`.** Here is the general rule. In a statement of the
form "∀ f partial recursive, ∃ T, … `P T f`", a constant function inside a *witness* (a
transformer, a `stop` table) cannot make the theorem easier, because the kernel checks that the
witness satisfies `P`. Only a definition inside `P` itself could make the theorem say less than
intended. Those definitions are exactly the ones in §3, and the comparator guarantees nothing
else is involved. These are all the constant functions in the source:

| Where | What | In a headline statement? | Why it is fine |
|---|---|---|---|
| [`Transformer.initMem`](../LinAttnTC/Model/Transformer.lean#L179) | `T.layers.map fun _ => 0` | yes | The empty attention state: zero memory for each layer (§3.7). |
| [`Head.IsVanilla`, `IsNormalized`, `IsDelta`](../LinAttnTC/Model/Transformer.lean#L39-L57) | branches `=> False`, `=> True` | yes | These branches *are* the definitions of the head kinds (§3.5). |
| [`Statements.S7`, `D3`](../LinAttnTC/Statements.lean#L102-L132), [`eqLM`, `anbnLM`](../LinAttnTC/Results/AnBn.lean#L178-L182), [`Examples.lean`](../LinAttnTC/Examples.lean#L143-L147) | `toRecLM (fun _ => true) (fun _ => false)` | only in S7 and D3 | One-pass recognition reads the single next token after the prompt and never uses `stop` or `isOut`. [`Transformer.recognizes_toRecLM_iff`](../LinAttnTC/Results/Contrast.lean#L46-L57) proves that any other choice gives the same statement (by `Iff.rfl`). |
| [`headUp_val`, `headDn_val`](../LinAttnTC/Simulation/RouteB.lean#L266-L272) | `… = fun _ => 1` | no (lemmas) | They state that Route B's value vector is the constant `1`, as the design specifies. |
| [`Minsky/Universality.lean:129–148`](../Minsky/Universality.lean#L129-L148), [`Minsky/Examples.lean:36`](../Minsky/Examples.lean#L36) | `cmp (fun _ => 0) 1 2` | no (proof) | Register allocation: the argument lives in register 0, the output goes to register 1, and scratch registers start at 2. |
| [`Minsky/Partrec.lean:97`](../Minsky/Partrec.lean#L97) | `TSpec zeroProg (fun _ => 0)` | no | The zero function, a base case of `Nat.Primrec'`. |
| [`Op.Legal`](../LinAttnTC/Simulation/Interface.lean#L60-L63), [`Prog.RegsLt`](../Minsky/Flatten.lean#L72-L77) | branches `=> True` | no | Proof-internal predicates. "Every move except a decrement is legal"; "`skip` uses no registers". |

The mutation test checks this rule from the other side. Replacing `stop := stop` by
`stop := fun _ => true` in the challenge's `toRecLM` is rejected by the comparator. So are
`isOut := fun _ => true`, letting delta-rule heads count as vanilla, and four other changes.
