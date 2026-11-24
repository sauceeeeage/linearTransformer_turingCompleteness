import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.FinEnum
import Mathlib.Data.List.MinMax
import Mathlib.Computability.StateTransition
import Mathlib.Data.Part
import Mathlib.Data.PFun
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Computability.Partrec
import Mathlib.Computability.Halting
import Audit.Challenge.CounterMachine

/-!
# The challenge: what this project proves, in one place

**To check what has been proved, read this file and the short
`Audit/Challenge/CounterMachine.lean` it imports.** Both import only Mathlib.
Together they contain:

1. every definition that the headline theorems' *statements* depend on, copied verbatim from
   the project (§1–§7 below, each pointing to its source file; §6 is the second file), and
2. the headline theorems themselves, with `sorry` instead of proofs (§8).

Nothing else from the project appears here: no lemma, no construction, no compiler. Lemmas,
attributes, `deriving` clauses and `#eval` helpers of the source files are left out; they cannot
change what a statement means.

The comparator `Audit/Compare.lean` checks mechanically that the theorems proved in the project
(libraries `LinAttnTC` and `Minsky`) are exactly these:

* every theorem in §8 is proved in the project under the same name, with the same type;
* every constant those types depend on (transitively, through definition bodies, structures and
  inductive types) is identical, term for term, to the one in the project, or comes from the
  same Mathlib module;
* the proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`;
* every declaration of the project passes the Lean kernel again (`Lean.Environment.replay`).

So reading this file, plus the Mathlib definitions it uses, tells you what has been proved.
The `sorry`s are intentional: this is the challenge, and the project holds the proofs.
Run all checks with `Audit/run.sh`. `docs/formal-statement.md` explains every definition.

## What the headline theorem says

`LinAttnTC.D5`: for every partial recursive `f : ℕ →. ℕ` (Mathlib's `Nat.Partrec`), there is
one fixed transformer with these properties:

* it has a finite vocabulary, finite dimensions and exact rational weights;
* it has one layer, and every attention head is vanilla linear attention;
* on the prompt `bos aⁿ`, greedy chain-of-thought decoding halts exactly when `f n` is defined,
  and has then generated exactly `f n` output tokens.

Only this direction is claimed: partial recursive ⟹ transformer-computable.
-/

-- The statements in §8 name hypotheses that their (absent) proofs would use.
set_option linter.unusedVariables false

/-! ## §1 Numbers and gadgets (source: `LinAttnTC/Basic.lean`) -/

namespace LinAttnTC

/-- The rectified linear unit on `ℚ`. -/
def relu (x : ℚ) : ℚ := max x 0

/-- Clamp to `[0, 1]`. This is our rational stand-in for a sigmoid gate. -/
def clamp01 (x : ℚ) : ℚ := max 0 (min x 1)

/-- Greedy argmax over a finite vocabulary. Ties are broken in favour of the token that comes
first in the fixed enumeration `FinEnum.toList V`. The `default` is returned only if `V` is empty,
which never happens when a `default : V` exists; it just makes the function total. -/
def argmax {V : Type} [FinEnum V] (f : V → ℚ) (default : V) : V :=
  ((FinEnum.toList V).argmax f).getD default

end LinAttnTC

/-! ## §2 Language models and the decoding loop (source: `LinAttnTC/Model/RecLM.lean`)

Every architecture compiles to a `RecLM`. The decoding loop `RecLM.step` computes the logits,
takes the argmax and appends that token. It stops when the last token is a stop token. -/

namespace LinAttnTC

/-- A generic autoregressive recurrent language model over a vocabulary `V`.
All numbers are in `ℚ`; tokens are discrete. -/
structure RecLM (V : Type) where
  /-- The recurrent state (for a transformer: the attention memory, plus the output vector of the
  most recent token). -/
  State : Type
  /-- The state before any token has been read. -/
  init : State
  /-- Process one token through the whole model. -/
  feed : State → V → State
  /-- Next-token scores, read off the current state. -/
  logits : State → V → ℚ
  /-- Stop tokens: decoding stops once the last token is one of these. -/
  stop : V → Bool
  /-- Output tokens: the result of a run is how many of these were *generated*. -/
  isOut : V → Bool

namespace RecLM

variable {V : Type} (M : RecLM V)

/-- Feed a list of tokens, left to right. -/
def feedAll (s : M.State) (ts : List V) : M.State := ts.foldl M.feed s

/-- The state after reading the tokens `ts` from scratch. -/
def read (ts : List V) : M.State := M.feedAll M.init ts

/-- A decoding configuration: the model state, the last token, and the number of output tokens
generated so far. -/
structure DecState where
  /-- The model state; it already includes the last token. -/
  s : M.State
  /-- The most recent token (prompt or generated). -/
  last : V
  /-- How many output tokens have been generated so far. -/
  nOut : ℕ

/-- The decoding configuration after reading the (nonempty) prompt `b :: rest`. -/
def start (b : V) (rest : List V) : M.DecState :=
  ⟨M.read (b :: rest), (b :: rest).getLast (List.cons_ne_nil _ _), 0⟩

variable [FinEnum V]

/-- The greedy next token in state `s`. -/
def next (s : M.State) (default : V) : V := argmax (M.logits s) default

/-- One step of greedy chain-of-thought decoding: stop if the last token is a stop token;
otherwise generate the argmax token and feed it back. -/
def step (st : M.DecState) : Option M.DecState :=
  if M.stop st.last then none
  else
    let τ := M.next st.s st.last
    some ⟨M.feed st.s τ, τ, st.nOut + if M.isOut τ then 1 else 0⟩

/-- Run the model on the prompt `b :: rest` until it stops. The result is the number of output
tokens generated; it is undefined (`Part.none`) if decoding never stops. -/
def run (b : V) (rest : List V) : Part ℕ :=
  (StateTransition.eval M.step (M.start b rest)).map DecState.nOut

end RecLM

end LinAttnTC

/-! ## §3 Linear-attention heads (source: `LinAttnTC/Model/LinearAttention.lean`)

A head keeps `S = Σᵢ vᵢ kᵢᵀ` and `z = Σᵢ kᵢ`, and answers a query `q` with `S q`
(normalized heads: `S q / (z · q)`). Feature map `φ = id`. -/

namespace LinAttnTC

open Matrix

/-- Vectors over `ℚ` indexed by a (finite) type `ι`. -/
abbrev Vec (ι : Type) := ι → ℚ

variable {D K Vd : Type}

/-- The vanilla linear-attention write: `S ↦ S + v kᵀ`. -/
def linUpdate (S : Matrix Vd K ℚ) (k : Vec K) (v : Vec Vd) : Matrix Vd K ℚ :=
  S + vecMulVec v k

/-- The memory of one attention head: the matrix `S`, and the running key sum `z`
(maintained by linear heads; only *read* by normalized ones). -/
structure HeadMem (K Vd : Type) where
  /-- The attention state `S = Σ v kᵀ` (or its delta-rule analogue). -/
  S : Matrix Vd K ℚ
  /-- The running sum of keys `z = Σ k`. -/
  z : Vec K

instance : Zero (HeadMem K Vd) := ⟨⟨0, 0⟩⟩

/-- The weights of a linear-attention head reading from and writing to a residual stream of
dimension `D`, with key dimension `K` and value dimension `Vd`. -/
structure LinHead (D K Vd : Type) where
  /-- Query projection. -/
  WQ : Matrix K D ℚ
  /-- Key projection. -/
  WK : Matrix K D ℚ
  /-- Value projection. -/
  WV : Matrix Vd D ℚ
  /-- Output projection, back into the residual stream. -/
  WO : Matrix D Vd ℚ
  /-- `false`: vanilla, unnormalized. `true`: divide the readout by `z · q`. -/
  normalized : Bool

namespace LinHead

variable [Fintype D] [Fintype K] [Fintype Vd]

/-- Write the current position (residual vector `x`) into the memory. -/
def write (h : LinHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : HeadMem K Vd :=
  ⟨linUpdate m.S (h.WK *ᵥ x) (h.WV *ᵥ x), m.z + h.WK *ᵥ x⟩

/-- The raw readout for the residual vector `x`, before the output projection.
Recall that Lean defines `a⁻¹ = 0` for `a = 0`, so constructions using normalized heads must
make sure the normalizer `z · q` is positive (CLAUDE.md §8). -/
def readout (h : LinHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : Vec Vd :=
  let q := h.WQ *ᵥ x
  if h.normalized then (m.z ⬝ᵥ q)⁻¹ • (m.S *ᵥ q) else m.S *ᵥ q

/-- What the head adds to the residual stream. -/
def read (h : LinHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : Vec D :=
  h.WO *ᵥ h.readout m x

end LinHead

end LinAttnTC

/-! ## §4 Delta-rule heads (source: `LinAttnTC/Model/DeltaNet.lean`)

The write is `S ↦ α • S (I − β k kᵀ) + β • v kᵀ`, with gates `α, β = clamp01 (w · x + b)`.
Used only by the delta-rule variant `D5_delta`; vanilla heads are a different constructor of
`Head` (§5). -/

namespace LinAttnTC

open Matrix

variable {D K Vd : Type}

/-- The delta-rule write: `S ↦ α • S (I − β k kᵀ) + β • v kᵀ`. -/
def deltaUpdate [Fintype K] [DecidableEq K] (α β : ℚ) (S : Matrix Vd K ℚ) (k : Vec K)
    (v : Vec Vd) : Matrix Vd K ℚ :=
  α • (S * (1 - β • vecMulVec k k)) + β • vecMulVec v k

/-- A scalar gate: `clamp01` of an affine function of the residual vector. -/
structure Gate (D : Type) where
  /-- Weight vector. -/
  w : Vec D
  /-- Bias. -/
  b : ℚ

/-- The value of a gate on the residual vector `x`; always in `[0, 1]`. -/
def Gate.eval [Fintype D] (g : Gate D) (x : Vec D) : ℚ := clamp01 (g.w ⬝ᵥ x + g.b)

/-- The weights of a delta-rule head. -/
structure DeltaHead (D K Vd : Type) where
  /-- Query projection. -/
  WQ : Matrix K D ℚ
  /-- Key projection. -/
  WK : Matrix K D ℚ
  /-- Value projection. -/
  WV : Matrix Vd D ℚ
  /-- Output projection, back into the residual stream. -/
  WO : Matrix D Vd ℚ
  /-- The decay gate `α` (Gated DeltaNet; `α = 1` is the plain delta rule). -/
  α : Gate D
  /-- The write-strength gate `β`. -/
  β : Gate D

namespace DeltaHead

variable [Fintype D] [Fintype K] [DecidableEq K] [Fintype Vd]

/-- Write the current position into the memory with the delta rule. (`z` is not used.) -/
def write (h : DeltaHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : HeadMem K Vd :=
  ⟨deltaUpdate (h.α.eval x) (h.β.eval x) m.S (h.WK *ᵥ x) (h.WV *ᵥ x), m.z⟩

/-- The raw readout `S q`. -/
def readout (h : DeltaHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : Vec Vd :=
  m.S *ᵥ (h.WQ *ᵥ x)

/-- What the head adds to the residual stream. -/
def read (h : DeltaHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : Vec D :=
  h.WO *ᵥ h.readout m x

end DeltaHead

end LinAttnTC

/-! ## §5 Heads, layers and transformers (source: `LinAttnTC/Model/Transformer.lean`)

No layer norm, no positional encoding (the embedding sees the token only), no softmax.
A layer is attention heads plus a ReLU feed-forward network, each with a residual connection.
`Transformer.toRecLM` turns a transformer into a `RecLM` (§2). -/

namespace LinAttnTC

open Matrix

variable {V D H K Vd Hid : Type}

/-- An attention head: either linear (vanilla or normalized) or delta-rule. -/
inductive Head (D K Vd : Type) where
  /-- A linear-attention head (`LinHead`). -/
  | lin (h : LinHead D K Vd)
  /-- A delta-rule head (`DeltaHead`). -/
  | delta (h : DeltaHead D K Vd)

namespace Head

/-- The head is a vanilla (unnormalized) linear-attention head. -/
def IsVanilla : Head D K Vd → Prop
  | lin h => h.normalized = false
  | delta _ => False

/-- The head is a normalized (Katharopoulos-style) linear-attention head. -/
def IsNormalized : Head D K Vd → Prop
  | lin h => h.normalized = true
  | delta _ => False

/-- The head is a delta-rule head. -/
def IsDelta : Head D K Vd → Prop
  | lin _ => False
  | delta _ => True

variable [Fintype D] [Fintype K] [DecidableEq K] [Fintype Vd]

/-- Write the current position into the head's memory. -/
def write : Head D K Vd → HeadMem K Vd → Vec D → HeadMem K Vd
  | lin h => h.write
  | delta h => h.write

/-- What the head adds to the residual stream. -/
def read : Head D K Vd → HeadMem K Vd → Vec D → Vec D
  | lin h => h.read
  | delta h => h.read

end Head

/-- A one-hidden-layer ReLU feed-forward network `x ↦ W₂ relu(W₁ x + b₁) + b₂`. -/
structure FFN (D Hid : Type) where
  /-- First weight matrix. -/
  W1 : Matrix Hid D ℚ
  /-- First bias. -/
  b1 : Vec Hid
  /-- Second weight matrix. -/
  W2 : Matrix D Hid ℚ
  /-- Second bias. -/
  b2 : Vec D

/-- The hidden activations `relu (W₁ x + b₁)`. -/
def FFN.hidden [Fintype D] (f : FFN D Hid) (x : Vec D) : Vec Hid :=
  fun i => relu ((f.W1 *ᵥ x) i + f.b1 i)

/-- Apply the feed-forward network. -/
def FFN.apply [Fintype D] [Fintype Hid] (f : FFN D Hid) (x : Vec D) : Vec D :=
  f.W2 *ᵥ f.hidden x + f.b2

/-- A layer: `H` attention heads and a feed-forward network, both with residual connections. -/
structure Layer (D H K Vd Hid : Type) where
  /-- The attention heads. -/
  heads : H → Head D K Vd
  /-- The feed-forward network. -/
  ffn : FFN D Hid

/-- The memory of one layer: one `HeadMem` per head. -/
abbrev LayerMem (H K Vd : Type) := H → HeadMem K Vd

section Forward

variable [Fintype D] [Fintype H] [Fintype K] [DecidableEq K] [Fintype Vd] [Fintype Hid]

/-- The residual vector after the attention sub-layer, given the (already updated) memory. -/
def Layer.attend (ℓ : Layer D H K Vd Hid) (m : LayerMem H K Vd) (x : Vec D) : Vec D :=
  x + ∑ h, (ℓ.heads h).read (m h) x

/-- One token through one layer. Every head first writes the current position into its memory
(causal attention includes the current position), then reads; the readouts are added to the
residual stream, and then the feed-forward network is applied residually.
Returns the new memory and the new residual vector. -/
def Layer.forward (ℓ : Layer D H K Vd Hid) (m : LayerMem H K Vd) (x : Vec D) :
    LayerMem H K Vd × Vec D :=
  let m' : LayerMem H K Vd := fun h => (ℓ.heads h).write (m h) x
  let y := ℓ.attend m' x
  (m', y + ℓ.ffn.apply y)

/-- One token through a stack of layers. The memory is a list with one entry per layer
(a missing entry is read as the zero memory). -/
def stackForward :
    List (Layer D H K Vd Hid) → List (LayerMem H K Vd) → Vec D → List (LayerMem H K Vd) × Vec D
  | [], _, x => ([], x)
  | ℓ :: ls, ms, x =>
    let r := ℓ.forward (ms.headD 0) x
    let r' := stackForward ls ms.tail r.2
    (r.1 :: r'.1, r'.2)

end Forward

/-- A transformer language model: token embedding (no positional encoding), a stack of layers,
and an unembedding matrix. -/
structure Transformer (V D H K Vd Hid : Type) where
  /-- Token embedding. It depends on the token only: there is no positional encoding. -/
  embed : V → Vec D
  /-- The layers, first to last. -/
  layers : List (Layer D H K Vd Hid)
  /-- Unembedding: logits are `unembed *ᵥ x` for the final residual vector `x`. -/
  unembed : Matrix V D ℚ

namespace Transformer

/-- Every head is a vanilla, unnormalized linear-attention head. -/
def IsVanilla (T : Transformer V D H K Vd Hid) : Prop :=
  ∀ ℓ ∈ T.layers, ∀ h, (ℓ.heads h).IsVanilla

/-- Every head is a normalized linear-attention head. -/
def IsNormalized (T : Transformer V D H K Vd Hid) : Prop :=
  ∀ ℓ ∈ T.layers, ∀ h, (ℓ.heads h).IsNormalized

/-- Every head is a delta-rule head. -/
def IsDelta (T : Transformer V D H K Vd Hid) : Prop :=
  ∀ ℓ ∈ T.layers, ∀ h, (ℓ.heads h).IsDelta

variable [Fintype D] [Fintype H] [Fintype K] [DecidableEq K] [Fintype Vd] [Fintype Hid]

/-- The attention memory of the whole model: one `LayerMem` per layer. -/
abbrev Mem (_T : Transformer V D H K Vd Hid) : Type := List (LayerMem H K Vd)

/-- The empty memory. -/
def initMem (T : Transformer V D H K Vd Hid) : T.Mem := T.layers.map fun _ => 0

/-- Process one token: embed it and run it through all layers.
Returns the new memory and the token's final residual vector. -/
def forward (T : Transformer V D H K Vd Hid) (m : T.Mem) (τ : V) : T.Mem × Vec D :=
  stackForward T.layers m (T.embed τ)

/-- A transformer as a recurrent language model, with a decoding convention: which tokens stop
decoding (`stop`) and which count as output (`isOut`).

The state is `(memory, out)`: the attention memory of every head, and the final residual vector
of the most recent token. `feed` ignores `out`; `logits` only unembeds it. -/
def toRecLM (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) : RecLM V where
  State := T.Mem × Vec D
  init := (T.initMem, 0)
  feed s τ := T.forward s.1 τ
  logits s := T.unembed *ᵥ s.2
  stop := stop
  isOut := isOut

end Transformer

end LinAttnTC

/-! ## §6 Counter machines: in `Audit/Challenge/CounterMachine.lean` (imported above)

`Instr`, `CounterMachine`, `Cfg`, `CounterMachine.step`, `.init`, `.run`, `.Computes`. They are
needed only to state Minsky's theorem, the hypothesis of the *conditional* theorems in §8.
They are in a separate file so that they are elaborated with exactly the imports of their
source, `LinAttnTC/Machine/Counter.lean`; that file explains why this matters. -/

/-! ## §7 What "computed by a transformer" means (source: `LinAttnTC/Results/Universality.lean`)

The transformer is chosen before `n`: its weights do not depend on the input (uniformity).
All index types are finite. `stop` and `isOut` are lookup tables on the finite vocabulary. -/

namespace LinAttnTC

/-- `f` is computed by some counter machine, with the conventions of `Machine/Counter.lean`:
input in counter `0`, output = number of `out` steps, finitely many counters and labels. -/
def CounterComputable (f : ℕ →. ℕ) : Prop :=
  ∃ (k : ℕ) (_ : NeZero k) (L : Type) (_ : FinEnum L) (M : CounterMachine k L), M.Computes f

/-- `f` is computed by a one-layer vanilla linear-attention transformer with chain-of-thought
decoding: there are a finite vocabulary, a transformer `T` with a single layer all of whose heads
are vanilla linear attention, a decoding convention (`stop`, `isOut`), and tokens `bos`, `a`,
such that for every `n`, greedy decoding from the prompt `bos aⁿ` halts exactly when `f n` is
defined, and then the number of output tokens generated is `f n`.

The transformer is fixed: its weights do not depend on `n` (uniformity). -/
def LinAttnComputable (f : ℕ →. ℕ) : Prop :=
  ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
    (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
    (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
    T.IsVanilla ∧ T.layers.length = 1 ∧
      ∀ n, (T.toRecLM stop isOut).run bos (List.replicate n a) = f n

/-- `f` is computed by a one-layer *delta-rule* transformer (every head is a `DeltaHead`) with
chain-of-thought decoding. Same conventions as `LinAttnComputable`. -/
def DeltaComputable (f : ℕ →. ℕ) : Prop :=
  ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
    (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
    (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
    T.IsDelta ∧ T.layers.length = 1 ∧
      ∀ n, (T.toRecLM stop isOut).run bos (List.replicate n a) = f n

/-- `f` is computed by a one-layer *normalized* linear-attention transformer with
chain-of-thought decoding. Same conventions as `LinAttnComputable`. -/
def NormAttnComputable (f : ℕ →. ℕ) : Prop :=
  ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
    (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
    (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
    T.IsNormalized ∧ T.layers.length = 1 ∧
      ∀ n, (T.toRecLM stop isOut).run bos (List.replicate n a) = f n

/-- **Minsky's theorem**, as a proposition: every partial recursive function is computed by some
counter machine. -/
def MinskyUniversality : Prop :=
  ∀ f : ℕ →. ℕ, Nat.Partrec f → CounterComputable f

end LinAttnTC

/-! ## §8 The headline theorems (proofs: `Minsky/Unconditional.lean`,
`LinAttnTC/Results/Universality.lean`, `LinAttnTC/Results/Halting.lean`,
`Minsky/Universality.lean`) -/

namespace LinAttnTC

/-- **D5 (headline), unconditional.** Every partial recursive function is computed by some
one-layer vanilla linear-attention transformer with exact rational arithmetic and greedy
chain-of-thought decoding, on unary input and output. -/
theorem D5 (f : ℕ →. ℕ) (hf : Nat.Partrec f) : LinAttnComputable f := sorry

/-- **The delta rule is Turing complete** (one layer, two heads, `α = 1`), unconditionally. -/
theorem D5_delta (f : ℕ →. ℕ) (hf : Nat.Partrec f) : DeltaComputable f := sorry

/-- **Normalized linear attention is Turing complete**, unconditionally. -/
theorem D5_normalized (f : ℕ →. ℕ) (hf : Nat.Partrec f) : NormAttnComputable f := sorry

/-- **D6, unconditional.** There is a fixed one-layer vanilla linear-attention transformer for
which "does greedy decoding from `bos aⁿ` halt?" is not a computable predicate of `n`. -/
theorem D6 :
    ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
      (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
      (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
      T.IsVanilla ∧ T.layers.length = 1 ∧
        ¬ ComputablePred fun n : ℕ =>
          ((T.toRecLM stop isOut).run bos (List.replicate n a)).Dom := sorry

/-- **D6 for the delta rule, unconditional.** -/
theorem D6_delta :
    ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
      (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
      (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
      T.IsDelta ∧ T.layers.length = 1 ∧
        ¬ ComputablePred fun n : ℕ =>
          ((T.toRecLM stop isOut).run bos (List.replicate n a)).Dom := sorry

/-- **D6 for normalized linear attention, unconditional.** -/
theorem D6_normalized :
    ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
      (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
      (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
      T.IsNormalized ∧ T.layers.length = 1 ∧
        ¬ ComputablePred fun n : ℕ =>
          ((T.toRecLM stop isOut).run bos (List.replicate n a)).Dom := sorry

/-- **D5, conditional on Minsky's theorem.** If counter machines compute every partial recursive
function, then so do one-layer vanilla linear-attention transformers with chain of thought. -/
theorem D5_conditional (hMinsky : MinskyUniversality) (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    LinAttnComputable f := sorry

/-- **The delta rule is Turing complete, conditional on Minsky's theorem.** -/
theorem D5_conditional_delta (hMinsky : MinskyUniversality) (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    DeltaComputable f := sorry

/-- **Normalized linear attention is Turing complete, conditional on Minsky's theorem.** -/
theorem D5_conditional_normalized (hMinsky : MinskyUniversality) (f : ℕ →. ℕ)
    (hf : Nat.Partrec f) : NormAttnComputable f := sorry

/-- **D6, conditional on Minsky's theorem.** There is a one-layer vanilla linear-attention
transformer whose halting set `{n | decoding from bos aⁿ stops}` is not computable. -/
theorem D6_conditional (hMinsky : MinskyUniversality) :
    ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
      (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
      (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
      T.IsVanilla ∧ T.layers.length = 1 ∧
        ¬ ComputablePred fun n : ℕ =>
          ((T.toRecLM stop isOut).run bos (List.replicate n a)).Dom := sorry

/-- **D6 for the delta rule, conditional on Minsky's theorem.** -/
theorem D6_conditional_delta (hMinsky : MinskyUniversality) :
    ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
      (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
      (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
      T.IsDelta ∧ T.layers.length = 1 ∧
        ¬ ComputablePred fun n : ℕ =>
          ((T.toRecLM stop isOut).run bos (List.replicate n a)).Dom := sorry

/-- **D6 for normalized linear attention, conditional on Minsky's theorem.** -/
theorem D6_conditional_normalized (hMinsky : MinskyUniversality) :
    ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
      (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
      (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
      T.IsNormalized ∧ T.layers.length = 1 ∧
        ¬ ComputablePred fun n : ℕ =>
          ((T.toRecLM stop isOut).run bos (List.replicate n a)).Dom := sorry

end LinAttnTC

namespace Minsky

open LinAttnTC

/-- **Minsky's theorem**, proved by the project's own compiler (`Minsky/`): counter machines
compute every partial recursive function. -/
theorem minskyUniversality : MinskyUniversality := sorry

end Minsky
