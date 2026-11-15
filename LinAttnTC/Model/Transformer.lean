import LinAttnTC.Model.RecLM
import LinAttnTC.Model.DeltaNet

/-!
# Transformers with linear-attention / delta-rule heads

A `Transformer` is an embedding, a list of layers, and an unembedding. Each layer has attention
heads (linear or delta-rule) and a residual ReLU feed-forward network. There is no layer norm and
no positional encoding (NoPE): the embedding depends on the token only (CLAUDE.md §3).

`Transformer.toRecLM` is where "it really is a transformer" lives: it packages the per-token
forward pass as a `RecLM`, whose state is the attention memory of every head plus the output
vector of the most recent token. The output vector is used *only* for unembedding; it is never
fed back (`Transformer.feed_out_irrelevant`).

## Shapes

`V` vocabulary, `D` residual stream, `H` heads per layer, `K` key/query dimension,
`Vd` value dimension, `Hid` FFN hidden dimension. All are finite index types.
-/

namespace LinAttnTC

open Matrix

variable {V D H K Vd Hid : Type}

/-! ## Attention heads -/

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

/-- The head is a linear-attention head (vanilla or normalized), not a delta-rule head. -/
def IsLinear : Head D K Vd → Prop
  | lin _ => True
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

/-! ## Feed-forward network -/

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

/-! ## Layers -/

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

/-! ## Transformers -/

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

/-- Every head is a linear-attention head (vanilla or normalized). -/
def IsLinear (T : Transformer V D H K Vd Hid) : Prop :=
  ∀ ℓ ∈ T.layers, ∀ h, (ℓ.heads h).IsLinear

/-- Every head is a normalized linear-attention head. -/
def IsNormalized (T : Transformer V D H K Vd Hid) : Prop :=
  ∀ ℓ ∈ T.layers, ∀ h, (ℓ.heads h).IsNormalized

/-- Every head is a delta-rule head. -/
def IsDelta (T : Transformer V D H K Vd Hid) : Prop :=
  ∀ ℓ ∈ T.layers, ∀ h, (ℓ.heads h).IsDelta

theorem IsVanilla.isLinear {T : Transformer V D H K Vd Hid} (h : T.IsVanilla) : T.IsLinear := by
  intro ℓ hℓ hd
  have := h ℓ hℓ hd
  cases hh : ℓ.heads hd with
  | lin _ => trivial
  | delta _ => rw [hh] at this; exact this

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

/-- No continuous feedback: processing a token never looks at the previous token's output
vector, only at the attention memory and the new (discrete) token. -/
theorem feed_out_irrelevant (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool)
    (m : T.Mem) (x x' : Vec D) (τ : V) :
    (T.toRecLM stop isOut).feed (m, x) τ = (T.toRecLM stop isOut).feed (m, x') τ := rfl

/-- In a one-layer model, feeding a token replaces the memory by the layer's new memory, and the
output vector is a function of the *new* memory and the token alone. -/
theorem oneLayer_feed (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool)
    {ℓ : Layer D H K Vd Hid} (hT : T.layers = [ℓ])
    (s : (T.toRecLM stop isOut).State) (τ : V) :
    (T.toRecLM stop isOut).feed s τ
      = ([(ℓ.forward (s.1.headD 0) (T.embed τ)).1],
          ℓ.attend (ℓ.forward (s.1.headD 0) (T.embed τ)).1 (T.embed τ)
            + ℓ.ffn.apply (ℓ.attend (ℓ.forward (s.1.headD 0) (T.embed τ)).1 (T.embed τ))) := by
  simp [Transformer.toRecLM, Transformer.forward, hT, stackForward, Layer.forward]

end Transformer

/-! ## Fast evaluation

Vectors and matrices are functions, so `#eval` would recompute every entry on every use, and the
cost of a run would explode with its length. A `Tab` stores a function on a `FinEnum` type in an
array; reading it back gives the same function (`Tab.get_ofFn`).

`Transformer.toRecLMFast` is `toRecLM` with the intermediate vectors and the state tabulated.
It is *equal* to `toRecLM` (`toRecLMFast_eq`), so `#eval` tests of the fast model are tests of
the model the theorems are about. Nothing in the proofs depends on this section. -/

/-- A function on a `FinEnum` type, stored in an array. -/
structure Tab (ι α : Type) [FinEnum ι] where
  /-- The stored values, in the order of the enumeration. -/
  arr : Array α
  /-- There is one value per element of `ι`. -/
  size_eq : arr.size = FinEnum.card ι

/-- Evaluate a function everywhere and store the results. -/
def Tab.ofFn {ι α : Type} [FinEnum ι] (f : ι → α) : Tab ι α :=
  ⟨Array.ofFn fun i : Fin (FinEnum.card ι) => f (FinEnum.equiv.symm i), by simp⟩

/-- Look up a stored value. -/
def Tab.get {ι α : Type} [FinEnum ι] (t : Tab ι α) (i : ι) : α :=
  t.arr[(FinEnum.equiv i).val]'(by rw [t.size_eq]; exact (FinEnum.equiv i).isLt)

@[simp] theorem Tab.get_ofFn {ι α : Type} [FinEnum ι] (f : ι → α) : (Tab.ofFn f).get = f := by
  funext i
  simp [Tab.get, Tab.ofFn]

/-- Tabulate a head's memory. Extensionally the identity (`HeadMem.tab_eq`). -/
def HeadMem.tab [FinEnum K] [FinEnum Vd] (m : HeadMem K Vd) : HeadMem K Vd :=
  let tS := Tab.ofFn fun i => Tab.ofFn (m.S i)
  let tz := Tab.ofFn m.z
  ⟨fun i j => (tS.get i).get j, tz.get⟩

@[simp] theorem HeadMem.tab_eq [FinEnum K] [FinEnum Vd] (m : HeadMem K Vd) : m.tab = m := by
  simp [HeadMem.tab]

section Fast

variable [Fintype D] [Fintype H] [Fintype K] [DecidableEq K] [Fintype Vd] [Fintype Hid]
  [FinEnum D] [FinEnum H] [FinEnum K] [FinEnum Vd] [FinEnum Hid]

/-- `Layer.forward` with every intermediate vector tabulated. -/
def Layer.forwardFast (ℓ : Layer D H K Vd Hid) (m : LayerMem H K Vd) (x : Vec D) :
    LayerMem H K Vd × Vec D :=
  let x' := Tab.ofFn x
  let m' := Tab.ofFn fun h => ((ℓ.heads h).write (m h) x'.get).tab
  let y := Tab.ofFn (ℓ.attend m'.get x'.get)
  let hid := Tab.ofFn (ℓ.ffn.hidden y.get)
  let out := Tab.ofFn (y.get + (ℓ.ffn.W2 *ᵥ hid.get + ℓ.ffn.b2))
  (m'.get, out.get)

theorem Layer.forwardFast_eq (ℓ : Layer D H K Vd Hid) (m : LayerMem H K Vd) (x : Vec D) :
    ℓ.forwardFast m x = ℓ.forward m x := by
  simp [Layer.forwardFast, Layer.forward, FFN.apply]

/-- `stackForward` with every intermediate vector tabulated. -/
def stackForwardFast :
    List (Layer D H K Vd Hid) → List (LayerMem H K Vd) → Vec D → List (LayerMem H K Vd) × Vec D
  | [], _, x => ([], x)
  | ℓ :: ls, ms, x =>
    let r := ℓ.forwardFast (ms.headD 0) x
    let r' := stackForwardFast ls ms.tail r.2
    (r.1 :: r'.1, r'.2)

theorem stackForwardFast_eq (ls : List (Layer D H K Vd Hid)) (ms : List (LayerMem H K Vd))
    (x : Vec D) : stackForwardFast ls ms x = stackForward ls ms x := by
  induction ls generalizing ms x with
  | nil => rfl
  | cons ℓ ls ih => simp [stackForwardFast, stackForward, Layer.forwardFast_eq, ih]

namespace Transformer

/-- `toRecLM`, computed with tabulated vectors so that `#eval` is fast. -/
def toRecLMFast (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) : RecLM V :=
  { T.toRecLM stop isOut with
    feed := fun s τ => stackForwardFast T.layers s.1 (T.embed τ) }

/-- The fast model is the model. -/
theorem toRecLMFast_eq (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) :
    T.toRecLMFast stop isOut = T.toRecLM stop isOut := by
  simp [toRecLMFast, toRecLM, forward, stackForwardFast_eq]

end Transformer

end Fast

end LinAttnTC
