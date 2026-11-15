import LinAttnTC.Model.Transformer
import LinAttnTC.Simulation.Interface

/-!
# Route A: vanilla, unnormalized linear attention simulates counter machines (D4)

For every counter machine `M` we define an explicit one-layer, one-head, vanilla
linear-attention transformer `compileA M` and prove that it simulates `M`, one generated token
per machine step.

## The construction (CLAUDE.md §4.5, Route A)

* **Keys** are one-hot per counter: `e_r` for a token whose op is `inc r` or `dec r`
  (and `e_0` for the input symbol `a`); zero otherwise.
* **Values** are the scalar `+1` for `inc`, `−1` for `dec`. So slot `r` of the attention state
  `S = Σ v kᵀ` is exactly the counter `c_r`, an integer.
* **Query** is `e_r` where `r` is the counter tested by the current instruction (zero if the
  current instruction is not a `jzdec`). So the readout is `o = c_r` (or `0`).
* **FFN** computes `h_ℓ = relu (I_ℓ − o)` for each label `ℓ`, where `I_ℓ` is the indicator that
  `ℓ` is the current label. Since `o` is a natural number, `h_ℓ = 1` exactly when `ℓ` is current
  and the tested counter is zero.
* **Unembedding** is linear in `I_ℓ` and `h_ℓ`, and the resulting logit of a token `τ'` is exactly
  `1` if `τ'` is the machine's next token and `0` otherwise (`unembedA_outA`). So the next token
  is a strict winner.

The weights depend on `M` only; they never depend on the input `n` (uniformity).
-/

namespace LinAttnTC

open Matrix

variable {k : ℕ} {L : Type}

/-! ## Residual-stream coordinates -/

/-- The coordinates of the Route-A residual stream. -/
inductive DimA (k : ℕ) (L : Type) where
  /-- `I_ℓ`: one-hot indicator of the current token's label. -/
  | lab (ℓ : L)
  /-- One-hot indicator of the counter touched by the current token's op (the key). -/
  | reg (r : Fin k)
  /-- `+1` for `inc`, `−1` for `dec`, `0` otherwise (the value). -/
  | sgn
  /-- The attention readout `o`: the value of the tested counter. -/
  | rd
  /-- `h_ℓ`: the FFN's zero-test result for label `ℓ`. -/
  | zt (ℓ : L)
  deriving DecidableEq, Repr

namespace DimA

/-- `DimA k L` as a sum type, to get its `Fintype` instance and to split sums. -/
def equivSum (k : ℕ) (L : Type) : DimA k L ≃ L ⊕ Fin k ⊕ Unit ⊕ Unit ⊕ L where
  toFun
    | lab ℓ => .inl ℓ
    | reg r => .inr (.inl r)
    | sgn => .inr (.inr (.inl ()))
    | rd => .inr (.inr (.inr (.inl ())))
    | zt ℓ => .inr (.inr (.inr (.inr ℓ)))
  invFun
    | .inl ℓ => lab ℓ
    | .inr (.inl r) => reg r
    | .inr (.inr (.inl _)) => sgn
    | .inr (.inr (.inr (.inl _))) => rd
    | .inr (.inr (.inr (.inr ℓ))) => zt ℓ
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl

instance [Fintype L] : Fintype (DimA k L) := Fintype.ofEquiv _ (equivSum k L).symm

instance [FinEnum L] : FinEnum (DimA k L) := ⟨_, (equivSum k L).trans FinEnum.equiv⟩

/-- A sum over the residual coordinates, split by kind of coordinate. -/
theorem sum_eq [Fintype L] (f : DimA k L → ℚ) :
    ∑ d, f d = ∑ ℓ, f (lab ℓ) + ∑ r, f (reg r) + f sgn + f rd + ∑ ℓ, f (zt ℓ) := by
  rw [← (equivSum k L).symm.sum_comp f]
  simp only [Fintype.sum_sum_type, equivSum, Equiv.coe_fn_symm_mk, Finset.univ_unique,
    Finset.sum_singleton]
  ring

end DimA

/-! ## Helper functions on instructions and ops -/

/-- The counter tested by an instruction, if any. -/
def Instr.test : Instr k L → Option (Fin k)
  | .jzdec r _ _ => some r
  | _ => none

/-- The instruction is `halt`. -/
def Instr.isHalt : Instr k L → Bool
  | .halt => true
  | _ => false

theorem Instr.isHalt_iff (i : Instr k L) : i.isHalt = true ↔ i = .halt := by
  cases i <;> simp [Instr.isHalt]

namespace Op

/-- The key of an op: the one-hot vector of the counter it touches (zero if none). -/
def key : Op k → Fin k → ℚ
  | inc r, r' => if r = r' then 1 else 0
  | dec r, r' => if r = r' then 1 else 0
  | _, _ => 0

/-- The value of an op: `+1` for `inc`, `−1` for `dec`, `0` otherwise. -/
def sign : Op k → ℚ
  | inc _ => 1
  | dec _ => -1
  | _ => 0

/-- Applying a legal op adds `sign * key` to the counters. This is the only place where the
truncated subtraction on `ℕ` meets the subtraction on `ℚ`. -/
theorem apply_cast (op : Op k) (c : Fin k → ℕ) (h : op.Legal c) (r : Fin k) :
    ((op.apply c r : ℕ) : ℚ) = c r + op.sign * op.key r := by
  cases op with
  | noop => simp [apply, sign]
  | emit => simp [apply, sign]
  | inc r' =>
    by_cases hr : r' = r
    · subst hr; simp [apply, sign, key]
    · simp [apply, sign, key, hr, Function.update_of_ne (Ne.symm hr)]
  | dec r' =>
    by_cases hr : r' = r
    · subst hr
      have h' : 1 ≤ c r' := h
      simp only [apply, sign, key, Function.update_self, if_true]
      push_cast [Nat.cast_sub h']
      ring
    · simp [apply, sign, key, hr, Function.update_of_ne (Ne.symm hr)]

end Op

namespace CounterMachine

/-- The value of the counter tested at label `ℓ` (`0` if the instruction there tests nothing). -/
def testVal (M : CounterMachine k L) (ℓ : L) (c : Fin k → ℕ) : ℕ :=
  match (M.prog ℓ).test with
  | some r => c r
  | none => 0

/-- The token for the move out of label `ℓ`, given whether the tested counter is zero. -/
def moveTok (M : CounterMachine k L) (ℓ : L) (isZero : Bool) : Option (Tok k L) :=
  match M.prog ℓ with
  | .inc r ℓ' => some (.step ℓ' (.inc r))
  | .jzdec r z p => if isZero then some (.step z .noop) else some (.step p (.dec r))
  | .out ℓ' => some (.step ℓ' .emit)
  | .halt => none

theorem nextTok_eq_moveTok (M : CounterMachine k L) (ℓ : L) (c : Fin k → ℕ) :
    M.nextTok ℓ c = M.moveTok ℓ (decide (M.testVal ℓ c = 0)) := by
  unfold nextTok moveTok testVal
  cases M.prog ℓ with
  | jzdec r z p => by_cases h : c r = 0 <;> simp [Instr.test, h]
  | _ => rfl

end CounterMachine

/-! ## The compiler -/

section Compile

variable [NeZero k] [FinEnum L] (M : CounterMachine k L)

/-- Token embedding: label one-hot, key one-hot, and value sign. No positional information. -/
def embedA (τ : Tok k L) : Vec (DimA k L)
  | .lab ℓ => if τ.label M.start = ℓ then 1 else 0
  | .reg r => τ.op.key r
  | .sgn => τ.op.sign
  | .rd => 0
  | .zt _ => 0

/-- The single attention head: counters live in the `1 × k` attention state. -/
def headA : LinHead (DimA k L) (Fin k) Unit where
  WQ := Matrix.of fun r d =>
    match d with
    | .lab ℓ => if (M.prog ℓ).test = some r then 1 else 0
    | _ => 0
  WK := Matrix.of fun r d =>
    match d with
    | .reg r' => if r' = r then 1 else 0
    | _ => 0
  WV := Matrix.of fun _ d =>
    match d with
    | .sgn => 1
    | _ => 0
  WO := Matrix.of fun d _ =>
    match d with
    | .rd => 1
    | _ => 0
  normalized := false

/-- The feed-forward network: hidden unit `ℓ` computes `h_ℓ = relu (I_ℓ − o)` and writes it to
coordinate `zt ℓ`. It does not depend on the machine. -/
def ffnA : FFN (DimA k L) L where
  W1 := Matrix.of fun ℓ d =>
    match d with
    | .lab ℓ' => if ℓ' = ℓ then 1 else 0
    | .rd => -1
    | _ => 0
  b1 := 0
  W2 := Matrix.of fun d ℓ =>
    match d with
    | .zt ℓ' => if ℓ' = ℓ then 1 else 0
    | _ => 0
  b2 := 0

/-- The unembedding: the logit of `τ'` is
`Σ_ℓ I_ℓ [τ' = pos-move of ℓ] + Σ_ℓ h_ℓ ([τ' = zero-move of ℓ] − [τ' = pos-move of ℓ])`. -/
def unembedA : Matrix (Tok k L) (DimA k L) ℚ :=
  Matrix.of fun τ' d =>
    match d with
    | .lab ℓ => if M.moveTok ℓ false = some τ' then 1 else 0
    | .zt ℓ =>
      (if M.moveTok ℓ true = some τ' then 1 else 0) - (if M.moveTok ℓ false = some τ' then 1 else 0)
    | _ => 0

/-- The single layer of the Route-A transformer. -/
def layerA : Layer (DimA k L) Unit (Fin k) Unit L := ⟨fun _ => .lin (headA M), ffnA⟩

/-- **The Route-A compiler.** A one-layer, one-head, vanilla linear-attention transformer. -/
def compileA : Transformer (Tok k L) (DimA k L) Unit (Fin k) Unit L where
  embed := embedA M
  layers := [layerA M]
  unembed := unembedA M

/-- Stop tokens: those standing at a `halt` instruction. -/
def stopA (τ : Tok k L) : Bool := (M.prog (τ.label M.start)).isHalt

/-- Output tokens: those whose op is `emit`. -/
def isOutA (τ : Tok k L) : Bool := τ.op.isEmit

/-- The Route-A transformer as a language model with its decoding convention. -/
def lmA : RecLM (Tok k L) := (compileA M).toRecLM (stopA M) isOutA

/-- `lmA` with tabulated states, for fast `#eval`. It is equal to `lmA` (`lmAFast_eq`). -/
def lmAFast : RecLM (Tok k L) := (compileA M).toRecLMFast (stopA M) isOutA

theorem lmAFast_eq : lmAFast M = lmA M := Transformer.toRecLMFast_eq _ _ _

theorem compileA_isVanilla : (compileA M).IsVanilla := by
  intro ℓ hℓ h
  simp only [compileA, List.mem_singleton] at hℓ
  subst hℓ
  rfl

theorem compileA_oneLayer : (compileA M).layers.length = 1 := rfl

/-! ## Computing the forward pass -/

omit [NeZero k] in
theorem headA_WK_mulVec (x : Vec (DimA k L)) (r : Fin k) :
    ((headA M).WK *ᵥ x) r = x (.reg r) := by
  simp [headA, mulVec, dotProduct, DimA.sum_eq]

omit [NeZero k] in
theorem headA_WV_mulVec (x : Vec (DimA k L)) (u : Unit) :
    ((headA M).WV *ᵥ x) u = x .sgn := by
  simp [headA, mulVec, dotProduct, DimA.sum_eq]

theorem headA_WQ_mulVec (τ : Tok k L) (r : Fin k) :
    ((headA M).WQ *ᵥ embedA M τ) r
      = if (M.prog (τ.label M.start)).test = some r then 1 else 0 := by
  simp [headA, mulVec, dotProduct, DimA.sum_eq, embedA]

/-- The residual vector after the attention sub-layer. -/
def midA (τ : Tok k L) (c : Fin k → ℕ) : Vec (DimA k L)
  | .lab ℓ => if τ.label M.start = ℓ then 1 else 0
  | .reg r => τ.op.key r
  | .sgn => τ.op.sign
  | .rd => (M.testVal (τ.label M.start) c : ℚ)
  | .zt _ => 0

/-- The final residual vector of token `τ`, when the memory (already including `τ`) holds the
counters `c`. -/
def outA (τ : Tok k L) (c : Fin k → ℕ) : Vec (DimA k L)
  | .lab ℓ => if τ.label M.start = ℓ then 1 else 0
  | .reg r => τ.op.key r
  | .sgn => τ.op.sign
  | .rd => (M.testVal (τ.label M.start) c : ℚ)
  | .zt ℓ => if τ.label M.start = ℓ ∧ M.testVal (τ.label M.start) c = 0 then 1 else 0

/-- The attention readout is the tested counter. -/
theorem headA_readout (m : HeadMem (Fin k) Unit) (τ : Tok k L) (c : Fin k → ℕ)
    (hm : ∀ r, m.S () r = c r) (u : Unit) :
    (headA M).readout m (embedA M τ) u = (M.testVal (τ.label M.start) c : ℚ) := by
  have hq := headA_WQ_mulVec M τ
  simp only [LinHead.readout, headA, Bool.false_eq_true, if_false] at hq ⊢
  simp only [mulVec, dotProduct] at hq ⊢
  simp only [hq, hm, CounterMachine.testVal]
  cases (M.prog (τ.label M.start)).test with
  | none => simp
  | some r => simp

theorem layerA_attend (m : LayerMem Unit (Fin k) Unit) (τ : Tok k L) (c : Fin k → ℕ)
    (hm : ∀ r, (m ()).S () r = c r) :
    (layerA M).attend m (embedA M τ) = midA M τ c := by
  funext d
  have hro := headA_readout M (m ()) τ c hm
  simp only [Layer.attend, layerA, Head.read, LinHead.read, Finset.univ_unique,
    Finset.sum_singleton, Pi.add_apply, mulVec, dotProduct, hro]
  cases d <;> simp [headA, embedA, midA]

theorem ffnA_hidden_midA (τ : Tok k L) (c : Fin k → ℕ) (ℓ : L) :
    (ffnA : FFN (DimA k L) L).hidden (midA M τ c) ℓ
      = if τ.label M.start = ℓ ∧ M.testVal (τ.label M.start) c = 0 then 1 else 0 := by
  have h1 : ((ffnA : FFN (DimA k L) L).W1 *ᵥ midA M τ c) ℓ
      = (if τ.label M.start = ℓ then 1 else 0) - (M.testVal (τ.label M.start) c : ℚ) := by
    simp [ffnA, mulVec, dotProduct, DimA.sum_eq, midA]
    ring
  simp only [FFN.hidden, h1]
  by_cases hℓ : τ.label M.start = ℓ
  · simp only [hℓ, if_true, true_and]
    have := relu_zero_test (M.testVal ℓ c)
    simpa [ffnA] using this
  · simp only [hℓ, if_false, false_and]
    have : (0 : ℚ) ≤ (M.testVal (τ.label M.start) c : ℚ) := Nat.cast_nonneg _
    simp only [ffnA, Pi.zero_apply, add_zero]
    exact relu_of_nonpos (by linarith)

theorem layerA_out (τ : Tok k L) (c : Fin k → ℕ) :
    midA M τ c + (ffnA : FFN (DimA k L) L).apply (midA M τ c) = outA M τ c := by
  funext d
  have hh := ffnA_hidden_midA M τ c
  simp only [Pi.add_apply, FFN.apply, mulVec, dotProduct, hh]
  cases d with
  | zt ℓ =>
    by_cases h0 : M.testVal (τ.label M.start) c = 0
    · by_cases hl : τ.label M.start = ℓ
      · subst hl; simp [ffnA, midA, outA, h0]
      · simp [ffnA, midA, outA, h0, hl, Ne.symm hl]
    · simp [ffnA, midA, outA, h0]
  | _ => simp [ffnA, midA, outA]

/-- One token through the layer: the new memory adds `sign * key` to the counter slots, and the
output vector is `outA`. -/
theorem layerA_forward (m : LayerMem Unit (Fin k) Unit) (τ : Tok k L) (c : Fin k → ℕ)
    (hm : ∀ r, (m ()).S () r = c r) (hleg : τ.op.Legal c) :
    (∀ r, ((((layerA M).forward m (embedA M τ)).1 ()).S () r : ℚ) = (τ.op.apply c r : ℕ)) ∧
      ((layerA M).forward m (embedA M τ)).2 = outA M τ (τ.op.apply c) := by
  have hmem : ∀ r, ((((layerA M).forward m (embedA M τ)).1 ()).S () r : ℚ)
      = (τ.op.apply c r : ℕ) := by
    intro r
    rw [Op.apply_cast _ _ hleg]
    simp [Layer.forward, layerA, Head.write, LinHead.write, headA_WK_mulVec, headA_WV_mulVec,
      embedA, hm]
  refine ⟨hmem, ?_⟩
  have hatt := layerA_attend M ((layerA M).forward m (embedA M τ)).1 τ (τ.op.apply c) hmem
  change (layerA M).attend ((layerA M).forward m (embedA M τ)).1 (embedA M τ)
      + (ffnA : FFN (DimA k L) L).apply
          ((layerA M).attend ((layerA M).forward m (embedA M τ)).1 (embedA M τ)) = _
  rw [hatt]
  exact layerA_out M τ _

/-- **The logit formula.** The logit of `τ'` is `1` if `τ'` is the machine's next token and `0`
otherwise. -/
theorem unembedA_outA (τ : Tok k L) (c : Fin k → ℕ) (τ' : Tok k L) :
    (unembedA M *ᵥ outA M τ c) τ'
      = if M.nextTok (τ.label M.start) c = some τ' then 1 else 0 := by
  rw [M.nextTok_eq_moveTok]
  simp only [unembedA, mulVec, dotProduct, DimA.sum_eq, outA, Matrix.of_apply]
  by_cases h0 : M.testVal (τ.label M.start) c = 0
  · simp [h0]
  · simp [h0]

/-! ## The specs and the main theorem -/

/-- The Route-A representation predicate: the memory is a single layer whose `1 × k` attention
state holds exactly the counters, and the cached output vector is `outA`. -/
def RepA (s : (lmA M).State) (τ : Tok k L) (c : Fin k → ℕ) : Prop :=
  (∃ m : LayerMem Unit (Fin k) Unit, s.1 = [m] ∧ ∀ r, (m ()).S () r = c r) ∧ s.2 = outA M τ c

/-- Feeding a legal token into a state whose memory holds `c` gives a state representing the
updated counters. -/
theorem feedA (s : (lmA M).State) (c : Fin k → ℕ) (τ : Tok k L)
    (hs : ∃ m : LayerMem Unit (Fin k) Unit, s.1 = [m] ∧ ∀ r, (m ()).S () r = c r)
    (hleg : τ.op.Legal c) : RepA M ((lmA M).feed s τ) τ (τ.op.apply c) := by
  obtain ⟨m, hsm, hm⟩ := hs
  obtain ⟨h1, h2⟩ := layerA_forward M m τ c hm hleg
  have hfeed : (lmA M).feed s τ
      = ([((layerA M).forward m (embedA M τ)).1], ((layerA M).forward m (embedA M τ)).2) := by
    simp [lmA, Transformer.toRecLM, Transformer.forward, compileA, hsm, stackForward]
  rw [hfeed]
  exact ⟨⟨_, rfl, h1⟩, h2⟩

/-- Route A satisfies the counter-layer interface. -/
theorem simulatesA : Simulates M (lmA M) (RepA M) where
  rep_bos := by
    have := feedA M (lmA M).init 0 .bos ⟨0, rfl, fun r => by simp⟩ trivial
    simpa [Tok.op, Op.apply] using this
  feed_spec := fun τ' hrep hleg _ => feedA M _ _ τ' hrep.1 hleg
  decide_spec := by
    intro s τ τ' c hrep hnext v hv
    have hl : ∀ w, (lmA M).logits s w = if M.nextTok (τ.label M.start) c = some w then 1 else 0 := by
      intro w
      show (unembedA M *ᵥ s.2) w = _
      rw [hrep.2, unembedA_outA]
    rw [hl, hl, hnext]
    simp [hv.symm]
  stop_spec := fun τ => Instr.isHalt_iff _
  out_spec := fun _ => rfl

/-- **D4 (main theorem, Route A), step form.** The decoding loop of `compileA M` respects the
step function of `M`: one machine step is one generated token. -/
theorem routeA_respects :
    StateTransition.Respects M.step (lmA M).step (SimRel M (lmA M) (RepA M)) :=
  (simulatesA M).respects

/-- **D4 (main theorem, Route A), run form.** Prompted with `bos aⁿ` and decoded greedily, the
transformer `compileA M` halts exactly when `M` halts on `n`, and the number of `emit` tokens it
generates equals the output of `M`. -/
theorem routeA_run (n : ℕ) : (lmA M).run .bos (List.replicate n .a) = M.run n :=
  (simulatesA M).run_eq n

end Compile

end LinAttnTC
