import LinAttnTC.Results.Warmups
import LinAttnTC.Results.Contrast
import LinAttnTC.Results.AnBn
import LinAttnTC.Results.Universality
import LinAttnTC.Results.Halting

/-!
# Every headline statement in one place

This file restates the results ladder of CLAUDE.md §6. Each statement is proved by a one-line
reference to the file where the real proof lives, so this file is the place to audit *what* is
claimed; `#print axioms` at the bottom audits *how*.

D5 and D6 appear here in their conditional forms (Minsky's theorem is a hypothesis). The
unconditional forms `LinAttnTC.D5` and `LinAttnTC.D6` are in the sub-project, in
`Minsky/Unconditional.lean`, which also audits their axioms.

To read a statement you need these definitions (and nothing else):

* `Basic.lean`: `relu`, `gate`, `tent`, `StrictWinner`, `argmax`.
* `Model/RecLM.lean`: `RecLM`, the decoding loop `RecLM.step`, `RecLM.run`, `RecLM.runBounded`.
* `Model/LinearAttention.lean`, `Model/DeltaNet.lean`: `linUpdate`, `deltaUpdate`, the heads.
* `Model/Transformer.lean`: `Transformer`, `Transformer.toRecLM`, `IsVanilla`, `IsLinear`.
* `Machine/Counter.lean`: `CounterMachine`, `CounterMachine.step`, `CounterMachine.run`.
* `Simulation/Interface.lean`: the tokens `Tok`, the relation `SimRel`.
* `Simulation/RouteA.lean`: the compiler `compileA` and the representation `RepA`.
* `Simulation/Scoring.lean`, `RouteB.lean`, `RouteC.lean`: the compilers `compileB` (delta rule)
  and `compileC` (normalized), with `RepB`, `RepC`.
* `Results/Contrast.lean`: `RecLM.Recognizes`, `anbn`, `RamReachable`.
* `Results/AnBn.lean`: the models `eqT`, `anbnT` and the language `eqLang`.
* `Results/Universality.lean`: `CounterComputable`, `LinAttnComputable`, `DeltaComputable`,
  `NormAttnComputable`, `MinskyUniversality`.
-/

namespace LinAttnTC.Statements

open LinAttnTC Matrix

/-! ## Simple results -/

/-- **S1** (Katharopoulos et al. 2020). Causal linear attention: the parallel form
`Σᵢ (q · kᵢ) vᵢ` equals the recurrent form `(Σᵢ vᵢ kᵢᵀ) q`. -/
theorem S1 {K Vd : Type} [Fintype K] (kvs : List (Vec K × Vec Vd)) (q : Vec K) :
    (kvs.map fun kv => (q ⬝ᵥ kv.1) • kv.2).sum = linState kvs *ᵥ q :=
  parallel_eq_recurrent kvs q

/-- **S2** (the RAM trick). The delta rule with a one-hot key and `α = β = 1` sets one slot to
`v` and leaves every other slot unchanged. -/
theorem S2 {K Vd : Type} [Fintype K] [DecidableEq K] (S : Matrix Vd K ℚ) (r : K) (v : Vec Vd)
    (i : Vd) (j : K) :
    deltaUpdate 1 1 S (Pi.single r 1) v i j = if j = r then v i else S i j :=
  deltaUpdate_onehot S r v i j

/-- **S3a.** One ReLU tests a natural number for zero. -/
theorem S3a (c : ℕ) : relu (1 - (c : ℚ)) = if c = 0 then 1 else 0 :=
  relu_zero_test c

/-- **S3b.** The gating gadget: `gate d I = I * d` for an indicator `I` and `|d| ≤ 2`. -/
theorem S3b {d I : ℚ} (hI : I = 0 ∨ I = 1) (hd : |d| ≤ 2) : gate d I = I * d :=
  gate_eq hI hd

/-- **S3c.** A strict winner is what greedy argmax returns, whatever the tie-break. -/
theorem S3c {V : Type} [FinEnum V] {f : V → ℚ} {w : V} (h : StrictWinner f w) (default : V) :
    argmax f default = w :=
  argmax_eq_of_strictWinner h default

/-- **S4a.** With any fixed budget of generated tokens, a model computes a total function, so
it cannot compute a function that is undefined somewhere. -/
theorem S4a {V : Type} [FinEnum V] (M : RecLM V) (fuel : ℕ) (b : V) (prompt : ℕ → List V)
    (f : ℕ →. ℕ) (hf : ∃ n, ¬ (f n).Dom) :
    ¬ ∀ n, f n = Part.some (M.runBounded fuel b (prompt n)) :=
  M.S4_not_partial fuel b prompt f hf

/-- **S4b.** With any fixed budget of generated tokens, a model cannot even compute the identity
with unary output. Unbounded time is necessary. -/
theorem S4b {V : Type} [FinEnum V] (M : RecLM V) (fuel : ℕ) (b : V) (prompt : ℕ → List V) :
    ¬ ∀ n, M.runBounded fuel b (prompt n) = n :=
  M.S4_not_identity fuel b prompt

section OneLayer

variable {V D H K Vd Hid : Type} [Fintype D] [Fintype H] [Fintype K] [DecidableEq K]
  [Fintype Vd] [Fintype Hid]

/-- **S5.** One layer, NoPE, linear attention: the attention memory after a prompt depends only
on the token counts (it is invariant under permuting the prompt). -/
theorem S5 (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) {ℓ : Layer D H K Vd Hid}
    (hT : T.layers = [ℓ]) (hlin : T.IsLinear) {p₁ p₂ : List V} (hp : p₁.Perm p₂) :
    ((T.toRecLM stop isOut).read p₁).1 = ((T.toRecLM stop isOut).read p₂).1 :=
  oneLayer_mem_perm T stop isOut hT hlin hp

/-- **S6.** So no one-layer NoPE linear-attention transformer recognizes `aⁿbⁿ` in one pass:
`aabb` and `abab` have the same counts and the same last token. -/
theorem S6 [FinEnum V] (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool)
    {ℓ : Layer D H K Vd Hid} (hT : T.layers = [ℓ]) (hlin : T.IsLinear) (bos yes : V)
    (enc : AB → V) :
    ¬ (T.toRecLM stop isOut).Recognizes bos yes enc anbn :=
  oneLayer_not_recognizes_anbn T stop isOut hT hlin bos yes enc

end OneLayer

/-- **S7.** A one-layer NoPE vanilla linear-attention transformer recognizes
`{w : #a(w) = #b(w)}` in one pass. -/
theorem S7 : eqT.IsVanilla ∧ eqT.layers.length = 1 ∧
    (eqT.toRecLM (fun _ => true) (fun _ => false)).Recognizes .bos .yes encR eqLang :=
  ⟨eqT_isVanilla, rfl, eqT_recognizes⟩

/-- **S7, continued.** That language is not regular. So, by D2, the S7 model has infinitely many
reachable states: it really uses unbounded precision. -/
theorem S7_not_regular : ¬ eqLang.IsRegular :=
  eqLang_not_regular

/-! ## Deeper results -/

/-- **D1.** A delta-rule RAM (`α = β = 1`, one-hot keys, values from a finite set) has finitely
many reachable states. -/
theorem D1 {K Vd : Type} [Fintype K] [DecidableEq K] (vals : Set (Vec Vd)) (hvals : vals.Finite) :
    {S : Matrix Vd K ℚ | RamReachable vals S}.Finite :=
  ramReachable_finite vals hvals

/-- **D2.** If a model's reachable states form a finite set, then for any acceptance criterion
on states, the accepted token strings form a regular language. -/
theorem D2 {V : Type} (M : RecLM V) (s₀ : M.State)
    (hfin : {s : M.State | ∃ w : List V, M.feedAll s₀ w = s}.Finite) (acc : M.State → Prop) :
    Language.IsRegular {w : List V | acc (M.feedAll s₀ w)} :=
  regular_of_finite_reachable M s₀ hfin acc

/-- **D3.** A two-layer NoPE vanilla linear-attention transformer recognizes `aⁿbⁿ` in one pass.
(Contrast with S6.) -/
theorem D3 : anbnT.IsVanilla ∧ anbnT.layers.length = 2 ∧
    (anbnT.toRecLM (fun _ => true) (fun _ => false)).Recognizes .bos .yes encR anbn :=
  ⟨anbnT_isVanilla, rfl, anbnT_recognizes⟩

section Main

variable {k : ℕ} [NeZero k] {L : Type} [FinEnum L]

/-- **D4 (main theorem, Route A), step form.** For every counter machine `M`, the one-layer
vanilla linear-attention transformer `compileA M` simulates `M`, one generated token per machine
step. -/
theorem D4_step (M : CounterMachine k L) :
    StateTransition.Respects M.step (lmA M).step (SimRel M (lmA M) (RepA M)) :=
  routeA_respects M

/-- **D4 (main theorem, Route A), run form.** Prompted with `bos aⁿ` and decoded greedily,
`compileA M` halts exactly when `M` halts on input `n`, and then the number of `emit` tokens it
generated equals the output of `M`. -/
theorem D4_run (M : CounterMachine k L) (n : ℕ) :
    ((compileA M).toRecLM (M.stopTok) outTok).run .bos (List.replicate n .a) = M.run n :=
  routeA_run M n

/-- `compileA M` really is a one-layer vanilla linear-attention transformer. -/
theorem D4_shape (M : CounterMachine k L) :
    (compileA M).IsVanilla ∧ (compileA M).layers.length = 1 :=
  ⟨compileA_isVanilla M, rfl⟩

/-- **D7 (Route B: the delta rule), run form.** For every counter machine `M`, the one-layer,
two-head delta-rule transformer `compileB M` (decay gate `α = 1`, write strength `β ∈ {0, ½}`)
halts on the prompt `bos aⁿ` exactly when `M` halts on `n`, with the same output. -/
theorem D7_run (M : CounterMachine k L) (n : ℕ) :
    ((compileB M).toRecLM M.stopTok outTok).run .bos (List.replicate n .a) = M.run n :=
  routeB_run M n

/-- **D7, step form.** One machine step is one generated token. -/
theorem D7_step (M : CounterMachine k L) :
    StateTransition.Respects M.step (lmB M).step (SimRel M (lmB M) (RepB M)) :=
  routeB_respects M

/-- `compileB M` really is a one-layer transformer all of whose heads are delta-rule heads. -/
theorem D7_shape (M : CounterMachine k L) :
    (compileB M).IsDelta ∧ (compileB M).layers.length = 1 :=
  ⟨compileB_isDelta M, rfl⟩

/-- **D8 (Route C: normalized linear attention), run form.** For every counter machine `M`, the
one-layer, one-head *normalized* linear-attention transformer `compileC M` halts on the prompt
`bos aⁿ` exactly when `M` halts on `n`, with the same output. -/
theorem D8_run (M : CounterMachine k L) (n : ℕ) :
    ((compileC M).toRecLM M.stopTok outTok).run .bos (List.replicate n .a) = M.run n :=
  routeC_run M n

/-- **D8, step form.** One machine step is one generated token. -/
theorem D8_step (M : CounterMachine k L) :
    StateTransition.Respects M.step (lmC M).step (SimRel M (lmC M) (RepC M)) :=
  routeC_respects M

/-- `compileC M` really is a one-layer transformer all of whose heads are normalized linear
attention. -/
theorem D8_shape (M : CounterMachine k L) :
    (compileC M).IsNormalized ∧ (compileC M).layers.length = 1 :=
  ⟨compileC_isNormalized M, rfl⟩

end Main

/-- **D5 (headline), conditional on Minsky's theorem.** If every partial recursive function is
computed by some counter machine, then every partial recursive function is computed by some
one-layer vanilla linear-attention transformer with chain-of-thought decoding, on unary input
and output. -/
theorem D5_conditional (hMinsky : MinskyUniversality) (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    LinAttnComputable f :=
  LinAttnTC.D5_conditional hMinsky f hf

/-- **D5 for the delta rule, conditional on Minsky's theorem.** -/
theorem D5_conditional_delta (hMinsky : MinskyUniversality) (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    DeltaComputable f :=
  LinAttnTC.D5_conditional_delta hMinsky f hf

/-- **D5 for normalized linear attention, conditional on Minsky's theorem.** -/
theorem D5_conditional_normalized (hMinsky : MinskyUniversality) (f : ℕ →. ℕ)
    (hf : Nat.Partrec f) : NormAttnComputable f :=
  LinAttnTC.D5_conditional_normalized hMinsky f hf

/-- **D6, conditional on Minsky's theorem.** There is a fixed one-layer vanilla linear-attention
transformer for which "does greedy decoding from `bos aⁿ` halt?" is not a computable predicate
of `n`. -/
theorem D6_conditional (hMinsky : MinskyUniversality) :
    ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
      (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
      (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
      T.IsVanilla ∧ T.layers.length = 1 ∧
        ¬ ComputablePred fun n : ℕ =>
          ((T.toRecLM stop isOut).run bos (List.replicate n a)).Dom :=
  LinAttnTC.D6_conditional hMinsky

end LinAttnTC.Statements

/-! ## Axiom audit

Each line must report only `propext`, `Classical.choice` and `Quot.sound` (CLAUDE.md §2). -/

section Audit

open LinAttnTC.Statements

/-- info: 'LinAttnTC.Statements.S1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S1

/-- info: 'LinAttnTC.Statements.S2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S2

/-- info: 'LinAttnTC.Statements.S3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S3a

/-- info: 'LinAttnTC.Statements.S3b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S3b

/-- info: 'LinAttnTC.Statements.S3c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S3c

/-- info: 'LinAttnTC.Statements.S4a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S4a

/-- info: 'LinAttnTC.Statements.S4b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S4b

/-- info: 'LinAttnTC.Statements.S5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S5

/-- info: 'LinAttnTC.Statements.S6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S6

/-- info: 'LinAttnTC.Statements.S7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S7

/-- info: 'LinAttnTC.Statements.S7_not_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms S7_not_regular

/-- info: 'LinAttnTC.Statements.D1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D1

/-- info: 'LinAttnTC.Statements.D2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D2

/-- info: 'LinAttnTC.Statements.D3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D3

/-- info: 'LinAttnTC.Statements.D4_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D4_step

/-- info: 'LinAttnTC.Statements.D4_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D4_run

/-- info: 'LinAttnTC.Statements.D4_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D4_shape

/-- info: 'LinAttnTC.Statements.D5_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D5_conditional

/-- info: 'LinAttnTC.Statements.D7_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D7_run

/-- info: 'LinAttnTC.Statements.D7_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D7_step

/-- info: 'LinAttnTC.Statements.D7_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D7_shape

/-- info: 'LinAttnTC.Statements.D8_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D8_run

/-- info: 'LinAttnTC.Statements.D8_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D8_step

/-- info: 'LinAttnTC.Statements.D8_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D8_shape

/-- info: 'LinAttnTC.Statements.D5_conditional_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D5_conditional_delta

/-- info: 'LinAttnTC.Statements.D5_conditional_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D5_conditional_normalized

/-- info: 'LinAttnTC.Statements.D6_conditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms D6_conditional

end Audit
