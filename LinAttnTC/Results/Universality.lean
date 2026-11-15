import LinAttnTC.Simulation.RouteA
import LinAttnTC.Simulation.RouteB
import LinAttnTC.Simulation.RouteC
import Mathlib.Computability.Partrec

/-!
# Universality: D5

**D5 (headline).** Every partial recursive function `f : ℕ →. ℕ` (`Nat.Partrec f`) is computed by
some one-layer vanilla linear-attention transformer, with exact rational arithmetic and greedy
chain-of-thought decoding, on unary input and output.

D5 is D4 plus *Minsky's theorem*: counter machines compute every partial recursive function.
This file proves:

* `linAttnComputable_of_counterComputable`: counter-machine computable ⟹ transformer computable
  (this is D4, repackaged; unconditional);
* `D5_conditional`: D5, with Minsky's theorem as the explicit hypothesis `MinskyUniversality`.

Discharging `MinskyUniversality` is the second half of Phase 5 (CLAUDE.md §7).
-/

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

/-- **D4, repackaged.** Anything a counter machine computes, a one-layer vanilla
linear-attention transformer computes. -/
theorem linAttnComputable_of_counterComputable {f : ℕ →. ℕ} (h : CounterComputable f) :
    LinAttnComputable f := by
  obtain ⟨k, _, L, _, M, hM⟩ := h
  exact ⟨Tok k L, DimA k L, Unit, Fin k, Unit, L, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, compileA M, M.stopTok, outTok,
    .bos, .a, compileA_isVanilla M, rfl, fun n => (routeA_run M n).trans (hM n)⟩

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

/-- **D7, repackaged.** Anything a counter machine computes, a one-layer delta-rule transformer
computes. -/
theorem deltaComputable_of_counterComputable {f : ℕ →. ℕ} (h : CounterComputable f) :
    DeltaComputable f := by
  obtain ⟨k, _, L, _, M, hM⟩ := h
  exact ⟨Tok k L, DimB k L, Bool, Fin k, Unit, L ⊕ L, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, compileB M, M.stopTok, outTok,
    .bos, .a, compileB_isDelta M, rfl, fun n => (routeB_run M n).trans (hM n)⟩

/-- **D8, repackaged.** Anything a counter machine computes, a one-layer normalized
linear-attention transformer computes. -/
theorem normAttnComputable_of_counterComputable {f : ℕ →. ℕ} (h : CounterComputable f) :
    NormAttnComputable f := by
  obtain ⟨k, _, L, _, M, hM⟩ := h
  exact ⟨Tok k L, DimC k L, Unit, Unit, VdC k, L ⊕ L, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, compileC M, M.stopTok, outTok,
    .bos, .a, compileC_isNormalized M, rfl, fun n => (routeC_run M n).trans (hM n)⟩

/-- **Minsky's theorem**, as a proposition: every partial recursive function is computed by some
counter machine. -/
def MinskyUniversality : Prop :=
  ∀ f : ℕ →. ℕ, Nat.Partrec f → CounterComputable f

/-- **D5, conditional on Minsky's theorem.** If counter machines compute every partial recursive
function, then so do one-layer vanilla linear-attention transformers with chain of thought. -/
theorem D5_conditional (hMinsky : MinskyUniversality) (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    LinAttnComputable f :=
  linAttnComputable_of_counterComputable (hMinsky f hf)

/-- **The delta rule is Turing complete, conditional on Minsky's theorem.** -/
theorem D5_conditional_delta (hMinsky : MinskyUniversality) (f : ℕ →. ℕ) (hf : Nat.Partrec f) :
    DeltaComputable f :=
  deltaComputable_of_counterComputable (hMinsky f hf)

/-- **Normalized linear attention is Turing complete, conditional on Minsky's theorem.** -/
theorem D5_conditional_normalized (hMinsky : MinskyUniversality) (f : ℕ →. ℕ)
    (hf : Nat.Partrec f) : NormAttnComputable f :=
  normAttnComputable_of_counterComputable (hMinsky f hf)

end LinAttnTC
