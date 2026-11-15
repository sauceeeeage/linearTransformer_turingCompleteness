import LinAttnTC.Model.Transformer

/-!
# Warm-ups: S1–S4

* **S1** `parallel_eq_recurrent` (in `Model/LinearAttention.lean`): causal linear attention in
  parallel form equals the recurrent form.
* **S2** `deltaUpdate_onehot` (in `Model/DeltaNet.lean`): a one-hot delta write with `α = β = 1`
  overwrites one slot.
* **S3** `relu_zero_test`, `gate_eq`, `tent_int`, `argmax_eq_of_strictWinner`
  (in `Basic.lean`): the gadgets.
* **S4** (this file): without unbounded chain of thought, the model computes a *total* function
  whose output is bounded by the time budget. So unbounded time is necessary, both to compute a
  properly partial function and to compute an unbounded total one.
-/

namespace LinAttnTC

namespace RecLM

variable {V : Type} [FinEnum V] (M : RecLM V)

theorem length_trace_go_le (fuel : ℕ) (st : M.DecState) :
    (trace.go M fuel st).length ≤ fuel := by
  induction fuel generalizing st with
  | zero => simp [trace.go]
  | succ n ih =>
    rw [trace.go]
    cases M.step st with
    | none => simp
    | some st' => simpa using ih st'

/-- Decoding for at most `fuel` steps generates at most `fuel` tokens. -/
theorem length_trace_le (fuel : ℕ) (b : V) (rest : List V) :
    (M.trace fuel b rest).length ≤ fuel :=
  M.length_trace_go_le fuel _

/-- **S4 (output bound).** With a time budget of `fuel` generated tokens, the output is at most
`fuel`. -/
theorem runBounded_le (fuel : ℕ) (b : V) (rest : List V) : M.runBounded fuel b rest ≤ fuel :=
  (List.length_filter_le _ _).trans (M.length_trace_le fuel b rest)

/-- **S4 (totality).** A model decoded with any fixed time budget computes a total function.
So it cannot compute a function that is undefined somewhere, whatever the prompt encoding. -/
theorem S4_not_partial (fuel : ℕ) (b : V) (prompt : ℕ → List V) (f : ℕ →. ℕ)
    (hf : ∃ n, ¬ (f n).Dom) :
    ¬ ∀ n, f n = Part.some (M.runBounded fuel b (prompt n)) := by
  obtain ⟨n, hn⟩ := hf
  intro h
  exact hn (by rw [h n]; trivial)

/-- **S4 (unbounded output).** A model decoded with any fixed time budget cannot even compute the
identity function with unary output, whatever the prompt encoding. In particular one pass
(`fuel = 1`) is not enough. -/
theorem S4_not_identity (fuel : ℕ) (b : V) (prompt : ℕ → List V) :
    ¬ ∀ n, M.runBounded fuel b (prompt n) = n := by
  intro h
  have := M.runBounded_le fuel b (prompt (fuel + 1))
  rw [h] at this
  omega

end RecLM

end LinAttnTC
