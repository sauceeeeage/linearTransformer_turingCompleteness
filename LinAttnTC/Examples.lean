import LinAttnTC.Simulation.RouteA
import LinAttnTC.Results.AnBn

/-!
# `#eval` sanity checks

Computable constructions get executable tests (CLAUDE.md §2). Here we compile a toy counter
machine with Route A and compare the transformer's generated tokens with the machine's own run.
-/

namespace LinAttnTC.Examples

open LinAttnTC

/-- A 1-counter machine that outputs `2 * n`: for each unit of input, emit twice.

```
0: jzdec 0 → (zero: 3) (pos: 1)
1: out → 2
2: out → 0
3: halt
```
-/
def double : CounterMachine 1 (Fin 4) where
  start := 0
  prog := fun ℓ =>
    match ℓ with
    | 0 => .jzdec 0 3 1
    | 1 => .out 2
    | 2 => .out 0
    | 3 => .halt

/-- A 2-counter machine that moves counter 0 to counter 1 and then emits counter 1 once per unit:
it computes the identity, exercising `inc`, `jzdec` on two counters, and `out`.

```
0: jzdec 0 → (zero: 2) (pos: 1)
1: inc 1 → 0
2: jzdec 1 → (zero: 4) (pos: 3)
3: out → 2
4: halt
```
-/
def copy : CounterMachine 2 (Fin 5) where
  start := 0
  prog := fun ℓ =>
    match ℓ with
    | 0 => .jzdec 0 2 1
    | 1 => .inc 1 0
    | 2 => .jzdec 1 4 3
    | 3 => .out 2
    | 4 => .halt

/-- The machine's output on input `n`, with a step budget. -/
def machineOut {k : ℕ} [NeZero k] {L : Type} (M : CounterMachine k L) (fuel n : ℕ) : ℕ :=
  (M.runFuel fuel (M.init n)).outCount

/-- The machine's label trace on input `n`, with a step budget. -/
def machineLabels {k : ℕ} [NeZero k] {L : Type} (M : CounterMachine k L) (fuel n : ℕ) : List L :=
  M.labelTrace fuel (M.init n)

/-- The transformer's generated tokens on the prompt `bos aⁿ`, with a token budget.
We evaluate `lmAFast`, which is equal to `lmA` (`lmAFast_eq`). -/
def tfTrace {k : ℕ} [NeZero k] {L : Type} [FinEnum L] (M : CounterMachine k L) (fuel n : ℕ) :
    List (Tok k L) :=
  (lmAFast M).trace fuel .bos (List.replicate n .a)

/-- The transformer's output (number of `emit` tokens) on the prompt `bos aⁿ`. -/
def tfOut {k : ℕ} [NeZero k] {L : Type} [FinEnum L] (M : CounterMachine k L) (fuel n : ℕ) : ℕ :=
  (lmAFast M).runBounded fuel .bos (List.replicate n .a)

/-- The labels of the transformer's generated tokens. -/
def tfLabels {k : ℕ} [NeZero k] {L : Type} [FinEnum L] (M : CounterMachine k L) (fuel n : ℕ) :
    List L :=
  (tfTrace M fuel n).map (Tok.label M.start)

/-! ### `double`: the generated tokens, one per machine step -/

/-- info: [LinAttnTC.Tok.step 1 (LinAttnTC.Op.dec 0),
 LinAttnTC.Tok.step 2 (LinAttnTC.Op.emit),
 LinAttnTC.Tok.step 0 (LinAttnTC.Op.emit),
 LinAttnTC.Tok.step 1 (LinAttnTC.Op.dec 0),
 LinAttnTC.Tok.step 2 (LinAttnTC.Op.emit),
 LinAttnTC.Tok.step 0 (LinAttnTC.Op.emit),
 LinAttnTC.Tok.step 3 (LinAttnTC.Op.noop)] -/
#guard_msgs in
#eval tfTrace double 100 2

/-! ### Outputs agree: (machine output, transformer output) for n = 0, …, 5 -/

/-- info: [(0, 0), (2, 2), (4, 4), (6, 6), (8, 8), (10, 10)] -/
#guard_msgs in
#eval (List.range 6).map fun n => (machineOut double 100 n, tfOut double 100 n)

/-- info: [(0, 0), (1, 1), (2, 2), (3, 3), (4, 4), (5, 5)] -/
#guard_msgs in
#eval (List.range 6).map fun n => (machineOut copy 100 n, tfOut copy 100 n)

/-! ### Label traces agree step by step -/

/-- info: true -/
#guard_msgs in
#eval (List.range 6).all fun n => machineLabels double 100 n == tfLabels double 100 n

/-- info: true -/
#guard_msgs in
#eval (List.range 6).all fun n => machineLabels copy 100 n == tfLabels copy 100 n

/-! ### The one-pass recognizers (S7, D3)

We evaluate the tabulated models, which are equal to the real ones (`toRecLMFast_eq`). -/

/-- The S7 model's answer on `w`: its greedy next token after `bos :: w`. -/
def eqAnswer (w : List AB) : TokR :=
  (eqT.toRecLMFast (fun _ => true) (fun _ => false)).predict .bos (w.map encR)

/-- The D3 model's answer on `w`. -/
def anbnAnswer (w : List AB) : TokR :=
  (anbnT.toRecLMFast (fun _ => true) (fun _ => false)).predict .bos (w.map encR)

/-- Test strings: `ε, ab, ba, aabb, abab, aab, bbaa, aaabbb`. -/
def tests : List (List AB) :=
  [[], [.a, .b], [.b, .a], [.a, .a, .b, .b], [.a, .b, .a, .b], [.a, .a, .b],
    [.b, .b, .a, .a], [.a, .a, .a, .b, .b, .b]]

/-- info: [LinAttnTC.TokR.yes,
 LinAttnTC.TokR.yes,
 LinAttnTC.TokR.yes,
 LinAttnTC.TokR.yes,
 LinAttnTC.TokR.yes,
 LinAttnTC.TokR.no,
 LinAttnTC.TokR.yes,
 LinAttnTC.TokR.yes] -/
#guard_msgs in
#eval tests.map eqAnswer

/-- info: [LinAttnTC.TokR.yes,
 LinAttnTC.TokR.yes,
 LinAttnTC.TokR.no,
 LinAttnTC.TokR.yes,
 LinAttnTC.TokR.no,
 LinAttnTC.TokR.no,
 LinAttnTC.TokR.no,
 LinAttnTC.TokR.yes] -/
#guard_msgs in
#eval tests.map anbnAnswer

end LinAttnTC.Examples
