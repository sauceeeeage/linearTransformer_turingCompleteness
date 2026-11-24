import Mathlib.Computability.StateTransition
import Mathlib.Data.Part
import Mathlib.Data.PFun
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.NeZero

/-!
# Challenge, part 2: counter machines (source: `LinAttnTC/Machine/Counter.lean`)

Part of the comparator's challenge; see `Audit/Challenge.lean`, which imports this file.
Counter machines are needed only to *state* Minsky's theorem, the hypothesis of the conditional
theorems. The unconditional headline theorems do not mention counter machines.

**Why this is a separate file.** The comparator demands that every definition be identical,
term for term, to the project's. Elaboration fills in instance arguments, and the instances it
finds depend on what is imported. For example, the `Zero ℕ` hidden inside `[NeZero k]` comes out
as `AddMonoid.toAddZeroClass …` with the imports below, but as `MulZeroClass.toZero …` with
the larger imports of `Audit/Challenge.lean`. The two are equal by definition, but they are
different terms, and the comparator rejects them. So this copy is elaborated with exactly the
imports of the original, all of them Mathlib.

For the same reason the `deriving` clause is kept: `CounterMachine.step` reuses the `match`
helper that `deriving Repr` generates.
-/

namespace LinAttnTC

/-- Instructions of a `k`-counter machine with labels in `L`. -/
inductive Instr (k : ℕ) (L : Type) where
  /-- Increment counter `r`, then go to `next`. -/
  | inc (r : Fin k) (next : L)
  /-- If counter `r` is zero go to `ifZero`; otherwise decrement it and go to `ifPos`. -/
  | jzdec (r : Fin k) (ifZero ifPos : L)
  /-- Emit one unit of output, then go to `next`. -/
  | out (next : L)
  /-- Stop. -/
  | halt
  deriving DecidableEq, Repr

/-- A `k`-counter machine: a program (one instruction per label) and a start label. -/
structure CounterMachine (k : ℕ) (L : Type) where
  /-- The program: the instruction at each label. -/
  prog : L → Instr k L
  /-- The label where execution starts. -/
  start : L

/-- A configuration: current label, counter values, and the number of outputs so far. -/
@[ext]
structure Cfg (k : ℕ) (L : Type) where
  /-- The current instruction label. -/
  label : L
  /-- The counters. -/
  regs : Fin k → ℕ
  /-- The number of `out` instructions executed so far. -/
  outCount : ℕ

namespace CounterMachine

variable {k : ℕ} {L : Type}

/-- One step of the machine; `none` exactly when the current instruction is `halt`. -/
def step (M : CounterMachine k L) (c : Cfg k L) : Option (Cfg k L) :=
  match M.prog c.label with
  | .inc r ℓ' => some ⟨ℓ', Function.update c.regs r (c.regs r + 1), c.outCount⟩
  | .jzdec r z p =>
    if c.regs r = 0 then some ⟨z, c.regs, c.outCount⟩
    else some ⟨p, Function.update c.regs r (c.regs r - 1), c.outCount⟩
  | .out ℓ' => some ⟨ℓ', c.regs, c.outCount + 1⟩
  | .halt => none

/-- The initial configuration on input `n`: counter `0` holds `n`, everything else is `0`. -/
def init [NeZero k] (M : CounterMachine k L) (n : ℕ) : Cfg k L :=
  ⟨M.start, Pi.single 0 n, 0⟩

/-- Run the machine on input `n`. The result is the number of outputs when it halts, and is
undefined if it never halts. -/
def run [NeZero k] (M : CounterMachine k L) (n : ℕ) : Part ℕ :=
  (StateTransition.eval M.step (M.init n)).map Cfg.outCount

/-- The machine `M` computes the partial function `f`. -/
def Computes [NeZero k] (M : CounterMachine k L) (f : ℕ →. ℕ) : Prop :=
  ∀ n, M.run n = f n

end CounterMachine

end LinAttnTC
