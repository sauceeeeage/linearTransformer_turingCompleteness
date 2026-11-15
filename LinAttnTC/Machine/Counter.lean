import Mathlib.Computability.StateTransition
import Mathlib.Data.Part
import Mathlib.Data.PFun
import Mathlib.Logic.Function.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.NeZero

/-!
# Counter machines

A `k`-counter machine over a label type `L` (Minsky 1967). Instructions:

* `inc r ℓ'`: increment counter `r`, go to `ℓ'`;
* `jzdec r z p`: if counter `r` is zero go to `z`; otherwise decrement it and go to `p`;
* `out ℓ'`: emit one unit of output, go to `ℓ'`;
* `halt`.

Input/output convention (CLAUDE.md §3): the input `n` starts in counter `0`, all other counters
start at `0`, and the result is the number of `out` instructions executed before halting.
A machine computes a partial function `ℕ →. ℕ`, matching `Nat.Partrec`.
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

/-- Fuel-bounded execution, for `#eval`: the configuration after at most `fuel` steps. -/
def runFuel (M : CounterMachine k L) : ℕ → Cfg k L → Cfg k L
  | 0, c => c
  | n + 1, c =>
    match M.step c with
    | none => c
    | some c' => M.runFuel n c'

/-- Fuel-bounded trace, for `#eval`: the labels visited in at most `fuel` steps. -/
def labelTrace (M : CounterMachine k L) : ℕ → Cfg k L → List L
  | 0, _ => []
  | n + 1, c =>
    match M.step c with
    | none => []
    | some c' => c'.label :: M.labelTrace n c'

end CounterMachine

end LinAttnTC
