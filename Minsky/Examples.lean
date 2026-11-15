import Minsky.Universality

/-!
# `#eval` sanity checks for the compiler

We build a few functions from the same combinators the compilation theorem uses
(`zeroProg`, `succProg`, `getProg`, `compProg`, `precProg`, `rfindProg`), flatten them to counter
machines with `machine`, and run the machines.
-/

namespace Minsky.Examples

open Minsky LinAttnTC

/-- `pred x = x - 1`, by primitive recursion: `pred 0 = 0`, `pred (y + 1) = y`. -/
def predC : (Fin 1 → ℕ) → ℕ → ℕ → Prog := precProg zeroProg (getProg 0)

/-- `monus (i, n) = n - i`, by primitive recursion on `i`: `n - 0 = n`, `n - (y + 1) = pred (n - y)`. -/
def monusC : (Fin 2 → ℕ) → ℕ → ℕ → Prog :=
  precProg (getProg 0) (compProg predC fun _ : Fin 1 => getProg 1)

/-- `add (x, y) = x + y`, by primitive recursion on `x`. -/
def addC : (Fin 2 → ℕ) → ℕ → ℕ → Prog :=
  precProg (getProg 0) (compProg succProg fun _ : Fin 1 => getProg 1)

/-- `double n = n + n`, by composition. -/
def doubleC : (Fin 1 → ℕ) → ℕ → ℕ → Prog := compProg addC fun _ : Fin 2 => getProg 0

/-- `ident n = μ i. (n - i = 0)`: the identity, computed by unbounded search. -/
def identC : (Fin 1 → ℕ) → ℕ → ℕ → Prog := rfindProg monusC

/-- `μ i. (n = 0)`: defined (with value `0`) only at `n = 0`. A properly partial function. -/
def zeroOnlyC : (Fin 1 → ℕ) → ℕ → ℕ → Prog := rfindProg (getProg 1)

/-- The top-level program: input in register `0`, output in register `1`, scratch from `2`. -/
def top (c : (Fin 1 → ℕ) → ℕ → ℕ → Prog) : Prog := c (fun _ => 0) 1 2

/-- Run the flattened machine for at most `fuel` steps on input `n`.
Returns `(halted?, number of out steps)`. -/
def runMachine (p : Prog) (fuel n : ℕ) : Bool × ℕ :=
  let M := machine (p.bound + 2) p
  let c := M.runFuel fuel (M.init n)
  ((M.step c).isNone, c.outCount)

/-! ### Sizes of the compiled machines: (registers, structured-program points) -/

/-- The number of program points of a program. -/
def size : Prog → ℕ
  | .skip => 0
  | .inc _ => 1
  | .seq p q => size p + size q
  | .loop _ p => 1 + size p

/-- info: [(11, 40), (13, 79)] -/
#guard_msgs in
#eval [top doubleC, top identC].map fun p => (p.bound + 2, size p)

/-! ### `double`: halts with output `2n` -/

/-- info: [(true, 0), (true, 2), (true, 4), (true, 6)] -/
#guard_msgs in
#eval (List.range 4).map (runMachine (top doubleC) 2000)

/-! ### `ident`, computed by unbounded search: halts with output `n` -/

/-- info: [(true, 0), (true, 1), (true, 2), (true, 3)] -/
#guard_msgs in
#eval (List.range 4).map (runMachine (top identC) 5000)

/-! ### A partial function: halts at `0`, runs forever at `n > 0` -/

/-- info: [(true, 0), (false, 0), (false, 0)] -/
#guard_msgs in
#eval (List.range 3).map (runMachine (top zeroOnlyC) 3000)

end Minsky.Examples
