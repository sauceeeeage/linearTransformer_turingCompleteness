import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.FinEnum
import Mathlib.Data.List.MinMax
import Mathlib.Computability.StateTransition

/-!
# Basic gadgets

Everything in this project is over `ℚ` (exact, finite rationals; CLAUDE.md §3).

* `relu`, `clamp01`: the only nonlinearities we use.
* `gate`, `tent`: small ReLU gadgets, with their specifications (result **S3**).
* `StrictWinner`, `argmax`: greedy decoding with a fixed tie-break, and the lemma that a strict
  winner is what `argmax` returns, so the tie-break never matters in our proofs.
-/

namespace LinAttnTC

/-! ## ReLU and clamp -/

/-- The rectified linear unit on `ℚ`. -/
def relu (x : ℚ) : ℚ := max x 0

/-- Clamp to `[0, 1]`. This is our rational stand-in for a sigmoid gate. -/
def clamp01 (x : ℚ) : ℚ := max 0 (min x 1)

theorem relu_of_nonneg {x : ℚ} (h : 0 ≤ x) : relu x = x := max_eq_left h

theorem relu_of_nonpos {x : ℚ} (h : x ≤ 0) : relu x = 0 := max_eq_right h

theorem relu_nonneg (x : ℚ) : 0 ≤ relu x := le_max_right _ _

@[simp] theorem relu_zero : relu 0 = 0 := relu_of_nonneg le_rfl

@[simp] theorem relu_one : relu 1 = 1 := relu_of_nonneg zero_le_one

theorem clamp01_of_mem {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp01 x = x := by
  simp [clamp01, min_eq_left h1, max_eq_right h0]

@[simp] theorem clamp01_zero : clamp01 0 = 0 := clamp01_of_mem le_rfl zero_le_one

@[simp] theorem clamp01_one : clamp01 1 = 1 := clamp01_of_mem zero_le_one le_rfl

theorem clamp01_nonneg (x : ℚ) : 0 ≤ clamp01 x := le_max_left _ _

theorem clamp01_le_one (x : ℚ) : clamp01 x ≤ 1 := max_le zero_le_one (min_le_right _ _)

/-! ## S3: gadgets -/

/-- **S3 (zero test).** For a natural number `c`, one ReLU decides whether `c = 0`. -/
theorem relu_zero_test (c : ℕ) : relu (1 - (c : ℚ)) = if c = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · have : (1 : ℚ) ≤ c := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    exact relu_of_nonpos (by linarith)

/-- Gating gadget (two ReLUs). For `I ∈ {0, 1}` and `|d| ≤ 2` it equals `I * d`. -/
def gate (d I : ℚ) : ℚ := relu (d - 2 * (1 - I)) - relu (-d - 2 * (1 - I))

/-- **S3 (gate).** `gate d I = I * d` when `I` is an indicator and `|d| ≤ 2`. -/
theorem gate_eq {d I : ℚ} (hI : I = 0 ∨ I = 1) (hd : |d| ≤ 2) : gate d I = I * d := by
  obtain ⟨h1, h2⟩ := abs_le.mp hd
  unfold gate
  rcases hI with rfl | rfl
  · rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith)]; ring
  · rcases le_total 0 d with h | h
    · rw [relu_of_nonneg (by linarith), relu_of_nonpos (by linarith)]; ring
    · rw [relu_of_nonpos (by linarith), relu_of_nonneg (by linarith)]; ring

/-- The "tent" gadget (three ReLUs): on integers it is the indicator of `0`. -/
def tent (d : ℚ) : ℚ := relu (d + 1) - 2 * relu d + relu (d - 1)

/-- **S3 (equality test).** On an integer `d`, `tent d` is `1` if `d = 0` and `0` otherwise. -/
theorem tent_int (d : ℤ) : tent (d : ℚ) = if d = 0 then 1 else 0 := by
  unfold tent
  split_ifs with h
  · subst h; simp [relu]
  · rcases lt_or_gt_of_ne h with h | h
    · have : (d : ℚ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith),
        relu_of_nonpos (by linarith)]
      ring
    · have : (1 : ℚ) ≤ d := by exact_mod_cast Int.add_one_le_of_lt h
      rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith),
        relu_of_nonneg (by linarith)]
      ring

/-! ## Strict winners and argmax -/

/-- `w` is the strict winner of the scores `f`: it beats every other candidate strictly. -/
def StrictWinner {V : Type} (f : V → ℚ) (w : V) : Prop := ∀ v, v ≠ w → f v < f w

theorem StrictWinner.unique {V : Type} {f : V → ℚ} {w w' : V}
    (h : StrictWinner f w) (h' : StrictWinner f w') : w = w' := by
  by_contra hne
  exact lt_asymm (h w' (Ne.symm hne)) (h' w hne)

/-- Greedy argmax over a finite vocabulary. Ties are broken in favour of the token that comes
first in the fixed enumeration `FinEnum.toList V`. The `default` is returned only if `V` is empty,
which never happens when a `default : V` exists; it just makes the function total. -/
def argmax {V : Type} [FinEnum V] (f : V → ℚ) (default : V) : V :=
  ((FinEnum.toList V).argmax f).getD default

/-- **S3 (argmax).** A strict winner is what `argmax` returns, whatever the tie-break. -/
theorem argmax_eq_of_strictWinner {V : Type} [FinEnum V] {f : V → ℚ} {w : V}
    (h : StrictWinner f w) (default : V) : argmax f default = w := by
  have key : (FinEnum.toList V).argmax f = some w := by
    rw [List.argmax_eq_some_iff]
    refine ⟨FinEnum.mem_toList w, fun a _ => ?_, fun a _ hle => ?_⟩
    · by_cases ha : a = w
      · rw [ha]
      · exact (h a ha).le
    · by_cases ha : a = w
      · rw [ha]
      · exact absurd (h a ha) (not_lt.mpr hle)
  simp [argmax, key]

end LinAttnTC
