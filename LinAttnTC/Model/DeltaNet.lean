import LinAttnTC.Model.LinearAttention

/-!
# The delta rule (Gated DeltaNet)

The delta-rule write is `S ↦ α • S (I − β k kᵀ) + β • v kᵀ`
(Schlag et al. 2021; Yang et al. 2025). The gates `α, β ∈ [0, 1]` are functions of the input;
we model each as `clamp01` of an affine map, a rational stand-in for the sigmoid (CLAUDE.md §4.5).

Result **S2** (`deltaUpdate_onehot`): with a one-hot key and `α = β = 1`, a write *overwrites*
one slot and leaves every other slot alone. This is the RAM trick behind Qwenputer.
-/

namespace LinAttnTC

open Matrix

variable {D K Vd : Type}

/-- The delta-rule write: `S ↦ α • S (I − β k kᵀ) + β • v kᵀ`. -/
def deltaUpdate [Fintype K] [DecidableEq K] (α β : ℚ) (S : Matrix Vd K ℚ) (k : Vec K)
    (v : Vec Vd) : Matrix Vd K ℚ :=
  α • (S * (1 - β • vecMulVec k k)) + β • vecMulVec v k

/-- A scalar gate: `clamp01` of an affine function of the residual vector. -/
structure Gate (D : Type) where
  /-- Weight vector. -/
  w : Vec D
  /-- Bias. -/
  b : ℚ

/-- The value of a gate on the residual vector `x`; always in `[0, 1]`. -/
def Gate.eval [Fintype D] (g : Gate D) (x : Vec D) : ℚ := clamp01 (g.w ⬝ᵥ x + g.b)

/-- The constant gate with value `clamp01 c`. -/
def Gate.const (c : ℚ) : Gate D := ⟨0, c⟩

@[simp] theorem Gate.eval_const [Fintype D] (c : ℚ) (x : Vec D) :
    (Gate.const c : Gate D).eval x = clamp01 c := by
  simp [Gate.eval, Gate.const]

/-- The weights of a delta-rule head. -/
structure DeltaHead (D K Vd : Type) where
  /-- Query projection. -/
  WQ : Matrix K D ℚ
  /-- Key projection. -/
  WK : Matrix K D ℚ
  /-- Value projection. -/
  WV : Matrix Vd D ℚ
  /-- Output projection, back into the residual stream. -/
  WO : Matrix D Vd ℚ
  /-- The decay gate `α` (Gated DeltaNet; `α = 1` is the plain delta rule). -/
  α : Gate D
  /-- The write-strength gate `β`. -/
  β : Gate D

namespace DeltaHead

variable [Fintype D] [Fintype K] [DecidableEq K] [Fintype Vd]

/-- Write the current position into the memory with the delta rule. (`z` is not used.) -/
def write (h : DeltaHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : HeadMem K Vd :=
  ⟨deltaUpdate (h.α.eval x) (h.β.eval x) m.S (h.WK *ᵥ x) (h.WV *ᵥ x), m.z⟩

/-- The raw readout `S q`. -/
def readout (h : DeltaHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : Vec Vd :=
  m.S *ᵥ (h.WQ *ᵥ x)

/-- What the head adds to the residual stream. -/
def read (h : DeltaHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : Vec D :=
  h.WO *ᵥ h.readout m x

end DeltaHead

/-! ## S2: a one-hot delta write overwrites one slot -/

section S2

variable [Fintype K] [DecidableEq K]

/-- Entrywise form of the delta rule for a one-hot key `e_r`:
slot `r` becomes `α (1 − β) S_r + β v`; every other slot is scaled by `α`. -/
theorem deltaUpdate_single (α β : ℚ) (S : Matrix Vd K ℚ) (r : K) (v : Vec Vd) (i : Vd) (j : K) :
    deltaUpdate α β S (Pi.single r 1) v i j
      = if j = r then α * (1 - β) * S i j + β * v i else α * S i j := by
  simp only [deltaUpdate, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Matrix.sub_apply, vecMulVec_apply, Matrix.one_apply, Pi.single_apply]
  by_cases hj : j = r
  · subst hj
    rw [Finset.sum_eq_single j]
    · simp; ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_single j]
    · simp [hj]
    · intro b _ hb; simp [hb, hj]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **S2 (the RAM trick).** With a one-hot key `e_r` and `α = β = 1`, the delta rule sets slot `r`
to `v` and leaves all other slots unchanged. -/
theorem deltaUpdate_onehot (S : Matrix Vd K ℚ) (r : K) (v : Vec Vd) (i : Vd) (j : K) :
    deltaUpdate 1 1 S (Pi.single r 1) v i j = if j = r then v i else S i j := by
  rw [deltaUpdate_single]; simp

end S2

end LinAttnTC
