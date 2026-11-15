import LinAttnTC.Basic

/-!
# Linear attention (vanilla, and Katharopoulos-style normalized)

A causal linear-attention head with feature map `φ = id` keeps a running sum
`S = Σᵢ vᵢ kᵢᵀ` (a `Vd × K` matrix) and answers a query `q` with `S q`.
The normalized variant also keeps `z = Σᵢ kᵢ` and answers with `S q / (z · q)`.

Result **S1** (`parallel_eq_recurrent`) says this recurrent form computes exactly the usual
"parallel" causal attention `Σ_{i ≤ t} (q · kᵢ) vᵢ`.
-/

namespace LinAttnTC

open Matrix

/-- Vectors over `ℚ` indexed by a (finite) type `ι`. -/
abbrev Vec (ι : Type) := ι → ℚ

variable {D K Vd : Type}

/-- The vanilla linear-attention write: `S ↦ S + v kᵀ`. -/
def linUpdate (S : Matrix Vd K ℚ) (k : Vec K) (v : Vec Vd) : Matrix Vd K ℚ :=
  S + vecMulVec v k

@[simp] theorem linUpdate_apply (S : Matrix Vd K ℚ) (k : Vec K) (v : Vec Vd) (i : Vd) (j : K) :
    linUpdate S k v i j = S i j + v i * k j := rfl

/-- The memory of one attention head: the matrix `S`, and the running key sum `z`
(maintained by linear heads; only *read* by normalized ones). -/
@[ext]
structure HeadMem (K Vd : Type) where
  /-- The attention state `S = Σ v kᵀ` (or its delta-rule analogue). -/
  S : Matrix Vd K ℚ
  /-- The running sum of keys `z = Σ k`. -/
  z : Vec K

instance : Zero (HeadMem K Vd) := ⟨⟨0, 0⟩⟩

@[simp] theorem HeadMem.zero_S : (0 : HeadMem K Vd).S = 0 := rfl

@[simp] theorem HeadMem.zero_z : (0 : HeadMem K Vd).z = 0 := rfl

/-- The weights of a linear-attention head reading from and writing to a residual stream of
dimension `D`, with key dimension `K` and value dimension `Vd`. -/
structure LinHead (D K Vd : Type) where
  /-- Query projection. -/
  WQ : Matrix K D ℚ
  /-- Key projection. -/
  WK : Matrix K D ℚ
  /-- Value projection. -/
  WV : Matrix Vd D ℚ
  /-- Output projection, back into the residual stream. -/
  WO : Matrix D Vd ℚ
  /-- `false`: vanilla, unnormalized. `true`: divide the readout by `z · q`. -/
  normalized : Bool

namespace LinHead

variable [Fintype D] [Fintype K] [Fintype Vd]

/-- Write the current position (residual vector `x`) into the memory. -/
def write (h : LinHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : HeadMem K Vd :=
  ⟨linUpdate m.S (h.WK *ᵥ x) (h.WV *ᵥ x), m.z + h.WK *ᵥ x⟩

/-- The raw readout for the residual vector `x`, before the output projection.
Recall that Lean defines `a⁻¹ = 0` for `a = 0`, so constructions using normalized heads must
make sure the normalizer `z · q` is positive (CLAUDE.md §8). -/
def readout (h : LinHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : Vec Vd :=
  let q := h.WQ *ᵥ x
  if h.normalized then (m.z ⬝ᵥ q)⁻¹ • (m.S *ᵥ q) else m.S *ᵥ q

/-- What the head adds to the residual stream. -/
def read (h : LinHead D K Vd) (m : HeadMem K Vd) (x : Vec D) : Vec D :=
  h.WO *ᵥ h.readout m x

end LinHead

/-! ## S1: the parallel form equals the recurrent form -/

section S1

variable [Fintype K]

/-- The recurrent attention state after writing a list of `(key, value)` pairs. -/
def linState (kvs : List (Vec K × Vec Vd)) : Matrix Vd K ℚ :=
  kvs.foldl (fun S kv => linUpdate S kv.1 kv.2) 0

theorem foldl_linUpdate_mulVec (kvs : List (Vec K × Vec Vd)) (S : Matrix Vd K ℚ) (q : Vec K) :
    (kvs.foldl (fun S kv => linUpdate S kv.1 kv.2) S) *ᵥ q
      = S *ᵥ q + (kvs.map fun kv => (q ⬝ᵥ kv.1) • kv.2).sum := by
  induction kvs generalizing S with
  | nil => simp
  | cons kv kvs ih =>
    rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ← add_assoc]
    congr 1
    ext i
    simp only [linUpdate, Pi.add_apply, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
      Matrix.add_apply, vecMulVec_apply, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- **S1 (Katharopoulos et al. 2020).** Causal linear attention in parallel form,
`Σᵢ (q · kᵢ) vᵢ`, equals the recurrent form `(Σᵢ vᵢ kᵢᵀ) q`. -/
theorem parallel_eq_recurrent (kvs : List (Vec K × Vec Vd)) (q : Vec K) :
    (kvs.map fun kv => (q ⬝ᵥ kv.1) • kv.2).sum = linState kvs *ᵥ q := by
  rw [linState, foldl_linUpdate_mulVec]
  simp

end S1

end LinAttnTC
