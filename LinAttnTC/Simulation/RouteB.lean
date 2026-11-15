import LinAttnTC.Simulation.Scoring

/-!
# Route B: the delta rule simulates counter machines (D7)

One layer, two *delta-rule* heads ("up" and "down"), with decay gate `α = 1`
(Gated DeltaNet with `α = 1`, i.e. the plain delta rule of Schlag et al. 2021).

A delta-rule write cannot add: with a one-hot key it *moves a slot towards the value*,
`s ← (1 − β) s + β v`. So a slot cannot hold a counter. Instead:

* Each head writes the value `1` at strength `β = ½` (and `β = 0` when it does not write). A write
  to slot `r` gives `s_r ← (s_r + 1) / 2`, so after `n` writes `s_r = 1 − 2⁻ⁿ`.
* The **up** head writes slot `r` on `inc r` (and slot `0` on the input symbol `a`); the **down**
  head writes slot `r` on `dec r`. So `up_r = 1 − 2^(−a_r)` and `down_r = 1 − 2^(−b_r)`, where
  `a_r`, `b_r` count the increments and decrements, and the counter is `c_r = a_r − b_r`.
* The query selects the tested counter in both heads.
* **Decision value:** `d = (3/2)·up_r − down_r − 1/2 = 2^(−b_r) − (3/2)·2^(−a_r)`.
  If `c_r = 0` then `d = −½·2^(−a_r) < 0`; if `c_r > 0` then `d ≥ ¼·2^(−b_r) > 0`
  (`decB_bounds`). The shared scoring layer (`Scoring.lean`) does the rest.

The gap that decides "zero or not" is exponentially small in the number of steps: Route B needs
about `t` bits of precision, against `log t` for Routes A and C. This is exactly where "argmax
ignores scale" is needed.
-/

namespace LinAttnTC

open Matrix

variable {k : ℕ} {L : Type}

/-! ## Route-specific residual coordinates -/

/-- The route-specific residual coordinates of Route B. -/
inductive ExtB (k : ℕ) where
  /-- Constant `1` (the value both heads write). -/
  | one
  /-- Key of the up head: `1` at `r` for `inc r`. -/
  | incReg (r : Fin k)
  /-- Key of the down head: `1` at `r` for `dec r`. -/
  | decReg (r : Fin k)
  /-- Readout of the up head. -/
  | rdUp
  /-- Readout of the down head. -/
  | rdDn
  deriving DecidableEq, Repr

namespace ExtB

/-- `ExtB k` as a sum type. -/
def equivSum (k : ℕ) : ExtB k ≃ Unit ⊕ Fin k ⊕ Fin k ⊕ Unit ⊕ Unit where
  toFun
    | one => .inl ()
    | incReg r => .inr (.inl r)
    | decReg r => .inr (.inr (.inl r))
    | rdUp => .inr (.inr (.inr (.inl ())))
    | rdDn => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl _ => one
    | .inr (.inl r) => incReg r
    | .inr (.inr (.inl r)) => decReg r
    | .inr (.inr (.inr (.inl _))) => rdUp
    | .inr (.inr (.inr (.inr _))) => rdDn
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl

instance : Fintype (ExtB k) := Fintype.ofEquiv _ (equivSum k).symm

instance : FinEnum (ExtB k) := ⟨_, (equivSum k).trans FinEnum.equiv⟩

theorem sum_eq (f : ExtB k → ℚ) :
    ∑ x, f x = f one + ∑ r, f (incReg r) + ∑ r, f (decReg r) + f rdUp + f rdDn := by
  rw [← (equivSum k).symm.sum_comp f]
  simp only [Fintype.sum_sum_type, equivSum, Equiv.coe_fn_symm_mk, Finset.univ_unique,
    Finset.sum_singleton]
  ring

end ExtB

/-- The residual stream of Route B. -/
abbrev DimB (k : ℕ) (L : Type) := DimG L (ExtB k)

instance : FinEnum Bool := FinEnum.ofNodupList [true, false] (by decide) (by decide)

/-! ## Ops as increments and decrements -/

namespace Op

/-- Key of the up head: one-hot at `r` for `inc r`, zero otherwise. -/
def incKey : Op k → Fin k → ℚ
  | inc r, r' => if r = r' then 1 else 0
  | _, _ => 0

/-- Key of the down head: one-hot at `r` for `dec r`, zero otherwise. -/
def decKey : Op k → Fin k → ℚ
  | dec r, r' => if r = r' then 1 else 0
  | _, _ => 0

/-- How many increments of counter `r` this op performs (`0` or `1`). -/
def incCount : Op k → Fin k → ℕ
  | inc r, r' => if r = r' then 1 else 0
  | _, _ => 0

/-- How many decrements of counter `r` this op performs (`0` or `1`). -/
def decCount : Op k → Fin k → ℕ
  | dec r, r' => if r = r' then 1 else 0
  | _, _ => 0

/-- Bookkeeping: counter = increments − decrements is preserved by a legal op. -/
theorem counts (op : Op k) {a b c : Fin k → ℕ} (hab : ∀ r, a r = c r + b r) (h : op.Legal c)
    (r : Fin k) : a r + op.incCount r = op.apply c r + (b r + op.decCount r) := by
  have := hab r
  cases op with
  | noop => simp [apply, incCount, decCount, this]
  | emit => simp [apply, incCount, decCount, this]
  | inc r' =>
    by_cases hr : r' = r
    · subst hr; simp [apply, incCount, decCount]; omega
    · simp [apply, incCount, decCount, hr, Function.update_of_ne (Ne.symm hr), this]
  | dec r' =>
    by_cases hr : r' = r
    · subst hr
      have h' : 0 < c r' := h
      simp [apply, incCount, decCount]; omega
    · simp [apply, incCount, decCount, hr, Function.update_of_ne (Ne.symm hr), this]

end Op

/-! ## Delta-rule arithmetic -/

theorem deltaUpdate_zero_beta {K Vd : Type} [Fintype K] [DecidableEq K] (α : ℚ)
    (S : Matrix Vd K ℚ) (key : Vec K) (v : Vec Vd) : deltaUpdate α 0 S key v = α • S := by
  simp [deltaUpdate]

/-- The decision value of Route B, as a function of the numbers of increments `a` and
decrements `b` of the tested counter. -/
def decB (a b : ℕ) : ℚ := 3 / 2 * (1 - (1 / 2 : ℚ) ^ a) - (1 - (1 / 2 : ℚ) ^ b) - 1 / 2

/-- **The Route-B decision value has the right sign**, with `c = a − b` the counter:
it is negative iff `c = 0`. Its size can be exponentially small, which is fine. -/
theorem decB_bounds (a b c : ℕ) (h : a = c + b) :
    |decB a b| ≤ 2 ∧ (c = 0 → decB a b < 0) ∧ (c ≠ 0 → 0 < decB a b) := by
  subst h
  have hp : (0 : ℚ) < (1 / 2 : ℚ) ^ b := by positivity
  have hp1 : (1 / 2 : ℚ) ^ b ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq : (0 : ℚ) < (1 / 2 : ℚ) ^ c := by positivity
  have hq1 : (1 / 2 : ℚ) ^ c ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hexp : decB (c + b) b = (1 / 2 : ℚ) ^ b - 3 / 2 * ((1 / 2 : ℚ) ^ c * (1 / 2 : ℚ) ^ b) := by
    rw [decB, pow_add]; ring
  have hqp0 : (0 : ℚ) < (1 / 2 : ℚ) ^ c * (1 / 2 : ℚ) ^ b := mul_pos hq hp
  have hqp1 : (1 / 2 : ℚ) ^ c * (1 / 2 : ℚ) ^ b ≤ (1 / 2 : ℚ) ^ b :=
    mul_le_of_le_one_left hp.le hq1
  rw [hexp]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun h0 => ?_, fun h0 => ?_⟩
  · subst h0; simp; linarith
  · have hc : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr h0
    have hq2 : (1 / 2 : ℚ) ^ c ≤ 1 / 2 := by
      calc (1 / 2 : ℚ) ^ c ≤ (1 / 2 : ℚ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hc
        _ = 1 / 2 := by norm_num
    have : (1 / 2 : ℚ) ^ c * (1 / 2 : ℚ) ^ b ≤ 1 / 2 * (1 / 2 : ℚ) ^ b :=
      mul_le_mul_of_nonneg_right hq2 hp.le
    linarith

/-! ## The compiler -/

section Compile

variable [NeZero k] [FinEnum L] (M : CounterMachine k L)

/-- Token embedding for Route B. -/
def embedB (τ : Tok k L) : Vec (DimB k L)
  | .lab ℓ => if τ.label M.start = ℓ then 1 else 0
  | .u _ => 0
  | .ext .one => 1
  | .ext (.incReg r) => τ.op.incKey r
  | .ext (.decReg r) => τ.op.decKey r
  | .ext .rdUp => 0
  | .ext .rdDn => 0

/-- The **up** head: on `inc r` it writes the value `1` to slot `r` at strength `β = ½`. -/
def headUp : DeltaHead (DimB k L) (Fin k) Unit where
  WQ := fun r d => match d with
    | .lab ℓ => if (M.prog ℓ).test = some r then 1 else 0
    | _ => 0
  WK := fun r d => match d with
    | .ext (.incReg r') => if r' = r then 1 else 0
    | _ => 0
  WV := fun _ d => match d with
    | .ext .one => 1
    | _ => 0
  WO := fun d _ => match d with
    | .ext .rdUp => 1
    | _ => 0
  α := Gate.const 1
  β := ⟨fun d => match d with
    | .ext (.incReg _) => 1 / 2
    | _ => 0, 0⟩

/-- The **down** head: on `dec r` it writes the value `1` to slot `r` at strength `β = ½`. -/
def headDn : DeltaHead (DimB k L) (Fin k) Unit where
  WQ := fun r d => match d with
    | .lab ℓ => if (M.prog ℓ).test = some r then 1 else 0
    | _ => 0
  WK := fun r d => match d with
    | .ext (.decReg r') => if r' = r then 1 else 0
    | _ => 0
  WV := fun _ d => match d with
    | .ext .one => 1
    | _ => 0
  WO := fun d _ => match d with
    | .ext .rdDn => 1
    | _ => 0
  α := Gate.const 1
  β := ⟨fun d => match d with
    | .ext (.decReg _) => 1 / 2
    | _ => 0, 0⟩

/-- The decision value reads `(3/2)·up − down − 1/2`. -/
def DmB : Matrix L (ExtB k) ℚ := fun _ x => match x with
  | .rdUp => 3 / 2
  | .rdDn => -1
  | _ => 0

/-- The constant part of the decision value. -/
def d0B : L → ℚ := fun _ => -1 / 2

/-- The single layer of the Route-B transformer: two delta-rule heads, then the scoring FFN. -/
def layerB : Layer (DimB k L) Bool (Fin k) Unit (L ⊕ L) :=
  ⟨fun up => match up with
    | true => .delta (headUp M)
    | false => .delta (headDn M), ffnG DmB d0B⟩

/-- **The Route-B compiler.** One layer, two delta-rule heads. -/
def compileB : Transformer (Tok k L) (DimB k L) Bool (Fin k) Unit (L ⊕ L) where
  embed := embedB M
  layers := [layerB M]
  unembed := unembedG M

/-- The Route-B transformer as a language model with its decoding convention. -/
def lmB : RecLM (Tok k L) := (compileB M).toRecLM M.stopTok outTok

/-- `lmB` with tabulated states, for fast `#eval`. -/
def lmBFast : RecLM (Tok k L) := (compileB M).toRecLMFast M.stopTok outTok

theorem lmBFast_eq : lmBFast M = lmB M := Transformer.toRecLMFast_eq _ _ _

/-- Every head of `compileB M` is a delta-rule head. -/
theorem compileB_isDelta : (compileB M).IsDelta := by
  intro ℓ hℓ h
  simp only [compileB, List.mem_singleton] at hℓ
  subst hℓ
  cases h <;> trivial

/-! ## The writes -/

theorem headUp_key (τ : Tok k L) : (headUp M).WK *ᵥ embedB M τ = τ.op.incKey := by
  funext r
  simp [headUp, mulVec, dotProduct, DimG.sum_eq, ExtB.sum_eq, embedB]

theorem headDn_key (τ : Tok k L) : (headDn M).WK *ᵥ embedB M τ = τ.op.decKey := by
  funext r
  simp [headDn, mulVec, dotProduct, DimG.sum_eq, ExtB.sum_eq, embedB]

theorem headUp_val (τ : Tok k L) : (headUp M).WV *ᵥ embedB M τ = fun _ => 1 := by
  funext u
  simp [headUp, mulVec, dotProduct, DimG.sum_eq, ExtB.sum_eq, embedB]

theorem headDn_val (τ : Tok k L) : (headDn M).WV *ᵥ embedB M τ = fun _ => 1 := by
  funext u
  simp [headDn, mulVec, dotProduct, DimG.sum_eq, ExtB.sum_eq, embedB]

/-- The up head's write strength: `½` on an `inc`, `0` otherwise. -/
theorem headUp_beta (τ : Tok k L) :
    (headUp M).β.eval (embedB M τ) = match τ.op with
      | .inc _ => 1 / 2
      | _ => 0 := by
  have h : clamp01 (2⁻¹ : ℚ) = 2⁻¹ := clamp01_of_mem (by norm_num) (by norm_num)
  cases hop : τ.op <;>
    simp [Gate.eval, headUp, dotProduct, DimG.sum_eq, ExtB.sum_eq, embedB, hop, Op.incKey, h]

/-- The down head's write strength: `½` on a `dec`, `0` otherwise. -/
theorem headDn_beta (τ : Tok k L) :
    (headDn M).β.eval (embedB M τ) = match τ.op with
      | .dec _ => 1 / 2
      | _ => 0 := by
  have h : clamp01 (2⁻¹ : ℚ) = 2⁻¹ := clamp01_of_mem (by norm_num) (by norm_num)
  cases hop : τ.op <;>
    simp [Gate.eval, headDn, dotProduct, DimG.sum_eq, ExtB.sum_eq, embedB, hop, Op.decKey, h]

/-- The up head keeps the invariant `slot r = 1 − 2^(−a_r)`, where `a_r` counts the increments
of counter `r`. -/
theorem headUp_write (m : HeadMem (Fin k) Unit) (τ : Tok k L) (a : Fin k → ℕ)
    (hm : ∀ r, m.S () r = 1 - (1 / 2 : ℚ) ^ a r) (r : Fin k) :
    ((headUp M).write m (embedB M τ)).S () r = 1 - (1 / 2 : ℚ) ^ (a r + τ.op.incCount r) := by
  have hα : (headUp M).α.eval (embedB M τ) = 1 := by simp [headUp]
  simp only [DeltaHead.write, headUp_key, headUp_val, headUp_beta, hα]
  cases τ.op with
  | inc r₀ =>
    have hk : (Op.inc r₀).incKey = Pi.single r₀ (1 : ℚ) := by
      funext r'; simp [Op.incKey, Pi.single_apply, eq_comm]
    rw [hk, deltaUpdate_single]
    by_cases h : r = r₀
    · subst h; simp [Op.incCount, hm, pow_succ]; ring
    · simp [Op.incCount, h, Ne.symm h, hm]
  | noop => simp [deltaUpdate_zero_beta, Op.incCount, hm]
  | dec r₀ => simp [deltaUpdate_zero_beta, Op.incCount, hm]
  | emit => simp [deltaUpdate_zero_beta, Op.incCount, hm]

/-- The down head keeps the invariant `slot r = 1 − 2^(−b_r)`, where `b_r` counts the decrements
of counter `r`. -/
theorem headDn_write (m : HeadMem (Fin k) Unit) (τ : Tok k L) (b : Fin k → ℕ)
    (hm : ∀ r, m.S () r = 1 - (1 / 2 : ℚ) ^ b r) (r : Fin k) :
    ((headDn M).write m (embedB M τ)).S () r = 1 - (1 / 2 : ℚ) ^ (b r + τ.op.decCount r) := by
  have hα : (headDn M).α.eval (embedB M τ) = 1 := by simp [headDn]
  simp only [DeltaHead.write, headDn_key, headDn_val, headDn_beta, hα]
  cases τ.op with
  | dec r₀ =>
    have hk : (Op.dec r₀).decKey = Pi.single r₀ (1 : ℚ) := by
      funext r'; simp [Op.decKey, Pi.single_apply, eq_comm]
    rw [hk, deltaUpdate_single]
    by_cases h : r = r₀
    · subst h; simp [Op.decCount, hm, pow_succ]; ring
    · simp [Op.decCount, h, Ne.symm h, hm]
  | noop => simp [deltaUpdate_zero_beta, Op.decCount, hm]
  | inc r₀ => simp [deltaUpdate_zero_beta, Op.decCount, hm]
  | emit => simp [deltaUpdate_zero_beta, Op.decCount, hm]

/-! ## The readouts and the decision value -/

/-- The up head reads the slot of the tested counter (or `0` if nothing is tested). -/
theorem headUp_readout (m : HeadMem (Fin k) Unit) (τ : Tok k L) (f : Fin k → ℚ)
    (hm : ∀ r, m.S () r = f r) (u : Unit) :
    (headUp M).readout m (embedB M τ) u = match (M.prog (τ.label M.start)).test with
      | some r => f r
      | none => 0 := by
  have hq : ∀ r, ((headUp M).WQ *ᵥ embedB M τ) r
      = if (M.prog (τ.label M.start)).test = some r then 1 else 0 := by
    intro r; simp [headUp, mulVec, dotProduct, DimG.sum_eq, embedB]
  simp only [DeltaHead.readout, mulVec, dotProduct] at hq ⊢
  simp only [hq, hm]
  cases (M.prog (τ.label M.start)).test with
  | none => simp
  | some r => simp

/-- The down head reads the slot of the tested counter (or `0` if nothing is tested). -/
theorem headDn_readout (m : HeadMem (Fin k) Unit) (τ : Tok k L) (f : Fin k → ℚ)
    (hm : ∀ r, m.S () r = f r) (u : Unit) :
    (headDn M).readout m (embedB M τ) u = match (M.prog (τ.label M.start)).test with
      | some r => f r
      | none => 0 := by
  have hq : ∀ r, ((headDn M).WQ *ᵥ embedB M τ) r
      = if (M.prog (τ.label M.start)).test = some r then 1 else 0 := by
    intro r; simp [headDn, mulVec, dotProduct, DimG.sum_eq, embedB]
  simp only [DeltaHead.readout, mulVec, dotProduct] at hq ⊢
  simp only [hq, hm]
  cases (M.prog (τ.label M.start)).test with
  | none => simp
  | some r => simp

/-- The residual vector after attention: the two readouts land in `rdUp` and `rdDn`. -/
theorem layerB_attend (m' : LayerMem Bool (Fin k) Unit) (τ : Tok k L) (fU fD : Fin k → ℚ)
    (hU : ∀ r, (m' true).S () r = fU r) (hD : ∀ r, (m' false).S () r = fD r) :
    (layerB M).attend m' (embedB M τ) = fun d => match d with
      | .ext .rdUp => (match (M.prog (τ.label M.start)).test with
          | some r => fU r
          | none => 0)
      | .ext .rdDn => (match (M.prog (τ.label M.start)).test with
          | some r => fD r
          | none => 0)
      | d => embedB M τ d := by
  have hu := headUp_readout M (m' true) τ fU hU
  have hd := headDn_readout M (m' false) τ fD hD
  funext d
  simp only [Layer.attend, layerB, Head.read, DeltaHead.read, Fintype.sum_bool, Pi.add_apply,
    mulVec, dotProduct, Finset.univ_unique, Finset.sum_singleton, hu, hd]
  rcases d with ℓ | ℓ | (_ | r | r | _ | _) <;> simp [headUp, headDn, embedB]

omit [NeZero k] [FinEnum L] in
theorem dvalB (y : Vec (DimB k L)) (ℓ : L) :
    dval (DmB : Matrix L (ExtB k) ℚ) d0B ℓ y = 3 / 2 * y (.ext .rdUp) - y (.ext .rdDn) - 1 / 2 := by
  simp [dval, DmB, d0B, ExtB.sum_eq]
  ring

/-! ## One token -/

/-- One token through the Route-B layer: both invariants are kept, the bookkeeping
`a = c + b` is kept, and the logits single out the machine's next token. -/
theorem stepB (s : (lmB M).State) (m : LayerMem Bool (Fin k) Unit) (hs : s.1 = [m])
    (a b c : Fin k → ℕ) (ha : ∀ r, (m true).S () r = 1 - (1 / 2 : ℚ) ^ a r)
    (hb : ∀ r, (m false).S () r = 1 - (1 / 2 : ℚ) ^ b r) (hab : ∀ r, a r = c r + b r)
    (τ : Tok k L) (hleg : τ.op.Legal c) :
    ∃ m' : LayerMem Bool (Fin k) Unit, ((lmB M).feed s τ).1 = [m'] ∧
      (∀ r, (m' true).S () r = 1 - (1 / 2 : ℚ) ^ (a r + τ.op.incCount r)) ∧
      (∀ r, (m' false).S () r = 1 - (1 / 2 : ℚ) ^ (b r + τ.op.decCount r)) ∧
      (∀ r, a r + τ.op.incCount r = τ.op.apply c r + (b r + τ.op.decCount r)) ∧
      ∀ τ', M.nextTok (τ.label M.start) (τ.op.apply c) = some τ' →
        StrictWinner ((lmB M).logits ((lmB M).feed s τ)) τ' := by
  have hfeed : (lmB M).feed s τ
      = ([((layerB M).forward m (embedB M τ)).1],
          (layerB M).attend ((layerB M).forward m (embedB M τ)).1 (embedB M τ)
            + (ffnG DmB d0B).apply
                ((layerB M).attend ((layerB M).forward m (embedB M τ)).1 (embedB M τ))) := by
    have := (compileB M).oneLayer_feed M.stopTok outTok (ℓ := layerB M) rfl s τ
    rw [hs] at this
    exact this
  set m' := ((layerB M).forward m (embedB M τ)).1 with hm'
  have hU : ∀ r, (m' true).S () r = 1 - (1 / 2 : ℚ) ^ (a r + τ.op.incCount r) :=
    headUp_write M (m true) τ a ha
  have hD : ∀ r, (m' false).S () r = 1 - (1 / 2 : ℚ) ^ (b r + τ.op.decCount r) :=
    headDn_write M (m false) τ b hb
  have hcnt := fun r => Op.counts τ.op hab hleg r
  refine ⟨m', congrArg Prod.fst hfeed, hU, hD, hcnt, ?_⟩
  intro τ' hnext
  have hlog : (lmB M).logits ((lmB M).feed s τ)
      = (unembedG M : Matrix (Tok k L) (DimB k L) ℚ) *ᵥ
          ((layerB M).attend m' (embedB M τ)
            + (ffnG DmB d0B).apply ((layerB M).attend m' (embedB M τ))) := by
    rw [hfeed]; rfl
  rw [hlog]
  have hatt := layerB_attend M m' τ _ _ hU hD
  -- the decision value, for every label, is `decB` of the tested counter's counts
  have hd : ∀ ℓ : L, |dval (DmB : Matrix L (ExtB k) ℚ) d0B ℓ ((layerB M).attend m' (embedB M τ))| ≤ 2 ∧
      (M.testVal (τ.label M.start) (τ.op.apply c) = 0 →
        dval (DmB : Matrix L (ExtB k) ℚ) d0B ℓ ((layerB M).attend m' (embedB M τ)) < 0) ∧
      (M.testVal (τ.label M.start) (τ.op.apply c) ≠ 0 →
        0 < dval (DmB : Matrix L (ExtB k) ℚ) d0B ℓ ((layerB M).attend m' (embedB M τ))) := by
    intro ℓ
    rw [dvalB, hatt]
    simp only [CounterMachine.testVal]
    cases (M.prog (τ.label M.start)).test with
    | none =>
      refine ⟨?_, fun _ => ?_, fun h => absurd rfl h⟩
      · rw [abs_le]; constructor <;> norm_num
      · norm_num
    | some r => exact decB_bounds _ _ _ (hcnt r)
  refine decideG M DmB d0B _ (τ.label M.start) (τ.op.apply c) τ' ?_ ?_ ?_ ?_ ?_ hnext
  · intro ℓ; rw [hatt]; rfl
  · intro ℓ; rw [hatt]; rfl
  · exact fun ℓ => (hd ℓ).1
  · exact (hd _).2.1
  · exact (hd _).2.2

/-! ## The specs and the theorem -/

/-- The Route-B representation predicate: there are increment counts `a` and decrement counts
`b` with `a = c + b`, the up head holds `1 − 2^(−a_r)` and the down head `1 − 2^(−b_r)`, and the
logits single out the machine's next token. -/
def RepB (s : (lmB M).State) (τ : Tok k L) (c : Fin k → ℕ) : Prop :=
  ∃ (m : LayerMem Bool (Fin k) Unit) (a b : Fin k → ℕ), s.1 = [m] ∧
    (∀ r, (m true).S () r = 1 - (1 / 2 : ℚ) ^ a r) ∧
    (∀ r, (m false).S () r = 1 - (1 / 2 : ℚ) ^ b r) ∧ (∀ r, a r = c r + b r) ∧
    ∀ τ', M.nextTok (τ.label M.start) c = some τ' → StrictWinner ((lmB M).logits s) τ'

/-- Route B satisfies the counter-layer interface. -/
theorem simulatesB : Simulates M (lmB M) (RepB M) where
  rep_bos := by
    obtain ⟨m', h1, h2, h3, h4, h5⟩ :=
      stepB M (lmB M).init 0 rfl 0 0 0 (fun r => by simp) (fun r => by simp) (fun r => rfl)
        .bos trivial
    exact ⟨m', _, _, h1, h2, h3, h4, h5⟩
  feed_spec := by
    rintro s τ c τ' ⟨m, a, b, hs, ha, hb, hab, -⟩ hleg -
    obtain ⟨m', h1, h2, h3, h4, h5⟩ := stepB M s m hs a b c ha hb hab τ' hleg
    exact ⟨m', _, _, h1, h2, h3, h4, h5⟩
  decide_spec := by
    rintro s τ τ' c ⟨m, a, b, -, -, -, -, hwin⟩ hnext
    exact hwin τ' hnext
  stop_spec := fun τ => Instr.isHalt_iff _
  out_spec := fun _ => rfl

/-- **D7 (Route B), step form.** The decoding loop of `compileB M` respects the step function of
`M`: one machine step is one generated token. -/
theorem routeB_respects :
    StateTransition.Respects M.step (lmB M).step (SimRel M (lmB M) (RepB M)) :=
  (simulatesB M).respects

/-- **D7 (Route B), run form.** The delta rule simulates every counter machine: prompted with
`bos aⁿ`, the one-layer two-head DeltaNet `compileB M` halts exactly when `M` halts on `n`, with
the same output. So the delta rule (Gated DeltaNet with `α = 1`) is Turing complete, given exact
rational arithmetic and chain-of-thought decoding. -/
theorem routeB_run (n : ℕ) : (lmB M).run .bos (List.replicate n .a) = M.run n :=
  (simulatesB M).run_eq n

end Compile

end LinAttnTC
