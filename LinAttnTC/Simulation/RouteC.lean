import LinAttnTC.Simulation.Scoring

/-!
# Route C: normalized (Katharopoulos-style) linear attention simulates counter machines (D8)

One layer, one *normalized* linear-attention head.

* **Key** and **query** are the constant `1`, so the normalizer is `z = t`, the number of tokens
  read so far.
* **Values** are the counter-increment vector (`+e_r` for `inc r`, `−e_r` for `dec r`) plus a
  flag coordinate that is `1` on `bos` only. So the attention state is `(c₀, …, c₍ₖ₋₁₎, 1)`.
* **Readout** is the state divided by `t`: it puts `c_r / t` for every `r`, and `1 / t`, into the
  residual stream. The normalizer is positive because `bos` has been read (recall `x / 0 = 0` in
  Lean).
* **Decision value** for a label `ℓ` testing counter `r`: `d = c_r / t − ½ · (1 / t)`. It is
  negative exactly when `c_r = 0`, and `|d| ≤ 1` because `c_r ≤ t`. The shared scoring layer
  (`Scoring.lean`) does the rest.

The model never sees a counter exactly: it sees `c_r / t`, with a gap of `1 / (2t)` around zero
that shrinks as the run gets longer. Precision needed: about `log t` bits.
-/

namespace LinAttnTC

open Matrix

variable {k : ℕ} {L : Type}

/-! ## Route-specific residual coordinates -/

/-- The route-specific residual coordinates of Route C. -/
inductive ExtC (k : ℕ) where
  /-- Constant `1` (key and query). -/
  | one
  /-- Value: `+1` at `r` for `inc r`, `−1` at `r` for `dec r`. -/
  | val (r : Fin k)
  /-- Value: `1` on `bos` only. -/
  | bosf
  /-- Readout: `c_r / t`. -/
  | cnt (r : Fin k)
  /-- Readout: `1 / t`. -/
  | inv
  deriving DecidableEq, Repr

namespace ExtC

/-- `ExtC k` as a sum type. -/
def equivSum (k : ℕ) : ExtC k ≃ Unit ⊕ Fin k ⊕ Unit ⊕ Fin k ⊕ Unit where
  toFun
    | one => .inl ()
    | val r => .inr (.inl r)
    | bosf => .inr (.inr (.inl ()))
    | cnt r => .inr (.inr (.inr (.inl r)))
    | inv => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl _ => one
    | .inr (.inl r) => val r
    | .inr (.inr (.inl _)) => bosf
    | .inr (.inr (.inr (.inl r))) => cnt r
    | .inr (.inr (.inr (.inr _))) => inv
  left_inv := by rintro (_ | _ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _ | _) <;> rfl

instance : Fintype (ExtC k) := Fintype.ofEquiv _ (equivSum k).symm

instance : FinEnum (ExtC k) := ⟨_, (equivSum k).trans FinEnum.equiv⟩

theorem sum_eq (f : ExtC k → ℚ) :
    ∑ x, f x = f one + ∑ r, f (val r) + f bosf + ∑ r, f (cnt r) + f inv := by
  rw [← (equivSum k).symm.sum_comp f]
  simp only [Fintype.sum_sum_type, equivSum, Equiv.coe_fn_symm_mk, Finset.univ_unique,
    Finset.sum_singleton]
  ring

end ExtC

/-- The residual stream of Route C. -/
abbrev DimC (k : ℕ) (L : Type) := DimG L (ExtC k)

/-- The value dimension of Route C: one coordinate per counter, plus the `bos` flag. -/
abbrev VdC (k : ℕ) := Fin k ⊕ Unit

/-! ## Arithmetic of the decision value -/

theorem Op.apply_le_succ (op : Op k) (c : Fin k → ℕ) (r : Fin k) : op.apply c r ≤ c r + 1 := by
  cases op with
  | noop => simp [Op.apply]
  | emit => simp [Op.apply]
  | inc r' => by_cases h : r = r' <;> simp [Op.apply, h]
  | dec r' =>
    by_cases h : r = r'
    · subst h; simp [Op.apply]; omega
    · simp [Op.apply, h]

theorem CounterMachine.testVal_le (M : CounterMachine k L) (ℓ : L) {c : Fin k → ℕ} {n : ℕ}
    (h : ∀ r, c r ≤ n) : M.testVal ℓ c ≤ n := by
  unfold CounterMachine.testVal
  cases (M.prog ℓ).test with
  | none => exact Nat.zero_le n
  | some r => exact h r

/-- The decision value `(c_r − ½) / t` of Route C: bounded, negative iff `c_r = 0`. -/
theorem decC_bounds (tv t : ℕ) (htv : tv ≤ t + 1) :
    |((tv : ℚ) - 1 / 2) * ((t + 1 : ℕ) : ℚ)⁻¹| ≤ 2 ∧
      (tv = 0 → ((tv : ℚ) - 1 / 2) * ((t + 1 : ℕ) : ℚ)⁻¹ < 0) ∧
      (tv ≠ 0 → 0 < ((tv : ℚ) - 1 / 2) * ((t + 1 : ℕ) : ℚ)⁻¹) := by
  have hT : (1 : ℚ) ≤ ((t + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le t)
  have hT0 : (0 : ℚ) < ((t + 1 : ℕ) : ℚ) := by linarith
  set i : ℚ := ((t + 1 : ℕ) : ℚ)⁻¹ with hi
  have hi0 : 0 < i := inv_pos.mpr hT0
  have hi1 : i ≤ 1 := inv_le_one_of_one_le₀ hT
  have htv' : (tv : ℚ) ≤ ((t + 1 : ℕ) : ℚ) := by exact_mod_cast htv
  have htvi : (tv : ℚ) * i ≤ 1 := mul_inv_le_one_of_le₀ htv' hT0.le
  have htv0 : (0 : ℚ) ≤ (tv : ℚ) * i := mul_nonneg (Nat.cast_nonneg _) hi0.le
  have hexp : ((tv : ℚ) - 1 / 2) * i = (tv : ℚ) * i - i / 2 := by ring
  rw [hexp]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, fun h0 => ?_, fun h0 => ?_⟩
  · subst h0; simp; linarith
  · have h1 : (1 : ℚ) ≤ tv := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    have : i ≤ (tv : ℚ) * i := le_mul_of_one_le_left hi0.le h1
    linarith

/-! ## The compiler -/

section Compile

variable [NeZero k] [FinEnum L] (M : CounterMachine k L)

/-- Token embedding for Route C. -/
def embedC (τ : Tok k L) : Vec (DimC k L)
  | .lab ℓ => if τ.label M.start = ℓ then 1 else 0
  | .u _ => 0
  | .ext .one => 1
  | .ext (.val r) => τ.op.sign * τ.op.key r
  | .ext .bosf => if τ = .bos then 1 else 0
  | .ext (.cnt _) => 0
  | .ext .inv => 0

/-- The single normalized head: constant key and query, value = counter increments + `bos`
flag. -/
def headC : LinHead (DimC k L) Unit (VdC k) where
  WQ := fun _ d => match d with
    | .ext .one => 1
    | _ => 0
  WK := fun _ d => match d with
    | .ext .one => 1
    | _ => 0
  WV := fun v d => match v, d with
    | .inl r, .ext (.val r') => if r' = r then 1 else 0
    | .inr _, .ext .bosf => 1
    | _, _ => 0
  WO := fun d v => match d, v with
    | .ext (.cnt r), .inl r' => if r' = r then 1 else 0
    | .ext .inv, .inr _ => 1
    | _, _ => 0
  normalized := true

/-- The decision value of label `ℓ` reads `c_r / t − ½ · (1 / t)`, where `r` is the counter
tested at `ℓ`. -/
def DmC : Matrix L (ExtC k) ℚ := fun ℓ x => match x with
  | .cnt r => if (M.prog ℓ).test = some r then 1 else 0
  | .inv => -1 / 2
  | _ => 0

/-- The single layer of the Route-C transformer. -/
def layerC : Layer (DimC k L) Unit Unit (VdC k) (L ⊕ L) :=
  ⟨fun _ => .lin headC, ffnG (DmC M) 0⟩

/-- **The Route-C compiler.** One layer, one normalized linear-attention head. -/
def compileC : Transformer (Tok k L) (DimC k L) Unit Unit (VdC k) (L ⊕ L) where
  embed := embedC M
  layers := [layerC M]
  unembed := unembedG M

/-- The Route-C transformer as a language model with its decoding convention. -/
def lmC : RecLM (Tok k L) := (compileC M).toRecLM M.stopTok outTok

/-- `lmC` with tabulated states, for fast `#eval`. -/
def lmCFast : RecLM (Tok k L) := (compileC M).toRecLMFast M.stopTok outTok

theorem lmCFast_eq : lmCFast M = lmC M := Transformer.toRecLMFast_eq _ _ _

/-- Every head of `compileC M` is a normalized linear-attention head. -/
theorem compileC_isNormalized : (compileC M).IsNormalized := by
  intro ℓ hℓ h
  simp only [compileC, List.mem_singleton] at hℓ
  subst hℓ
  rfl

/-! ## Computing the forward pass -/

/-- The memory after one token: counters move by `sign * key`, the `bos` flag is counted, and
the normalizer goes up by one. -/
theorem layerC_mem (m : LayerMem Unit Unit (VdC k)) (τ : Tok k L) :
    (∀ r, (((layerC M).forward m (embedC M τ)).1 ()).S (.inl r) ()
        = (m ()).S (.inl r) () + τ.op.sign * τ.op.key r) ∧
    ((((layerC M).forward m (embedC M τ)).1 ()).S (.inr ()) ()
        = (m ()).S (.inr ()) () + if τ = .bos then 1 else 0) ∧
    ((((layerC M).forward m (embedC M τ)).1 ()).z () = (m ()).z () + 1) := by
  refine ⟨fun r => ?_, ?_, ?_⟩ <;>
    simp [Layer.forward, layerC, Head.write, LinHead.write, headC, mulVec, dotProduct,
      DimG.sum_eq, ExtC.sum_eq, embedC]

/-- The residual vector after attention: the readout `S / z` lands in `cnt` and `inv`. -/
theorem layerC_attend (m' : LayerMem Unit Unit (VdC k)) (τ : Tok k L) :
    (layerC M).attend m' (embedC M τ) = fun d => match d with
      | .ext (.cnt r) => ((m' ()).z ())⁻¹ * (m' ()).S (.inl r) ()
      | .ext .inv => ((m' ()).z ())⁻¹ * (m' ()).S (.inr ()) ()
      | d => embedC M τ d := by
  funext d
  rcases d with ℓ | ℓ | (_ | r | _ | r | _) <;>
    simp [Layer.attend, layerC, Head.read, LinHead.read, LinHead.readout, headC, mulVec,
      dotProduct, DimG.sum_eq, ExtC.sum_eq, embedC]

/-- The decision value computed from the residual vector after attention. -/
theorem dvalC (m' : LayerMem Unit Unit (VdC k)) (τ : Tok k L) (c : Fin k → ℕ) (t : ℕ)
    (hc : ∀ r, (m' ()).S (.inl r) () = c r) (hf : (m' ()).S (.inr ()) () = 1)
    (ht : (m' ()).z () = ((t + 1 : ℕ) : ℚ)) (ℓ : L) :
    dval (DmC M) 0 ℓ ((layerC M).attend m' (embedC M τ))
      = ((M.testVal ℓ c : ℚ) - 1 / 2) * ((t + 1 : ℕ) : ℚ)⁻¹ := by
  rw [layerC_attend]
  simp only [dval, DmC, ExtC.sum_eq, hc, hf, ht, CounterMachine.testVal]
  cases (M.prog ℓ).test with
  | none => simp; ring
  | some r => simp; ring

/-- One token through the Route-C layer. The memory is updated; and if the `bos` flag is `1`
and the counters are at most the token count, the logits single out the machine's next token. -/
theorem stepC (s : (lmC M).State) (m : LayerMem Unit Unit (VdC k)) (hs : s.1 = [m])
    (c : Fin k → ℕ) (f : ℚ) (t : ℕ) (hc : ∀ r, (m ()).S (.inl r) () = c r)
    (hf : (m ()).S (.inr ()) () = f) (ht : (m ()).z () = t) (τ : Tok k L)
    (hleg : τ.op.Legal c) :
    ∃ m' : LayerMem Unit Unit (VdC k), ((lmC M).feed s τ).1 = [m'] ∧
      (∀ r, (m' ()).S (.inl r) () = (τ.op.apply c r : ℕ)) ∧
      (m' ()).S (.inr ()) () = f + (if τ = .bos then 1 else 0) ∧
      (m' ()).z () = ((t + 1 : ℕ) : ℚ) ∧
      (f + (if τ = .bos then 1 else 0) = 1 → (∀ r, τ.op.apply c r ≤ t + 1) →
        ∀ τ', M.nextTok (τ.label M.start) (τ.op.apply c) = some τ' →
          StrictWinner ((lmC M).logits ((lmC M).feed s τ)) τ') := by
  have hfeed : (lmC M).feed s τ
      = ([((layerC M).forward m (embedC M τ)).1],
          (layerC M).attend ((layerC M).forward m (embedC M τ)).1 (embedC M τ)
            + (ffnG (DmC M) 0).apply
                ((layerC M).attend ((layerC M).forward m (embedC M τ)).1 (embedC M τ))) := by
    have := (compileC M).oneLayer_feed M.stopTok outTok (ℓ := layerC M) rfl s τ
    rw [hs] at this
    exact this
  obtain ⟨h1, h2, h3⟩ := layerC_mem M m τ
  set m' := ((layerC M).forward m (embedC M τ)).1 with hm'
  have hc' : ∀ r, (m' ()).S (.inl r) () = (τ.op.apply c r : ℕ) := by
    intro r; rw [h1, hc, Op.apply_cast _ _ hleg]
  have hf' : (m' ()).S (.inr ()) () = f + (if τ = .bos then 1 else 0) := by rw [h2, hf]
  have ht' : (m' ()).z () = ((t + 1 : ℕ) : ℚ) := by rw [h3, ht]; push_cast; ring
  refine ⟨m', congrArg Prod.fst hfeed, hc', hf', ht', ?_⟩
  intro hf1 hle τ' hnext
  have hlog : (lmC M).logits ((lmC M).feed s τ)
      = (unembedG M : Matrix (Tok k L) (DimC k L) ℚ) *ᵥ
          ((layerC M).attend m' (embedC M τ)
            + (ffnG (DmC M) 0).apply ((layerC M).attend m' (embedC M τ))) := by
    rw [hfeed]; rfl
  rw [hlog]
  have hd := dvalC M m' τ (τ.op.apply c) t hc' (hf'.trans hf1) ht'
  have hb := fun ℓ => decC_bounds (M.testVal ℓ (τ.op.apply c)) t (M.testVal_le ℓ hle)
  refine decideG M (DmC M) 0 _ (τ.label M.start) (τ.op.apply c) τ' ?_ ?_ ?_ ?_ ?_ hnext
  · intro ℓ; rw [layerC_attend]; rfl
  · intro ℓ; rw [layerC_attend]; rfl
  · intro ℓ; rw [hd]; exact (hb ℓ).1
  · intro h0; rw [hd]; exact (hb _).2.1 h0
  · intro h0; rw [hd]; exact (hb _).2.2 h0

/-! ## The specs and the theorem -/

/-- The Route-C representation predicate: the attention state is `(c, 1)`, the normalizer is
some token count `t` that bounds every counter, and the logits single out the machine's next
token. -/
def RepC (s : (lmC M).State) (τ : Tok k L) (c : Fin k → ℕ) : Prop :=
  ∃ (m : LayerMem Unit Unit (VdC k)) (t : ℕ), s.1 = [m] ∧
    (∀ r, (m ()).S (.inl r) () = c r) ∧ (m ()).S (.inr ()) () = 1 ∧ (m ()).z () = t ∧
    (∀ r, c r ≤ t) ∧
    ∀ τ', M.nextTok (τ.label M.start) c = some τ' → StrictWinner ((lmC M).logits s) τ'

/-- Route C satisfies the counter-layer interface. -/
theorem simulatesC : Simulates M (lmC M) (RepC M) where
  rep_bos := by
    obtain ⟨m', h1, h2, h3, h4, h5⟩ :=
      stepC M (lmC M).init 0 rfl 0 0 0 (fun r => by simp) rfl (by simp) .bos trivial
    refine ⟨m', 1, h1, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Tok.op, Op.apply] using h2
    · simpa using h3
    · simpa using h4
    · intro r; simp
    · exact h5 (by simp) (fun r => by simp [Tok.op, Op.apply])
  feed_spec := by
    rintro s τ c τ' ⟨m, t, hs, hc, hf, ht, hle, -⟩ hleg hbos
    obtain ⟨m', h1, h2, h3, h4, h5⟩ := stepC M s m hs c 1 t hc hf ht τ' hleg
    have hle' : ∀ r, τ'.op.apply c r ≤ t + 1 := fun r =>
      (Op.apply_le_succ _ _ r).trans (Nat.succ_le_succ (hle r))
    exact ⟨m', t + 1, h1, h2, by simpa [hbos] using h3, h4, hle', h5 (by simp [hbos]) hle'⟩
  decide_spec := by
    rintro s τ τ' c ⟨m, t, -, -, -, -, -, hwin⟩ hnext
    exact hwin τ' hnext
  stop_spec := fun τ => Instr.isHalt_iff _
  out_spec := fun _ => rfl

/-- **D8 (Route C), step form.** The decoding loop of `compileC M` respects the step function of
`M`: one machine step is one generated token. -/
theorem routeC_respects :
    StateTransition.Respects M.step (lmC M).step (SimRel M (lmC M) (RepC M)) :=
  (simulatesC M).respects

/-- **D8 (Route C), run form.** Normalized linear attention simulates every counter machine:
prompted with `bos aⁿ`, `compileC M` halts exactly when `M` halts on `n`, with the same output. -/
theorem routeC_run (n : ℕ) : (lmC M).run .bos (List.replicate n .a) = M.run n :=
  (simulatesC M).run_eq n

end Compile

end LinAttnTC
