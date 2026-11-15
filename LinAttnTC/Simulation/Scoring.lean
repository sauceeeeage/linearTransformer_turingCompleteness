import LinAttnTC.Model.Transformer
import LinAttnTC.Simulation.Interface

/-!
# The shared scoring layer (CLAUDE.md §4.4)

Routes B and C cannot read a counter exactly; they only get a *signed decision value* `d`
(negative iff the tested counter is zero), possibly tiny. This file packages, once, everything
that turns such a value into the machine's next token:

* `DimG L X`: a residual stream with label indicators `lab ℓ`, gated values `u ℓ`, and
  route-specific coordinates `ext x`.
* `ffnG`: a feed-forward network computing the gated signed value `u_ℓ = gate d_ℓ I_ℓ`
  (`= I_ℓ * d_ℓ`), where `d_ℓ` is an affine function of the route-specific coordinates.
* `unembedG`: the unembedding. The successors of `ℓ` score `I_ℓ`; in addition the zero-branch
  successor of a `jzdec` scores `− u_ℓ` and the nonzero-branch successor scores `+ u_ℓ`.
* `decideG`: if the decision value at the current label has the right sign, the machine's next
  token is the strict winner. The correct token scores `1 + |u|`, the other branch `1 − |u|`,
  everything else `0`; so it wins **however small `|u|` is**, because argmax ignores scale.
-/

namespace LinAttnTC

open Matrix

variable {k : ℕ} {L X : Type}

/-! ## The residual stream -/

/-- Residual coordinates shared by Routes B and C. -/
inductive DimG (L X : Type) where
  /-- `I_ℓ`: one-hot indicator of the current token's label. -/
  | lab (ℓ : L)
  /-- `u_ℓ`: the gated signed value computed by the FFN. -/
  | u (ℓ : L)
  /-- Route-specific coordinates. -/
  | ext (x : X)
  deriving DecidableEq, Repr

namespace DimG

/-- `DimG L X` as a sum type. -/
def equivSum (L X : Type) : DimG L X ≃ L ⊕ L ⊕ X where
  toFun
    | lab ℓ => .inl ℓ
    | u ℓ => .inr (.inl ℓ)
    | ext x => .inr (.inr x)
  invFun
    | .inl ℓ => lab ℓ
    | .inr (.inl ℓ) => u ℓ
    | .inr (.inr x) => ext x
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _) <;> rfl

instance [Fintype L] [Fintype X] : Fintype (DimG L X) := Fintype.ofEquiv _ (equivSum L X).symm

instance [FinEnum L] [FinEnum X] : FinEnum (DimG L X) := ⟨_, (equivSum L X).trans FinEnum.equiv⟩

theorem sum_eq [Fintype L] [Fintype X] (f : DimG L X → ℚ) :
    ∑ d, f d = ∑ ℓ, f (lab ℓ) + ∑ ℓ, f (u ℓ) + ∑ x, f (ext x) := by
  rw [← (equivSum L X).symm.sum_comp f]
  simp only [Fintype.sum_sum_type, equivSum, Equiv.coe_fn_symm_mk]
  ring

end DimG

/-! ## Scores -/

section Score

variable [DecidableEq L] (M : CounterMachine k L)

/-- `1` if `τ'` names a move out of label `ℓ` (either branch), `0` otherwise. -/
def succCoef (ℓ : L) (τ' : Tok k L) : ℚ :=
  if M.moveTok ℓ true = some τ' ∨ M.moveTok ℓ false = some τ' then 1 else 0

/-- `+1` on the nonzero-branch move of a `jzdec` at `ℓ`, `−1` on its zero-branch move, and `0`
on everything else (in particular on the single move of an `inc` or `out`). -/
def signCoef (ℓ : L) (τ' : Tok k L) : ℚ :=
  (if M.moveTok ℓ false = some τ' then 1 else 0) - (if M.moveTok ℓ true = some τ' then 1 else 0)

/-- **The shared scoring lemma.** At the current label `ℓ₀`, score every token by
`succCoef + u * signCoef`. If `u < 0` when the tested counter is zero and `u > 0` when it is not,
then the machine's next token is the strict winner, however small `|u|` is. -/
theorem score_strictWinner (ℓ₀ : L) (c : Fin k → ℕ) (u : ℚ) (τ' : Tok k L)
    (hneg : M.testVal ℓ₀ c = 0 → u < 0) (hpos : M.testVal ℓ₀ c ≠ 0 → 0 < u)
    (hnext : M.nextTok ℓ₀ c = some τ') :
    StrictWinner (fun τ'' => succCoef M ℓ₀ τ'' + u * signCoef M ℓ₀ τ'') τ' := by
  intro v hv
  simp only [succCoef, signCoef]
  cases hp : M.prog ℓ₀ with
  | inc r ℓ' =>
    have hm : ∀ b, M.moveTok ℓ₀ b = some (.step ℓ' (.inc r)) := by
      intro b; simp [CounterMachine.moveTok, hp]
    obtain rfl : τ' = .step ℓ' (.inc r) := by
      simpa [CounterMachine.nextTok, hp] using hnext.symm
    simp [hm, Ne.symm hv]
  | out ℓ' =>
    have hm : ∀ b, M.moveTok ℓ₀ b = some (.step ℓ' .emit) := by
      intro b; simp [CounterMachine.moveTok, hp]
    obtain rfl : τ' = .step ℓ' .emit := by
      simpa [CounterMachine.nextTok, hp] using hnext.symm
    simp [hm, Ne.symm hv]
  | halt => simp [CounterMachine.nextTok, hp] at hnext
  | jzdec r z p =>
    have hmt : M.moveTok ℓ₀ true = some (.step z .noop) := by simp [CounterMachine.moveTok, hp]
    have hmf : M.moveTok ℓ₀ false = some (.step p (.dec r)) := by
      simp [CounterMachine.moveTok, hp]
    have htv : M.testVal ℓ₀ c = c r := by simp [CounterMachine.testVal, hp, Instr.test]
    rw [hmt, hmf]
    by_cases hc : c r = 0
    · obtain rfl : τ' = .step z .noop := by
        simpa [CounterMachine.nextTok, hp, hc] using hnext.symm
      have hu : u < 0 := hneg (by rw [htv]; exact hc)
      by_cases hvp : v = .step p (.dec r)
      · subst hvp; simp; linarith
      · simp [Ne.symm hv, Ne.symm hvp]; linarith
    · obtain rfl : τ' = .step p (.dec r) := by
        simpa [CounterMachine.nextTok, hp, hc] using hnext.symm
      have hu : 0 < u := hpos (by rw [htv]; exact hc)
      by_cases hvz : v = .step z .noop
      · subst hvz; simp; linarith
      · simp [Ne.symm hv, Ne.symm hvz]; linarith

end Score

/-! ## The scoring layer: FFN and unembedding -/

section Layer

variable [Fintype L] [DecidableEq L] [Fintype X]

/-- The decision value for label `ℓ`: an affine function of the route-specific coordinates. -/
def dval (Dm : Matrix L X ℚ) (d0 : L → ℚ) (ℓ : L) (y : Vec (DimG L X)) : ℚ :=
  ∑ x, Dm ℓ x * y (.ext x) + d0 ℓ

/-- The shared FFN: two ReLUs per label compute `u_ℓ = gate d_ℓ I_ℓ`. -/
def ffnG (Dm : Matrix L X ℚ) (d0 : L → ℚ) : FFN (DimG L X) (L ⊕ L) where
  W1 := fun h d => match h, d with
    | .inl ℓ, .lab ℓ' => if ℓ' = ℓ then 2 else 0
    | .inl ℓ, .ext x => Dm ℓ x
    | .inr ℓ, .lab ℓ' => if ℓ' = ℓ then 2 else 0
    | .inr ℓ, .ext x => -Dm ℓ x
    | _, _ => 0
  b1 := fun h => match h with
    | .inl ℓ => d0 ℓ - 2
    | .inr ℓ => -d0 ℓ - 2
  W2 := fun d h => match d, h with
    | .u ℓ', .inl ℓ => if ℓ' = ℓ then 1 else 0
    | .u ℓ', .inr ℓ => if ℓ' = ℓ then -1 else 0
    | _, _ => 0
  b2 := 0

theorem ffnG_hidden_inl (Dm : Matrix L X ℚ) (d0 : L → ℚ) (y : Vec (DimG L X)) (ℓ : L) :
    (ffnG Dm d0).hidden y (.inl ℓ) = relu (dval Dm d0 ℓ y - 2 * (1 - y (.lab ℓ))) := by
  simp only [FFN.hidden, ffnG, mulVec, dotProduct, DimG.sum_eq, dval]
  congr 1
  simp
  ring

theorem ffnG_hidden_inr (Dm : Matrix L X ℚ) (d0 : L → ℚ) (y : Vec (DimG L X)) (ℓ : L) :
    (ffnG Dm d0).hidden y (.inr ℓ) = relu (-dval Dm d0 ℓ y - 2 * (1 - y (.lab ℓ))) := by
  simp only [FFN.hidden, ffnG, mulVec, dotProduct, DimG.sum_eq, dval]
  congr 1
  simp [Finset.sum_neg_distrib]
  ring

/-- The shared FFN writes `gate d_ℓ I_ℓ` to coordinate `u ℓ` and nothing anywhere else. -/
theorem ffnG_apply (Dm : Matrix L X ℚ) (d0 : L → ℚ) (y : Vec (DimG L X)) :
    (ffnG Dm d0).apply y = fun d => match d with
      | .u ℓ => gate (dval Dm d0 ℓ y) (y (.lab ℓ))
      | _ => 0 := by
  funext d
  have hl := ffnG_hidden_inl Dm d0 y
  have hr := ffnG_hidden_inr Dm d0 y
  simp only [FFN.apply, mulVec, dotProduct, Fintype.sum_sum_type, hl, hr, Pi.add_apply]
  cases d with
  | u ℓ => simp [ffnG, gate]; ring
  | lab ℓ => simp [ffnG]
  | ext x => simp [ffnG]

variable (M : CounterMachine k L)

/-- The shared unembedding. -/
def unembedG : Matrix (Tok k L) (DimG L X) ℚ :=
  fun τ' d => match d with
    | .lab ℓ => succCoef M ℓ τ'
    | .u ℓ => signCoef M ℓ τ'
    | .ext _ => 0

/-- **The decision lemma for Routes B and C.** Let `y` be the residual vector after attention,
with one-hot label indicators at `ℓ₀` and nothing yet in the `u` coordinates. If every decision
value is at most `2` in absolute value, and the one at `ℓ₀` is negative when the tested counter
is zero and positive otherwise, then after the shared FFN the logits have the machine's next
token as strict winner. -/
theorem decideG (Dm : Matrix L X ℚ) (d0 : L → ℚ) (y : Vec (DimG L X)) (ℓ₀ : L)
    (c : Fin k → ℕ) (τ' : Tok k L)
    (hlab : ∀ ℓ, y (.lab ℓ) = if ℓ₀ = ℓ then 1 else 0) (hu : ∀ ℓ, y (.u ℓ) = 0)
    (hbd : ∀ ℓ, |dval Dm d0 ℓ y| ≤ 2)
    (hneg : M.testVal ℓ₀ c = 0 → dval Dm d0 ℓ₀ y < 0)
    (hpos : M.testVal ℓ₀ c ≠ 0 → 0 < dval Dm d0 ℓ₀ y)
    (hnext : M.nextTok ℓ₀ c = some τ') :
    StrictWinner ((unembedG M : Matrix (Tok k L) (DimG L X) ℚ) *ᵥ (y + (ffnG Dm d0).apply y))
      τ' := by
  have hgate : ∀ ℓ, gate (dval Dm d0 ℓ y) (if ℓ₀ = ℓ then 1 else 0)
      = (if ℓ₀ = ℓ then 1 else 0) * dval Dm d0 ℓ y := by
    intro ℓ
    refine gate_eq ?_ (hbd ℓ)
    by_cases h : ℓ₀ = ℓ <;> simp [h]
  have hlog : ((unembedG M : Matrix (Tok k L) (DimG L X) ℚ) *ᵥ (y + (ffnG Dm d0).apply y))
      = fun τ'' => succCoef M ℓ₀ τ'' + dval Dm d0 ℓ₀ y * signCoef M ℓ₀ τ'' := by
    funext τ''
    simp only [mulVec, dotProduct, DimG.sum_eq, unembedG, Pi.add_apply, ffnG_apply, hlab, hu,
      hgate]
    simp
    ring
  rw [hlog]
  exact score_strictWinner M ℓ₀ c _ τ' hneg hpos hnext

end Layer

end LinAttnTC
