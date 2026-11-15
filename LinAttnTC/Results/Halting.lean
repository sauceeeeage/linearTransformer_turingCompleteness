import LinAttnTC.Results.Universality
import Mathlib.Computability.Halting

/-!
# D6: halting is undecidable for these transformers

There is a single, fixed one-layer linear-attention transformer `T` such that the set of inputs
`n` on which greedy chain-of-thought decoding of `T` (from the prompt `bos aⁿ`) halts is not a
computable predicate. So no algorithm decides whether such a transformer's decoding stops.

The proof is the usual one: take `T` computing the universal partial recursive function
(D5), whose domain is the halting set.

Like D5, the statements here are conditional on Minsky's theorem; the unconditional versions are
in `Minsky/Unconditional.lean`.
-/

namespace LinAttnTC

open Nat.Partrec (Code)

/-- The universal partial recursive function on a paired input: `universalFn ⟨c, n⟩ = φ_c(n)`. -/
def universalFn : ℕ →. ℕ := fun m =>
  Code.eval (Denumerable.ofNat Code m.unpair.1) m.unpair.2

theorem universalFn_partrec : Nat.Partrec universalFn := by
  rw [← Partrec.nat_iff]
  exact Code.eval_part.comp ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
    (Computable.snd.comp Computable.unpair)

/-- The domain of the universal function (the halting set) is not computable. -/
theorem universalFn_dom_not_computable : ¬ ComputablePred fun m => (universalFn m).Dom := by
  rintro ⟨inst, hcomp⟩
  apply ComputablePred.halting_problem 0
  have heq : ∀ c : Code, universalFn (Nat.pair (Encodable.encode c) 0) = Code.eval c 0 := by
    intro c
    simp [universalFn, Nat.unpair_pair]
  have hg : Computable fun c : Code => Nat.pair (Encodable.encode c) 0 :=
    (Primrec₂.natPair.comp Primrec.encode (Primrec.const 0)).to_comp
  refine ⟨fun c => decidable_of_iff (universalFn (Nat.pair (Encodable.encode c) 0)).Dom
    (by rw [heq]), (hcomp.comp hg).of_eq fun c => ?_⟩
  simp only [decide_eq_decide, heq]

/-- **D6, conditional on Minsky's theorem.** There is a one-layer vanilla linear-attention
transformer whose halting set `{n | decoding from bos aⁿ stops}` is not computable. -/
theorem D6_conditional (hMinsky : MinskyUniversality) :
    ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
      (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
      (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
      T.IsVanilla ∧ T.layers.length = 1 ∧
        ¬ ComputablePred fun n : ℕ =>
          ((T.toRecLM stop isOut).run bos (List.replicate n a)).Dom := by
  obtain ⟨V, D, H, K, Vd, Hid, i1, i2, i3, i4, i5, i6, i7, T, stop, isOut, bos, a, hv, hl, hrun⟩ :=
    D5_conditional hMinsky _ universalFn_partrec
  refine ⟨V, D, H, K, Vd, Hid, i1, i2, i3, i4, i5, i6, i7, T, stop, isOut, bos, a, hv, hl, ?_⟩
  simp only [hrun]
  exact universalFn_dom_not_computable

/-- **D6 for the delta rule, conditional on Minsky's theorem.** -/
theorem D6_conditional_delta (hMinsky : MinskyUniversality) :
    ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
      (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
      (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
      T.IsDelta ∧ T.layers.length = 1 ∧
        ¬ ComputablePred fun n : ℕ =>
          ((T.toRecLM stop isOut).run bos (List.replicate n a)).Dom := by
  obtain ⟨V, D, H, K, Vd, Hid, i1, i2, i3, i4, i5, i6, i7, T, stop, isOut, bos, a, hv, hl, hrun⟩ :=
    D5_conditional_delta hMinsky _ universalFn_partrec
  refine ⟨V, D, H, K, Vd, Hid, i1, i2, i3, i4, i5, i6, i7, T, stop, isOut, bos, a, hv, hl, ?_⟩
  simp only [hrun]
  exact universalFn_dom_not_computable

/-- **D6 for normalized linear attention, conditional on Minsky's theorem.** -/
theorem D6_conditional_normalized (hMinsky : MinskyUniversality) :
    ∃ (V D H K Vd Hid : Type) (_ : FinEnum V) (_ : Fintype D) (_ : Fintype H) (_ : Fintype K)
      (_ : DecidableEq K) (_ : Fintype Vd) (_ : Fintype Hid)
      (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool) (bos a : V),
      T.IsNormalized ∧ T.layers.length = 1 ∧
        ¬ ComputablePred fun n : ℕ =>
          ((T.toRecLM stop isOut).run bos (List.replicate n a)).Dom := by
  obtain ⟨V, D, H, K, Vd, Hid, i1, i2, i3, i4, i5, i6, i7, T, stop, isOut, bos, a, hv, hl, hrun⟩ :=
    D5_conditional_normalized hMinsky _ universalFn_partrec
  refine ⟨V, D, H, K, Vd, Hid, i1, i2, i3, i4, i5, i6, i7, T, stop, isOut, bos, a, hv, hl, ?_⟩
  simp only [hrun]
  exact universalFn_dom_not_computable

end LinAttnTC
