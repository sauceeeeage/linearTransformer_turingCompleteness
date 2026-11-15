import Minsky.Universality

/-!
# Plugging in: unconditional universality

`LinAttnTC` proves its headline theorems *conditionally* on Minsky's theorem
(`LinAttnTC.MinskyUniversality`). The `Minsky` sub-project proves Minsky's theorem
(`Minsky.minskyUniversality`). This file plugs the one into the other.

So there are two ways to read the headline result:

* rely on Minsky (1967) and use `LinAttnTC.D5_conditional`, which needs nothing from this
  sub-project;
* or use `LinAttnTC.D5` below, which is fully proved in Lean.
-/

namespace LinAttnTC

/-- **D5 (headline), unconditional.** Every partial recursive function is computed by some
one-layer vanilla linear-attention transformer with exact rational arithmetic and greedy
chain-of-thought decoding, on unary input and output. -/
theorem D5 (f : ℕ →. ℕ) (hf : Nat.Partrec f) : LinAttnComputable f :=
  D5_conditional Minsky.minskyUniversality f hf

/-- **The delta rule is Turing complete** (one layer, two heads, `α = 1`), unconditionally. -/
theorem D5_delta (f : ℕ →. ℕ) (hf : Nat.Partrec f) : DeltaComputable f :=
  D5_conditional_delta Minsky.minskyUniversality f hf

/-- **Normalized linear attention is Turing complete**, unconditionally. -/
theorem D5_normalized (f : ℕ →. ℕ) (hf : Nat.Partrec f) : NormAttnComputable f :=
  D5_conditional_normalized Minsky.minskyUniversality f hf

end LinAttnTC

/-! ## Axiom audit -/

/-- info: 'Minsky.minskyUniversality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Minsky.minskyUniversality

/-- info: 'LinAttnTC.D5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LinAttnTC.D5

/-- info: 'LinAttnTC.D5_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LinAttnTC.D5_delta

/-- info: 'LinAttnTC.D5_normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LinAttnTC.D5_normalized
