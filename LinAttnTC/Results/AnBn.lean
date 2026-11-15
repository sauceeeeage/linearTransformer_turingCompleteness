import LinAttnTC.Results.Contrast

/-!
# One-pass recognizers: S7 and D3

Two explicit NoPE vanilla linear-attention transformers that read a string over `{a, b}` once
and answer `yes` or `no` with their next token.

* **S7** `eqT_recognizes`: a *one-layer* model recognizes the non-regular language
  `{w : #a(w) = #b(w)}`. The attention state holds the two counts; the FFN tests their
  difference for zero with the `tent` gadget.
* **D3** `anbnT_recognizes`: a *two-layer* model recognizes `aⁿbⁿ`. Layer 1 is the S7 layer.
  Layer 2 uses key `[token is a]` and value `#b so far`, so its state counts the pairs
  "a `b` somewhere before an `a`". The string is in `a*b*` exactly when that count is zero.

By S6 (`oneLayer_not_recognizes_anbn`) one layer cannot do what D3 does with two: depth buys
order sensitivity even without positional encodings.
-/

namespace LinAttnTC

open Matrix

/-! ## Vocabulary and residual coordinates -/

/-- Tokens of the recognizers. -/
inductive TokR where
  | bos
  | a
  | b
  | yes
  | no
  deriving DecidableEq, Repr

instance : FinEnum TokR :=
  FinEnum.ofNodupList [.bos, .a, .b, .yes, .no] (by intro x; cases x <;> simp) (by decide)

/-- The encoding of the alphabet `{a, b}` into tokens. -/
def encR : AB → TokR
  | .a => .a
  | .b => .b

instance : Fintype AB := ⟨⟨↑[AB.a, AB.b], by decide⟩, by intro x; cases x <;> simp⟩

instance : FinEnum AB :=
  FinEnum.ofNodupList [.a, .b] (by intro x; cases x <;> simp) (by decide)

theorem AB.sum_eq (f : AB → ℚ) : ∑ x, f x = f .a + f .b := by
  show (Multiset.map f (↑[AB.a, AB.b] : Multiset AB)).sum = _
  simp

/-- Residual-stream coordinates of the recognizers. -/
inductive DimR where
  /-- Constant `1`. -/
  | one
  /-- `1` if the token is `a`. -/
  | isA
  /-- `1` if the token is `b`. -/
  | isB
  /-- Layer-1 readout: the number of `a`s so far. -/
  | ca
  /-- Layer-1 readout: the number of `b`s so far. -/
  | cb
  /-- Layer-1 FFN output: `tent (#a − #b)`, i.e. `1` iff the counts agree. -/
  | eq
  /-- Layer-2 readout: the number of pairs "a `b` before an `a`". -/
  | p
  /-- Layer-2 FFN output: `relu (1 − p)`, i.e. `1` iff there is no such pair. -/
  | ord
  deriving DecidableEq, Repr

instance : Fintype DimR :=
  ⟨⟨↑[DimR.one, .isA, .isB, .ca, .cb, .eq, .p, .ord], by decide⟩, by intro x; cases x <;> simp⟩

instance : FinEnum DimR :=
  FinEnum.ofNodupList [.one, .isA, .isB, .ca, .cb, .eq, .p, .ord]
    (by intro x; cases x <;> simp) (by decide)

theorem DimR.sum_eq (f : DimR → ℚ) :
    ∑ d, f d = f .one + f .isA + f .isB + f .ca + f .cb + f .eq + f .p + f .ord := by
  show (Multiset.map f (↑[DimR.one, .isA, .isB, .ca, .cb, .eq, .p, .ord] : Multiset DimR)).sum = _
  simp
  ring

/-! ## The weights -/

/-- Token embedding (no positional information). -/
def embedR (τ : TokR) : Vec DimR
  | .one => 1
  | .isA => if τ = .a then 1 else 0
  | .isB => if τ = .b then 1 else 0
  | _ => 0

/-- Layer-1 head: constant key and query, value `(isA, isB)`. Its state is `(#a, #b)`. -/
def headCount : LinHead DimR Unit AB where
  WQ := fun _ d => match d with
    | .one => 1
    | _ => 0
  WK := fun _ d => match d with
    | .one => 1
    | _ => 0
  WV := fun x d => match x, d with
    | .a, .isA => 1
    | .b, .isB => 1
    | _, _ => 0
  WO := fun d x => match d, x with
    | .ca, .a => 1
    | .cb, .b => 1
    | _, _ => 0
  normalized := false

/-- Layer-1 FFN: `eq ← tent (ca − cb)`, using three ReLUs. -/
def ffnTent : FFN DimR (Fin 3) where
  W1 := fun i d => match d with
    | .ca => 1
    | .cb => -1
    | .one => ![1, 0, -1] i
    | _ => 0
  b1 := 0
  W2 := fun d i => match d with
    | .eq => ![1, -2, 1] i
    | _ => 0
  b2 := 0

/-- Layer-2 head: key `isA`, value `cb` (the number of `b`s so far, read from layer 1). -/
def headPairs : LinHead DimR Unit AB where
  WQ := fun _ d => match d with
    | .one => 1
    | _ => 0
  WK := fun _ d => match d with
    | .isA => 1
    | _ => 0
  WV := fun x d => match x, d with
    | .a, .cb => 1
    | _, _ => 0
  WO := fun d x => match d, x with
    | .p, .a => 1
    | _, _ => 0
  normalized := false

/-- Layer-2 FFN: `ord ← relu (1 − p)`, using one ReLU. -/
def ffnOrd : FFN DimR (Fin 3) where
  W1 := fun i d => match d with
    | .one => ![1, 0, 0] i
    | .p => ![-1, 0, 0] i
    | _ => 0
  b1 := 0
  W2 := fun d i => match d with
    | .ord => ![1, 0, 0] i
    | _ => 0
  b2 := 0

/-- Layer 1: count `a`s and `b`s, and test the counts for equality. -/
def layerCount : Layer DimR Unit Unit AB (Fin 3) := ⟨fun _ => .lin headCount, ffnTent⟩

/-- Layer 2: count the pairs "`b` before `a`", and test that count for zero. -/
def layerPairs : Layer DimR Unit Unit AB (Fin 3) := ⟨fun _ => .lin headPairs, ffnOrd⟩

/-- **The S7 model**: one layer. `yes` scores `eq`, `no` scores `1/2`. -/
def eqT : Transformer TokR DimR Unit Unit AB (Fin 3) where
  embed := embedR
  layers := [layerCount]
  unembed := fun τ d => match τ, d with
    | .yes, .eq => 1
    | .no, .one => 1 / 2
    | _, _ => 0

/-- **The D3 model**: two layers. `yes` scores `eq + ord`, `no` scores `3/2`. -/
def anbnT : Transformer TokR DimR Unit Unit AB (Fin 3) where
  embed := embedR
  layers := [layerCount, layerPairs]
  unembed := fun τ d => match τ, d with
    | .yes, .eq => 1
    | .yes, .ord => 1
    | .no, .one => 3 / 2
    | _, _ => 0

/-- The S7 model as a language model. One pass only, so the decoding convention is irrelevant. -/
def eqLM : RecLM TokR := eqT.toRecLM (fun _ => true) (fun _ => false)

/-- The D3 model as a language model. -/
def anbnLM : RecLM TokR := anbnT.toRecLM (fun _ => true) (fun _ => false)

theorem eqT_isVanilla : eqT.IsVanilla := by
  intro ℓ hℓ h
  simp only [eqT, List.mem_singleton] at hℓ
  subst hℓ; rfl

theorem anbnT_isVanilla : anbnT.IsVanilla := by
  intro ℓ hℓ h
  simp only [anbnT, List.mem_cons, List.not_mem_nil, or_false] at hℓ
  rcases hℓ with rfl | rfl <;> rfl

/-! ## Layer 1 -/

/-- The residual vector after layer 1, for token `τ` with (inclusive) counts `A`, `B`. -/
def out1 (τ : TokR) (A B : ℚ) : Vec DimR
  | .one => 1
  | .isA => if τ = .a then 1 else 0
  | .isB => if τ = .b then 1 else 0
  | .ca => A
  | .cb => B
  | .eq => tent (A - B)
  | .p => 0
  | .ord => 0

theorem layerCount_mem (m : LayerMem Unit Unit AB) (τ : TokR) :
    (((layerCount.forward m (embedR τ)).1 ()).S .a () = (m ()).S .a () + if τ = .a then 1 else 0) ∧
    (((layerCount.forward m (embedR τ)).1 ()).S .b () = (m ()).S .b () + if τ = .b then 1 else 0)
    := by
  constructor <;>
    simp [Layer.forward, layerCount, Head.write, LinHead.write, headCount, mulVec, dotProduct,
      DimR.sum_eq, embedR]

theorem layerCount_out (m : LayerMem Unit Unit AB) (τ : TokR) (A B : ℚ)
    (hA : ((layerCount.forward m (embedR τ)).1 ()).S .a () = A)
    (hB : ((layerCount.forward m (embedR τ)).1 ()).S .b () = B) :
    (layerCount.forward m (embedR τ)).2 = out1 τ A B := by
  set m' := (layerCount.forward m (embedR τ)).1 with hm'
  have hatt : layerCount.attend m' (embedR τ) = fun d => match d with
      | .ca => A
      | .cb => B
      | d => embedR τ d := by
    funext d
    cases d <;>
      simp [Layer.attend, layerCount, Head.read, LinHead.read, LinHead.readout, headCount,
        mulVec, dotProduct, DimR.sum_eq, AB.sum_eq, embedR, hA, hB]
  have hout : (layerCount.forward m (embedR τ)).2
      = layerCount.attend m' (embedR τ) + ffnTent.apply (layerCount.attend m' (embedR τ)) := rfl
  rw [hout, hatt]
  funext d
  cases d <;>
    simp [FFN.apply, FFN.hidden, ffnTent, mulVec, dotProduct, DimR.sum_eq, Fin.sum_univ_three,
      embedR, out1, tent]
  rw [show (1 : ℚ) + A + -B = A - B + 1 by ring, show A + -B = A - B by ring,
    show (-1 : ℚ) + A + -B = A - B - 1 by ring]
  ring

/-! ## Layer 2 -/

/-- The final residual vector of the two-layer model, for token `τ` with counts `A`, `B` and
pair count `P`. -/
def out2 (τ : TokR) (A B P : ℚ) : Vec DimR
  | .one => 1
  | .isA => if τ = .a then 1 else 0
  | .isB => if τ = .b then 1 else 0
  | .ca => A
  | .cb => B
  | .eq => tent (A - B)
  | .p => P
  | .ord => relu (1 - P)

theorem layerPairs_mem (m : LayerMem Unit Unit AB) (τ : TokR) (A B : ℚ) :
    (((layerPairs.forward m (out1 τ A B)).1 ()).S .a ()
        = (m ()).S .a () + B * if τ = .a then 1 else 0) ∧
    (((layerPairs.forward m (out1 τ A B)).1 ()).S .b () = (m ()).S .b ()) := by
  constructor <;>
    simp [Layer.forward, layerPairs, Head.write, LinHead.write, headPairs, mulVec, dotProduct,
      DimR.sum_eq, out1]

theorem layerPairs_out (m : LayerMem Unit Unit AB) (τ : TokR) (A B P : ℚ)
    (hP : ((layerPairs.forward m (out1 τ A B)).1 ()).S .a () = P) :
    (layerPairs.forward m (out1 τ A B)).2 = out2 τ A B P := by
  set m' := (layerPairs.forward m (out1 τ A B)).1 with hm'
  have hatt : layerPairs.attend m' (out1 τ A B) = fun d => match d with
      | .p => P
      | d => out1 τ A B d := by
    funext d
    cases d <;>
      simp [Layer.attend, layerPairs, Head.read, LinHead.read, LinHead.readout, headPairs,
        mulVec, dotProduct, DimR.sum_eq, AB.sum_eq, out1, hP]
  have hout : (layerPairs.forward m (out1 τ A B)).2
      = layerPairs.attend m' (out1 τ A B) + ffnOrd.apply (layerPairs.attend m' (out1 τ A B)) :=
    rfl
  rw [hout, hatt]
  funext d
  cases d <;>
    simp [FFN.apply, FFN.hidden, ffnOrd, mulVec, dotProduct, DimR.sum_eq, Fin.sum_univ_three,
      out1, out2]
  congr 1
  ring

/-! ## S7: one layer recognizes `#a = #b` -/

/-- The language of strings with as many `a`s as `b`s. It is not regular. -/
def eqLang : Language AB := {w | w.count .a = w.count .b}

/-- `{w : #a(w) = #b(w)}` is not a regular language (pumping lemma). Together with D2 this shows
that the S7 model has infinitely many reachable states: it needs unbounded precision. -/
theorem eqLang_not_regular : ¬ eqLang.IsRegular := by
  rintro ⟨σ, _, A, hA⟩
  have hx : List.replicate (Fintype.card σ) AB.a ++ List.replicate (Fintype.card σ) AB.b
      ∈ A.accepts := by
    rw [hA]
    show (List.replicate (Fintype.card σ) AB.a ++ List.replicate (Fintype.card σ) AB.b).count .a
      = (List.replicate (Fintype.card σ) AB.a ++ List.replicate (Fintype.card σ) AB.b).count .b
    simp [List.count_append, List.count_replicate]
  obtain ⟨a, b, c, hxabc, hlen, hb, hpump⟩ := A.pumping_lemma hx (by simp)
  -- `a ++ b` lies inside the block of `a`s
  have hR : List.take (a.length + b.length) (a ++ b ++ c) = a ++ b := List.take_left' (by simp)
  have hL : List.take (a.length + b.length)
      (List.replicate (Fintype.card σ) AB.a ++ List.replicate (Fintype.card σ) AB.b)
      = List.replicate (a.length + b.length) AB.a := by
    rw [List.take_append_of_le_length (by simpa using hlen), List.take_replicate,
      Nat.min_eq_left hlen]
  have hab : a ++ b = List.replicate (a.length + b.length) AB.a := by rw [← hR, ← hxabc, hL]
  have hall : ∀ y ∈ b, y = AB.a := fun y hy =>
    List.eq_of_mem_replicate (hab ▸ List.mem_append_right a hy)
  have hbb : b.count AB.b = 0 := by
    rw [List.count_eq_zero]
    intro hmem
    exact absurd (hall _ hmem) (by decide)
  have hba : 0 < b.count AB.a := by
    cases b with
    | nil => exact absurd rfl hb
    | cons y t => rw [hall y (by simp)]; simp
  -- the original word and the pumped word are both accepted
  have h1 : (a ++ b ++ c).count .a = (a ++ b ++ c).count .b := by
    have : a ++ b ++ c ∈ eqLang := by rw [← hA, ← hxabc]; exact hx
    exact this
  have h2 : (a ++ (b ++ b) ++ c).count .a = (a ++ (b ++ b) ++ c).count .b := by
    have : a ++ (b ++ b) ++ c ∈ eqLang := by
      rw [← hA]
      refine hpump (Language.append_mem_mul (Language.append_mem_mul rfl ?_) rfl)
      refine Language.mem_kstar.mpr ⟨[b, b], by simp, fun y hy => ?_⟩
      have hy' : y = b := by simpa using hy
      rw [hy']; rfl
    exact this
  simp only [List.count_append] at h1 h2
  omega

/-- The state of the S7 model after reading `bos :: w`: the attention state holds the counts. -/
theorem eqLM_read (w : List AB) :
    ∃ (m : LayerMem Unit Unit AB) (τ : TokR), (eqLM.read (.bos :: w.map encR)).1 = [m] ∧
      (m ()).S .a () = (w.count .a : ℚ) ∧ (m ()).S .b () = (w.count .b : ℚ) ∧
      (eqLM.read (.bos :: w.map encR)).2 = out1 τ (w.count .a) (w.count .b) := by
  induction w using List.reverseRecOn with
  | nil =>
    have hc : out1 .bos ((([] : List AB).count .a : ℕ) : ℚ) ((([] : List AB).count .b : ℕ) : ℚ)
        = out1 .bos 0 0 := by simp
    have hfeed := Transformer.oneLayer_feed eqT (fun _ => true) (fun _ => false) (ℓ := layerCount) rfl
      eqLM.init .bos
    obtain ⟨hA, hB⟩ := layerCount_mem (0 : LayerMem Unit Unit AB) .bos
    simp only [HeadMem.zero_S, Pi.zero_apply, Matrix.zero_apply, zero_add, reduceCtorEq,
      if_false] at hA hB
    refine ⟨(layerCount.forward 0 (embedR .bos)).1, .bos, congrArg Prod.fst hfeed, ?_, ?_, ?_⟩
    · simpa using hA
    · simpa using hB
    · rw [hc]
      exact (congrArg Prod.snd hfeed).trans (layerCount_out 0 .bos 0 0 hA hB)
  | append_singleton w x ih =>
    obtain ⟨m, τ, hm, hA, hB, -⟩ := ih
    have hread : eqLM.read (.bos :: (w ++ [x]).map encR)
        = eqLM.feed (eqLM.read (.bos :: w.map encR)) (encR x) := by
      rw [List.map_append, List.map_singleton, ← List.cons_append, RecLM.read_concat]
    have hfeed := Transformer.oneLayer_feed eqT (fun _ => true) (fun _ => false) (ℓ := layerCount) rfl
      (eqLM.read (.bos :: w.map encR)) (encR x)
    rw [show (eqLM.read (.bos :: w.map encR)).1 = [m] from hm] at hfeed
    obtain ⟨hA', hB'⟩ := layerCount_mem m (encR x)
    have hcA : (((w ++ [x]).count .a : ℕ) : ℚ)
        = (m ()).S .a () + if encR x = .a then 1 else 0 := by
      rw [hA]; cases x <;> simp [encR]
    have hcB : (((w ++ [x]).count .b : ℕ) : ℚ)
        = (m ()).S .b () + if encR x = .b then 1 else 0 := by
      rw [hB]; cases x <;> simp [encR]
    rw [hread]
    refine ⟨(layerCount.forward m (embedR (encR x))).1, encR x, congrArg Prod.fst hfeed, ?_, ?_, ?_⟩
    · rw [hcA]; exact hA'
    · rw [hcB]; exact hB'
    · exact (congrArg Prod.snd hfeed).trans
        (layerCount_out m (encR x) _ _ (hA'.trans hcA.symm) (hB'.trans hcB.symm))

theorem eqT_logits (τ : TokR) (A B : ℚ) (τ' : TokR) :
    (eqT.unembed *ᵥ out1 τ A B) τ' =
      match τ' with
      | .yes => tent (A - B)
      | .no => 1 / 2
      | _ => 0 := by
  cases τ' <;> simp [eqT, mulVec, dotProduct, DimR.sum_eq, out1]

/-- **S7.** A one-layer NoPE vanilla linear-attention transformer recognizes, in one pass, the
language `{w : #a(w) = #b(w)}`. -/
theorem eqT_recognizes : eqLM.Recognizes .bos .yes encR eqLang := by
  intro w
  obtain ⟨m, τ, -, -, -, hout⟩ := eqLM_read w
  have hlog : ∀ τ', eqLM.logits (eqLM.read (.bos :: w.map encR)) τ' =
      match τ' with
      | .yes => tent ((w.count .a : ℚ) - (w.count .b : ℚ))
      | .no => 1 / 2
      | _ => 0 := by
    intro τ'
    show (eqT.unembed *ᵥ (eqLM.read (.bos :: w.map encR)).2) τ' = _
    rw [hout, eqT_logits]
  have htent : tent ((w.count .a : ℚ) - (w.count .b : ℚ))
      = if w.count .a = w.count .b then 1 else 0 := by
    have := tent_int ((w.count .a : ℤ) - (w.count .b : ℤ))
    push_cast at this
    rw [this]
    simp [sub_eq_zero]
  show eqLM.next (eqLM.read (.bos :: w.map encR)) .bos = .yes ↔ w.count .a = w.count .b
  by_cases h : w.count .a = w.count .b
  · have hwin : StrictWinner (eqLM.logits (eqLM.read (.bos :: w.map encR))) .yes := by
      intro v hv
      rw [hlog, hlog, htent, if_pos h]
      cases v <;> first | exact absurd rfl hv | norm_num
    simp [RecLM.next, argmax_eq_of_strictWinner hwin, h]
  · have hwin : StrictWinner (eqLM.logits (eqLM.read (.bos :: w.map encR))) .no := by
      intro v hv
      rw [hlog, hlog, htent, if_neg h]
      cases v <;> first | exact absurd rfl hv | norm_num
    simp [RecLM.next, argmax_eq_of_strictWinner hwin, h]

/-! ## D3: two layers recognize `aⁿbⁿ` -/

/-- One step of the left-to-right scan: the state is (number of `b`s, number of pairs
"`b` before `a`"). -/
def scanStep (acc : ℕ × ℕ) : AB → ℕ × ℕ
  | .a => (acc.1, acc.2 + acc.1)
  | .b => (acc.1 + 1, acc.2)

/-- The number of pairs of positions `j < i` with `w j = b` and `w i = a`. -/
def pairs (w : List AB) : ℕ := (w.foldl scanStep (0, 0)).2

theorem scan_fst (w : List AB) : (w.foldl scanStep (0, 0)).1 = w.count .b := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases x <;> simp [scanStep, ih]

theorem pairs_append_a (w : List AB) : pairs (w ++ [.a]) = pairs w + w.count .b := by
  simp [pairs, List.foldl_append, scanStep, scan_fst]

theorem pairs_append_b (w : List AB) : pairs (w ++ [.b]) = pairs w := by
  simp [pairs, List.foldl_append, scanStep]

/-- A string has no "`b` before `a`" pair exactly when it is of the form `a*b*`. -/
theorem pairs_eq_zero_iff (w : List AB) :
    pairs w = 0 ↔ w = List.replicate (w.count .a) .a ++ List.replicate (w.count .b) .b := by
  induction w using List.reverseRecOn with
  | nil => simp [pairs]
  | append_singleton w x ih =>
    cases x with
    | a =>
      rw [pairs_append_a]
      have hca : (w ++ [AB.a]).count .a = w.count .a + 1 := by simp
      have hcb : (w ++ [AB.a]).count .b = w.count .b := by simp
      rw [hca, hcb]
      constructor
      · intro h
        have hp : pairs w = 0 := by omega
        have hb : w.count .b = 0 := by omega
        have hw := ih.mp hp
        rw [hb] at hw ⊢
        simp only [List.replicate_zero, List.append_nil] at hw ⊢
        rw [List.replicate_succ', ← hw]
      · intro h
        have hb : w.count .b = 0 := by
          by_contra hne
          obtain ⟨n, hn⟩ := Nat.exists_eq_add_one_of_ne_zero hne
          rw [hn, List.replicate_succ' (n := n) (a := AB.b), ← List.append_assoc] at h
          have := congrArg List.getLast? h
          simp at this
        rw [hb] at h ⊢
        simp only [List.replicate_zero, List.append_nil, List.replicate_succ'] at h
        have hw : w = List.replicate (w.count .a) .a := List.append_cancel_right h
        have : pairs w = 0 := ih.mpr (by rw [hb]; simpa using hw)
        omega
    | b =>
      rw [pairs_append_b]
      have hca : (w ++ [AB.b]).count .a = w.count .a := by simp
      have hcb : (w ++ [AB.b]).count .b = w.count .b + 1 := by simp
      rw [hca, hcb, ih, List.replicate_succ', ← List.append_assoc]
      constructor
      · intro h; rw [← h]
      · intro h; exact List.append_cancel_right h

/-- `aⁿbⁿ` is: equal counts, and no "`b` before `a`" pair. -/
theorem mem_anbn_iff (w : List AB) : w ∈ anbn ↔ w.count .a = w.count .b ∧ pairs w = 0 := by
  constructor
  · rintro ⟨n, rfl⟩
    have ha : (List.replicate n AB.a ++ List.replicate n AB.b).count .a = n := by
      simp [List.count_replicate]
    have hb : (List.replicate n AB.a ++ List.replicate n AB.b).count .b = n := by
      simp [List.count_replicate]
    refine ⟨by rw [ha, hb], ?_⟩
    rw [pairs_eq_zero_iff, ha, hb]
  · rintro ⟨hc, hp⟩
    refine ⟨w.count .a, ?_⟩
    have := (pairs_eq_zero_iff w).mp hp
    rwa [← hc] at this

/-- In a two-layer model, feeding a token runs it through both layers in turn. -/
theorem anbnLM_feed (s : anbnLM.State) (m₁ m₂ : LayerMem Unit Unit AB) (hs : s.1 = [m₁, m₂])
    (τ : TokR) :
    anbnLM.feed s τ
      = ([(layerCount.forward m₁ (embedR τ)).1,
          (layerPairs.forward m₂ (layerCount.forward m₁ (embedR τ)).2).1],
          (layerPairs.forward m₂ (layerCount.forward m₁ (embedR τ)).2).2) := by
  simp [anbnLM, Transformer.toRecLM, Transformer.forward, anbnT, stackForward, hs]

/-- One token through the two-layer model: the counts and the pair count are updated. -/
theorem anbnLM_step (s : anbnLM.State) (m₁ m₂ : LayerMem Unit Unit AB) (hs : s.1 = [m₁, m₂])
    (A B P : ℚ) (hA : (m₁ ()).S .a () = A) (hB : (m₁ ()).S .b () = B)
    (hP : (m₂ ()).S .a () = P) (τ : TokR) (A' B' P' : ℚ)
    (hA' : A' = A + if τ = .a then 1 else 0) (hB' : B' = B + if τ = .b then 1 else 0)
    (hP' : P' = P + B' * if τ = .a then 1 else 0) :
    ∃ m₁' m₂' : LayerMem Unit Unit AB, (anbnLM.feed s τ).1 = [m₁', m₂'] ∧
      (m₁' ()).S .a () = A' ∧ (m₁' ()).S .b () = B' ∧ (m₂' ()).S .a () = P' ∧
      (anbnLM.feed s τ).2 = out2 τ A' B' P' := by
  obtain ⟨h1a, h1b⟩ := layerCount_mem m₁ τ
  rw [hA, ← hA'] at h1a
  rw [hB, ← hB'] at h1b
  have hout1 := layerCount_out m₁ τ A' B' h1a h1b
  rw [anbnLM_feed s m₁ m₂ hs, hout1]
  obtain ⟨h2a, -⟩ := layerPairs_mem m₂ τ A' B'
  rw [hP, ← hP'] at h2a
  exact ⟨_, _, rfl, h1a, h1b, h2a, layerPairs_out m₂ τ A' B' P' h2a⟩

/-- The state of the D3 model after reading `bos :: w`: layer 1 holds the counts, layer 2 holds
the number of "`b` before `a`" pairs. -/
theorem anbnLM_read (w : List AB) :
    ∃ (m₁ m₂ : LayerMem Unit Unit AB) (τ : TokR),
      (anbnLM.read (.bos :: w.map encR)).1 = [m₁, m₂] ∧
      (m₁ ()).S .a () = (w.count .a : ℚ) ∧ (m₁ ()).S .b () = (w.count .b : ℚ) ∧
      (m₂ ()).S .a () = (pairs w : ℚ) ∧
      (anbnLM.read (.bos :: w.map encR)).2 = out2 τ (w.count .a) (w.count .b) (pairs w) := by
  induction w using List.reverseRecOn with
  | nil =>
    obtain ⟨m₁', m₂', h1, h2, h3, h4, h5⟩ :=
      anbnLM_step anbnLM.init 0 0 rfl 0 0 0 rfl rfl rfl .bos 0 0 0 (by simp) (by simp) (by simp)
    have hc : out2 .bos ((([] : List AB).count .a : ℕ) : ℚ) ((([] : List AB).count .b : ℕ) : ℚ)
        ((pairs [] : ℕ) : ℚ) = out2 .bos 0 0 0 := by simp [pairs]
    refine ⟨m₁', m₂', .bos, h1, by simpa using h2, by simpa using h3, by simpa [pairs] using h4, ?_⟩
    rw [hc]
    exact h5
  | append_singleton w x ih =>
    obtain ⟨m₁, m₂, τ, hm, hA, hB, hP, -⟩ := ih
    have hread : anbnLM.read (.bos :: (w ++ [x]).map encR)
        = anbnLM.feed (anbnLM.read (.bos :: w.map encR)) (encR x) := by
      rw [List.map_append, List.map_singleton, ← List.cons_append, RecLM.read_concat]
    rw [hread]
    obtain ⟨m₁', m₂', h1, h2, h3, h4, h5⟩ :=
      anbnLM_step _ m₁ m₂ hm _ _ _ hA hB hP (encR x)
        ((w ++ [x]).count .a) ((w ++ [x]).count .b) (pairs (w ++ [x]))
        (by cases x <;> simp [encR]) (by cases x <;> simp [encR])
        (by cases x <;> simp [encR, pairs_append_a, pairs_append_b])
    exact ⟨m₁', m₂', encR x, h1, h2, h3, h4, h5⟩

theorem anbnT_logits (τ : TokR) (A B P : ℚ) (τ' : TokR) :
    (anbnT.unembed *ᵥ out2 τ A B P) τ' =
      match τ' with
      | .yes => tent (A - B) + relu (1 - P)
      | .no => 3 / 2
      | _ => 0 := by
  cases τ' <;> simp [anbnT, mulVec, dotProduct, DimR.sum_eq, out2]

/-- **D3.** A two-layer NoPE vanilla linear-attention transformer recognizes `aⁿbⁿ` in one
pass. (By S6, no one-layer model of this kind can.) -/
theorem anbnT_recognizes : anbnLM.Recognizes .bos .yes encR anbn := by
  intro w
  obtain ⟨m₁, m₂, τ, -, -, -, -, hout⟩ := anbnLM_read w
  have hlog : ∀ τ', anbnLM.logits (anbnLM.read (.bos :: w.map encR)) τ' =
      match τ' with
      | .yes => tent ((w.count .a : ℚ) - (w.count .b : ℚ)) + relu (1 - (pairs w : ℚ))
      | .no => 3 / 2
      | _ => 0 := by
    intro τ'
    show (anbnT.unembed *ᵥ (anbnLM.read (.bos :: w.map encR)).2) τ' = _
    rw [hout, anbnT_logits]
  have htent : tent ((w.count .a : ℚ) - (w.count .b : ℚ))
      = if w.count .a = w.count .b then 1 else 0 := by
    have := tent_int ((w.count .a : ℤ) - (w.count .b : ℤ))
    push_cast at this
    rw [this]
    simp [sub_eq_zero]
  have hrelu := relu_zero_test (pairs w)
  show anbnLM.next (anbnLM.read (.bos :: w.map encR)) .bos = .yes ↔ w ∈ anbn
  rw [mem_anbn_iff]
  by_cases h : w.count .a = w.count .b ∧ pairs w = 0
  · have hwin : StrictWinner (anbnLM.logits (anbnLM.read (.bos :: w.map encR))) .yes := by
      intro v hv
      rw [hlog, hlog, htent, hrelu, if_pos h.1, if_pos h.2]
      cases v <;> first | exact absurd rfl hv | norm_num
    simp [RecLM.next, argmax_eq_of_strictWinner hwin, h]
  · have hwin : StrictWinner (anbnLM.logits (anbnLM.read (.bos :: w.map encR))) .no := by
      intro v hv
      rw [hlog, hlog, htent, hrelu]
      have hle : ((if w.count .a = w.count .b then (1 : ℚ) else 0)
          + if pairs w = 0 then 1 else 0) ≤ 1 := by
        by_cases h1 : w.count .a = w.count .b <;> by_cases h2 : pairs w = 0 <;>
          simp [h1, h2] at h ⊢
      cases v with
      | no => exact absurd rfl hv
      | yes =>
        show ((if w.count .a = w.count .b then (1 : ℚ) else 0) + if pairs w = 0 then 1 else 0)
          < 3 / 2
        linarith
      | _ => norm_num
    simp [RecLM.next, argmax_eq_of_strictWinner hwin, h]

end LinAttnTC
