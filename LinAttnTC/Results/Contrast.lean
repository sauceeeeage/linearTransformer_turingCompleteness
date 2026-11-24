import LinAttnTC.Model.Transformer
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic

/-!
# Structure and contrast results: S5, S6, D1, D2

These results show what breaks without each ingredient of the main theorem.

* **S5** `oneLayer_mem_perm`: in a one-layer NoPE linear-attention model, the attention memory
  after a prompt depends only on the token counts (it is invariant under permuting the prompt).
* **S6** `oneLayer_not_recognizes_anbn`: so such a model, in one pass, cannot recognize `aⁿbⁿ`:
  `aabb` and `abab` have the same counts and the same last token.
* **D1** `ramReachable_finite`: a delta-rule RAM (`α = β = 1`, one-hot keys, values from a finite
  set) has finitely many reachable states.
* **D2** `regular_of_finite_reachable`: if a model's reachable states form a finite set (finite
  precision), then the prompts it accepts form a regular language.

Together D1 and D2 say that a Qwenputer-style RAM, as built, is a finite automaton: without
unbounded precision the "symbolic machine" inside the network is finite.
-/

namespace LinAttnTC

open Matrix

variable {V D H K Vd Hid : Type}

/-! ## One-pass recognition -/

namespace RecLM

variable [FinEnum V] (M : RecLM V)

/-- One-pass acceptance: after reading `bos :: w`, the greedy next token is `yes`. -/
def Accepts (bos yes : V) (w : List V) : Prop := M.predict bos w = yes

/-- The model recognizes the language `Lang` over the alphabet `α` (encoded into tokens by
`enc`) in one pass. -/
def Recognizes {α : Type} (bos yes : V) (enc : α → V) (Lang : Language α) : Prop :=
  ∀ w : List α, M.Accepts bos yes (w.map enc) ↔ w ∈ Lang

end RecLM

/-- **One-pass recognition ignores the decoding convention.** `Recognizes` looks only at the
greedy next token after the prompt (`RecLM.predict`), never at `stop` or `isOut`. So the choice
`stop := fun _ => true`, `isOut := fun _ => false` in S7 and D3 is immaterial: any other choice
states the same thing. (The proof is `Iff.rfl`: the two sides are equal by definition.) -/
theorem Transformer.recognizes_toRecLM_iff [FinEnum V] [Fintype D] [Fintype H] [Fintype K]
    [DecidableEq K] [Fintype Vd] [Fintype Hid] (T : Transformer V D H K Vd Hid)
    (stop isOut stop' isOut' : V → Bool) {α : Type} (bos yes : V) (enc : α → V)
    (Lang : Language α) :
    (T.toRecLM stop isOut).Recognizes bos yes enc Lang ↔
      (T.toRecLM stop' isOut').Recognizes bos yes enc Lang :=
  Iff.rfl

/-! ## S5: one layer, NoPE, linear attention only sees token counts -/

section S5

variable [Fintype D] [Fintype H] [Fintype K] [DecidableEq K] [Fintype Vd] [Fintype Hid]

/-- The key a head computes from a residual vector. -/
def Head.keyOf : Head D K Vd → Vec D → Vec K
  | .lin h, x => h.WK *ᵥ x
  | .delta h, x => h.WK *ᵥ x

/-- The value a head computes from a residual vector. -/
def Head.valOf : Head D K Vd → Vec D → Vec Vd
  | .lin h, x => h.WV *ᵥ x
  | .delta h, x => h.WV *ᵥ x

omit [Fintype Vd] in
theorem Head.write_of_isLinear {hd : Head D K Vd} (h : hd.IsLinear) (m : HeadMem K Vd)
    (x : Vec D) :
    hd.write m x = ⟨m.S + vecMulVec (hd.valOf x) (hd.keyOf x), m.z + hd.keyOf x⟩ := by
  cases hd with
  | lin lh => rfl
  | delta dh => exact absurd h (by simp [Head.IsLinear])

variable (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool)

/-- The memory of a one-layer linear model after reading the tokens `p` from memory `m`:
each head has accumulated the sum of `v kᵀ` and the sum of `k` over the tokens. -/
theorem oneLayer_feedAll_mem {ℓ : Layer D H K Vd Hid} (hT : T.layers = [ℓ])
    (hlin : T.IsLinear) (p : List V) (s : (T.toRecLM stop isOut).State)
    (m : LayerMem H K Vd) (hs : s.1 = [m]) :
    ((T.toRecLM stop isOut).feedAll s p).1
      = [fun h => ⟨(m h).S + (p.map fun τ =>
            vecMulVec ((ℓ.heads h).valOf (T.embed τ)) ((ℓ.heads h).keyOf (T.embed τ))).sum,
          (m h).z + (p.map fun τ => (ℓ.heads h).keyOf (T.embed τ)).sum⟩] := by
  induction p generalizing s m with
  | nil => simp [hs]
  | cons τ p ih =>
    have hℓ : ∀ h, (ℓ.heads h).IsLinear := hlin ℓ (by simp [hT])
    rw [RecLM.feedAll_cons, ih _ _ (by rw [T.oneLayer_feed stop isOut hT])]
    congr 1
    funext h
    simp only [hs, List.headD_cons, Layer.forward, Head.write_of_isLinear (hℓ h), List.map_cons,
      List.sum_cons, add_assoc]

/-- **S5.** In a one-layer NoPE linear-attention transformer (vanilla or normalized), the
attention memory after reading a prompt depends only on the token counts: permuting the prompt
does not change it. -/
theorem oneLayer_mem_perm {ℓ : Layer D H K Vd Hid} (hT : T.layers = [ℓ]) (hlin : T.IsLinear)
    {p₁ p₂ : List V} (hp : p₁.Perm p₂) :
    ((T.toRecLM stop isOut).read p₁).1 = ((T.toRecLM stop isOut).read p₂).1 := by
  have h0 : (T.toRecLM stop isOut).init.1 = [0] := by
    simp [Transformer.toRecLM, Transformer.initMem, hT]
  rw [RecLM.read, RecLM.read, oneLayer_feedAll_mem T stop isOut hT hlin p₁ _ 0 h0,
    oneLayer_feedAll_mem T stop isOut hT hlin p₂ _ 0 h0]
  congr 1
  funext h
  rw [(hp.map _).sum_eq, (hp.map _).sum_eq]

/-- **S6 (state form).** Two prompts with the same token counts and the same last token put a
one-layer NoPE linear-attention transformer in exactly the same state (memory and output
vector), hence give the same logits. -/
theorem oneLayer_read_perm {ℓ : Layer D H K Vd Hid} (hT : T.layers = [ℓ]) (hlin : T.IsLinear)
    {p₁ p₂ : List V} (hp : p₁.Perm p₂) (τ : V) :
    (T.toRecLM stop isOut).read (p₁ ++ [τ]) = (T.toRecLM stop isOut).read (p₂ ++ [τ]) := by
  have hmem := oneLayer_mem_perm T stop isOut hT hlin (hp.append_right [τ])
  rw [RecLM.read_concat, RecLM.read_concat] at hmem ⊢
  rw [T.oneLayer_feed stop isOut hT] at hmem ⊢
  rw [T.oneLayer_feed stop isOut hT] at hmem ⊢
  simp only [List.cons.injEq, and_true] at hmem
  rw [hmem]

end S5

/-! ## S6: a one-layer model cannot recognize `aⁿbⁿ` -/

/-- A two-letter alphabet. -/
inductive AB where
  | a
  | b
  deriving DecidableEq, Repr

/-- The language `aⁿbⁿ`. -/
def anbn : Language AB := {w | ∃ n : ℕ, w = List.replicate n AB.a ++ List.replicate n AB.b}

theorem aabb_mem_anbn : [AB.a, AB.a, AB.b, AB.b] ∈ anbn := ⟨2, rfl⟩

theorem abab_not_mem_anbn : [AB.a, AB.b, AB.a, AB.b] ∉ anbn := by
  rintro ⟨n, hn⟩
  have hlen := congrArg List.length hn
  simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate]
    at hlen
  obtain rfl : n = 2 := by omega
  simp [List.replicate] at hn

section S6

variable [FinEnum V] [Fintype D] [Fintype H] [Fintype K] [DecidableEq K] [Fintype Vd]
  [Fintype Hid]

/-- **S6.** No one-layer NoPE linear-attention transformer recognizes `aⁿbⁿ` in one pass,
whatever the token encoding: `aabb` and `abab` have the same counts and the same last token, so
the model is in the same state after reading either. -/
theorem oneLayer_not_recognizes_anbn (T : Transformer V D H K Vd Hid) (stop isOut : V → Bool)
    {ℓ : Layer D H K Vd Hid} (hT : T.layers = [ℓ]) (hlin : T.IsLinear) (bos yes : V)
    (enc : AB → V) :
    ¬ (T.toRecLM stop isOut).Recognizes bos yes enc anbn := by
  intro hrec
  have hstate : (T.toRecLM stop isOut).read (bos :: [AB.a, AB.a, AB.b, AB.b].map enc)
      = (T.toRecLM stop isOut).read (bos :: [AB.a, AB.b, AB.a, AB.b].map enc) := by
    have hperm : [bos, enc AB.a, enc AB.a, enc AB.b].Perm [bos, enc AB.a, enc AB.b, enc AB.a] :=
      ((List.Perm.swap _ _ _).cons _).cons _
    exact oneLayer_read_perm T stop isOut hT hlin hperm (enc AB.b)
  have h1 := (hrec [AB.a, AB.a, AB.b, AB.b]).mpr aabb_mem_anbn
  have h2 : (T.toRecLM stop isOut).Accepts bos yes ([AB.a, AB.b, AB.a, AB.b].map enc) := by
    unfold RecLM.Accepts RecLM.predict at h1 ⊢
    rw [← hstate]; exact h1
  exact abab_not_mem_anbn ((hrec _).mp h2)

end S6

/-! ## D1: a delta-rule RAM has finitely many reachable states -/

section D1

variable [Fintype K] [DecidableEq K]

/-- The attention states reachable from the empty memory by delta-rule writes with
`α = β = 1`, one-hot keys, and values taken from the set `vals`. -/
inductive RamReachable (vals : Set (Vec Vd)) : Matrix Vd K ℚ → Prop
  /-- The empty memory is reachable. -/
  | zero : RamReachable vals 0
  /-- Writing a value from `vals` at a one-hot key keeps the state reachable. -/
  | write {S : Matrix Vd K ℚ} (r : K) (v : Vec Vd) (hv : v ∈ vals) :
      RamReachable vals S → RamReachable vals (deltaUpdate 1 1 S (Pi.single r 1) v)

/-- Every slot (column) of a reachable RAM state is either still empty or holds one of the
values. -/
theorem RamReachable.col_mem {vals : Set (Vec Vd)} {S : Matrix Vd K ℚ}
    (h : RamReachable vals S) (j : K) : (fun i => S i j) ∈ insert (0 : Vec Vd) vals := by
  induction h with
  | zero => left; rfl
  | @write S r v hv _ ih =>
    by_cases hj : j = r
    · right
      have : (fun i => deltaUpdate 1 1 S (Pi.single r 1) v i j) = v := by
        funext i; simp [deltaUpdate_onehot, hj]
      rw [this]; exact hv
    · have : (fun i => deltaUpdate 1 1 S (Pi.single r 1) v i j) = fun i => S i j := by
        funext i; simp [deltaUpdate_onehot, hj]
      rw [this]; exact ih

/-- **D1.** A delta-rule RAM whose values come from a finite set has finitely many reachable
states: at most `(|vals| + 1) ^ |K|`. -/
theorem ramReachable_finite (vals : Set (Vec Vd)) (hvals : vals.Finite) :
    {S : Matrix Vd K ℚ | RamReachable vals S}.Finite := by
  let col : Matrix Vd K ℚ → (K → Vec Vd) := fun S j i => S i j
  have hcol : Function.Injective col := fun S S' h => by
    ext i j; exact congrFun (congrFun h j) i
  have hpi : (Set.pi Set.univ fun _ : K => insert (0 : Vec Vd) vals).Finite :=
    Set.Finite.pi fun _ => hvals.insert 0
  refine (hpi.preimage hcol.injOn).subset fun S hS => ?_
  show col S ∈ Set.pi Set.univ fun _ : K => insert (0 : Vec Vd) vals
  intro j _
  exact hS.col_mem j

end D1

/-! ## D2: finitely many reachable states means a regular language -/

section D2

/-- **D2.** If only finitely many states of a recurrent language model are reachable from `s₀`
(as happens with finite precision), then for *any* acceptance criterion `acc` on states, the
set of token strings it accepts is a regular language. The DFA's states are the reachable states
of the model. -/
theorem regular_of_finite_reachable (M : RecLM V) (s₀ : M.State)
    (hfin : {s : M.State | ∃ w : List V, M.feedAll s₀ w = s}.Finite) (acc : M.State → Prop) :
    Language.IsRegular {w : List V | acc (M.feedAll s₀ w)} := by
  classical
  let σ : Type := {s : M.State // ∃ w : List V, M.feedAll s₀ w = s}
  have : Fintype σ := hfin.fintype
  let A : DFA V σ :=
    { step := fun s a => ⟨M.feed s.1 a, by
        obtain ⟨w, hw⟩ := s.2
        exact ⟨w ++ [a], by rw [RecLM.feedAll_append, hw]; rfl⟩⟩
      start := ⟨s₀, [], rfl⟩
      accept := {s | acc s.1} }
  have heval : ∀ (w : List V) (s : σ), (A.evalFrom s w).1 = M.feedAll s.1 w := by
    intro w
    induction w with
    | nil => intro s; rfl
    | cons a w ih => intro s; rw [DFA.evalFrom_cons, ih]; rfl
  refine ⟨σ, inferInstance, A, ?_⟩
  ext w
  rw [DFA.mem_accepts]
  show acc (A.evalFrom A.start w).1 ↔ acc (M.feedAll s₀ w)
  rw [heval]

/-- **D2 (one-pass acceptance form).** If a model has finitely many reachable states, then the
set of prompts `w` it accepts in one pass (greedy next token after `bos :: w` is `yes`) is a
regular language. -/
theorem accepts_regular_of_finite_reachable [FinEnum V] (M : RecLM V) (bos yes : V)
    (hfin : {s : M.State | ∃ w : List V, M.feedAll (M.feed M.init bos) w = s}.Finite) :
    Language.IsRegular {w : List V | M.Accepts bos yes w} :=
  regular_of_finite_reachable M (M.feed M.init bos) hfin fun s => M.next s bos = yes

end D2

end LinAttnTC
