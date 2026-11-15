import LinAttnTC.Model.RecLM
import LinAttnTC.Machine.Counter

/-!
# The counter-layer interface: one machine step is one token

This file sets up the correspondence of CLAUDE.md §4.1–§4.4 and proves the run-level theorem
**once**, for any recurrent language model:

> feed spec + decide spec + stop spec  ⟹  `StateTransition.Respects`  ⟹  same halting
> behaviour and same output.

Each route (A: vanilla, B: delta rule, C: normalized) then only has to supply a representation
predicate `Rep` and prove the three specs (`Simulates`).

## Tokens

`Tok.step ℓ op` means "the machine has just moved to instruction `ℓ`, and the move did `op`".
The prompt for input `n` is `bos aⁿ`; `bos` and `a` count as label `start`, with ops `noop` and
`inc 0`. So each `a` loads one unit of input into counter `0`.
-/

namespace LinAttnTC

/-! ## Operations and tokens -/

/-- The effect of one machine move on the counters and the output. -/
inductive Op (k : ℕ) where
  /-- Nothing changes (the zero branch of a `jzdec`). -/
  | noop
  /-- Counter `r` goes up by one. -/
  | inc (r : Fin k)
  /-- Counter `r` goes down by one (only ever used when it is positive). -/
  | dec (r : Fin k)
  /-- One unit of output. -/
  | emit
  deriving DecidableEq, Repr

/-- The vocabulary: `bos`, the unary input symbol `a`, and one token per (label, op) pair. -/
inductive Tok (k : ℕ) (L : Type) where
  /-- Beginning of sequence. -/
  | bos
  /-- The unary input symbol. -/
  | a
  /-- "The machine has just moved to instruction `ℓ`, and the move did `op`." -/
  | step (ℓ : L) (op : Op k)
  deriving DecidableEq, Repr

variable {k : ℕ} {L : Type}

namespace Op

/-- Apply an op to the counters. -/
def apply : Op k → (Fin k → ℕ) → (Fin k → ℕ)
  | noop, c => c
  | inc r, c => Function.update c r (c r + 1)
  | dec r, c => Function.update c r (c r - 1)
  | emit, c => c

/-- An op is legal for counters `c` unless it decrements a counter that is zero. -/
def Legal : Op k → (Fin k → ℕ) → Prop
  | dec r, c => 0 < c r
  | _, _ => True

/-- The op is `emit`. -/
def isEmit : Op k → Bool
  | emit => true
  | _ => false

/-- Enumeration of `Op k`, to make the vocabulary a `FinEnum`. -/
def equivSum (k : ℕ) : Op k ≃ Unit ⊕ Fin k ⊕ Fin k ⊕ Unit where
  toFun
    | noop => .inl ()
    | inc r => .inr (.inl r)
    | dec r => .inr (.inr (.inl r))
    | emit => .inr (.inr (.inr ()))
  invFun
    | .inl _ => noop
    | .inr (.inl r) => inc r
    | .inr (.inr (.inl r)) => dec r
    | .inr (.inr (.inr _)) => emit
  left_inv := by rintro (_ | _ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | _ | _) <;> rfl

instance : FinEnum (Op k) := ⟨_, (equivSum k).trans FinEnum.equiv⟩

end Op

namespace Tok

/-- Enumeration of `Tok k L`. -/
def equivSum (k : ℕ) (L : Type) : Tok k L ≃ Unit ⊕ Unit ⊕ (L × Op k) where
  toFun
    | bos => .inl ()
    | a => .inr (.inl ())
    | step ℓ op => .inr (.inr (ℓ, op))
  invFun
    | .inl _ => bos
    | .inr (.inl _) => a
    | .inr (.inr (ℓ, op)) => step ℓ op
  left_inv := by rintro (_ | _ | _) <;> rfl
  right_inv := by rintro (_ | _ | ⟨_, _⟩) <;> rfl

instance [FinEnum L] : FinEnum (Tok k L) := ⟨_, (equivSum k L).trans FinEnum.equiv⟩

/-- The op a token performs. `bos` does nothing; `a` increments counter `0`. -/
def op [NeZero k] : Tok k L → Op k
  | bos => .noop
  | a => .inc 0
  | step _ o => o

/-- The label a token stands at. `bos` and `a` count as the start label. -/
def label (start : L) : Tok k L → L
  | bos => start
  | a => start
  | step ℓ _ => ℓ

end Tok

/-! ## The machine's moves as tokens -/

namespace CounterMachine

/-- The token naming the machine's next move from label `ℓ` with counters `c`;
`none` exactly when the instruction at `ℓ` is `halt`. -/
def nextTok (M : CounterMachine k L) (ℓ : L) (c : Fin k → ℕ) : Option (Tok k L) :=
  match M.prog ℓ with
  | .inc r ℓ' => some (.step ℓ' (.inc r))
  | .jzdec r z p => if c r = 0 then some (.step z .noop) else some (.step p (.dec r))
  | .out ℓ' => some (.step ℓ' .emit)
  | .halt => none

theorem nextTok_eq_none (M : CounterMachine k L) {ℓ : L} {c : Fin k → ℕ} :
    M.nextTok ℓ c = none ↔ M.prog ℓ = .halt := by
  unfold nextTok
  cases M.prog ℓ with
  | jzdec r z p => by_cases h : c r = 0 <;> simp [h]
  | _ => simp

variable [NeZero k] (M : CounterMachine k L)

/-- The configuration reached by performing the move named by the token `τ`. -/
def applyTok (c : Cfg k L) (τ : Tok k L) : Cfg k L :=
  ⟨τ.label M.start, τ.op.apply c.regs, c.outCount + if τ.op.isEmit then 1 else 0⟩

/-- A machine step is: pick the next token, then perform the move it names. -/
theorem step_eq (c : Cfg k L) :
    M.step c = (M.nextTok c.label c.regs).map (M.applyTok c) := by
  unfold step nextTok
  cases M.prog c.label with
  | inc r ℓ' => rfl
  | jzdec r z p => by_cases h : c.regs r = 0 <;> simp [h, applyTok, Tok.label, Tok.op, Op.apply,
      Op.isEmit]
  | out ℓ' => rfl
  | halt => rfl

/-- The machine only ever names legal moves (it decrements only positive counters), and never
names `bos`. -/
theorem nextTok_legal {ℓ : L} {c : Fin k → ℕ} {τ : Tok k L} (h : M.nextTok ℓ c = some τ) :
    τ.op.Legal c ∧ τ ≠ .bos := by
  unfold nextTok at h
  cases hp : M.prog ℓ with
  | inc r ℓ' => rw [hp] at h; cases h; exact ⟨trivial, by simp⟩
  | jzdec r z p =>
    rw [hp] at h
    by_cases hc : c r = 0
    · simp only [hc, if_true, Option.some.injEq] at h; subst h; exact ⟨trivial, by simp⟩
    · simp only [hc, if_false, Option.some.injEq] at h; subst h
      exact ⟨Nat.pos_of_ne_zero hc, by simp⟩
  | out ℓ' => rw [hp] at h; cases h; exact ⟨trivial, by simp⟩
  | halt => rw [hp] at h; cases h

end CounterMachine

/-! ## The interface -/

section Interface

variable [NeZero k] [FinEnum L]

/-- **The counter-layer interface.** The language model `T` simulates the counter machine `M`
through the representation predicate `Rep`, where `Rep s τ c` reads
"`s` is a state of `T` whose last token is `τ` and which represents the counters `c`". -/
structure Simulates (M : CounterMachine k L) (T : RecLM (Tok k L))
    (Rep : T.State → Tok k L → (Fin k → ℕ) → Prop) : Prop where
  /-- After reading `bos`, the state represents all-zero counters. -/
  rep_bos : Rep (T.feed T.init .bos) .bos 0
  /-- **Feed spec.** Appending a (legal, non-`bos`) token updates the represented counters by
  that token's op. -/
  feed_spec : ∀ {s : T.State} {τ : Tok k L} {c : Fin k → ℕ} (τ' : Tok k L),
    Rep s τ c → τ'.op.Legal c → τ' ≠ .bos → Rep (T.feed s τ') τ' (τ'.op.apply c)
  /-- **Decide spec.** The logits have a strict winner, and it is the machine's next token. -/
  decide_spec : ∀ {s : T.State} {τ τ' : Tok k L} {c : Fin k → ℕ},
    Rep s τ c → M.nextTok (τ.label M.start) c = some τ' → StrictWinner (T.logits s) τ'
  /-- **Stop spec.** Stop tokens are exactly the tokens whose label is a `halt` instruction. -/
  stop_spec : ∀ τ : Tok k L, T.stop τ = true ↔ M.prog (τ.label M.start) = .halt
  /-- Output tokens are exactly the tokens whose op is `emit`. -/
  out_spec : ∀ τ : Tok k L, T.isOut τ = τ.op.isEmit

/-- The simulation relation between machine configurations and decoding configurations:
same label, the state represents the counters, same output count. -/
def SimRel (M : CounterMachine k L) (T : RecLM (Tok k L))
    (Rep : T.State → Tok k L → (Fin k → ℕ) → Prop) (c : Cfg k L) (st : T.DecState) : Prop :=
  st.last.label M.start = c.label ∧ Rep st.s st.last c.regs ∧ st.nOut = c.outCount

variable {M : CounterMachine k L} {T : RecLM (Tok k L)}
  {Rep : T.State → Tok k L → (Fin k → ℕ) → Prop}

/-- **One machine step is one generated token.** If the specs hold, the decoding loop respects
the machine's step function: whenever the machine steps, the model generates exactly one token
and the relation is preserved; whenever the machine halts, the model stops. -/
theorem Simulates.respects (h : Simulates M T Rep) :
    StateTransition.Respects M.step T.step (SimRel M T Rep) := by
  intro c st hR
  obtain ⟨hlab, hrep, hout⟩ := hR
  rw [M.step_eq]
  cases hτ : M.nextTok c.label c.regs with
  | none =>
    have hhalt : M.prog c.label = .halt := (M.nextTok_eq_none).mp hτ
    have hstop : T.stop st.last = true := (h.stop_spec _).mpr (by rw [hlab]; exact hhalt)
    simp [RecLM.step, hstop]
  | some τ' =>
    have hne : M.prog c.label ≠ .halt := by
      intro hh; rw [(M.nextTok_eq_none).mpr hh] at hτ; cases hτ
    have hstop : ¬ (T.stop st.last = true) := by
      intro hs; exact hne (by rw [← hlab]; exact (h.stop_spec _).mp hs)
    have hτ' : M.nextTok (st.last.label M.start) c.regs = some τ' := by rw [hlab]; exact hτ
    have hnext : T.next st.s st.last = τ' :=
      argmax_eq_of_strictWinner (h.decide_spec hrep hτ') _
    obtain ⟨hlegal, hbos⟩ := M.nextTok_legal hτ
    refine ⟨⟨T.feed st.s τ', τ', st.nOut + if T.isOut τ' then 1 else 0⟩, ⟨rfl, ?_, ?_⟩, ?_⟩
    · exact h.feed_spec τ' hrep hlegal hbos
    · simp [CounterMachine.applyTok, h.out_spec, hout]
    · apply Relation.TransGen.single
      simp [RecLM.step, hstop, hnext]

omit [FinEnum L] in
/-- After reading the prompt `bos aⁿ`, the model is in a configuration related to the machine's
initial configuration on input `n`. -/
theorem Simulates.start (h : Simulates M T Rep) (n : ℕ) :
    SimRel M T Rep (M.init n) (T.start .bos (List.replicate n .a)) := by
  have key : ∀ n : ℕ, ∃ τ : Tok k L, (τ = .bos ∨ τ = .a) ∧
      (Tok.bos :: List.replicate n Tok.a).getLast? = some τ ∧
      Rep (T.read (Tok.bos :: List.replicate n Tok.a)) τ (Pi.single 0 n) := by
    intro n
    induction n with
    | zero => exact ⟨.bos, Or.inl rfl, rfl, by simpa [RecLM.read] using h.rep_bos⟩
    | succ n ih =>
      obtain ⟨τ, -, -, hrep⟩ := ih
      refine ⟨.a, Or.inr rfl, ?_, ?_⟩
      · rw [List.replicate_succ', ← List.cons_append]
        exact List.getLast?_concat
      · have := h.feed_spec (τ := τ) Tok.a hrep trivial (by simp)
        rw [List.replicate_succ', ← List.cons_append, RecLM.read_concat]
        convert this using 1
        ext r
        by_cases hr : r = 0
        · subst hr; simp [Tok.op, Op.apply]
        · simp [Tok.op, Op.apply, hr]
  obtain ⟨τ, hτ, hlast, hrep⟩ := key n
  replace hlast : (Tok.bos :: List.replicate n Tok.a).getLast (List.cons_ne_nil _ _) = τ :=
    Option.some.inj ((List.getLast?_eq_some_getLast _).symm.trans hlast)
  refine ⟨?_, ?_, rfl⟩
  · show ((Tok.bos :: List.replicate n Tok.a).getLast _).label M.start = M.start
    rw [hlast]; rcases hτ with rfl | rfl <;> rfl
  · show Rep (T.read _) ((Tok.bos :: List.replicate n Tok.a).getLast _) (Pi.single 0 n)
    rw [hlast]; exact hrep

/-- **Run-level theorem.** If the specs hold, then on every input `n` the model (prompted with
`bos aⁿ`, decoded greedily) halts exactly when the machine halts, and then the number of output
tokens it generated equals the machine's output. -/
theorem Simulates.run_eq (h : Simulates M T Rep) (n : ℕ) :
    T.run .bos (List.replicate n .a) = M.run n := by
  have hR := h.respects
  have h0 := h.start n
  ext x
  simp only [RecLM.run, CounterMachine.run, Part.mem_map_iff]
  constructor
  · rintro ⟨st, hst, rfl⟩
    obtain ⟨c, hc, hmem⟩ := StateTransition.tr_eval_rev hR h0 hst
    exact ⟨c, hmem, hc.2.2.symm⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨st, hst, hmem⟩ := StateTransition.tr_eval hR h0 hc
    exact ⟨st, hmem, hst.2.2⟩

/-- Halting agreement, as a separate corollary. -/
theorem Simulates.run_dom (h : Simulates M T Rep) (n : ℕ) :
    (T.run .bos (List.replicate n .a)).Dom ↔ (M.run n).Dom := by
  rw [h.run_eq]

end Interface

/-! ## Helper functions shared by the routes -/

/-- The counter tested by an instruction, if any. -/
def Instr.test : Instr k L → Option (Fin k)
  | .jzdec r _ _ => some r
  | _ => none

/-- The instruction is `halt`. -/
def Instr.isHalt : Instr k L → Bool
  | .halt => true
  | _ => false

theorem Instr.isHalt_iff (i : Instr k L) : i.isHalt = true ↔ i = .halt := by
  cases i <;> simp [Instr.isHalt]

namespace Op

/-- The key of an op: the one-hot vector of the counter it touches (zero if none). -/
def key : Op k → Fin k → ℚ
  | inc r, r' => if r = r' then 1 else 0
  | dec r, r' => if r = r' then 1 else 0
  | _, _ => 0

/-- The value of an op: `+1` for `inc`, `−1` for `dec`, `0` otherwise. -/
def sign : Op k → ℚ
  | inc _ => 1
  | dec _ => -1
  | _ => 0

/-- Applying a legal op adds `sign * key` to the counters. This is the only place where the
truncated subtraction on `ℕ` meets the subtraction on `ℚ`. -/
theorem apply_cast (op : Op k) (c : Fin k → ℕ) (h : op.Legal c) (r : Fin k) :
    ((op.apply c r : ℕ) : ℚ) = c r + op.sign * op.key r := by
  cases op with
  | noop => simp [apply, sign]
  | emit => simp [apply, sign]
  | inc r' =>
    by_cases hr : r' = r
    · subst hr; simp [apply, sign, key]
    · simp [apply, sign, key, hr, Function.update_of_ne (Ne.symm hr)]
  | dec r' =>
    by_cases hr : r' = r
    · subst hr
      have h' : 1 ≤ c r' := h
      simp only [apply, sign, key, Function.update_self, if_true]
      push_cast [Nat.cast_sub h']
      ring
    · simp [apply, sign, key, hr, Function.update_of_ne (Ne.symm hr)]

end Op

namespace CounterMachine

/-- The value of the counter tested at label `ℓ` (`0` if the instruction there tests nothing). -/
def testVal (M : CounterMachine k L) (ℓ : L) (c : Fin k → ℕ) : ℕ :=
  match (M.prog ℓ).test with
  | some r => c r
  | none => 0

/-- The token for the move out of label `ℓ`, given whether the tested counter is zero. -/
def moveTok (M : CounterMachine k L) (ℓ : L) (isZero : Bool) : Option (Tok k L) :=
  match M.prog ℓ with
  | .inc r ℓ' => some (.step ℓ' (.inc r))
  | .jzdec r z p => if isZero then some (.step z .noop) else some (.step p (.dec r))
  | .out ℓ' => some (.step ℓ' .emit)
  | .halt => none

theorem nextTok_eq_moveTok (M : CounterMachine k L) (ℓ : L) (c : Fin k → ℕ) :
    M.nextTok ℓ c = M.moveTok ℓ (decide (M.testVal ℓ c = 0)) := by
  unfold nextTok moveTok testVal
  cases M.prog ℓ with
  | jzdec r z p => by_cases h : c r = 0 <;> simp [Instr.test, h]
  | _ => rfl

end CounterMachine

/-! ## The decoding convention shared by the routes -/

/-- Stop tokens: those standing at a `halt` instruction. -/
def CounterMachine.stopTok (M : CounterMachine k L) (τ : Tok k L) : Bool :=
  (M.prog (τ.label M.start)).isHalt

/-- Output tokens: those whose op is `emit`. -/
def outTok [NeZero k] (τ : Tok k L) : Bool := τ.op.isEmit

end LinAttnTC
