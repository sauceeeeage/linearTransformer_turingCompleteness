import Minsky.Prog
import LinAttnTC.Machine.Counter
import Mathlib.Data.FinEnum

/-!
# Structured counter programs compile to flat counter machines

`Minsky/Prog.lean` programs are structured (`;;`, `loop`); the counter machines of
`LinAttnTC/Machine/Counter.lean` are flat (labels and jumps). This file compiles the former to
the latter and proves the compilation correct in both directions:

* `reaches_of_exec`: if the program terminates, the machine reaches the continuation label with
  the same registers;
* `exec_of_stepsTo`: if the machine halts, the program terminated (so a diverging program gives a
  diverging machine).

## Labels without arithmetic

The labels of the compiled program `p` are its *program points* `Pt p`, a type defined by
recursion on `p` (a sum type mirroring the syntax tree). So there is no address arithmetic:
compiling `p ;; q` just puts the points of `p` and of `q` side by side.
-/

namespace Minsky

open LinAttnTC StateTransition

/-! ## Counting machine steps -/

/-- `stepsTo f n a b`: the transition function `f` takes `a` to `b` in exactly `n` steps. -/
def stepsTo {α : Type} (f : α → Option α) : ℕ → α → α → Prop
  | 0, a, b => a = b
  | n + 1, a, b => ∃ c, f a = some c ∧ stepsTo f n c b

theorem stepsTo_reaches {α : Type} {f : α → Option α} :
    ∀ {n : ℕ} {a b : α}, stepsTo f n a b → Reaches f a b
  | 0, _, _, h => h ▸ Relation.ReflTransGen.refl
  | _ + 1, _, _, ⟨_, hc, h⟩ => Relation.ReflTransGen.head hc (stepsTo_reaches h)

theorem reaches_stepsTo {α : Type} {f : α → Option α} {a b : α} (h : Reaches f a b) :
    ∃ n, stepsTo f n a b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, rfl⟩
  | head hac _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, _, hac, hn⟩

/-! ## Program points, registers -/

/-- The program points of `p`: one per `inc` and one per `loop` test. -/
def Pt : Prog → Type
  | .skip => Empty
  | .inc _ => Unit
  | .seq p q => Pt p ⊕ Pt q
  | .loop _ p => Unit ⊕ Pt p

/-- Program points can be enumerated. -/
@[instance_reducible]
def Pt.finEnum : (p : Prog) → FinEnum (Pt p)
  | .skip => inferInstanceAs (FinEnum Empty)
  | .inc _ => inferInstanceAs (FinEnum Unit)
  | .seq p q =>
    haveI := Pt.finEnum p
    haveI := Pt.finEnum q
    inferInstanceAs (FinEnum (Pt p ⊕ Pt q))
  | .loop _ p =>
    haveI := Pt.finEnum p
    inferInstanceAs (FinEnum (Unit ⊕ Pt p))

instance (p : Prog) : FinEnum (Pt p) := Pt.finEnum p

/-- All registers mentioned by the program are below `k`. -/
def Prog.RegsLt (k : ℕ) : Prog → Prop
  | .skip => True
  | .inc r => r < k
  | .seq p q => p.RegsLt k ∧ q.RegsLt k
  | .loop r p => r < k ∧ p.RegsLt k

/-- One more than the largest register mentioned by the program. -/
def Prog.bound : Prog → ℕ
  | .skip => 0
  | .inc r => r + 1
  | .seq p q => max p.bound q.bound
  | .loop r p => max (r + 1) p.bound

theorem Prog.regsLt_of_bound_le {k : ℕ} : ∀ (p : Prog), p.bound ≤ k → p.RegsLt k
  | .skip, _ => trivial
  | .inc _, h => h
  | .seq p q, h =>
    ⟨p.regsLt_of_bound_le (le_trans (le_max_left _ _) h),
      q.regsLt_of_bound_le (le_trans (le_max_right _ _) h)⟩
  | .loop _ p, h =>
    ⟨le_trans (le_max_left _ _) h, p.regsLt_of_bound_le (le_trans (le_max_right _ _) h)⟩

section Compile

variable {k : ℕ} [NeZero k]

/-- Register `r` as a machine register (reduced mod `k`; the identity when `r < k`). -/
def reg (k : ℕ) [NeZero k] (r : ℕ) : Fin k := ⟨r % k, Nat.mod_lt _ (NeZero.pos k)⟩

/-- The machine registers holding (the first `k` registers of) a store. -/
def toRegs (k : ℕ) (σ : Store) : Fin k → ℕ := fun i => σ i

theorem toRegs_reg {r : ℕ} (h : r < k) (σ : Store) : toRegs k σ (reg k r) = σ r := by
  simp [toRegs, reg, Nat.mod_eq_of_lt h]

theorem toRegs_update {r : ℕ} (h : r < k) (σ : Store) (v : ℕ) :
    toRegs k (Function.update σ r v) = Function.update (toRegs k σ) (reg k r) v := by
  funext i
  simp only [toRegs, Function.update_apply]
  have : (i : ℕ) = r ↔ i = reg k r := by
    constructor
    · intro hi; apply Fin.ext; simp [reg, Nat.mod_eq_of_lt h, hi]
    · intro hi; rw [hi]; simp [reg, Nat.mod_eq_of_lt h]
  by_cases hi : (i : ℕ) = r
  · rw [if_pos hi, if_pos (this.mp hi)]
  · rw [if_neg hi, if_neg (fun h' => hi (this.mpr h'))]

variable {Λ : Type}

/-- The label at which `p` starts, given its continuation label `κ` and the embedding `inj` of
its program points into the machine's labels. -/
def entry : (p : Prog) → (κ : Λ) → (inj : Pt p → Λ) → Λ
  | .skip, κ, _ => κ
  | .inc _, _, inj => inj ()
  | .seq p q, κ, inj => entry p (entry q κ (inj ∘ Sum.inr)) (inj ∘ Sum.inl)
  | .loop _ _, _, inj => inj (Sum.inl ())

/-- The instruction at each program point of `p`. -/
def code (k : ℕ) [NeZero k] : (p : Prog) → (κ : Λ) → (inj : Pt p → Λ) → Pt p → Instr k Λ
  | .skip, _, _ => fun x => x.elim
  | .inc r, κ, _ => fun _ => .inc (reg k r) κ
  | .seq p q, κ, inj =>
    Sum.elim (code k p (entry q κ (inj ∘ Sum.inr)) (inj ∘ Sum.inl)) (code k q κ (inj ∘ Sum.inr))
  | .loop r p, κ, inj =>
    Sum.elim (fun _ => .jzdec (reg k r) κ (entry p (inj (Sum.inl ())) (inj ∘ Sum.inr)))
      (code k p (inj (Sum.inl ())) (inj ∘ Sum.inr))

/-- The machine `M` contains the code of `p` (with continuation `κ`) at the labels `inj`. -/
def Embedded (M : CounterMachine k Λ) (p : Prog) (κ : Λ) (inj : Pt p → Λ) : Prop :=
  ∀ x, M.prog (inj x) = code k p κ inj x

/-! ## Forward: terminating programs give machine runs -/

/-- If `p` takes `σ` to `σ'`, the machine runs from the entry of `p` to its continuation, taking
the registers from `σ` to `σ'` and leaving the output count alone. -/
theorem reaches_of_exec (M : CounterMachine k Λ) {p : Prog} {σ σ' : Store} (h : Exec p σ σ') :
    ∀ (κ : Λ) (inj : Pt p → Λ) (o : ℕ), Embedded M p κ inj → p.RegsLt k →
      Reaches M.step ⟨entry p κ inj, toRegs k σ, o⟩ ⟨κ, toRegs k σ', o⟩ := by
  induction h with
  | skip σ => intro κ inj o _ _; exact Relation.ReflTransGen.refl
  | inc r σ =>
    intro κ inj o hE hr
    apply Relation.ReflTransGen.single
    have hp : M.prog (inj ()) = .inc (reg k r) κ := hE ()
    simp [entry, CounterMachine.step, hp, toRegs_update hr, toRegs_reg hr]
  | @seq p q σ τ σ' _ _ ih1 ih2 =>
    intro κ inj o hE hr
    exact (ih1 _ _ o (fun x => hE (Sum.inl x)) hr.1).trans
      (ih2 κ _ o (fun y => hE (Sum.inr y)) hr.2)
  | @loopZero r p σ hz =>
    intro κ inj o hE hr
    apply Relation.ReflTransGen.single
    have hp : M.prog (inj (Sum.inl ()))
        = .jzdec (reg k r) κ (entry p (inj (Sum.inl ())) (inj ∘ Sum.inr)) := hE (Sum.inl ())
    simp [entry, CounterMachine.step, hp, toRegs_reg hr.1, hz]
  | @loopSucc r p σ τ σ' hnz _ _ ih1 ih2 =>
    intro κ inj o hE hr
    have hp : M.prog (inj (Sum.inl ()))
        = .jzdec (reg k r) κ (entry p (inj (Sum.inl ())) (inj ∘ Sum.inr)) := hE (Sum.inl ())
    refine Relation.ReflTransGen.head ?_
      ((ih1 (inj (Sum.inl ())) (inj ∘ Sum.inr) o (fun x => hE (Sum.inr x)) hr.2).trans
        (ih2 κ inj o hE hr))
    simp [entry, CounterMachine.step, hp, toRegs_reg hr.1, hnz, toRegs_update hr.1]

/-! ## Backward: halting machine runs come from terminating programs -/

/-- If the machine, started at the entry of `p`, reaches a halting configuration `b` in `N`
steps, then `p` terminates, in some store `σ'`; and the machine passes through the continuation
of `p` with registers `σ'` on its way to `b`. -/
theorem exec_of_stepsTo (M : CounterMachine k Λ) :
    ∀ (p : Prog) (N : ℕ) (κ : Λ) (inj : Pt p → Λ) (σ : Store) (o : ℕ) (b : Cfg k Λ),
      Embedded M p κ inj → p.RegsLt k →
      stepsTo M.step N ⟨entry p κ inj, toRegs k σ, o⟩ b → M.step b = none →
      ∃ (σ' : Store) (N' : ℕ), N' ≤ N ∧ Exec p σ σ' ∧
        stepsTo M.step N' ⟨κ, toRegs k σ', o⟩ b := by
  intro p
  induction p with
  | skip => intro N κ inj σ o b _ _ hs _; exact ⟨σ, N, le_rfl, .skip σ, hs⟩
  | inc r =>
    intro N κ inj σ o b hE hr hs hb
    have hp : M.prog (inj ()) = .inc (reg k r) κ := hE ()
    have hstep : M.step ⟨inj (), toRegs k σ, o⟩
        = some ⟨κ, toRegs k (Function.update σ r (σ r + 1)), o⟩ := by
      simp [CounterMachine.step, hp, toRegs_update hr, toRegs_reg hr]
    cases N with
    | zero =>
      have hb' : b = ⟨inj (), toRegs k σ, o⟩ := hs.symm
      rw [hb', hstep] at hb; cases hb
    | succ N =>
      obtain ⟨c, hc, hs'⟩ := hs
      rw [show entry (.inc r) κ inj = inj () from rfl, hstep] at hc
      cases hc
      exact ⟨_, N, Nat.le_succ N, .inc r σ, hs'⟩
  | seq p q ihp ihq =>
    intro N κ inj σ o b hE hr hs hb
    obtain ⟨τ, N₁, hN₁, h1, hs1⟩ :=
      ihp N _ _ σ o b (fun x => hE (Sum.inl x)) hr.1 hs hb
    obtain ⟨σ', N₂, hN₂, h2, hs2⟩ := ihq N₁ κ _ τ o b (fun y => hE (Sum.inr y)) hr.2 hs1 hb
    exact ⟨σ', N₂, le_trans hN₂ hN₁, .seq h1 h2, hs2⟩
  | loop r p ihp =>
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ihN =>
      intro κ inj σ o b hE hr hs hb
      have hp : M.prog (inj (Sum.inl ()))
          = .jzdec (reg k r) κ (entry p (inj (Sum.inl ())) (inj ∘ Sum.inr)) := hE (Sum.inl ())
      by_cases hz : σ r = 0
      · have hstep : M.step ⟨inj (Sum.inl ()), toRegs k σ, o⟩ = some ⟨κ, toRegs k σ, o⟩ := by
          simp [CounterMachine.step, hp, toRegs_reg hr.1, hz]
        cases N with
        | zero =>
          have hb' : b = ⟨inj (Sum.inl ()), toRegs k σ, o⟩ := hs.symm
          rw [hb', hstep] at hb; cases hb
        | succ N =>
          obtain ⟨c, hc, hs'⟩ := hs
          rw [show entry (.loop r p) κ inj = inj (Sum.inl ()) from rfl, hstep] at hc
          cases hc
          exact ⟨σ, N, Nat.le_succ N, .loopZero hz, hs'⟩
      · have hstep : M.step ⟨inj (Sum.inl ()), toRegs k σ, o⟩
            = some ⟨entry p (inj (Sum.inl ())) (inj ∘ Sum.inr),
                toRegs k (Function.update σ r (σ r - 1)), o⟩ := by
          simp [CounterMachine.step, hp, toRegs_reg hr.1, hz, toRegs_update hr.1]
        cases N with
        | zero =>
          have hb' : b = ⟨inj (Sum.inl ()), toRegs k σ, o⟩ := hs.symm
          rw [hb', hstep] at hb; cases hb
        | succ N =>
          obtain ⟨c, hc, hs'⟩ := hs
          rw [show entry (.loop r p) κ inj = inj (Sum.inl ()) from rfl, hstep] at hc
          cases hc
          obtain ⟨τ, N₁, hN₁, h1, hs1⟩ :=
            ihp N (inj (Sum.inl ())) (inj ∘ Sum.inr) _ o b (fun x => hE (Sum.inr x)) hr.2 hs' hb
          obtain ⟨σ', N₂, hN₂, h2, hs2⟩ :=
            ihN N₁ (Nat.lt_succ_of_le hN₁) κ inj τ o b hE hr hs1 hb
          exact ⟨σ', N₂, by omega, .loopSucc hz h1 h2, hs2⟩

end Compile

end Minsky
