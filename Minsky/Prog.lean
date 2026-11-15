import Mathlib.Tactic
import Mathlib.Logic.Function.Basic

/-!
# Structured counter programs

A tiny structured language over registers named by natural numbers:

* `skip`;
* `inc r`: add one to register `r`;
* `p ;; q`: sequential composition;
* `loop r p`: `while r ≠ 0 do (r := r - 1; p)`.

Its big-step semantics `Exec p σ σ'` says: started in store `σ`, the program `p` terminates in
store `σ'`. Programs may diverge (then no `σ'` exists); they are deterministic (`Exec.det`).

This is the intermediate language of our proof of Minsky's theorem: partial recursive functions
compile to it (`Minsky/Partrec.lean`), and it compiles to flat counter machines
(`Minsky/Flatten.lean`).
-/

namespace Minsky

/-- A store: the contents of every register. -/
abbrev Store := ℕ → ℕ

/-- Structured counter programs. -/
inductive Prog where
  /-- Do nothing. -/
  | skip
  /-- Increment register `r`. -/
  | inc (r : ℕ)
  /-- Run `p`, then `q`. -/
  | seq (p q : Prog)
  /-- `while r ≠ 0 do (r := r - 1; p)`. -/
  | loop (r : ℕ) (p : Prog)
  deriving Repr

@[inherit_doc] infixr:60 " ;; " => Prog.seq

/-- Big-step semantics: `Exec p σ σ'` means `p`, started in `σ`, terminates in `σ'`. -/
inductive Exec : Prog → Store → Store → Prop
  | skip (σ : Store) : Exec .skip σ σ
  | inc (r : ℕ) (σ : Store) : Exec (.inc r) σ (Function.update σ r (σ r + 1))
  | seq {p q : Prog} {σ τ σ' : Store} : Exec p σ τ → Exec q τ σ' → Exec (p ;; q) σ σ'
  | loopZero {r : ℕ} {p : Prog} {σ : Store} : σ r = 0 → Exec (.loop r p) σ σ
  | loopSucc {r : ℕ} {p : Prog} {σ τ σ' : Store} :
      σ r ≠ 0 → Exec p (Function.update σ r (σ r - 1)) τ → Exec (.loop r p) τ σ' →
      Exec (.loop r p) σ σ'

/-- Programs are deterministic. -/
theorem Exec.det {p : Prog} {σ σ₁ σ₂ : Store} (h1 : Exec p σ σ₁) (h2 : Exec p σ σ₂) :
    σ₁ = σ₂ := by
  induction h1 generalizing σ₂ with
  | skip => cases h2; rfl
  | inc => cases h2; rfl
  | seq _ _ ih1 ih2 =>
    cases h2 with
    | seq h3 h4 => exact ih2 (ih1 h3 ▸ h4)
  | loopZero h =>
    cases h2 with
    | loopZero => rfl
    | loopSucc h' => exact absurd h h'
  | loopSucc h _ _ ih1 ih2 =>
    cases h2 with
    | loopZero h' => exact absurd h' h
    | loopSucc _ h3 h4 => exact ih2 (ih1 h3 ▸ h4)

/-- Transport the final store along an equality. -/
theorem Exec.cast {p : Prog} {σ τ τ' : Store} (h : Exec p σ τ) (e : τ = τ') : Exec p σ τ' :=
  e ▸ h

/-- For a program known to terminate in `τ`, terminating in `σ'` means `σ' = τ`. -/
theorem Exec.iff_eq {p : Prog} {σ τ : Store} (h : Exec p σ τ) (σ' : Store) :
    Exec p σ σ' ↔ σ' = τ :=
  ⟨fun h' => h'.det h, fun h' => h' ▸ h⟩

theorem exec_skip_iff {σ σ' : Store} : Exec .skip σ σ' ↔ σ' = σ :=
  (Exec.skip σ).iff_eq σ'

theorem exec_inc_iff {r : ℕ} {σ σ' : Store} :
    Exec (.inc r) σ σ' ↔ σ' = Function.update σ r (σ r + 1) :=
  (Exec.inc r σ).iff_eq σ'

theorem exec_seq_iff {p q : Prog} {σ σ' : Store} :
    Exec (p ;; q) σ σ' ↔ ∃ τ, Exec p σ τ ∧ Exec q τ σ' :=
  ⟨fun h => by cases h with | seq h1 h2 => exact ⟨_, h1, h2⟩, fun ⟨_, h1, h2⟩ => .seq h1 h2⟩

/-- If `p` surely takes `σ` to `τ`, then `p ;; q` behaves like `q` from `τ`. -/
theorem exec_seq_of_left {p q : Prog} {σ τ : Store} (h : Exec p σ τ) (σ' : Store) :
    Exec (p ;; q) σ σ' ↔ Exec q τ σ' := by
  rw [exec_seq_iff]
  exact ⟨fun ⟨τ', h1, h2⟩ => (h1.det h) ▸ h2, fun h2 => ⟨τ, h, h2⟩⟩

/-- Closes goals of the form `store₁ = store₂` built from `Function.update`s, by case analysis
on the register. -/
macro "store_eq" : tactic =>
  `(tactic| (funext x; simp only [Function.update_apply]; split_ifs <;>
      first | rfl | omega | (simp_all; done) | (simp_all; omega) | (subst_vars; simp_all; omega)))

/-! ## Macros -/

/-- `r := 0`. -/
def clear (r : ℕ) : Prog := .loop r .skip

theorem exec_clear (r : ℕ) (σ : Store) : Exec (clear r) σ (Function.update σ r 0) := by
  generalize hn : σ r = n
  induction n generalizing σ with
  | zero =>
    have : Function.update σ r 0 = σ := by rw [← hn]; exact Function.update_eq_self r σ
    rw [this]; exact .loopZero hn
  | succ n ih =>
    refine .loopSucc (by omega) (.skip _) ?_
    have := ih (Function.update σ r (σ r - 1)) (by simp [hn])
    rwa [Function.update_idem] at this

/-- `x := x + r; r := 0`. -/
def transfer (r x : ℕ) : Prog := .loop r (.inc x)

theorem exec_transfer {r x : ℕ} (hrx : r ≠ x) (σ : Store) :
    Exec (transfer r x) σ (Function.update (Function.update σ x (σ x + σ r)) r 0) := by
  generalize hn : σ r = n
  induction n generalizing σ with
  | zero =>
    have : Function.update (Function.update σ x (σ x + 0)) r 0 = σ := by store_eq
    rw [this]; exact .loopZero hn
  | succ n ih =>
    refine .loopSucc (by omega) (.inc _ _) ?_
    refine Exec.cast (ih _ ?_) ?_
    · simp [Function.update_apply, hrx, hn]
    · store_eq

/-- `x := x + r; y := y + r; r := 0`. -/
def transfer2 (r x y : ℕ) : Prog := .loop r (.inc x ;; .inc y)

theorem exec_transfer2 {r x y : ℕ} (hrx : r ≠ x) (hry : r ≠ y) (hxy : x ≠ y) (σ : Store) :
    Exec (transfer2 r x y) σ
      (Function.update (Function.update (Function.update σ x (σ x + σ r)) y (σ y + σ r)) r 0) := by
  generalize hn : σ r = n
  induction n generalizing σ with
  | zero =>
    have : Function.update (Function.update (Function.update σ x (σ x + 0)) y (σ y + 0)) r 0
        = σ := by store_eq
    rw [this]; exact .loopZero hn
  | succ n ih =>
    refine .loopSucc (by omega) (.seq (.inc _ _) (.inc _ _)) ?_
    refine Exec.cast (ih _ ?_) ?_
    · simp [Function.update_apply, hrx, hry, hn]
    · store_eq

/-- `dst := src`, non-destructively, assuming `dst = 0` and `tmp = 0` beforehand. -/
def copy (src dst tmp : ℕ) : Prog := transfer2 src dst tmp ;; transfer tmp src

theorem exec_copy {src dst tmp : ℕ} (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (σ : Store) (hd : σ dst = 0) (ht : σ tmp = 0) :
    Exec (copy src dst tmp) σ (Function.update σ dst (σ src)) := by
  refine .seq (exec_transfer2 hsd hst hdt σ) ?_
  refine Exec.cast (exec_transfer (Ne.symm hst) _) ?_
  store_eq

/-- Clear the block of registers `free, …, free + j - 1`. -/
def clearBlock (free : ℕ) : ℕ → Prog
  | 0 => .skip
  | j + 1 => clearBlock free j ;; clear (free + j)

theorem exec_clearBlock (free j : ℕ) (σ : Store) :
    Exec (clearBlock free j) σ (fun r => if free ≤ r ∧ r < free + j then 0 else σ r) := by
  induction j with
  | zero =>
    have : (fun r => if free ≤ r ∧ r < free + 0 then 0 else σ r) = σ := by
      funext r; simp
    rw [this]; exact .skip σ
  | succ j ih =>
    refine .seq ih ?_
    refine Exec.cast (exec_clear (free + j) _) ?_
    funext r
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega

end Minsky
