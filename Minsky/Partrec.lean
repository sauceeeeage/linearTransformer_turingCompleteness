import Minsky.Prog
import Mathlib.Computability.PartrecBasis

/-!
# Partial recursive functions compile to structured counter programs

Mathlib's `Nat.Partrec'` presents the partial recursive functions `ℕⁿ →. ℕ` by: zero, successor,
projections, composition, primitive recursion, and unbounded search (`rfind`). We compile each
of these to a structured counter program (`Minsky/Prog.lean`) and prove the compilation correct.
No pairing function or Gödel numbering is needed, because programs may use as many registers as
they like.

## Calling convention (`Frame`, `Spec`)

A compiled function is a family of programs `cmp args out free`:

* it reads its arguments from the registers `args i` and leaves them unchanged;
* it writes its result to the register `out`, which must be `0` beforehand;
* registers `≥ free` are scratch: they must be `0` beforehand and are `0` again afterwards;
* every other register is untouched.

`Spec cmp f` says: in any store satisfying the convention, `cmp args out free` terminates in
`σ'` **iff** `f` is defined on the arguments with some value `y` and `σ'` is the initial store
with `out` set to `y`. The "iff" covers divergence: the program halts exactly when `f` is
defined.
-/

namespace Minsky

/-! ## The calling convention -/

/-- The precondition of the calling convention. -/
structure Frame {n : ℕ} (args : Fin n → ℕ) (out free : ℕ) (σ : Store) : Prop where
  /-- Argument registers are below the scratch area. -/
  args_lt : ∀ i, args i < free
  /-- The output register is below the scratch area. -/
  out_lt : out < free
  /-- The output register is not an argument register. -/
  args_ne : ∀ i, args i ≠ out
  /-- The output register starts at `0`. -/
  out_zero : σ out = 0
  /-- The scratch area starts at `0`. -/
  free_zero : ∀ r, free ≤ r → σ r = 0

/-- The argument vector read from the store. -/
def argv {n : ℕ} (args : Fin n → ℕ) (σ : Store) : List.Vector ℕ n :=
  List.Vector.ofFn fun i => σ (args i)

theorem argv_congr {n : ℕ} {args : Fin n → ℕ} {σ τ : Store} (h : ∀ i, τ (args i) = σ (args i)) :
    argv args τ = argv args σ := by
  simp only [argv, h]

theorem argv_cons {n : ℕ} (a : ℕ) (args : Fin n → ℕ) (σ : Store) :
    argv (Fin.cons a args) σ = σ a ::ᵥ argv args σ := by
  simp [argv, List.Vector.ofFn]

theorem argv_head {n : ℕ} (args : Fin (n + 1) → ℕ) (σ : Store) :
    (argv args σ).head = σ (args 0) := List.Vector.head_ofFn _

theorem argv_tail {n : ℕ} (args : Fin (n + 1) → ℕ) (σ : Store) :
    (argv args σ).tail = argv (fun i => args i.succ) σ := List.Vector.tail_ofFn _

/-- `cmp` computes the partial function `f` under the calling convention. -/
def Spec {n : ℕ} (cmp : (Fin n → ℕ) → ℕ → ℕ → Prog) (f : List.Vector ℕ n →. ℕ) : Prop :=
  ∀ args out free σ, Frame args out free σ →
    ∀ σ', Exec (cmp args out free) σ σ' ↔ ∃ y ∈ f (argv args σ), σ' = Function.update σ out y

/-- `cmp` computes the total function `f` under the calling convention. -/
def TSpec {n : ℕ} (cmp : (Fin n → ℕ) → ℕ → ℕ → Prog) (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ args out free σ, Frame args out free σ →
    Exec (cmp args out free) σ (Function.update σ out (f (argv args σ)))

theorem spec_of_tspec {n : ℕ} {cmp : (Fin n → ℕ) → ℕ → ℕ → Prog} {f : List.Vector ℕ n → ℕ}
    (h : TSpec cmp f) : Spec cmp (f : List.Vector ℕ n →. ℕ) := by
  intro args out free σ hF σ'
  rw [(h args out free σ hF).iff_eq]
  simp

theorem tspec_of_spec {n : ℕ} {cmp : (Fin n → ℕ) → ℕ → ℕ → Prog} {f : List.Vector ℕ n → ℕ}
    (h : Spec cmp (f : List.Vector ℕ n →. ℕ)) : TSpec cmp f := by
  intro args out free σ hF
  exact (h args out free σ hF _).mpr ⟨_, by simp, rfl⟩

/-! ## Zero, successor, projections -/

/-- The program for the constant `0` (the output register is already `0`). -/
def zeroProg : (Fin 0 → ℕ) → ℕ → ℕ → Prog := fun _ _ _ => .skip

/-- The program for the successor function. -/
def succProg : (Fin 1 → ℕ) → ℕ → ℕ → Prog := fun args out free =>
  copy (args 0) out free ;; .inc out

/-- The program for the `i`-th projection. -/
def getProg {n : ℕ} (i : Fin n) : (Fin n → ℕ) → ℕ → ℕ → Prog := fun args out free =>
  copy (args i) out free

theorem tspec_zero : TSpec zeroProg (fun _ => 0) := by
  intro args out free σ hF
  refine (Exec.skip σ).cast ?_
  have := Function.update_eq_self out σ
  rw [hF.out_zero] at this
  exact this.symm

theorem tspec_succ : TSpec succProg (fun v => Nat.succ v.head) := by
  intro args out free σ hF
  refine .seq (exec_copy (hF.args_ne 0) (ne_of_lt (hF.args_lt 0)) (ne_of_lt hF.out_lt) σ
    hF.out_zero (hF.free_zero free le_rfl)) ?_
  refine (Exec.inc out _).cast ?_
  show _ = Function.update σ out (Nat.succ (argv args σ).head)
  rw [argv_head]
  store_eq

theorem tspec_get {n : ℕ} (i : Fin n) : TSpec (getProg i) (fun v => v.get i) := by
  intro args out free σ hF
  refine (exec_copy (hF.args_ne i) (ne_of_lt (hF.args_lt i)) (ne_of_lt hF.out_lt) σ
    hF.out_zero (hF.free_zero free le_rfl)).cast ?_
  show _ = Function.update σ out ((argv args σ).get i)
  rw [argv, List.Vector.get_ofFn]

/-! ## Composition -/

/-- Membership in `mOfFn` for `Part`: every component is defined, with the given value. -/
theorem mem_mOfFn {n : ℕ} (G : Fin n → Part ℕ) (w : List.Vector ℕ n) :
    w ∈ List.Vector.mOfFn G ↔ ∀ i, w.get i ∈ G i := by
  induction n with
  | zero =>
    constructor
    · intro _ i; exact i.elim0
    · intro _
      simp only [List.Vector.mOfFn, Part.pure_eq_some, Part.mem_some_iff]
      exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [List.Vector.mOfFn, Part.bind_eq_bind, Part.mem_bind_iff, Part.pure_eq_some,
      Part.mem_some_iff]
    constructor
    · rintro ⟨a, ha, v, hv, rfl⟩ i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using (ih _ v).mp hv j
    · intro h
      refine ⟨w.head, by simpa using h 0, w.tail, (ih _ w.tail).mpr fun j => ?_, by simp⟩
      simpa [List.Vector.get_tail_succ] using h j.succ

/-- Evaluate the first `j` inner functions into the scratch registers `free, …, free + j - 1`. -/
def evalArgs {m n : ℕ} (cg : Fin n → (Fin m → ℕ) → ℕ → ℕ → Prog) (args : Fin m → ℕ)
    (free : ℕ) : ℕ → Prog
  | 0 => .skip
  | j + 1 =>
    evalArgs cg args free j ;;
      (if h : j < n then cg ⟨j, h⟩ args (free + j) (free + n) else .skip)

/-- The store `σ` with the block `free, …, free + j - 1` set to `ys 0, …, ys (j - 1)`. -/
def setBlock (σ : Store) (free j : ℕ) (ys : ℕ → ℕ) : Store :=
  fun r => if free ≤ r ∧ r < free + j then ys (r - free) else σ r

/-- The program for a composition `f (g₀ v, …, g₍ₙ₋₁₎ v)`: evaluate the `gᵢ` into scratch
registers, apply `f` to them, clear the scratch registers. -/
def compProg {m n : ℕ} (cf : (Fin n → ℕ) → ℕ → ℕ → Prog)
    (cg : Fin n → (Fin m → ℕ) → ℕ → ℕ → Prog) : (Fin m → ℕ) → ℕ → ℕ → Prog :=
  fun args out free =>
    evalArgs cg args free n ;; cf (fun i => free + i) out (free + n) ;; clearBlock free n

theorem exec_evalArgs {m n : ℕ} {cg : Fin n → (Fin m → ℕ) → ℕ → ℕ → Prog}
    {g : Fin n → List.Vector ℕ m →. ℕ} (hg : ∀ i, Spec (cg i) (g i)) (args : Fin m → ℕ)
    (out free : ℕ) (σ : Store) (hF : Frame args out free σ) :
    ∀ (j : ℕ) (hj : j ≤ n) (σ' : Store), Exec (evalArgs cg args free j) σ σ' ↔
      ∃ ys : ℕ → ℕ, (∀ i (h : i < j), ys i ∈ g ⟨i, lt_of_lt_of_le h hj⟩ (argv args σ)) ∧
        σ' = setBlock σ free j ys := by
  intro j
  induction j with
  | zero =>
    intro hj σ'
    have h0 : ∀ ys, setBlock σ free 0 ys = σ := fun ys => by funext r; simp [setBlock]
    simp only [evalArgs, exec_skip_iff, h0]
    exact ⟨fun h => ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero i), h⟩, fun ⟨_, _, h⟩ => h⟩
  | succ j ih =>
    intro hj σ'
    have hjn : j < n := hj
    -- facts about the intermediate store
    have hFτ : ∀ ys, Frame args (free + j) (free + n) (setBlock σ free j ys) := fun ys =>
      { args_lt := fun i => lt_of_lt_of_le (hF.args_lt i) (Nat.le_add_right _ _)
        out_lt := by omega
        args_ne := fun i => by have := hF.args_lt i; omega
        out_zero := by
          simp only [setBlock]
          rw [if_neg (by omega)]
          exact hF.free_zero _ (by omega)
        free_zero := fun r hr => by
          simp only [setBlock]
          rw [if_neg (by omega)]
          exact hF.free_zero _ (by omega) }
    have hargv : ∀ ys, argv args (setBlock σ free j ys) = argv args σ := fun ys =>
      argv_congr fun i => by
        have := hF.args_lt i
        simp only [setBlock]
        rw [if_neg (by omega)]
    have hupd : ∀ ys y, Function.update (setBlock σ free j ys) (free + j) y
        = setBlock σ free (j + 1) (Function.update ys j y) := fun ys y => by
      funext r
      simp only [setBlock, Function.update_apply]
      by_cases h1 : r = free + j
      · subst h1; simp
      · by_cases h2 : free ≤ r ∧ r < free + j
        · have h3 : r - free ≠ j := by omega
          have h4 : free ≤ r ∧ r < free + (j + 1) := by omega
          simp [h1, h2, h3, h4]
        · have h4 : ¬ (free ≤ r ∧ r < free + (j + 1)) := by omega
          simp [h1, h2, h4]
    simp only [evalArgs, dif_pos hjn, exec_seq_iff]
    constructor
    · rintro ⟨τ, h1, h2⟩
      obtain ⟨ys, hys, rfl⟩ := (ih (le_of_lt hjn) τ).mp h1
      obtain ⟨y, hy, rfl⟩ := (hg ⟨j, hjn⟩ args (free + j) (free + n) _ (hFτ ys) σ').mp h2
      rw [hargv] at hy
      refine ⟨Function.update ys j y, fun i hi => ?_, hupd ys y⟩
      by_cases hij : i = j
      · subst hij; simpa using hy
      · rw [Function.update_of_ne hij]; exact hys i (by omega)
    · rintro ⟨ys, hys, rfl⟩
      refine ⟨setBlock σ free j ys, (ih (le_of_lt hjn) _).mpr ⟨ys, fun i hi => hys i (by omega), rfl⟩,
        (hg ⟨j, hjn⟩ args (free + j) (free + n) _ (hFτ ys) _).mpr ⟨ys j, ?_, ?_⟩⟩
      · rw [hargv]; exact hys j (Nat.lt_succ_self j)
      · rw [hupd, Function.update_eq_self]

/-- **Composition.** -/
theorem spec_comp {m n : ℕ} {cf : (Fin n → ℕ) → ℕ → ℕ → Prog}
    {cg : Fin n → (Fin m → ℕ) → ℕ → ℕ → Prog} {f : List.Vector ℕ n →. ℕ}
    {g : Fin n → List.Vector ℕ m →. ℕ} (hf : Spec cf f) (hg : ∀ i, Spec (cg i) (g i)) :
    Spec (compProg cf cg) (fun v => (List.Vector.mOfFn fun i => g i v) >>= f) := by
  intro args out free σ hF σ'
  have hev := exec_evalArgs hg args out free σ hF n le_rfl
  -- facts about the store after evaluating the arguments
  have hFτ : ∀ ys, Frame (fun i : Fin n => free + (i : ℕ)) out (free + n) (setBlock σ free n ys) :=
    fun ys =>
      { args_lt := fun i => by have := i.isLt; omega
        out_lt := lt_of_lt_of_le hF.out_lt (Nat.le_add_right _ _)
        args_ne := fun i => by have := hF.out_lt; omega
        out_zero := by
          have := hF.out_lt
          simp only [setBlock]
          rw [if_neg (by omega)]
          exact hF.out_zero
        free_zero := fun r hr => by
          simp only [setBlock]
          rw [if_neg (by omega)]
          exact hF.free_zero _ (by omega) }
  have hargv : ∀ ys, argv (fun i : Fin n => free + (i : ℕ)) (setBlock σ free n ys)
      = List.Vector.ofFn fun i : Fin n => ys i := fun ys => by
    simp only [argv, setBlock]
    congr 1
    funext i
    have := i.isLt
    rw [if_pos (by omega)]
    congr 1
    omega
  have hclr : ∀ ys z, (fun r => if free ≤ r ∧ r < free + n then 0
      else Function.update (setBlock σ free n ys) out z r) = Function.update σ out z :=
    fun ys z => by
      funext r
      have := hF.out_lt
      simp only [setBlock, Function.update_apply]
      by_cases h1 : free ≤ r ∧ r < free + n
      · rw [if_pos h1, if_neg (by omega)]
        exact (hF.free_zero r h1.1).symm
      · rw [if_neg h1, if_neg h1]
  -- `f` is a `PFun`, which `simp` does not see through: restate the bind explicitly
  show Exec (compProg cf cg args out free) σ σ' ↔
    ∃ y ∈ Part.bind (List.Vector.mOfFn fun i => g i (argv args σ)) (fun w => f w),
      σ' = Function.update σ out y
  simp only [compProg, exec_seq_iff, Part.mem_bind_iff, mem_mOfFn]
  constructor
  · rintro ⟨τ₁, h1, τ₂, h2, h3⟩
    obtain ⟨ys, hys, rfl⟩ := (hev τ₁).mp h1
    obtain ⟨z, hz, rfl⟩ := (hf _ out (free + n) _ (hFτ ys) τ₂).mp h2
    have h3' := h3.det (exec_clearBlock free n _)
    rw [hclr] at h3'
    rw [hargv] at hz
    refine ⟨z, ⟨List.Vector.ofFn fun i : Fin n => ys i, fun i => ?_, hz⟩, h3'⟩
    rw [List.Vector.get_ofFn]
    exact hys i i.isLt
  · rintro ⟨y, ⟨w, hw, hyw⟩, rfl⟩
    let ys : ℕ → ℕ := fun i => if h : i < n then w.get ⟨i, h⟩ else 0
    have hwys : (List.Vector.ofFn fun i : Fin n => ys i) = w := by
      apply List.Vector.ext
      intro i
      rw [List.Vector.get_ofFn]
      simp [ys]
    refine ⟨setBlock σ free n ys, (hev _).mpr ⟨ys, fun i hi => ?_, rfl⟩,
      Function.update (setBlock σ free n ys) out y,
      (hf _ out (free + n) _ (hFτ ys) _).mpr ⟨y, ?_, rfl⟩, ?_⟩
    · simp only [ys, dif_pos hi]; exact hw ⟨i, hi⟩
    · rw [hargv, hwys]; exact hyw
    · exact (exec_clearBlock free n _).cast (hclr ys y)

theorem tspec_comp {m n : ℕ} {cf : (Fin n → ℕ) → ℕ → ℕ → Prog}
    {cg : Fin n → (Fin m → ℕ) → ℕ → ℕ → Prog} {f : List.Vector ℕ n → ℕ}
    {g : Fin n → List.Vector ℕ m → ℕ} (hf : TSpec cf f) (hg : ∀ i, TSpec (cg i) (g i)) :
    TSpec (compProg cf cg) (fun a => f (List.Vector.ofFn fun i => g i a)) := by
  apply tspec_of_spec
  have h := spec_comp (spec_of_tspec hf) (fun i => spec_of_tspec (hg i))
  have e : (fun v => (List.Vector.mOfFn fun i => (g i : List.Vector ℕ m →. ℕ) v)
        >>= (f : List.Vector ℕ n →. ℕ))
      = ((fun a => f (List.Vector.ofFn fun i => g i a) : List.Vector ℕ m → ℕ) :
          List.Vector ℕ m →. ℕ) := by
    funext v
    show Part.bind (List.Vector.mOfFn fun i => Part.some (g i v)) (fun w => Part.some (f w))
      = Part.some (f (List.Vector.ofFn fun i => g i v))
    rw [Vector.mOfFn_part_some, Part.bind_some]
  rwa [e] at h

/-! ## Primitive recursion -/

/-- The program for primitive recursion `h (x, w) = rec (f w) (fun y ih => g (y, ih, w)) x`.
Scratch registers: `free` counts `y`, `free + 1` holds the previous value, `free + 2` counts
down from `x`. -/
def precProg {n : ℕ} (cf : (Fin n → ℕ) → ℕ → ℕ → Prog)
    (cg : (Fin (n + 2) → ℕ) → ℕ → ℕ → Prog) : (Fin (n + 1) → ℕ) → ℕ → ℕ → Prog :=
  fun args out free =>
    cf (fun i => args i.succ) out (free + 3) ;;
    copy (args 0) (free + 2) (free + 1) ;;
    .loop (free + 2)
      (transfer out (free + 1) ;;
        cg (Fin.cons free (Fin.cons (free + 1) fun i => args i.succ)) out (free + 3) ;;
        clear (free + 1) ;; .inc free) ;;
    clear free

/-- **Primitive recursion.** -/
theorem tspec_prec {n : ℕ} {cf : (Fin n → ℕ) → ℕ → ℕ → Prog}
    {cg : (Fin (n + 2) → ℕ) → ℕ → ℕ → Prog} {f : List.Vector ℕ n → ℕ}
    {g : List.Vector ℕ (n + 2) → ℕ} (hf : TSpec cf f) (hg : TSpec cg g) :
    TSpec (precProg cf cg)
      (fun v : List.Vector ℕ (n + 1) =>
        v.head.rec (f v.tail) fun y IH => g (y ::ᵥ IH ::ᵥ v.tail)) := by
  intro args out free σ hF
  show Exec _ σ (Function.update σ out
    ((argv args σ).head.rec (f (argv args σ).tail) fun y IH => g (y ::ᵥ IH ::ᵥ (argv args σ).tail)))
  rw [argv_head, argv_tail]
  -- notation
  set w := argv (fun i => args i.succ) σ with hw
  let R : ℕ → ℕ := fun j => Nat.rec (f w) (fun y IH => g (y ::ᵥ IH ::ᵥ w)) j
  let S : ℕ → ℕ → Store := fun j d =>
    Function.update (Function.update (Function.update σ out (R j)) free j) (free + 2) d
  -- register facts
  have ho := hF.out_lt
  have ha0 := hF.args_lt 0
  have ha0' := hF.args_ne 0
  have hz0 : σ free = 0 := hF.free_zero _ le_rfl
  have hz1 : σ (free + 1) = 0 := hF.free_zero _ (by omega)
  have hz2 : σ (free + 2) = 0 := hF.free_zero _ (by omega)
  have hSout : ∀ j d, S j d out = R j := fun j d => by
    simp [S, show out ≠ free + 2 by omega, show out ≠ free by omega]
  have hSfree : ∀ j d, S j d free = j := fun j d => by simp [S]
  have hSt : ∀ j d, S j d (free + 1) = 0 := fun j d => by
    simp [S, show free + 1 ≠ out by omega, hz1]
  have hSxc : ∀ j d, S j d (free + 2) = d := fun j d => by simp [S]
  have hSother : ∀ j d r, r ≠ out → r ≠ free → r ≠ free + 2 → S j d r = σ r := fun j d r h1 h2 h3 => by
    simp [S, h1, h2, h3]
  -- step 1: the base case `f w` into `out`
  have h1 : Exec (cf (fun i => args i.succ) out (free + 3)) σ (Function.update σ out (f w)) :=
    hf (fun i => args i.succ) out (free + 3) σ
      { args_lt := fun i => by have := hF.args_lt i.succ; omega
        out_lt := by omega
        args_ne := fun i => hF.args_ne i.succ
        out_zero := hF.out_zero
        free_zero := fun r hr => hF.free_zero r (by omega) }
  -- step 2: copy `x` into the countdown register
  have h2 : Exec (copy (args 0) (free + 2) (free + 1)) (Function.update σ out (f w))
      (S 0 (σ (args 0))) := by
    refine (exec_copy (by omega) (by omega) (by omega) _ ?_ ?_).cast ?_
    · rw [Function.update_of_ne (by omega)]; exact hz2
    · rw [Function.update_of_ne (by omega)]; exact hz1
    · simp only [S, R]
      funext x
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | omega | (subst_vars; omega)
  -- step 3: the loop
  have h3 : ∀ d j, Exec
      (.loop (free + 2)
        (transfer out (free + 1) ;;
          cg (Fin.cons free (Fin.cons (free + 1) fun i => args i.succ)) out (free + 3) ;;
          clear (free + 1) ;; .inc free)) (S j d) (S (j + d) 0) := by
    intro d
    induction d with
    | zero => intro j; exact .loopZero (hSxc j 0)
    | succ d ih =>
      intro j
      have hdec : Function.update (S j (d + 1)) (free + 2) (S j (d + 1) (free + 2) - 1) = S j d := by
        rw [hSxc]; simp [S]
      refine .loopSucc (by rw [hSxc]; omega) ?_
        ((ih (j + 1)).cast (by rw [show j + 1 + d = j + (d + 1) by omega]))
      rw [hdec]
      -- the body
      set τ₁ := Function.update (Function.update (S j d) (free + 1)
        (S j d (free + 1) + S j d out)) out 0 with hτ₁
      have hτ₁out : τ₁ out = 0 := by simp [hτ₁]
      have hτ₁free : τ₁ free = j := by
        simp [hτ₁, show free ≠ out by omega, hSfree]
      have hτ₁t : τ₁ (free + 1) = R j := by
        simp [hτ₁, show free + 1 ≠ out by omega, hSt, hSout]
      have hτ₁other : ∀ r, r ≠ out → r ≠ free → r ≠ free + 1 → r ≠ free + 2 → τ₁ r = σ r :=
        fun r r1 r2 r3 r4 => by
          simp [hτ₁, r1, r3, hSother j d r r1 r2 r4]
      have hFτ : Frame (Fin.cons free (Fin.cons (free + 1) fun i => args i.succ) : Fin (n + 2) → ℕ)
          out (free + 3) τ₁ :=
        { args_lt := fun i => by
            refine Fin.cases ?_ (fun i => ?_) i
            · simp
            · refine Fin.cases ?_ (fun i => ?_) i
              · simp
              · have := hF.args_lt i.succ; simp; omega
          out_lt := by omega
          args_ne := fun i => by
            refine Fin.cases ?_ (fun i => ?_) i
            · simp; omega
            · refine Fin.cases ?_ (fun i => ?_) i
              · simp; omega
              · simpa using hF.args_ne i.succ
          out_zero := hτ₁out
          free_zero := fun r hr => by
            rw [hτ₁other r (by omega) (by omega) (by omega) (by omega)]
            exact hF.free_zero r (by omega) }
      have hargv : argv (Fin.cons free (Fin.cons (free + 1) fun i => args i.succ) : Fin (n + 2) → ℕ) τ₁
          = j ::ᵥ R j ::ᵥ w := by
        rw [argv_cons, argv_cons, hτ₁free, hτ₁t]
        congr 2
        exact argv_congr fun i => by
          have := hF.args_lt i.succ
          have := hF.args_ne i.succ
          exact hτ₁other _ (by omega) (by omega) (by omega) (by omega)
      have hcg := hg _ out (free + 3) τ₁ hFτ
      rw [hargv] at hcg
      refine .seq (exec_transfer (show out ≠ free + 1 by omega) _) (.seq hcg
        (.seq (exec_clear _ _) ((Exec.inc _ _).cast ?_)))
      -- the store after the body is `S (j + 1) d`
      funext x
      by_cases x1 : x = out
      · subst x1
        simp [S, R, Function.update_apply, show x ≠ free by omega, show x ≠ free + 1 by omega,
          show x ≠ free + 2 by omega]
      · by_cases x2 : x = free
        · subst x2
          simp [S, hτ₁free, show x ≠ out by omega]
        · by_cases x3 : x = free + 1
          · subst x3
            simp [S, Function.update_apply, show free + 1 ≠ out by omega, hz1]
          · by_cases x4 : x = free + 2
            · subst x4
              simp [S, Function.update_apply, show free + 2 ≠ out by omega, hτ₁]
            · simp [Function.update_apply, x1, x2, x3, hτ₁other x x1 x2 x3 x4,
                hSother (j + 1) d x x1 x2 x4]
  -- step 4: clear the counter
  have h4 : Exec (clear free) (S (0 + σ (args 0)) 0)
      (Function.update σ out (R (σ (args 0)))) := by
    refine (exec_clear _ _).cast ?_
    rw [Nat.zero_add]
    simp only [S]
    funext x
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega | (subst_vars; omega)
  exact .seq h1 (.seq h2 (.seq (h3 _ 0) h4))

/-! ## Unbounded search -/

/-- The program for `μ i. f (i, v) = 0`. The candidate `i` lives in `out`; the scratch register
`free` holds `f (i, v)`. -/
def rfindProg {n : ℕ} (cf : (Fin (n + 1) → ℕ) → ℕ → ℕ → Prog) : (Fin n → ℕ) → ℕ → ℕ → Prog :=
  fun args out free =>
    cf (Fin.cons out args) free (free + 1) ;;
    .loop free (clear free ;; .inc out ;; cf (Fin.cons out args) free (free + 1))

/-- **Unbounded search.** The program halts exactly when a zero exists, with the least one. -/
theorem spec_rfind {n : ℕ} {cf : (Fin (n + 1) → ℕ) → ℕ → ℕ → Prog}
    {f : List.Vector ℕ (n + 1) → ℕ} (hf : TSpec cf f) :
    Spec (rfindProg cf)
      (fun v => Nat.rfind fun i => Part.some (decide (f (i ::ᵥ v) = 0))) := by
  intro args out free σ hF σ'
  show Exec _ σ σ' ↔ ∃ y ∈ Nat.rfind (fun i => Part.some (decide (f (i ::ᵥ argv args σ) = 0))),
    σ' = Function.update σ out y
  set v := argv args σ with hv
  have ho := hF.out_lt
  have hz0 : σ free = 0 := hF.free_zero _ le_rfl
  let T : ℕ → Store := fun i => Function.update (Function.update σ out i) free (f (i ::ᵥ v))
  -- one evaluation of `f (i, v)` into `free`
  have hcf : ∀ (τ : Store) (i : ℕ), τ out = i → τ free = 0 →
      (∀ r, r ≠ out → r ≠ free → τ r = σ r) →
      Exec (cf (Fin.cons out args) free (free + 1)) τ (Function.update τ free (f (i ::ᵥ v))) := by
    intro τ i h1 h2 h3
    have hFτ : Frame (Fin.cons out args : Fin (n + 1) → ℕ) free (free + 1) τ :=
      { args_lt := fun j => by
          refine Fin.cases ?_ (fun j => ?_) j
          · simp; omega
          · have := hF.args_lt j; simp; omega
        out_lt := by omega
        args_ne := fun j => by
          refine Fin.cases ?_ (fun j => ?_) j
          · simp; omega
          · have := hF.args_lt j; simp; omega
        out_zero := h2
        free_zero := fun r hr => by
          rw [h3 r (by omega) (by omega)]; exact hF.free_zero r (by omega) }
    have := hf _ free (free + 1) τ hFτ
    rwa [argv_cons, h1, argv_congr (σ := σ) fun j => by
      have := hF.args_lt j
      have := hF.args_ne j
      exact h3 _ (by omega) (by omega)] at this
  have hTout : ∀ i, T i out = i := fun i => by
    simp [T, show out ≠ free by omega]
  have hTfree : ∀ i, T i free = f (i ::ᵥ v) := fun i => by simp [T]
  -- the first evaluation
  have h0 : Exec (cf (Fin.cons out args) free (free + 1)) σ (T 0) := by
    refine (hcf σ 0 hF.out_zero hz0 (fun _ _ _ => rfl)).cast ?_
    simp only [T]
    congr 1
    have := Function.update_eq_self out σ
    rw [hF.out_zero] at this
    exact this.symm
  -- one iteration of the loop body
  have hbody : ∀ i, Exec (clear free ;; .inc out ;; cf (Fin.cons out args) free (free + 1))
      (Function.update (T i) free (T i free - 1)) (T (i + 1)) := by
    intro i
    refine .seq (exec_clear _ _) (.seq (.inc _ _) ((hcf _ (i + 1) ?_ ?_ ?_).cast ?_))
    · simp [show out ≠ free by omega, hTout]
    · simp [Function.update_apply, show free ≠ out by omega]
    · intro r r1 r2; simp [T, Function.update_apply, r1, r2]
    · funext x
      simp only [T, Function.update_apply]
      split_ifs <;> first | rfl | omega
  -- forward: if a least zero exists at distance `d`, the loop finds it
  have hfwd : ∀ d i, f ((i + d) ::ᵥ v) = 0 → (∀ m, i ≤ m → m < i + d → f (m ::ᵥ v) ≠ 0) →
      Exec (.loop free (clear free ;; .inc out ;; cf (Fin.cons out args) free (free + 1)))
        (T i) (Function.update σ out (i + d)) := by
    intro d
    induction d with
    | zero =>
      intro i hi _
      refine (Exec.loopZero (by rw [hTfree]; exact hi)).cast ?_
      rw [Nat.add_zero] at hi ⊢
      simp only [T, hi]
      funext x
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | omega | (subst_vars; omega)
    | succ d ih =>
      intro i hi hmin
      refine .loopSucc (by rw [hTfree]; exact hmin i le_rfl (by omega)) (hbody i) ?_
      refine (ih (i + 1) (by rwa [show i + 1 + d = i + (d + 1) by omega])
        (fun m h1 h2 => hmin m (by omega) (by omega))).cast ?_
      rw [show i + 1 + d = i + (d + 1) by omega]
  -- backward: if the loop terminates, it terminates at a least zero
  have hbwd : ∀ (p : Prog) (τ σ' : Store), Exec p τ σ' →
      p = .loop free (clear free ;; .inc out ;; cf (Fin.cons out args) free (free + 1)) →
      ∀ i, τ = T i → ∃ d, f ((i + d) ::ᵥ v) = 0 ∧
        (∀ m, i ≤ m → m < i + d → f (m ::ᵥ v) ≠ 0) ∧ σ' = Function.update σ out (i + d) := by
    intro p τ σ' h
    induction h with
    | skip => intro hp; cases hp
    | inc => intro hp; cases hp
    | seq => intro hp; cases hp
    | loopZero hz =>
      intro hp i hτ
      cases hp
      subst hτ
      rw [hTfree] at hz
      refine ⟨0, hz, fun m h1 h2 => absurd h2 (by omega), ?_⟩
      simp only [T, hz, Nat.add_zero]
      funext x
      simp only [Function.update_apply]
      split_ifs <;> first | rfl | omega | (subst_vars; omega)
    | loopSucc hnz hb _ _ ih =>
      intro hp i hτ
      cases hp
      subst hτ
      rw [hTfree] at hnz
      obtain ⟨d, hd, hmin, hσ'⟩ := ih rfl (i + 1) (hb.det (hbody i))
      refine ⟨d + 1, by rwa [show i + (d + 1) = i + 1 + d by omega], fun m h1 h2 => ?_,
        by rw [hσ', show i + (d + 1) = i + 1 + d by omega]⟩
      by_cases hmi : m = i
      · subst hmi; exact hnz
      · exact hmin m (by omega) (by omega)
  -- assemble
  rw [rfindProg, exec_seq_of_left h0]
  constructor
  · intro h
    obtain ⟨d, hd, hmin, hσ'⟩ := hbwd _ _ _ h rfl 0 rfl
    rw [Nat.zero_add] at hd hσ'
    refine ⟨d, Nat.mem_rfind.mpr ⟨by simp [hd], fun {m} hm => ?_⟩, hσ'⟩
    have := hmin m (Nat.zero_le m) (by omega)
    simp [this]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy1, hy2⟩ := Nat.mem_rfind.mp hy
    have h := hfwd y 0 (by simpa using hy1) (fun m _ hm => by
      have := hy2 (m := m) (by omega)
      simpa using this)
    rwa [Nat.zero_add] at h

/-! ## The compilation theorem -/

/-- Every primitive recursive function (in Mathlib's `Nat.Primrec'` presentation) is computed by
a structured counter program. -/
theorem exists_tspec_of_primrec' {n : ℕ} {f : List.Vector ℕ n → ℕ} (hf : Nat.Primrec' f) :
    ∃ cmp, TSpec cmp f := by
  induction hf with
  | zero => exact ⟨_, tspec_zero⟩
  | succ => exact ⟨_, tspec_succ⟩
  | get i => exact ⟨_, tspec_get i⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    choose cg hcg using ihg
    exact ⟨_, tspec_comp hcf hcg⟩
  | prec _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    obtain ⟨cg, hcg⟩ := ihg
    exact ⟨_, tspec_prec hcf hcg⟩

/-- **Every partial recursive function (in Mathlib's `Nat.Partrec'` presentation) is computed by
a structured counter program**, under the calling convention `Spec`. -/
theorem exists_spec_of_partrec' {n : ℕ} {f : List.Vector ℕ n →. ℕ} (hf : Nat.Partrec' f) :
    ∃ cmp, Spec cmp f := by
  induction hf with
  | prim hf =>
    obtain ⟨c, hc⟩ := exists_tspec_of_primrec' hf
    exact ⟨c, spec_of_tspec hc⟩
  | comp g _ _ ihf ihg =>
    obtain ⟨cf, hcf⟩ := ihf
    choose cg hcg using ihg
    exact ⟨_, spec_comp hcf hcg⟩
  | rfind _ ih =>
    obtain ⟨cf, hcf⟩ := ih
    exact ⟨_, spec_rfind (tspec_of_spec hcf)⟩

end Minsky
