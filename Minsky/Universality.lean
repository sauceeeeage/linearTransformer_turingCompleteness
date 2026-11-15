import Minsky.Partrec
import Minsky.Flatten
import LinAttnTC.Results.Universality

/-!
# Minsky's theorem: counter machines compute every partial recursive function

Putting the two compilers together. For a partial recursive `f : ℕ →. ℕ`:

1. `Minsky/Partrec.lean` gives a structured program `p` that reads `n` from register `0` and
   writes `f n` to register `1` (halting iff `f n` is defined);
2. `Minsky/Flatten.lean` turns `p` into a flat counter machine;
3. here we append the *output loop* `while r₁ ≠ 0 do (r₁ := r₁ - 1; out)`, so that the number of
   `out` steps is `f n`, as the conventions of `LinAttnTC/Machine/Counter.lean` require.

The result is `minskyUniversality : LinAttnTC.MinskyUniversality`, the hypothesis of the
conditional theorem `LinAttnTC.D5_conditional`.
-/

namespace Minsky

open LinAttnTC StateTransition

/-- Labels of the final machine: the program points of `p`, then the three labels of the output
loop (`0`: test, `1`: emit, `2`: halt). -/
abbrev Lbl (p : Prog) : Type := Pt p ⊕ Fin 3

/-- The counter machine for the program `p`: the code of `p`, followed by the output loop on
register `1`. -/
def machine (k : ℕ) [NeZero k] (p : Prog) : CounterMachine k (Lbl p) where
  start := entry p (.inr 0) Sum.inl
  prog := fun ℓ =>
    match ℓ with
    | .inl x => code k p (.inr 0) Sum.inl x
    | .inr 0 => .jzdec (reg k 1) (.inr 2) (.inr 1)
    | .inr 1 => .out (.inr 0)
    | .inr 2 => .halt

/-- The store holding the input `n` in register `0` and `0` everywhere else. -/
def inputStore (n : ℕ) : Store := fun r => if r = 0 then n else 0

section Run

variable {k : ℕ} [NeZero k] (p : Prog)

theorem toRegs_inputStore (n : ℕ) : toRegs k (inputStore n) = Pi.single 0 n := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [toRegs, inputStore]
  · have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
    simp [toRegs, inputStore, this, hi]

/-- The output loop: from the test label with `y` in register `1`, the machine performs `y`
`out` steps and reaches the halt label. -/
theorem out_loop (y : ℕ) : ∀ (c : Fin k → ℕ) (o : ℕ), c (reg k 1) = y →
    ∃ c', Reaches (machine k p).step ⟨.inr 0, c, o⟩ ⟨.inr 2, c', o + y⟩ := by
  induction y with
  | zero =>
    intro c o hc
    refine ⟨c, Relation.ReflTransGen.single ?_⟩
    simp [CounterMachine.step, machine, hc]
  | succ y ih =>
    intro c o hc
    obtain ⟨c', hc'⟩ := ih (Function.update c (reg k 1) (c (reg k 1) - 1)) (o + 1)
      (by simp [hc])
    refine ⟨c', Relation.ReflTransGen.head
      (b := ⟨.inr 1, Function.update c (reg k 1) (c (reg k 1) - 1), o⟩) ?_
      (Relation.ReflTransGen.head
        (b := ⟨.inr 0, Function.update c (reg k 1) (c (reg k 1) - 1), o + 1⟩) ?_ ?_)⟩
    · simp [CounterMachine.step, machine, hc]
    · simp [CounterMachine.step, machine]
    · rwa [show o + (y + 1) = o + 1 + y by omega]

/-- If `p` computes `f` from register `0` into register `1`, then `machine k p` computes `f` in
the sense of `CounterMachine.Computes`. -/
theorem machine_computes (hk : 2 ≤ k) (hr : p.RegsLt k) (f : ℕ →. ℕ)
    (hp : ∀ n σ', Exec p (inputStore n) σ' ↔
      ∃ y ∈ f n, σ' = Function.update (inputStore n) 1 y) :
    (machine k p).Computes f := by
  have hE : Embedded (machine k p) p (.inr 0) Sum.inl := fun _ => rfl
  have hhalt : ∀ (c : Fin k → ℕ) (o : ℕ), (machine k p).step ⟨.inr 2, c, o⟩ = none := by
    intro c o; simp [CounterMachine.step, machine]
  have hinit : ∀ n, (machine k p).init n
      = ⟨entry p (.inr 0) Sum.inl, toRegs k (inputStore n), 0⟩ := by
    intro n; rw [toRegs_inputStore]; rfl
  -- from the test label with result `y`, the machine halts with output `y`
  have hfin : ∀ (n y : ℕ), ∃ c', (⟨.inr 2, c', 0 + y⟩ : Cfg k (Lbl p)) ∈
      eval (machine k p).step ⟨.inr 0, toRegs k (Function.update (inputStore n) 1 y), 0⟩ := by
    intro n y
    obtain ⟨c', hc'⟩ := out_loop p y (toRegs k (Function.update (inputStore n) 1 y)) 0
      (by rw [toRegs_reg (by omega)]; simp)
    exact ⟨c', mem_eval.mpr ⟨hc', hhalt _ _⟩⟩
  intro n
  ext x
  simp only [CounterMachine.run, Part.mem_map_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨hreach, hnone⟩ := mem_eval.mp hb
    rw [hinit] at hreach
    obtain ⟨N, hN⟩ := reaches_stepsTo hreach
    obtain ⟨σ', N', -, hexec, hs⟩ :=
      exec_of_stepsTo (machine k p) p N (.inr 0) Sum.inl (inputStore n) 0 b hE hr hN hnone
    obtain ⟨y, hy, rfl⟩ := (hp n σ').mp hexec
    obtain ⟨c', hc'⟩ := hfin n y
    have hb' : b ∈ eval (machine k p).step
        ⟨.inr 0, toRegs k (Function.update (inputStore n) 1 y), 0⟩ :=
      mem_eval.mpr ⟨stepsTo_reaches hs, hnone⟩
    rw [Part.mem_unique hb' hc']
    simpa using hy
  · intro hx
    have hexec : Exec p (inputStore n) (Function.update (inputStore n) 1 x) :=
      (hp n _).mpr ⟨x, hx, rfl⟩
    obtain ⟨c', hc'⟩ := hfin n x
    have h1 := reaches_of_exec (machine k p) hexec (.inr 0) Sum.inl 0 hE hr
    obtain ⟨h2, hnone⟩ := mem_eval.mp hc'
    refine ⟨⟨.inr 2, c', 0 + x⟩, mem_eval.mpr ⟨?_, hnone⟩, by simp⟩
    rw [hinit]
    exact h1.trans h2

end Run

/-- **Minsky's theorem (1967).** Every partial recursive function `ℕ →. ℕ` is computed by a
counter machine with finitely many counters and labels, with the input in counter `0` and the
output given by the number of `out` steps. -/
theorem counterComputable_of_partrec (f : ℕ →. ℕ) (hf : Nat.Partrec f) : CounterComputable f := by
  have h1 : Nat.Partrec' (fun v : List.Vector ℕ 1 => f v.head) :=
    Nat.Partrec'.part_iff₁.mpr (Partrec.nat_iff.mpr hf)
  obtain ⟨cmp, hcmp⟩ := exists_spec_of_partrec' h1
  have hk : 0 < max (cmp (fun _ => 0) 1 2).bound 2 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have : NeZero (max (cmp (fun _ => 0) 1 2).bound 2) := ⟨hk.ne'⟩
  refine ⟨max (cmp (fun _ => 0) 1 2).bound 2, inferInstance, Lbl (cmp (fun _ => 0) 1 2),
    inferInstance, machine _ (cmp (fun _ => 0) 1 2),
    machine_computes _ (le_max_right _ _) (Prog.regsLt_of_bound_le _ (le_max_left _ _)) f ?_⟩
  intro n σ'
  have hF : Frame (fun _ : Fin 1 => 0) 1 2 (inputStore n) :=
    { args_lt := fun _ => by norm_num
      out_lt := by norm_num
      args_ne := fun _ => by norm_num
      out_zero := by simp [inputStore]
      free_zero := fun r hr => by
        have : r ≠ 0 := by omega
        simp [inputStore, this] }
  have hh : (argv (fun _ : Fin 1 => 0) (inputStore n)).head = n := by
    rw [argv_head]; simp [inputStore]
  have h : Exec (cmp (fun _ => 0) 1 2) (inputStore n) σ' ↔
      ∃ y ∈ f (argv (fun _ : Fin 1 => 0) (inputStore n)).head,
        σ' = Function.update (inputStore n) 1 y :=
    hcmp (fun _ => 0) 1 2 (inputStore n) hF σ'
  rwa [hh] at h

/-- Minsky's theorem, in the form assumed by `LinAttnTC.D5_conditional`. -/
theorem minskyUniversality : MinskyUniversality :=
  counterComputable_of_partrec

end Minsky
