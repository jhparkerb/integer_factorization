import IntegerFactorization.Model.Compile.Sim

/-!
# Compilation of frame-local RAM programs to `LVMachine`s (T0.8)

The output convention: a factoring program outputs the list `[p₁, e₁, p₂, e₂, …]`, and
`encodeOut` (`Model/Compile/Layout.lean`) turns it into the `OutSym` encoding of
`Statement.lean`.

`compile` is stated for inputs on which the program halts on **every** coin sequence (which is
what `factoring_program_exists` provides), and then asserts that the machine also halts on every
coin sequence. Outputs, expected time and worst-case space transfer with constant overhead plus
the input length. The machine reads one coin per transition while the program reads coins on
demand, so the machine run on `ω` simulates the program run on a subsequence of `ω`
(`compile_pointwise`); the expected time transfers because that subsequence is again a fair coin
sequence (`lintegral_select`).

`compile` is proved here from `compile_pointwise`, `lintegral_select` and
`Prog.exists_run_congr_prefix`, which are proved (their files `Compile/Resample.lean`,
`Compile/Sim.lean`, `Compile/ExecFacts.lean` contain no `sorry`); `compile` itself stays open
through the remaining `sorry`s of `Model/Compile/*.lean` (see the note on `compile`).
Proof design: `docs/design/compile.md`.
-/

namespace IntegerFactorization.Model

open IntegerFactorization

open MeasureTheory
open scoped ENNReal

/-- **T0.8** compilation theorem. The primitive `primeTest` is implemented with the AKS machine
of classical input C8 (a `KTM`, simulated on stacks: one tape is two stacks). The result is
transferred to the `KTM` model of `Statement.lean` by `tm2_to_ktm`.

Open: depends on the `sorry`s of `Model/Compile/*.lean`. -/
theorem compile (hA : ∃ M : KTM, AKSMachineSpec M) (p : Prog) : ∃ (M : LVMachine) (C : ℝ), 0 < C ∧
    ∀ N : ℕ, 2 ≤ N → (∀ ω, (p.run [(N : ℤ)] ω).isSome) →
    -- the machine halts on every coin sequence
    (∀ ω, M.time N ω ≠ ⊤) ∧
    -- outputs: every halting machine run outputs an encoding of some halting program output
    (∀ ω t, M.Halted (M.cfg N ω t) →
      ∃ ω' r, p.run [(N : ℤ)] ω' = some r ∧ M.output (M.cfg N ω t) = encodeOut r.out) ∧
    -- expected time
    ∫⁻ ω, (M.time N ω : ℝ≥0∞) ∂coinMeasure ≤
      ENNReal.ofReal C * (p.expTime [(N : ℤ)] + (Nat.size N : ℝ≥0∞) + 1) ∧
    -- worst-case space
    (M.worstSpace N : ℝ≥0∞) ≤
      ENNReal.ofReal C * ((p.worstSpace [(N : ℤ)] : ℝ≥0∞) + (Nat.size N : ℝ≥0∞) + 1) := by
  obtain ⟨M, C, τ, hC, h⟩ := compile_pointwise hA p
  refine ⟨M, C, by exact_mod_cast hC, fun N hN hH => ?_⟩
  obtain ⟨hsel, hpt⟩ := h N hN hH
  have : IsProbabilityMeasure coinMeasure := by unfold coinMeasure; infer_instance
  rw [ENNReal.ofReal_natCast]
  -- pointwise bounds in `ℝ≥0∞`, in terms of `p.time` and `p.space` at the selected coins
  have htime : ∀ ω, (M.time N ω : ℝ≥0∞) ≤
      (C : ℝ≥0∞) * ((p.time [(N : ℤ)] (select (τ N) ω) : ℝ≥0∞) + (Nat.size N : ℝ≥0∞) + 1) := by
    intro ω
    obtain ⟨r, hr, ht, -⟩ := hpt ω
    have := ENat.toENNReal_le.mpr ht
    simp only [Prog.time, hr]
    push_cast at this ⊢
    exact this
  have hspace : ∀ ω, (M.space N ω : ℝ≥0∞) ≤
      (C : ℝ≥0∞) * ((p.space [(N : ℤ)] (select (τ N) ω) : ℝ≥0∞) + (Nat.size N : ℝ≥0∞) + 1) := by
    intro ω
    obtain ⟨r, hr, -, hs, -⟩ := hpt ω
    have := ENat.toENNReal_le.mpr hs
    simp only [Prog.space, hr]
    push_cast at this ⊢
    exact this
  refine ⟨fun ω htop => ?_, fun ω t ht => ?_, ?_, ?_⟩
  · obtain ⟨r, -, ht, -⟩ := hpt ω
    rw [htop] at ht
    exact ENat.coe_ne_top _ (top_le_iff.mp ht)
  · obtain ⟨r, hr, -, -, hout⟩ := hpt ω
    exact ⟨_, r, hr, hout t ht⟩
  · obtain ⟨B, hB⟩ := Prog.exists_run_congr_prefix p [(N : ℤ)] hH
    calc ∫⁻ ω, (M.time N ω : ℝ≥0∞) ∂coinMeasure
        ≤ ∫⁻ ω, (C : ℝ≥0∞) * ((p.time [(N : ℤ)] (select (τ N) ω) : ℝ≥0∞) +
            (Nat.size N : ℝ≥0∞) + 1) ∂coinMeasure := lintegral_mono htime
      _ = (C : ℝ≥0∞) * (∫⁻ ω, (p.time [(N : ℤ)] (select (τ N) ω) : ℝ≥0∞) ∂coinMeasure +
            (Nat.size N : ℝ≥0∞) + 1) := by
          rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top C),
            lintegral_add_right _ measurable_const, lintegral_add_right _ measurable_const,
            lintegral_const, lintegral_const, measure_univ, mul_one, mul_one]
      _ = _ := by
          rw [lintegral_select hsel (fun ω => (p.time [(N : ℤ)] ω : ℝ≥0∞)) B
            (fun ω ω' h => by simp only [Prog.time, hB ω ω' h])]
          rfl
  · have hle : ∀ ω, (p.space [(N : ℤ)] (select (τ N) ω) : ℝ≥0∞) ≤
        (p.worstSpace [(N : ℤ)] : ℝ≥0∞) := fun ω =>
      ENat.toENNReal_le.mpr (le_iSup (p.space [(N : ℤ)]) _)
    have hall : ∀ ω, M.space N ω ≤ (C : ℕ∞) * (p.worstSpace [(N : ℤ)] + Nat.size N + 1) := by
      intro ω
      obtain ⟨r, hr, -, hs, -⟩ := hpt ω
      refine hs.trans ?_
      have hrs : (r.space : ℕ∞) ≤ p.worstSpace [(N : ℤ)] := by
        have : p.space [(N : ℤ)] (select (τ N) ω) ≤ p.worstSpace [(N : ℤ)] :=
          le_iSup (p.space [(N : ℤ)]) _
        simpa only [Prog.space, hr] using this
      push_cast
      gcongr
    have := ENat.toENNReal_le.mpr (iSup_le hall : M.worstSpace N ≤ _)
    push_cast at this
    exact this

end IntegerFactorization.Model
