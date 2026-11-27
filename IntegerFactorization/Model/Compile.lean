import IntegerFactorization.ClassicalInputs
import IntegerFactorization.Model.TM2Machine

/-!
# Compilation of frame-local RAM programs to `LVMachine`s (T0.8) — statement

The output convention: a factoring program outputs the list `[p₁, e₁, p₂, e₂, …]`, and
`encodeOut` turns it into the `OutSym` encoding of `Statement.lean`.

The compilation theorem is stated in distributional form: halting probability, zero-error
output, expected time and worst-case space transfer with constant overhead plus the input length.
(The machine reads one coin per transition while the program reads coins on demand. The
statement is about laws, so no pointwise coupling of `ω` is asserted.)
-/

namespace IntegerFactorization.Model

open IntegerFactorization

open MeasureTheory
open scoped ENNReal

/-- `[p₁, e₁, p₂, e₂, …] ↦ p₁ # e₁ # p₂ # e₂ # ⋯`. -/
def encodeOut (l : List ℤ) : List OutSym :=
  (l.map fun z => encodeNat z.toNat ++ [OutSym.sep]).flatten

/-- **T0.8** compilation theorem. The primitive `primeTest` is implemented with the AKS machine
of classical input C8 (a `KTM`, simulated on stacks: one tape is two stacks). The result is
transferred to the `KTM` model of `Statement.lean` by `tm2_to_ktm`.

Open: the proof is `sorry`. -/
theorem compile (hA : ∃ M : KTM, AKSMachineSpec M) (p : Prog) : ∃ (M : LVMachine) (C : ℝ), 0 < C ∧
    ∀ N : ℕ, 2 ≤ N →
    -- halting probability
    coinMeasure {ω | M.time N ω = ⊤} = coinMeasure {ω | p.run [N] ω = none} ∧
    -- outputs: every halting machine run outputs an encoding of some halting program output
    (∀ ω t, M.Halted (M.cfg N ω t) →
      ∃ ω' r, p.run [N] ω' = some r ∧ M.output (M.cfg N ω t) = encodeOut r.out) ∧
    -- expected time
    ∫⁻ ω, (M.time N ω : ℝ≥0∞) ∂coinMeasure ≤
      ENNReal.ofReal C * (p.expTime [N] + (Nat.size N : ℝ≥0∞) + 1) ∧
    -- worst-case space
    (M.worstSpace N : ℝ≥0∞) ≤
      ENNReal.ofReal C * ((p.worstSpace [N] : ℝ≥0∞) + (Nat.size N : ℝ≥0∞) + 1) := by
  sorry

end IntegerFactorization.Model
