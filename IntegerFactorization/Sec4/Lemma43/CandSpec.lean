import IntegerFactorization.Sec4.Lemma43.CandDefs

/-!
# Lemma 4.3: statements of the candidate-pair estimates (specification)

Each theorem is the analogue, for an arbitrary candidate tuned pair of a point of `B_{q₀}`, of a
`B*` estimate (`rho_total`, `bdry_fibre`, `small_pair`).
-/

namespace IntegerFactorization

open Real
open Classical

open Classical in
/-- **Candidate total mass** (PDF p. 33–34, Lemma 3.5(4)(b) with `u' = 2`): for `(a, b) ∈ B_{q₀}`
(primitive, off `B_{bad-a}`) and a candidate pair `c ∈ C_{a,b}`,
`∑_{g ∈ I} ρ^{c}_{a,b}(g) ≤ (ln N)⁴ |I| ν_{a,b}(c)/q₀` (the analogue of `rho_total`). -/
theorem cand_rho_total (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) →
    ∀ c ∈ P.candSet q s w,
      ∑ g ∈ P.subBlock s, Rc q w c g ≤
        (log (P.N : ℝ)) ^ 4 * (P.subBlock s).card * (P.nuC q s w c / q) := by
  sorry

open Classical in
/-- **Candidate boundary strip** (analogue of `bdry_fibre`): `∑_{g ∈ I_bdry} ρ^{c}_{a,b}(g) ≤
3 (ln N)⁴ L_N(1/3,−0.19) |I| ν_{a,b}(c)/q₀`. -/
theorem cand_bdry (hC : ClassicalInputs) : EvParams fun P => ∀ q s, P.LocalSetting q s →
    ∀ w ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) →
    ∀ c ∈ P.candSet q s w,
      ∑ g ∈ P.Ibdry q s, Rc q w c g ≤
        (log (P.N : ℝ)) ^ 4 * (3 * L13 P.N (-0.19)) * (P.subBlock s).card *
          (P.nuC q s w c / q) := by
  sorry

open Classical in
/-- **Candidate interior pair** (analogue of `small_pair`, PDF p. 33: Lemma 3.5(4)(b) with
`u' = 2` along the lines `g + t(a', b')`, then shift averaging): for distinct primitive
`(a,b), (a',b') ∈ B_{q₀}` off `B_{bad-a}` on one lattice, and candidates `c₁ ∈ C_{a,b}`,
`c₂ ∈ C_{a',b'}`, if the total mass of `ρ^{c₂}_{a',b'}` is `≤ (ln N)⁴|I|ν_{a',b'}(c₂)/q₀` then
`∑_{g ∈ I∖I_bdry} ρ^{c₁}_{a,b}ρ^{c₂}_{a',b'} ≤ (ln N)⁸ |I| ν_{a,b}(c₁)ν_{a',b'}(c₂)/q₀`. -/
theorem cand_pair_interior (hC : ClassicalInputs) : EvParams fun P => ∀ q s,
    P.LocalSetting q s →
    ∀ w ∈ P.Bq q, ∀ w' ∈ P.Bq q, Int.gcd w.1 w.2 = 1 → Int.gcd w'.1 w'.2 = 1 →
    (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w.1) → (∀ f ∈ P.Sbad, ¬ (f : ℤ) ∣ w'.1) →
    w' ≠ w → (q : ℤ) ∣ w.1 * w'.2 - w.2 * w'.1 →
    ∀ c₁ ∈ P.candSet q s w, ∀ c₂ ∈ P.candSet q s w',
      ∑ g ∈ P.subBlock s, Rc q w' c₂ g ≤
        (log (P.N : ℝ)) ^ 4 * (P.subBlock s).card * (P.nuC q s w' c₂ / q) →
      ∑ g ∈ P.subBlock s \ P.Ibdry q s, Rc q w c₁ g * Rc q w' c₂ g ≤
        (log (P.N : ℝ)) ^ 8 * (P.subBlock s).card *
          (P.nuC q s w c₁ * P.nuC q s w' c₂ / q) := by
  sorry

end IntegerFactorization
