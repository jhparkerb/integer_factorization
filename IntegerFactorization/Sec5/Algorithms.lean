import IntegerFactorization.Sec5.Certification
import IntegerFactorization.Sec5.Lemma52
import IntegerFactorization.Model.Prog

/-!
# Algorithmic statements for §5: the character sampler (L5.1(3), cost) and the 3-adic
Newton–Hensel square root (L5.2, algorithm)
-/

namespace IntegerFactorization

open Model Real Polynomial NumberField
open scoped ENNReal

/-- Input encoding of a `FormField`: `[c₀, …, c_d]`. -/
def FormField.input (F : FormField) : List ℤ := (List.range (F.d + 1)).map F.c

/-- **L5.1(3)** (sampler), **frame form (round 3b, now the main statement).** Using the primitive
`primeTest` (AKS), there is a capped sampler for `Unif(I_ch(ι))`. The fixed parameters `N, K_ch` go
in the frame **scalars**; the variable-length coefficient word `[c₀, …, c_d]` goes in **array `0`**
(so the sampler can iterate over it); output `[ℓ, s]` or `FAIL = []` in array `0`. Expected time
`≤ L_N(1/3, 7)` and worst-case space `≤ L_N(1/3, 4)` as `ℝ≥0∞`, with halting on every coin sequence,
and output uniform on `I_ch` off a failure probability `≤ L_N(1/3, −1)`. (Replaces the round-1
`run`-based statement and the interim `ProgLaw.lemma_5_1_3_sampler_fr`.) -/
theorem lemma_5_1_3_sampler :
    ∃ samp : Prog, EvParams fun P => ∀ (F : FormField) (_ : F.Hyp), F.d = P.d →
      (∀ i ≤ F.d, |F.c i| ≤ 2 * (P.M : ℤ)) → Int.gcd F.cd P.N = 1 →
      let fr : Frame := ⟨[(P.N : ℤ), (P.Kch : ℤ)], [F.input]⟩
      let I := F.Ich P.N P.xch
      (∀ ω, samp.HaltsFr fr ω) ∧
      (∀ ω r, samp.runFr fr ω = some r → r.out = [] ∨ ∃ ls ∈ I, r.out = [(ls.1 : ℤ), (ls.2 : ℤ)]) ∧
      (samp.probFr fr {[]}).toReal ≤ L13 P.N (-1) ∧
      (∀ ls ∈ I, (samp.probFr fr {[(ls.1 : ℤ), (ls.2 : ℤ)]}).toReal * I.card =
          1 - (samp.probFr fr {[]}).toReal) ∧
      samp.expTimeFr fr ≤ ENNReal.ofReal (L13 P.N 7) ∧
      (samp.worstSpaceFr fr : ℝ≥0∞) ≤ ENNReal.ofReal (L13 P.N 4) := by
  sorry

/-- **Old program-level form of L5.2** (`Prog`-valued; frame form, round 3b). Used only by the
bridge (`Sec6/FactorProgram`), and removed with it in the one cut of `docs/plans/v0.md` §4.
The statement over `Comp` is `lemma_5_2_alg` (`Sec5/Lemma52.lean`).

The deterministic 3-adic Newton–Hensel
algorithm decides whether `Γ̃` is a square in `K` and, if so, outputs `[1, b̂₀, …, b̂_{d−1}]` with
`β̂(θ)² = Γ̃` and `|b̂_j| ≤ 2^{B_bit}`; otherwise outputs `[0]`. The fixed parameters `N, M` go in
the frame **scalars**; the two variable-length words — the coefficient list `[c₀, …, c_d]` and the
flattened pair list `[a₁, b₁, …]` — go in **arrays `0` and `1`** (so the algorithm can iterate over
them). Time `O(d³ B_bit²)`, space `O(d² B_bit)`; deterministic (halts on every coin sequence).
(Replaces the round-1 `run`-based statement.) -/
theorem lemma_5_2_prog : ∃ (sq : Prog) (K : ℝ), ∀ (F : FormField) (hF : F.Hyp) (N M : ℕ),
    1 ≤ M → (∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) →
    Irreducible (F.ftil.map (Int.castRingHom (ZMod 3))) →
    ∀ (m : ℕ) (ab : Fin m → ℤ × ℤ), (∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧
      (ab ν).2 ≤ N ∧ Int.gcd (ab ν).1 (ab ν).2 = 1) →
    let Bbit : ℕ := ⌈4 * (F.d : ℝ) ^ 3 * logb 2 (2 * F.d * M) +
      m * (logb 2 (2 * N) + F.d * logb 2 (2 * M))⌉₊
    let fr : Frame :=
      ⟨[(N : ℤ), (M : ℤ)], [F.input, (List.ofFn ab).flatMap fun p => [p.1, p.2]]⟩
    ∀ ω, ∃ r, sq.runFr fr ω = some r ∧
      (r.time : ℝ) ≤ K * F.d ^ 3 * Bbit ^ 2 + K ∧ (r.space : ℝ) ≤ K * F.d ^ 2 * Bbit + K ∧
      ((¬ ∃ y : F.K, y ^ 2 = F.Γtil ab) → r.out = [0]) ∧
      ((∃ y : F.K, y ^ 2 = F.Γtil ab) →
        ∃ β : ℤ[X], β.degree < F.d ∧ (∀ j, |β.coeff j| ≤ 2 ^ Bbit) ∧
          ((aeval F.θ β : 𝓞 F.K) : F.K) ^ 2 = F.Γtil ab ∧
          r.out = 1 :: (List.range F.d).map β.coeff) := by
  sorry

end IntegerFactorization
