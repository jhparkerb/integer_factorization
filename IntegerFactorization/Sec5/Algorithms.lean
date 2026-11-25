import IntegerFactorization.Sec5.Certification
import IntegerFactorization.Model.Prog

/-!
# Algorithmic statements for §5: the character sampler (L5.1(3), cost) and the 3-adic
Newton–Hensel square root (L5.2, algorithm)
-/

namespace IntegerFactorization

open Model Real Polynomial NumberField

/-- Input encoding of a `FormField`: `[c₀, …, c_d]`. -/
def FormField.input (F : FormField) : List ℤ := (List.range (F.d + 1)).map F.c

/-- **L5.1(3)** (sampler) Using a primality test `aks`, there is a capped sampler for
`Unif(I_ch(ι))` (input `[N, K_ch] ++ [c₀, …, c_d]`, output `[ℓ, s]` or `FAIL = []`) with
expected time `≤ L_N(1/3, 7)` and worst-case space `≤ L_N(1/3, 4)`. Its output is uniform on
`I_ch` off a failure probability `≤ L_N(1/3, −1)`. -/
theorem lemma_5_1_3_sampler (aks : Prog) (haks : AKSSpec aks) :
    ∃ samp : Prog, EvParams fun P => ∀ (F : FormField) (hF : F.Hyp), F.d = P.d →
      (∀ i ≤ F.d, |F.c i| ≤ 2 * (P.M : ℤ)) → Int.gcd F.cd P.N = 1 →
      let x : List ℤ := (P.N : ℤ) :: (P.Kch : ℤ) :: F.input
      let I := F.Ich P.N P.xch
      (∀ ω r, samp.run x ω = some r → r.out = [] ∨ ∃ ls ∈ I, r.out = [(ls.1 : ℤ), (ls.2 : ℤ)]) ∧
      (samp.prob x {[]}).toReal ≤ L13 P.N (-1) ∧
      (∀ ls ∈ I, (samp.prob x {[(ls.1 : ℤ), (ls.2 : ℤ)]}).toReal * I.card = 1 - (samp.prob x {[]}).toReal) ∧
      (samp.expTime x).toReal ≤ L13 P.N 7 ∧ (samp.worstSpace x : ENNReal).toReal ≤ L13 P.N 4 := by
  sorry

/-- `Γ̃ = f̃′(θ)² ∏_ν (c_d a_ν − b_ν θ)`. -/
noncomputable def FormField.Γtil (F : FormField) {m : ℕ} (ab : Fin m → ℤ × ℤ) : F.K :=
  ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K) ^ 2 * ∏ ν, F.γK (ab ν).1 (ab ν).2

/-- **L5.2** (algorithm) The deterministic 3-adic Newton–Hensel algorithm (input
`[N, M] ++ [c₀, …, c_d] ++ [a₁, b₁, …]`) decides whether `Γ̃` is a square in `K` and, if so,
outputs `[1, b̂₀, …, b̂_{d−1}]` with `β̂(θ)² = Γ̃` and `|b̂_j| ≤ 2^{B_bit}`; otherwise it outputs
`[0]`. Time `O(d³ B_bit²)`, space `O(d² B_bit)`. -/
theorem lemma_5_2_alg : ∃ (sq : Prog) (K : ℝ), ∀ (F : FormField) (hF : F.Hyp) (N M : ℕ),
    1 ≤ M → (∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) →
    Irreducible (F.ftil.map (Int.castRingHom (ZMod 3))) →
    ∀ (m : ℕ) (ab : Fin m → ℤ × ℤ), (∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧
      (ab ν).2 ≤ N ∧ Int.gcd (ab ν).1 (ab ν).2 = 1) →
    let Bbit : ℕ := ⌈4 * (F.d : ℝ) ^ 3 * logb 2 (2 * F.d * M) + m * logb 2 (2 * N) +
      F.d * logb 2 (2 * M)⌉₊
    let x : List ℤ := (N : ℤ) :: (M : ℤ) :: F.input ++ (List.ofFn ab).flatMap fun p => [p.1, p.2]
    ∀ ω, ∃ r, sq.run x ω = some r ∧
      (r.time : ℝ) ≤ K * F.d ^ 3 * Bbit ^ 2 + K ∧ (r.space : ℝ) ≤ K * F.d ^ 2 * Bbit + K ∧
      ((¬ ∃ y : F.K, y ^ 2 = F.Γtil ab) → r.out = [0]) ∧
      ((∃ y : F.K, y ^ 2 = F.Γtil ab) →
        ∃ β : ℤ[X], β.degree < F.d ∧ (∀ j, |β.coeff j| ≤ 2 ^ Bbit) ∧
          ((aeval F.θ β : 𝓞 F.K) : F.K) ^ 2 = F.Γtil ab ∧
          r.out = 1 :: (List.range F.d).map β.coeff) := by
  sorry

end IntegerFactorization
