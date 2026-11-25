import IntegerFactorization.Sec3.APAsymptotic
import IntegerFactorization.Lattice2

/-!
# Lemma 3.6 — lattice-box sampling, skewness excision, bad-conductor geometry
(`paper.txt:1937–2277`) — items L3.6(1)–(4)

The algorithmic half of L3.6(2) (non-skewness test, exact rejection sampler) is
`lemma_3_6_2_alg` in `Sec3/Algorithms.lean`.
-/

namespace IntegerFactorization

open Real

namespace Params

variable (P : Params)

open Classical in
/-- `S_bad = ⋃ F_bad(y_{k,ℓ}, u₀)` over `2 ≤ k ≤ J`, `0 ≤ ℓ ≤ L_grid`, admissible `(y_{k,ℓ}, u₀)`. -/
noncomputable def Sbad : Finset ℕ :=
  (Finset.Icc 2 P.J).biUnion fun k => (Finset.range (P.Lgrid + 1)).biUnion fun ℓ =>
    ((Finset.range (P.ucap + 1)).filter fun u₀ => P.Admissible (P.ygrid k ℓ) u₀).biUnion
      fun u₀ => Fbad P.N (P.ygrid k ℓ) u₀

open Classical in
/-- `Q_exc = {q prime : B < q ≤ Q₀, q ∣ N or q ∣ f for some f ∈ S_bad}`. -/
noncomputable def Qexc : Finset ℕ :=
  (Finset.Ioc P.B P.Q0).filter fun q => q.Prime ∧ (q ∣ P.N ∨ ∃ f ∈ P.Sbad, q ∣ f)

/-- `Λ_{q, r_q} = {(a, b) : a ≡ b r_q (mod q)}` is `L_{r_q}` of `Lattice2.lean` with modulus `q`. -/
abbrev InLam (q rq : ℕ) (w : ℤ × ℤ) : Prop := InLz q rq w

/-- `(q, r_q)` is non-skewed: `λ₁(Λ_{q,r_q}) ≥ √q / S_skew`. -/
def NonSkewed (q rq : ℕ) : Prop :=
  ∀ w : ℤ × ℤ, w ≠ 0 → InLam q rq w → (q : ℝ) / (P.Sskew : ℝ) ^ 2 ≤ nsq w

open Classical in
/-- `Λ_{q,r_q} ∩ B_q`. -/
noncomputable def latBox (q rq : ℕ) : Finset (ℤ × ℤ) := (P.Bq q).filter (InLam q rq)

open Classical in
/-- Primitive points of `Λ_{q,r_q} ∩ B_q`. -/
noncomputable def latBoxPrim (q rq : ℕ) : Finset (ℤ × ℤ) :=
  (P.latBox q rq).filter fun w => Int.gcd w.1 w.2 = 1

end Params

/-- Standing hypotheses of Lemma 3.6 and §4: `N` has no prime factor `≤ B`, and the base pair
`(g₀, g₁) ∈ [G, 2G]²` is coprime with `gcd(g₀ g₁, N) = 1`. -/
def BaseHyp (P : Params) (g₀ g₁ : ℕ) : Prop :=
  (∀ p, p.Prime → p ∣ P.N → P.B < p) ∧ P.G ≤ g₀ ∧ g₀ ≤ 2 * P.G ∧ P.G ≤ g₁ ∧ g₁ ≤ 2 * P.G ∧
    Nat.Coprime g₀ g₁ ∧ Nat.Coprime (g₀ * g₁) P.N

/-- **L3.6(1)** exceptional set sizes. -/
theorem lemma_3_6_1 (hLS : LargeSieve) (hPNT : PNTWithError) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    (P.Sbad.card : ℝ) ≤ L13 P.N 1.48 ∧ (P.Qexc.card : ℝ) ≤ L13 P.N 1.49 ∧
    ∀ q, q.Prime → P.B < q → q ≤ P.Q0 → q ∉ P.Qexc → ¬ q ∣ 3 * P.N ∧ ∀ f ∈ P.Sbad, ¬ q ∣ f := by
  sorry

/-- **L3.6(2)** non-skewed special-q box counts. -/
theorem lemma_3_6_2 : ∃ C : ℝ, EvParams fun P =>
    ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 → rq < q → P.NonSkewed q rq →
      (P.Efun q : ℝ) ^ 2 / (33 * q) ≤ (P.latBox q rq).card ∧
      ((P.latBox q rq).card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) ∧
      |((P.latBoxPrim q rq).card : ℝ) / (6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 / (32 * q)) - 1| ≤
        C * L13 P.N (-1 / 2) := by
  sorry

open Classical in
/-- `P_bad(a, Y_forb; y₁)`: primes `p ∈ (B, y₁]` with `p ∈ Q_exc`, `p ∣ b`, `p ∣ Y_forb`, or
(`p ∤ b` and `(p, a b⁻¹ mod p)` skewed). -/
noncomputable def Params.Pbad (P : Params) (a b : ℤ) (Yforb y₁ : ℕ) : Finset ℕ :=
  (Finset.Ioc P.B y₁).filter fun p => p.Prime ∧
    (p ∈ P.Qexc ∨ (p : ℤ) ∣ b ∨ p ∣ Yforb ∨
      (¬ (p : ℤ) ∣ b ∧ ¬ P.NonSkewed p ((a : ZMod p) * (b : ZMod p)⁻¹).val))

/-- **L3.6(3)** bad-child rarity in arithmetic progressions. -/
theorem lemma_3_6_3 (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) →
    ∀ (y₁ u₀ : ℕ) (a b : ℤ) (Yforb z₀ R mAP u' : ℕ), P.Admissible y₁ u₀ →
      1 ≤ a → a ≤ P.N → 1 ≤ b → b ≤ P.N → Int.gcd a b = 1 → sqrt y₁ ≤ max a b →
      1 ≤ Yforb → (Yforb : ℝ) ≤ (P.N : ℝ) ^ (P.J ^ 2 + 2 * P.J) →
      (Nat.gcd z₀ mAP : ℝ) ≤ min (P.B : ℝ) ((y₁ : ℝ) ^ ((3 : ℝ) / 10)) →
      |4 * u₀ * (log y₁ - κ0) - log z₀| ≤ 2 →
      1 ≤ mAP → 1 ≤ R → (2 * mAP * R : ℝ) ≤ z₀ / 2 →
      1 ≤ u' → u' ≤ 2 * u₀ → 6 * mAP * (z₀ / (2 * mAP * R : ℝ)) ≤ ((y₁ : ℝ) / 2) ^ u' →
      1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R,
          (if ∃ p ∈ P.Pbad a b Yforb y₁, (p : ℤ) ∣ z₀ + mAP * t then
            (wt y₁ u₀ (z₀ + mAP * t) : ℝ) else 0) ≤
        (3 * (u' + 1) * log y₁) ^ u' * L13 P.N (-0.93) * nu z₀ y₁ u₀ := by
  sorry

/-! ### Lemma 3.6(4) -/

/-- Data of Lemma 3.6(4): the special prime `q`, the residue `r_q`, the ancestors `a*_t` and
the ancestor values `y*_t` (`t < r`). -/
structure AncestorData where
  q : ℕ
  rq : ℕ
  r : ℕ
  astar : Fin r → ℤ × ℤ
  ystar : Fin r → ℕ

namespace AncestorData

variable (D : AncestorData)

/-- `R_anc = ∏_{t₁ < t₂} |b*_{t₁} a*_{t₂} − a*_{t₁} b*_{t₂}|`. -/
def Ranc : ℕ :=
  ∏ t₁ : Fin D.r, ∏ t₂ : Fin D.r,
    if t₁ < t₂ then ((D.astar t₁).2 * (D.astar t₂).1 - (D.astar t₁).1 * (D.astar t₂).2).natAbs
    else 1

/-- `Δ_t(a) = |b*_t a − a*_t b|`. -/
def Δ (t : Fin D.r) (w : ℤ × ℤ) : ℕ := ((D.astar t).2 * w.1 - (D.astar t).1 * w.2).natAbs

/-- The prime-to-`q` part `Δ'_t(a) = Δ_t(a) / q^{v_q(Δ_t(a))}`. -/
def Δ' (t : Fin D.r) (w : ℤ × ℤ) : ℕ := D.Δ t w / D.q ^ ((D.Δ t w).factorization D.q)

end AncestorData

namespace Params

variable (P : Params)

open Classical in
/-- `A_alg`: primitive `a ∈ Λ_{q,r_q} ∩ B_q` with `gcd(a g₁ − b g₀, N) = 1` and (i), (ii), (iii′). -/
noncomputable def Aalg (g₀ g₁ : ℕ) (D : AncestorData) : Finset (ℤ × ℤ) :=
  (P.latBoxPrim D.q D.rq).filter fun w =>
    Int.gcd (w.1 * g₁ - w.2 * g₀) P.N = 1 ∧ ∀ t : Fin D.r,
      -- (i)
      (D.astar t).1 * P.Efun D.q ≤ P.Mwed * D.Δ t w ∧
      -- (ii)
      Nat.gcd (D.Δ' t w) (D.ystar t) ≤ P.Egcd ∧
      (∏ p ∈ (Nat.gcd (D.Δ' t w) D.Ranc).primeFactors, p) ≤ P.Egcd ∧
      -- (iii′)
      (∏ p ∈ (D.Δ' t w).primeFactors.filter
          (fun p => p ^ 2 ≤ P.H0 ∧ 2 ≤ (D.Δ' t w).factorization p),
        p ^ min ((D.Δ' t w).factorization p) (P.eH0 p)) ≤ P.K0

open Classical in
/-- `A⁰_clean`: no prime power `p^e > H₀` dividing an element of `S_bad` divides any `Δ'_t(a)`. -/
noncomputable def A0clean (g₀ g₁ : ℕ) (D : AncestorData) : Finset (ℤ × ℤ) :=
  (P.Aalg g₀ g₁ D).filter fun w => ∀ t : Fin D.r, ∀ f ∈ P.Sbad, ∀ p e : ℕ, p.Prime →
    P.H0 < p ^ e → p ^ e ∣ f → ¬ p ^ e ∣ D.Δ' t w

/-- `m_AP(a₁, a₂) = 3q (∏_t Δ_t(a₁)) |b₂ a₁ − a₂ b₁| / q`. -/
def mAP (D : AncestorData) (w₁ w₂ : ℤ × ℤ) : ℕ :=
  3 * D.q * (∏ t, D.Δ t w₁) * ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs / D.q)

/-- `(a₁, a₂)` is AP-admissible. -/
def APAdmissible (D : AncestorData) (w₁ w₂ : ℤ × ℤ) : Prop :=
  w₁ ≠ w₂ ∧ (P.Efun D.q : ℝ) ^ 2 / Mpair P.N ≤ (w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs ∧
    ∀ f ∈ P.Sbad, ¬ f ∣ mAP D w₁ w₂

end Params

open Classical in
/-- The conclusion of Lemma 3.6(4) for a candidate set `Aclean` (Lemma 4.4 is stated for every
such set). -/
def Params.CleanSet (P : Params) (g₀ g₁ : ℕ) (D : AncestorData) (Aclean : Finset (ℤ × ℤ)) :
    Prop :=
  Aclean ⊆ P.A0clean g₀ g₁ D ∧
    (1 - exp (-34 * P.llN ^ 2)) * (P.latBoxPrim D.q D.rq).card ≤ Aclean.card ∧
    ((P.Aalg g₀ g₁ D \ Aclean).card : ℝ) ≤ 5 * L13 P.N 1.50 ∧
    (∀ w₁ ∈ Aclean, ∃ w₂ ∈ Aclean, P.APAdmissible D w₁ w₂) ∧
    ∀ w₂ ∈ Aclean,
      -- (a)
      (((Aclean.erase w₂).filter fun w₁ => ∃ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂).card : ℝ) ≤
        L13 P.N 1.50 ∧
      -- (b)
      (((Aclean.erase w₂).filter fun w₁ =>
          ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N).card :
          ℝ) ≤ L13 P.N (-0.14) * Aclean.card

/-- Hypotheses of Lemma 3.6(4) on the special prime and the ancestors. -/
def Params.AncestorHyp (P : Params) (g₀ g₁ : ℕ) (D : AncestorData) : Prop :=
  BaseHyp P g₀ g₁ ∧ D.q.Prime ∧ P.B < D.q ∧ D.q ≤ P.Q0 ∧ D.q ∉ P.Qexc ∧ D.rq < D.q ∧
    P.NonSkewed D.q D.rq ∧ D.r ≤ (P.J + 1) / 2 ∧ Function.Injective D.astar ∧
    (∀ t, 1 ≤ (D.astar t).1 ∧ (D.astar t).1 ≤ P.N ∧ 1 ≤ (D.astar t).2 ∧
      (D.astar t).2 ≤ P.N ∧ Int.gcd (D.astar t).1 (D.astar t).2 = 1 ∧
      4 * (P.Efun D.q : ℤ) < (D.astar t).1) ∧
    (∀ t, 1 ≤ D.ystar t ∧ D.ystar t ≤ P.N ^ 2)

/-- **L3.6(4)** composite bad-conductor avoidance on `Λ_{q,r_q} ∩ B_q`. -/
theorem lemma_3_6_4 (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (g₀ g₁ : ℕ) (D : AncestorData), P.AncestorHyp g₀ g₁ D →
      ∃ Aclean, P.CleanSet g₀ g₁ D Aclean := by
  sorry

end IntegerFactorization
