module

public import IntegerFactorization.Sec6.Step3
public import IntegerFactorization.Sec6.Gauss
public import IntegerFactorization.Sec6.Lemma52Main
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# The paper's Step 4 finisher (Definition 6.1, Step 4, PDF p. 46)

Step 4 (PDF p. 46): "By deterministic `𝔽₂` Gaussian elimination on the `D_row × R_tot` matrix
`[v_{m₁}, …, v_{m_{R_tot}}]` (`R_tot = D_row + 3`), compute 3 linearly independent
right-nullspace vectors `x⁽¹⁾, x⁽²⁾, x⁽³⁾ ∈ 𝔽₂^{R_tot}`. For each nonzero `λ` … invoke Lemma 5.2
on `Γ̃_{x,1}` and `Γ̃_{x,2}`."

`paperFinisher` is that finisher: its null-space chooser is `Gauss.gaussKernel`, and its
square root is the deterministic output `sqrtCV` of the Lemma 5.2 algorithm `prim.sqrtC`
(Sec6/Lemma52Comp.lean, `lemma_5_2_alg` in Sec6/Lemma52Main.lean) on the pairs of `Γ̃`
(PDF p. 43: "Given `M_fac ≥ 0` primitive pairs `(a_ν, b_ν) ∈ [1, N]²` … There is a deterministic
algorithm … that decides whether `Γ̃ ∈ (K_ι^×)²` and, if so, outputs `β̂(X)` … with
`β̂(θ_ι)² = Γ̃`"). Lemma 5.2 is run on a form field of `c̃⁽ι⁾` when one exists (the algorithm reads
`f̃_ι`); otherwise there is no square root to return.

`paperFinisher_admissible`: it is `Admissible` (Phase.lean).
-/

namespace IntegerFactorization

namespace Phase

open Polynomial NumberField

/-- The one cost of a run of `prim.sqrtC` (it reads no coins, so every run has the same cost,
`Primitives.detVal_sqrtC`). -/
noncomputable def sqrtCost (prim : Primitives) [StatedStepCosts prim.C] (F : FormField) (N M m : ℕ)
    (ab : Fin m → ℤ × ℤ) : Cost :=
  Classical.choose (prim.detVal_sqrtC F N M m ab)

/-- **Lemma 5.2 as a computation**: the algorithm `prim.sqrtC` of the proof (PDF pp. 43–44),
written in its normal form: it reads no coins and returns its value `sqrtCV` at its one cost on
every coin sequence, so it is the constant computation `charge (cost) (value)`
(`sqrtChargeC_eq`: it *is* `prim.sqrtC`). -/
@[glue_ledger "IntegerFactorization.Primitives.sqrtCV"
  "Lemma 5.2 in normal form: the cost of the run of prim.sqrtC (sqrtChargeC_eq), the second root \
    of this audit (costs.md §B, Lemma 5.2 row)"]
noncomputable def sqrtChargeC (prim : Primitives) [StatedStepCosts prim.C] (F : FormField)
    (N M m : ℕ)
    (ab : Fin m → ℤ × ℤ) : Comp (Option ℤ[X]) :=
  Comp.charge (sqrtCost prim F N M m ab).time (sqrtCost prim F N M m ab).space
    (Primitives.sqrtCV F N M m ab)

/-- `sqrtChargeC` is the algorithm `prim.sqrtC` (as computations: equal on every coin
sequence). -/
theorem sqrtChargeC_eq (prim : Primitives) [StatedStepCosts prim.C] (F : FormField) (N M m : ℕ)
    (ab : Fin m → ℤ × ℤ) :
    sqrtChargeC prim F N M m ab = prim.sqrtC F N M m ab := by
  funext ω
  rw [Classical.choose_spec (prim.detVal_sqrtC F N M m ab) ω]
  rfl

open Classical in
/-- The form field of `c̃⁽ι⁾` on which Lemma 5.2 runs, if `c̃⁽ι⁾` has one. -/
noncomputable def formOf {P : Params} (σ : Setup P) (ι : Side) : Option FormField :=
  if h : ∃ F : FormField, F.Hyp ∧ Matches σ.C (σ.X.vec ι) F then some h.choose else none

/-- Lemma 5.2's output on the pair list `ab`. -/
noncomputable def sqrtCVList (F : FormField) (N M : ℕ) (ab : List (ℤ × ℤ)) : Option ℤ[X] :=
  Primitives.sqrtCV F N M ab.length fun ν => ab.get ν

/-- **The paper's Step 4 finisher**: Gaussian elimination and Lemma 5.2. -/
noncomputable def paperFinisher (P : Params) : Finisher P where
  kernel _ {_R} V := Gauss.gaussKernel V
  sqrt σ ι ab := match formOf σ ι with
    | none => none
    | some F => sqrtCVList F P.N P.M ab

/-! ### Admissibility -/

theorem aeval_foldr_pairs (F : FormField) (t : F.K) (cd : ℤ) (ab : List (ℤ × ℤ)) :
    aeval t (ab.foldr (fun x acc => (Polynomial.C (cd * x.1) - Polynomial.C x.2 * X) * acc)
      (1 : ℤ[X])) = (ab.map fun x => ((cd * x.1 : ℤ) : F.K) - (x.2 : F.K) * t).prod := by
  induction ab with
  | nil => simp
  | cons e es ih =>
    rw [List.foldr_cons, map_mul, ih]
    simp [List.map_cons, List.prod_cons]

/-- `Γ̃` as a polynomial evaluated at `θ` is Lemma 5.2's `Γ̃`. -/
theorem aeval_Γof {P : Params} (σ : Setup P) (ι : Side) (F : FormField)
    (hM : Matches σ.C (σ.X.vec ι) F) (ab : List (ℤ × ℤ)) :
    aeval (F.θ : F.K) (Γof σ ι ab) = F.Γtil (fun ν : Fin ab.length => ab.get ν) := by
  have hft : σ.C.ftil (σ.X.vec ι) = F.ftil := hM.ftil_eq.symm
  have hcd : cdS σ ι = F.cd := hM.cd_eq.symm
  unfold Γof FormField.Γtil
  have hD : aeval (F.θ : F.K) (derivative F.ftil) =
      ((aeval F.θ (derivative F.ftil) : 𝓞 F.K) : F.K) :=
    Polynomial.aeval_algebraMap_apply F.K F.θ _
  rw [hft, hcd, map_mul, map_pow, aeval_foldr_pairs F _ F.cd ab, hD]
  congr 1
  rw [← Fin.prod_ofFn]
  congr 1
  apply List.ext_getElem <;> simp [FormField.γK_eq]

theorem aeval_ftil (F : FormField) (hF : F.Hyp) : aeval (F.θ : F.K) F.ftil = 0 := by
  rw [← hF.2.2.2.2.2, Polynomial.aeval_algebraMap_apply F.K F.θ, minpoly.aeval]
  simp

/-- **Lemma 5.2's output clauses** (`lemma_5_2_alg`, the algorithm `prim.sqrtC` whose value is
`sqrtCVList`), instantiated on a setup side satisfying its hypotheses. -/
theorem sqrtCVList_spec (prim : Primitives) [StatedStepCosts prim.C] {P : Params} (σ : Setup P)
    (ι : Side)
    (hS : σ.SqrtHyp ι) {F : FormField} (hF : F.Hyp) (hM : Matches σ.C (σ.X.vec ι) F)
    (ab : List (ℤ × ℤ)) (hab : ∀ w ∈ ab, PairOK P.N w) :
    (sqrtCVList F P.N P.M ab = none ↔ ¬ ∃ y : F.K, y ^ 2 = F.Γtil fun ν => ab.get ν) ∧
    ∀ β, sqrtCVList F P.N P.M ab = some β →
      ((aeval F.θ β : 𝓞 F.K) : F.K) ^ 2 = F.Γtil fun ν => ab.get ν := by
  obtain ⟨-, hM1, hcoef, hirr⟩ := hS
  have hd : F.d = σ.C.d := hM.1
  have hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (P.M : ℤ) := by
    intro i hi
    have := hM.2.1 ⟨i, by omega⟩
    simp only at this
    rw [this]; exact hcoef _
  have hirr' : Irreducible (F.ftil.map (Int.castRingHom (ZMod 3))) := by
    rw [hM.ftil_eq]; exact hirr
  have hpairs : ∀ ν : Fin ab.length, 1 ≤ (ab.get ν).1 ∧ (ab.get ν).1 ≤ P.N ∧
      1 ≤ (ab.get ν).2 ∧ (ab.get ν).2 ≤ P.N ∧ Int.gcd (ab.get ν).1 (ab.get ν).2 = 1 :=
    fun ν => hab _ (List.get_mem ab ν)
  have heq : sqrtCVList F P.N P.M ab =
      HenselSqrt.sqrtV F.ftil (F.Γpoly fun ν => ab.get ν) (FormField.Bbit F.d P.M P.N ab.length) :=
    Primitives.sqrtCV_eq F hF P.N P.M hM1 ab.length _ (Primitives.pairs_N fun ν =>
      ⟨(hpairs ν).1, (hpairs ν).2.1, (hpairs ν).2.2.1, (hpairs ν).2.2.2.1⟩)
  obtain ⟨-, -, hnone, hsome⟩ := lemma_5_2_alg prim F hF P.N P.M hM1 hc hirr' ab.length
    (fun ν => ab.get ν) hpairs
  rw [heq]
  refine ⟨hnone, fun β hβ => ?_⟩
  have hex : ∃ y : F.K, y ^ 2 = F.Γtil fun ν => ab.get ν := by
    by_contra h
    rw [← hnone] at h
    rw [h] at hβ; cases hβ
  obtain ⟨β', hβ', -, -, hsq⟩ := hsome hex
  rw [hβ] at hβ'
  cases hβ'
  exact hsq

/-- **The paper's finisher is admissible.** The kernel clauses are `gaussKernel_sound`/
`gaussKernel_complete`; the square-root clauses are Lemma 5.2 (`lemma_5_2_alg`, through
`sqrtCVList_spec`) on a side
satisfying its hypotheses. -/
theorem paperFinisher_admissible (prim : Primitives) [StatedStepCosts prim.C] (P : Params) :
    Admissible (paperFinisher P) where
  kernel_sound := by intro σ R V xs h; exact Gauss.gaussKernel_sound V h
  kernel_complete := by intro σ R V hex; exact Gauss.gaussKernel_complete V hex
  sqrt_sound := by
    intro σ ι hS ab hab β hβ
    classical
    have hex := hS.1
    have hform : formOf σ ι = some hex.choose := by
      unfold formOf; rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨hF, hM⟩ := hex.choose_spec
    change (match formOf σ ι with
      | none => none
      | some F => sqrtCVList F P.N P.M ab) = some β at hβ
    rw [hform] at hβ
    have hsq := (sqrtCVList_spec prim σ ι hS hF hM ab hab).2 β hβ
    set F := hex.choose
    rw [← hM.ftil_eq]
    apply F.ftil_dvd_of_ψ hF
    apply ψ_eq_zero_of_aeval
    rw [map_sub, map_pow, aeval_Γof σ ι F hM ab, ← hsq,
      Polynomial.aeval_algebraMap_apply F.K F.θ β, sub_self]
  sqrt_complete := by
    rintro σ ι hS ab hab ⟨β₀, -, hdvd⟩
    classical
    have hex := hS.1
    have hform : formOf σ ι = some hex.choose := by
      unfold formOf; rw [dite_eq_left_of_eq_true (eq_true hex)]
    obtain ⟨hF, hM⟩ := hex.choose_spec
    change (match formOf σ ι with
      | none => none
      | some F => sqrtCVList F P.N P.M ab).isSome
    rw [hform]
    set F := hex.choose
    have hspec := (sqrtCVList_spec prim σ ι hS hF hM ab hab).1
    -- `β₀(θ)` is a square root of `Γ̃`
    have hy : ∃ y : F.K, y ^ 2 = F.Γtil fun ν => ab.get ν := by
      refine ⟨aeval (F.θ : F.K) β₀, ?_⟩
      obtain ⟨g, hg⟩ := hdvd
      have h0 : aeval (F.θ : F.K) (β₀ ^ 2 - Γof σ ι ab) = 0 := by
        rw [hg, map_mul, ← hM.ftil_eq, aeval_ftil F hF, zero_mul]
      rw [map_sub, map_pow, aeval_Γof σ ι F hM ab, sub_eq_zero] at h0
      exact h0
    show (sqrtCVList F P.N P.M ab).isSome
    rw [Option.isSome_iff_ne_none]
    exact fun h => hspec.1 h hy

end Phase

end IntegerFactorization
