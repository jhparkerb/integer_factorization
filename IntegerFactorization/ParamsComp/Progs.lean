import IntegerFactorization.ParamsComp.Ideal
import IntegerFactorization.Model.Prog

/-!
# Lemma 2.8(0): the programs computing `idealParams`

Each statement: a program of the RAM language computes the corresponding data of
`idealParams N` (`ParamsComp/Ideal.lean`) in `(log₂ N)^K` time and space. The proofs are
verified-program work in the style of `Sec3/LGProg.lean` (`Sec3/RegKit.lean`): the fixed-point
recurrences of `ParamsComp/Prim.lean` are loops over registers with bounded intermediate values.

Note (2026-11): `idealParams` now uses `gd N = 64 + 2·size(size N)` fractional bits (`Lfx`,
`LLfx`, `r30`; see `Ideal.lean`), so the statements below (phrased through `idealParams`) are
unchanged but the programs must carry `gd N` guard bits, still `(log₂ N)^K` time and space.
-/

namespace IntegerFactorization.ParamsComp

open Model Real

/-- Deterministic evaluation (same as `ParamProgs.eval`). -/
noncomputable def evalP (p : Prog) (x : List ℤ) : List ℤ :=
  match p.run x (fun _ => false) with
  | some r => r.out
  | none => []

/-- The scalar outputs of `ParamProgs.scalars` (numerators/denominators, then the integers). -/
def scalarList (P : Params) : List ℤ :=
  [P.L1h.num, P.L1h.den, P.L2h.num, P.L2h.den, P.Λ13h.num, P.Λ13h.den, P.Λ23h.num, P.Λ23h.den,
    P.Υh.num, P.Υh.den, P.L1qh.num, P.L1qh.den, P.κ0h.num, P.κ0h.den] ++
  ([P.B, P.G, P.Mpre, P.Kξ, P.Wcut, P.Sskew, P.Mbins, P.Mwed, P.H0, P.K0, P.Egcd,
    P.Kch, P.Mcf] : List ℕ).map (fun n : ℕ => (n : ℤ))

/-- Time/space bound. -/
noncomputable def TB (N : ℕ) (K : ℝ) : List ℤ → ℝ := fun _ => (logb 2 N) ^ K

/-- **Program for `scalars`.** (Size: very large — `lnA`, `icbrt`, `mulExpFx` as verified loops.) -/
theorem exists_scalars : ∃ (p : Prog) (K : ℝ), ∀ N : ℕ, Nalg < N →
    p.Computes (· = [(N : ℤ)]) (evalP p) (TB N K) (TB N K) ∧
    evalP p [(N : ℤ)] = scalarList (idealParams N) := by
  sorry

/-- **Program for `lnh`** on the domain of `Params.Spec.lnh_spec`. -/
theorem exists_lnh : ∃ (p : Prog) (K : ℝ), ∀ N : ℕ, Nalg < N →
    p.Computes (fun x => ∃ q : ℚ, 2 ≤ q ∧ q ≤ (N : ℚ) ^ 2 ∧ q.num ≤ (N : ℤ) ^ 2 ∧
      q.den ≤ N ^ 2 ∧ x = [(N : ℤ), q.num, q.den]) (evalP p) (TB N K) (TB N K) ∧
    ∀ q : ℚ, 2 ≤ q → q ≤ (N : ℚ) ^ 2 → q.num ≤ (N : ℤ) ^ 2 → q.den ≤ N ^ 2 →
      (((evalP p [(N : ℤ), q.num, q.den]).getD 0 0 : ℤ) : ℚ) /
        ((evalP p [(N : ℤ), q.num, q.den]).getD 1 1 : ℤ) = (idealParams N).lnh q := by
  sorry

/-- **Program for `Yfun`** (needs `ℓ_Q`, hence `Q₀`, by a binary search). -/
theorem exists_Yf : ∃ (p : Prog) (K : ℝ), ∀ N : ℕ, Nalg < N →
    p.Computes (fun x => ∃ j : ℕ, 1 ≤ j ∧ j < (idealParams N).J ∧ x = [(N : ℤ), j])
      (evalP p) (TB N K) (TB N K) ∧
    ∀ j : ℕ, 1 ≤ j → j < (idealParams N).J →
      ((evalP p [(N : ℤ), j]).getD 0 0).toNat = (idealParams N).Yfun j := by
  sorry

/-- **Program for the grid `y_{k,ℓ}`** (needs `J`, `Y_k`). -/
theorem exists_yg : ∃ (p : Prog) (K : ℝ), ∀ N : ℕ, Nalg < N →
    p.Computes (fun x => ∃ k ℓ : ℕ, 2 ≤ k ∧ k ≤ (idealParams N).J ∧ ℓ ≤ (idealParams N).Lgrid ∧
      x = [(N : ℤ), k, ℓ]) (evalP p) (TB N K) (TB N K) ∧
    ∀ k ℓ : ℕ, 2 ≤ k → k ≤ (idealParams N).J → ℓ ≤ (idealParams N).Lgrid →
      ((evalP p [(N : ℤ), k, ℓ]).getD 0 0).toNat = (idealParams N).ygrid k ℓ := by
  sorry

/-- **Program for `E_q`.** -/
theorem exists_Ef : ∃ (p : Prog) (K : ℝ), ∀ N : ℕ, Nalg < N →
    p.Computes (fun x => ∃ q : ℕ, (idealParams N).B < q ∧ q ≤ (idealParams N).Q0 ∧
      x = [(N : ℤ), q]) (evalP p) (TB N K) (TB N K) ∧
    ∀ q : ℕ, (idealParams N).B < q → q ≤ (idealParams N).Q0 →
      ((evalP p [(N : ℤ), q]).getD 0 0).toNat = (idealParams N).Efun q := by
  sorry

/-- **Program for `T_try`** (input `[N, q, f]`, `f = 0` for `κ = 2.75`, `1` for `κ = 2`). -/
theorem exists_Tf : ∃ (p : Prog) (K : ℝ), ∀ N : ℕ, Nalg < N →
    p.Computes (fun x => ∃ q : ℕ, ∃ f : ℤ, (idealParams N).B < q ∧ q ≤ (idealParams N).Q0 ∧
      (f = 0 ∨ f = 1) ∧ x = [(N : ℤ), q, f]) (evalP p) (TB N K) (TB N K) ∧
    ∀ q : ℕ, (idealParams N).B < q → q ≤ (idealParams N).Q0 → ∀ f : ℤ, (f = 0 ∨ f = 1) →
      ((evalP p [(N : ℤ), q, f]).getD 0 0).toNat =
        (idealParams N).Tfun q (if f = 0 then 2.75 else 2) := by
  sorry

end IntegerFactorization.ParamsComp
