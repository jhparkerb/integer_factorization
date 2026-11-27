import Mathlib.Analysis.SpecialFunctions.Log.Base
import IntegerFactorization.Params
import IntegerFactorization.Model.Prog

/-!
# Lemma 2.8, computability part (PDF pp. 12–13) — item L2.8(0)

The parameters used by the algorithm are those produced by a fixed family of programs
(`ParamProgs`). The functions `ln̂`, `Y_j`, `y_{k,ℓ}`, `E_q` are evaluated on demand, as in the
paper. `ParamProgs.toParams pp N` is the parameter record they define. L2.8(0) says that some
family computes a record satisfying `Params.Spec` within `(ln N)^{O(1)}` time and space.
-/

namespace IntegerFactorization

open Model Real

/-- Programs computing the data fields of `Params` (Definition 2.7).
* `scalars`: `[N] ↦ [L̂₁ num, den, L̂₂ num, den, Λ̂_{1/3} …, Λ̂_{2/3} …, Υ̂ …, L̂₁^{1/4} …, κ̂₀ …,
  B, G, Mpre, K_ξ, W_cut, S_skew, M_bins, M_wed, H₀, K₀, E_gcd, K_ch]`;
* `lnh`: `[N, num, den] ↦ [num', den']`;
* `Yf`: `[N, j] ↦ [Y_j]`; `yg`: `[N, k, ℓ] ↦ [y_{k,ℓ}]`; `Ef`: `[N, q] ↦ [E_q]`. -/
structure ParamProgs where
  scalars : Prog
  lnh : Prog
  Yf : Prog
  yg : Prog
  Ef : Prog
  /-- `Tf`: `[N, q, κflag] ↦ [T]` with `κflag = 0` for `κ = 2.75` and `1` for `κ = 2`; `T` in the
  window `Spec.Ttry_win`. -/
  Tf : Prog

namespace ParamProgs

/-- Deterministic evaluation (all-`false` coins; the programs use no coins). -/
noncomputable def eval (p : Prog) (x : List ℤ) : List ℤ :=
  match p.run x (fun _ => false) with
  | some r => r.out
  | none => []

/-- Decode a rational from two integers. -/
def rat (l : List ℤ) (i : ℕ) : ℚ := (l.getD i 0 : ℚ) / (l.getD (i + 1) 1 : ℚ)

/-- The parameter record defined by the programs. -/
noncomputable def toParams (pp : ParamProgs) (N : ℕ) : Params :=
  let s := eval pp.scalars [(N : ℤ)]
  let nat := fun i => (s.getD i 0).toNat
  { N := N
    L1h := rat s 0, L2h := rat s 2, Λ13h := rat s 4, Λ23h := rat s 6, Υh := rat s 8
    L1qh := rat s 10, κ0h := rat s 12
    lnh := fun x => rat (eval pp.lnh [(N : ℤ), x.num, x.den]) 0
    B := nat 14, G := nat 15, Mpre := nat 16, Kξ := nat 17, Wcut := nat 18
    Yfun := fun j => ((eval pp.Yf [(N : ℤ), j]).getD 0 0).toNat
    ygrid := fun k ℓ => ((eval pp.yg [(N : ℤ), k, ℓ]).getD 0 0).toNat
    Efun := fun q => ((eval pp.Ef [(N : ℤ), q]).getD 0 0).toNat
    Sskew := nat 19, Mbins := nat 20, Mwed := nat 21, H0 := nat 22, K0 := nat 23
    Egcd := nat 24, Kch := nat 25
    Mcf := nat 26
    Tfun := fun q κ => ((eval pp.Tf [(N : ℤ), q, if κ = 2.75 then 0 else 1]).getD 0 0).toNat }

/-- The programs are correct (`Spec`) and run deterministically in `(log₂ N)^K` time and space
on all inputs used by the algorithm. -/
def Good (pp : ParamProgs) (K : ℝ) : Prop :=
  ∀ N : ℕ, Nalg < N →
    let P := pp.toParams N
    let T : List ℤ → ℝ := fun _ => (logb 2 N) ^ K
    P.Spec ∧
    pp.scalars.Computes (· = [(N : ℤ)]) (eval pp.scalars) T T ∧
    pp.lnh.Computes (fun x => ∃ q : ℚ, 2 ≤ q ∧ q ≤ (N : ℚ) ^ 2 ∧ q.num ≤ (N : ℤ) ^ 2 ∧
      q.den ≤ N ^ 2 ∧ x = [(N : ℤ), q.num, q.den]) (eval pp.lnh) T T ∧
    pp.Yf.Computes (fun x => ∃ j : ℕ, 1 ≤ j ∧ j < P.J ∧ x = [(N : ℤ), j]) (eval pp.Yf) T T ∧
    pp.yg.Computes (fun x => ∃ k ℓ : ℕ, 2 ≤ k ∧ k ≤ P.J ∧ ℓ ≤ P.Lgrid ∧ x = [(N : ℤ), k, ℓ])
      (eval pp.yg) T T ∧
    pp.Ef.Computes (fun x => ∃ q : ℕ, P.B < q ∧ q ≤ P.Q0 ∧ x = [(N : ℤ), q]) (eval pp.Ef) T T ∧
    pp.Tf.Computes (fun x => ∃ q : ℕ, ∃ f : ℤ, P.B < q ∧ q ≤ P.Q0 ∧ (f = 0 ∨ f = 1) ∧
      x = [(N : ℤ), q, f]) (eval pp.Tf) T T

end ParamProgs

/-- **L2.8(0)** All algorithmic quantities of Definition 2.7 are computable in `(ln N)^{O(1)}`
time and space. -/
theorem lemma_2_8_0 : ∃ (pp : ParamProgs) (K : ℝ), pp.Good K := by
  sorry

end IntegerFactorization
