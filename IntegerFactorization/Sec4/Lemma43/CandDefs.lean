module

public import IntegerFactorization.Sec4.Lemma43.Main

@[expose] public section

/-!
# Lemma 4.3: candidate tuned pairs for the rounding-boundary points `Rd`

For `(a, b) ∈ B_{q₀}` the tuned pair of `z_{a,b}(g)` may vary with `g ∈ I`; the finitely many
values it takes are the *candidates* `candSet`.  `Rc` is the weighted indicator
`1[q₀ ∣ a g₁ − b g₀] w̃_{y,u}(z_{a,b}(g))` of one candidate `(u, y)`.
-/

namespace IntegerFactorization

open Real
open Classical

/-- `ρ^{(u,y)}_{a,b}(g) = 1[q₀ ∣ a g₁ − b g₀] w̃_{y,u}(z_{a,b}(g))` for a candidate `c = (u, y)`
(`ρ_{a,b}` of `Pairs.lean` with an arbitrary tuned pair in place of `(ū_{a,b}, ȳ_{a,b})`). -/
noncomputable def Rc (q : ℕ) (w : ℤ × ℤ) (c : ℕ × ℕ) (g : ℕ × ℕ) : ℝ :=
  if (q : ℤ) ∣ w.1 * g.2 - w.2 * g.1 then (wt c.2 c.1 (Params.zab g.1 g.2 q w) : ℝ) else 0

namespace Params

variable (P : Params)

/-- The candidate tuned pairs `(u₀, y*)` of `(a, b)`: the values of the tuned pair of
`z_{a,b}(g)` as `g` ranges over the sub-block `I`. -/
noncomputable def candSet (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) : Finset (ℕ × ℕ) :=
  (P.subBlock s).image fun g => P.tuned (zrat q g w) P.J

/-- `ν_{a,b}(c) = ν(z̄_{a,b}; y, u)` for a candidate `c = (u, y)` (`nuB` is the case
`c = tbar`). -/
noncomputable def nuCand (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) (c : ℕ × ℕ) : ℝ :=
  nu ((P.zbar q s w : ℚ) : ℝ) c.2 c.1

theorem nuCand_nonneg (q : ℕ) (s : ℕ × ℕ) (w : ℤ × ℤ) (c : ℕ × ℕ) : 0 ≤ P.nuCand q s w c :=
  nu_nonneg _ _ _

end Params

theorem Rc_nonneg (q : ℕ) (w : ℤ × ℤ) (c : ℕ × ℕ) (g : ℕ × ℕ) : 0 ≤ Rc q w c g := by
  unfold Rc
  split_ifs
  · exact (Rat.cast_nonneg (K := ℝ)).2 (wt_nonneg _ _ _)
  · exact le_rfl

end IntegerFactorization
