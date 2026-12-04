module

public import IntegerFactorization.Sec6.PhaseRelCheckC

@[expose] public section

/-!
# One trial of Step 3 over `Comp`: its value up to the descents (Definition 6.1, PDF p. 45)

Definition 6.1, Step 3 (PDF p. 45): "(a) Draw `z_m ∼ Unif({1, …, N − 1})`. If
`g* := gcd(z_m, N) > 1`, return `g*` (note `1 < g* < N`). Store `z_m ∈ G_N` in a sealed array not
read until Step 5, and compute `w_m := z_m² mod N`. (b) … Run Lagrange–Gauss reduction … to find
a shortest nonzero vector `(x₁, y₁)` with `x₁ > 0`. Compute `g* := gcd(x₁, N)` and
`g*′ := gcd(y₁, N)`, returning either if it lies in `(1, N)`. Check `2 ≤ x₁, y₁ ≤ ⌊½√N⌋` and
`g* = g*′ = 1` (else reject `m`). Call `Factor(x₁)` and `Factor(y₁)`, and verify … (else reject
`m`). (c) … For each `q₀ ∈ A_m ∪ B_m`, run `DescentTree(q₀)` …"

Here, when `Factor` returns prime factorizations (`FacSpec`), the value of the Comp trial
`trialC` is written as the branch structure of Step 3(b)–(c) (PDF p. 45):

* `preV`: the deterministic part after `w_m` up to the descents — the gcd splits of `(x₁, y₁)`
  (`lgOut`), the range/gcd rejection, and the verification on the factor *sets*
  (`RelOK`, `relCheckV_facList_iff`); on success the roots `A.sort ++ B.sort`;
* `tailV`: the trial on `w_m` with the descents (`treesC`) left as computations on their coins;
* `out_trialC`: the trial is the draw `z_m` (even coins), the gcd gate on `z_m`, then `tailV` on
  `w_m = z_m² mod N` (coins `odds^[3]` of the odd coins); `z_m` enters only as the tag stored with
  a rejected or accepted `m` (`setZ`). So the trial's outcome other than that tag depends on `z_m`
  only through `w_m` ("blind smoothing", p. 45; p. 48: "Because `Factor` has zero error, its
  returned factorizations depend solely on `w_m`").
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open Phase

namespace PhaseC

variable (prim : Primitives) {P : Params} (σ : Setup P)

/-- The value of Step 3(b) on `w = w_m` up to the descents (PDF p. 45), with `s = ⌊½√N⌋`:
`split g` for a gcd of `(x₁, y₁) = lgOut(N, w)` in `(1, N)`; `fail` (reject `m`) when the range or
gcd check or the verification on `Factor`'s factorizations fails; otherwise `ok (A.sort, B.sort)`,
`A, B` the prime factor sets of `x₁, y₁` (the roots of the `2r₀` descents, in order). -/
noncomputable def preV (s : ℤ) (w : ℕ) : DOut (List ℕ × List ℕ) :=
  let N := P.N
  let v := lgOut N w
  let g₁ := Int.gcd v.1 N
  let g₂ := Int.gcd v.2 N
  if 1 < g₁ ∧ g₁ < N then .split g₁ else
  if 1 < g₂ ∧ g₂ < N then .split g₂ else
  if ¬ (2 ≤ v.1 ∧ v.1 ≤ s ∧ 2 ≤ v.2 ∧ v.2 ≤ s ∧ g₁ = 1 ∧ g₂ = 1) then .fail else
  haveI := Classical.dec (RelOK σ v.1.toNat v.2.toNat)
  if RelOK σ v.1.toNat v.2.toNat then
    .ok (v.1.toNat.primeFactors.sort (· ≤ ·), v.2.toNat.primeFactors.sort (· ≤ ·))
  else .fail

/-- Replace the `z_m` stored with a rejected or accepted trial by `z`. -/
def setZ (z : ℕ) : TrOut → TrOut
  | .reject _ => .reject z
  | .accept _ a => .accept z a
  | o => o

variable (fac : ℕ → Comp (List (ℕ × ℕ))) (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ))

/-- Step 3(c) after the descents on the roots `la ++ lb` returned `o`, on the coins `b'` of the
rest: a `FAIL` rejects; a `SPLIT(d)` is verified (`d ∣ N`, `1 < d < N`) and returned, else
rejected; success records `w`, `(A, B)`, the trees and the parity vector (`parityC`). The stored
`z_m` is the placeholder `0` (`setZ` puts `z_m` in). -/
noncomputable def postV (w : ℕ) (la lb : List ℕ) (o : DOut (List (ℕ × TreeOut))) (b' : ℕ → Bool) :
    Option TrOut :=
  match o with
  | .fail => some (.reject 0)
  | .split d => some (if decide ((d : ℤ) ∣ (P.N : ℤ)) = true ∧ 1 < d ∧ d < P.N then .split d
      else .reject 0)
  | .ok ts => ((parityC prim σ ps fb₁ fb₂ (relOf la lb ts)).out (evens b')).map fun pv =>
      .accept 0 (w, ((la, lb), ts), pv)

/-- **The trial on `w_m` with coins `b`** (Step 3(b)–(c), PDF p. 45), given `Factor` returns
prime factorizations: `preV`, then the descents `treesC` on the coins `evens (odds^[6] b)`, then
`postV` on `odds^[7] b`. -/
noncomputable def tailV [StatedStepCosts prim.C] (s : ℤ) (w : ℕ) (b : ℕ → Bool) : Option TrOut :=
  match preV σ s w with
  | .fail => some (.reject 0)
  | .split g => some (.split g)
  | .ok (la, lb) => ((treesC prim σ fac (la ++ lb)).out (evens (odds^[6] b))).bind fun o =>
      postV prim σ ps fb₁ fb₂ w la lb o (odds^[7] b)

/-- `w_m = z_m² mod N`. -/
theorem out_sqModC (z : ℕ) (ω : ℕ → Bool) :
    (sqModC prim (P := P) z).out ω = some (z * z % P.N) := by
  unfold sqModC
  simp only [Comp.out_bind, DetCost.out_run, Option.bind_some, prim.out_divC]
  change some (((z : ℤ) * (z : ℤ)) % (P.N : ℤ)).toNat = _
  congr 1

theorem odds_iterate_succ (k : ℕ) (b : ℕ → Bool) : odds^[k + 1] b = odds^[k] (odds b) :=
  Function.iterate_succ_apply _ _ _

/-- **The value of one Comp trial** (Definition 6.1, Step 3(a)–(c), PDF p. 45) when `Factor`
returns prime factorizations below `N` (`FacSpec`) and `s < N`: the draw `z_m` on the even coins;
`split gcd(z_m, N)` if that gcd is in `(1, N)` (restart if it is `N`); otherwise the trial on
`w_m = z_m² mod N` (`tailV`) on the coins `odds^[3] c`, with `z_m` as the stored
tag. -/
theorem out_trialC [StatedStepCosts prim.C] (hfac : FacSpec fac P.N) (s : ℤ) (hs : s < P.N)
    (c : ℕ → Bool) :
    (trialC prim σ fac s ps fb₁ fb₂).out c =
      ((drawZC prim (P := P)).out (evens c)).bind fun oz => match oz with
      | none => some .restart
      | some z =>
        if 1 < Nat.gcd z P.N ∧ Nat.gcd z P.N < P.N then some (.split (Nat.gcd z P.N)) else
        if 1 < Nat.gcd z P.N then some .restart else
        (tailV prim σ fac ps fb₁ fb₂ s (z * z % P.N) (odds^[3] c)).map (setZ z) := by
  classical
  unfold trialC
  rw [Comp.out_bind]
  rcases (drawZC prim (P := P)).out (evens c) with _ | _ | z
  · rfl
  · rfl
  simp only [Option.bind_some]
  rw [Comp.out_bind, prim.out_gcdC, Option.bind_some]
  have hg : Int.gcd (z : ℤ) (P.N : ℤ) = Nat.gcd z P.N := Int.gcd_natCast_natCast _ _
  simp only [hg]
  split_ifs with h1 h2
  · rfl
  · rfl
  rw [Comp.out_bind, out_sqModC, Option.bind_some]
  set b := odds (odds (odds c)) with hb
  have hb3 : odds^[3] c = b := rfl
  rw [hb3]
  generalize z * z % P.N = w
  -- the tail
  simp only [Comp.out_bind, prim.out_lgOutC, prim.out_gcdC, Option.bind_some]
  unfold tailV preV
  dsimp only
  set v := lgOut (P.N : ℤ) (w : ℤ) with hv
  split_ifs with k1 k2 k3 hok
  any_goals rfl
  -- the range check passed: `Factor` returns the factorizations
  all_goals
    obtain ⟨hx2, hxs, hy2, hys, -, -⟩ := k3
    have hx0 : (0 : ℤ) ≤ v.1 := by omega
    have hy0 : (0 : ℤ) ≤ v.2 := by omega
    have hfx : ∀ ω, (fac v.1.toNat).out ω = some (facList v.1.toNat) :=
      hfac _ (by omega) (by omega)
    have hfy : ∀ ω, (fac v.2.toNat).out ω = some (facList v.2.toNat) :=
      hfac _ (by omega) (by omega)
    rw [Comp.out_bind, hfx, Option.bind_some, Comp.out_bind, hfy, Option.bind_some, Comp.out_bind,
      out_relCheckC, Option.bind_some]
    have hvv : v = ((v.1.toNat : ℤ), (v.2.toNat : ℤ)) := by
      ext <;> simp [hx0, hy0]
    have hiff : RelCheckV σ v (facList v.1.toNat) (facList v.2.toNat) ↔
        RelOK σ v.1.toNat v.2.toNat := by
      rw [hvv]
      simp only [Int.toNat_natCast]
      exact relCheckV_facList_iff σ (by omega) (by omega)
  · have hd : decide (RelCheckV σ v (facList v.1.toNat) (facList v.2.toNat)) = true :=
      decide_eq_true (hiff.2 hok)
    simp only [hd, Bool.true_eq_false, ite_false, map_fst_facList]
    rw [Comp.out_bind]
    simp only [odds_iterate_succ, Function.iterate_zero, id]
    rcases (treesC prim σ fac _).out (evens _) with _ | o
    · rfl
    simp only [Option.bind_some]
    unfold postV
    rcases o with _ | d | ts
    · rfl
    · simp only [Comp.out_bind, prim.out_dvdC, Option.bind_some]
      split_ifs <;> rfl
    · simp only [Comp.out_bind]
      rcases (parityC prim σ ps fb₁ fb₂ _).out _ with _ | pv
      · rfl
      · rfl
  · have hd : decide (RelCheckV σ v (facList v.1.toNat) (facList v.2.toNat)) = false :=
      decide_eq_false (fun h => hok (hiff.1 h))
    simp only [hd, ite_true]
    rfl

end PhaseC

end IntegerFactorization
