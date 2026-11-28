import IntegerFactorization.Model.Hoare
import IntegerFactorization.Model.Linking
import IntegerFactorization.ParamsComp
import IntegerFactorization.Sec5.Certification

/-!
# The factoring program, part 1: conventions, the subroutine interface, small helpers
(items D4.5, D6.1)

`factorProgram` (Sec6/Machine.lean) is one procedure table. This file fixes

* the **calling conventions** of the table,
* the **parameter word** (`paramWord`) and the other data words passed between procedures,
* the **subroutine interface** `FactorLib`: the leaf subroutines (samplers, Lagrange–Gauss,
  the non-skewness test, square roots, linear algebra mod 2, ...) whose behaviour is specified by
  the §2–§5 lemmas; they are linked behind the §6 procedures by `linkLibs` (relocation by
  `Stmt.shiftCalls`, Model/Linking.lean),
* the **small concrete helpers** (procedures 5–14 of the table): gcd, modular inverse, trial
  division, rejection sampling of uniform integers and Bernoulli coins, `FactorPos`, child-prime
  extraction, sorting of the prime multiset, and the root-set check of Step 3(b).

The §6 procedures themselves are in Sec6/FactorProgramProcs.lean, the assembly in
Sec6/FactorProgram.lean.

## Calling conventions

Three conventions for a procedure's start frame, the output is always the callee's final array
`0`:

* **(A) scalar input**: the input is a fixed-length list of scalars, as for `Prog.run`. Called by
  `callA p args out` = `.call p args [] [] [out]`.
* **(B) array input**: the input word is array `0` of the start frame and there are no scalars,
  as for `Prog.runFr ⟨[], [x]⟩` (the input convention of `lemma_4_2_2_sampler_fr`,
  `lemma_5_1_3_sampler_fr`, `descentFrame`). Called by `callB p inp out` =
  `.call p [] [inp] [] [out]`.
  Every leaf with a variable-length input (anything depending on `d`, on a factorization, or on
  the relations) uses (B) or (C): a `call` has a fixed argument list, so a variable-length input
  cannot be passed in scalars.
* **(C) scalars and arrays**: fixed parameters in the scalars, the variable-length words in
  arrays `0, 1, …`, as in the frames of `lemma_5_1_3_sampler`, `lemma_3_5_1_eval` and
  `lemma_5_2_prog`. Called by an explicit `.call p scalars arrays [] [out]`.

`Factor`, `SingleSplit` and the outer phase take `[N]` in scalars (A), as in Machine.lean;
`DescentTree` takes `descentInput` in array `0` (B), as `descentFrame` in Sec6/ProgLaw.lean.

Truth values are the integers `1`/`0`. An output word `[]` means FAIL or timeout of a sampler.

## Data words

* **Parameter word** `paramWord P` (offsets in `PW`): `ParamsValid(N)`, `B`, `d`, `r₀`, `Q₀`, `J`,
  `M`, `W`, `L_ch`, `K_ch`, `S_skew`, `⌊½√N⌋`, the draw caps, the phase cap, then the ladder
  `Y₀, …, Y_J`.
* **Polynomial input** `C.input = [N, g₀, g₁, h̄₀, …, h̄_{d−1}]` (length `d + 3`).
* **Descent input** `descentInput C q₀ c₁ c₂ = C.input ++ [q₀] ++ c̃⁽¹⁾ ++ c̃⁽²⁾`: `q₀` at `d + 3`,
  `c̃⁽¹⁾` at `d + 4`, `c̃⁽²⁾` at `2d + 5` (each of length `d + 1`).
* **Setup word** (Steps 1–2): `C.input ++ c̃⁽¹⁾ ++ c̃⁽²⁾ ++ ch₁ ++ ch₂`: `c̃⁽¹⁾` at `d + 3`,
  `c̃⁽²⁾` at `2d + 4`, the `L_ch` character pairs `(ℓ, s)` of side 1 at `3d + 5`, of side 2 at
  `3d + 5 + 2 L_ch`.
* **Factorization word** `[p₁, e₁, …, p_k, e_k]`, `p₁ < ⋯ < p_k` (output of `Factor`).
* **Descent output** `[0]` (FAIL), `[1, g]` (SPLIT), `2 :: a₀ :: b₀ :: n_rat :: nodes` with one
  `[side, a, b, σ]` per visited `AlgNode` (side `0` = `ι = 1`, `1` = `ι = 2`), i.e.
  `ProgLaw.encodeDOut`.
* **Relation word** (an accepted trial of Step 3, `Phase.PRel`): `|A| :: A ++ |B| :: B ++ trees`,
  `A`, `B` increasing, and for each root `q₀` in the order `A` then `B`:
  `q₀ :: len :: (descent output without the tag 2)`.
-/

namespace IntegerFactorization

open Model

namespace FP

/-! ### Expression and statement shorthands -/

/-- Scalar. -/
abbrev V (x : ℕ) : Expr := .var x
/-- Constant. -/
abbrev C (z : ℤ) : Expr := .const z
/-- `a ≤ b`. -/
def le (a b : Expr) : Expr := .eq (.lt b a) (.const 0)
/-- Conjunction of truth values `0/1`. -/
def andE (a b : Expr) : Expr := .mul a b
/-- Negation of a truth value. -/
def notE (a : Expr) : Expr := .eq a (.const 0)
/-- `a ≠ b`. -/
def neE (a b : Expr) : Expr := notE (.eq a b)
/-- `a < b < c`. -/
def btw (a b c : Expr) : Expr := andE (.lt a b) (.lt b c)
/-- Entry `i` of array `arr`. -/
abbrev ix (arr : ℕ) (i : Expr) : Expr := .get arr i

/-- Right-nested sequence. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqs ss)

/-- `if c then s`. -/
def when (c : Expr) (s : Stmt) : Stmt := .ite c s .skip

/-- Call a convention-(A) procedure: scalars `args`, output into array `out`. -/
def callA (p : ℕ) (args : List ℕ) (out : ℕ) : Stmt := .call p args [] [] [out]

/-- Call a convention-(B) procedure: input word array `inp`, output into array `out`. -/
def callB (p : ℕ) (inp out : ℕ) : Stmt := .call p [] [inp] [] [out]

/-- Append entries `lo ≤ i < hi` of `src` to `dst` (counter `i`). -/
def appendRange (dst src i : ℕ) (lo hi : Expr) : Stmt := forS i lo hi (.push dst (ix src (V i)))

/-- Append all of `src` to `dst` (counter `i`). -/
def appendA (dst src i : ℕ) : Stmt := appendRange dst src i (C 0) (.len src)

/-- `dst := src` (counter `i`). -/
def copyA (dst src i : ℕ) : Stmt := .seq (.clear dst) (appendA dst src i)

/-- Push `k` copies of `x` onto `arr` (counter `i`). -/
def pushK (arr : ℕ) (x k : Expr) (i : ℕ) : Stmt := forS i (C 0) k (.push arr x)

/-- Set array `0` to `xs`. -/
def setOut (xs : List Expr) : Stmt := .seq (.clear 0) (seqs (xs.map (.push 0)))

/-- `x := |e|` (two statements). -/
def assignAbs (x : ℕ) (e : Expr) : Stmt :=
  .seq (.assign x e) (when (.lt (V x) (C 0)) (.assign x (.sub (C 0) (V x))))

/-! ### The parameter word -/

-- Offsets in the parameter word.
namespace PW
abbrev valid : ℕ := 0
abbrev B : ℕ := 1
abbrev d : ℕ := 2
abbrev r0 : ℕ := 3
abbrev Q0 : ℕ := 4
abbrev J : ℕ := 5
abbrev M : ℕ := 6
abbrev W : ℕ := 7
abbrev Lch : ℕ := 8
abbrev Kch : ℕ := 9
abbrev Sskew : ℕ := 10
abbrev sqrtHalf : ℕ := 11
abbrev drawCap : ℕ := 12
abbrev propCap : ℕ := 13
abbrev phaseCap : ℕ := 14
/-- `Y₀` (the ladder `Y₀, …, Y_J` follows). -/
abbrev Y0 : ℕ := 15
end PW

open Classical in
/-- The parameter word of `P`, output of the `params` leaf on `[N]`. The caps are those of the
paper: `⌈10(L̂₁+1)²⌉` attempts per elementary uniform or Bernoulli draw (Def. 4.5, Def. 6.1),
`⌈10⁴(L̂₁+1)³⌉` lattice-box proposals (Def. 4.5), and the phase cap `⌈3 L̂₁⌉` of D9a
(`L̂₁ ≈ ln N`). -/
noncomputable def paramWord (P : Params) : List ℤ :=
  ([if P.Valid then 1 else 0, P.B, P.d, P.r0, P.Q0, P.J, P.M, P.W, Lch P, P.Kch, P.Sskew,
    Nat.sqrt P.N / 2, ⌈10 * ((P.L1h : ℝ) + 1) ^ 2⌉₊, ⌈10 ^ 4 * ((P.L1h : ℝ) + 1) ^ 3⌉₊,
    ⌈3 * (P.L1h : ℝ)⌉₊] : List ℕ).map (fun n : ℕ => (n : ℤ)) ++
    (List.range (P.J + 1)).map fun j => (P.Y j : ℤ)

theorem paramWord_length (P : Params) : (paramWord P).length = PW.Y0 + P.J + 1 := by
  show _ = 15 + P.J + 1
  simp [paramWord]; omega

/-! ### Indices of the procedures of the table -/

namespace Idx
abbrev factor : ℕ := 0
abbrev singleSplit : ℕ := 1
abbrev outerPhase : ℕ := 2
abbrev descent : ℕ := 3
abbrev algNode : ℕ := 4
abbrev gcd : ℕ := 5
abbrev modInv : ℕ := 6
abbrev trialDiv : ℕ := 7
abbrev tdFactor : ℕ := 8
abbrev unif : ℕ := 9
abbrev bern : ℕ := 10
abbrev factorPos : ℕ := 11
abbrev childPrimes : ℕ := 12
abbrev sortGroup : ℕ := 13
abbrev relCheck : ℕ := 14
abbrev phaseSetup : ℕ := 15
abbrev phaseTrial : ℕ := 16
abbrev phaseFinish : ℕ := 17
end Idx

/-- Number of procedures written in this development (indices `0 … 17`); the libraries are linked
behind them. -/
abbrev nMain : ℕ := 18

/-! ### The subroutine interface -/

/-- **The leaf subroutines** of the factoring program, each a `Prog` (its own table and entry),
with its calling convention and the object of the paper it computes. "(A)"/"(B)"/"(C)" is the
calling convention; "sampler" means randomized with output `[]` on timeout or failure. The parameter
evaluator `E_q` is `pp.Ef` itself (convention (A), input `[N, q]`). The specifying statement of
each leaf is named in brackets (Sec6/LeafSpecs.lean unless it is a lemma of §2–§5). -/
structure FactorLib where
  /-- (A) `[N] ↦ paramWord (pp.toParams N)` (Def. 2.7, `ParamsValid`, the caps, the ladder)
  [`params_spec`]. -/
  params : Prog
  /-- (A) `[N, q, κ]` ↦ `[T_try(q)]`, with `κ = 0` for the root exponent `2.75` and `κ = 1` for
  the node exponent `2.00` (`Params.Ttry`) [`ttry_spec`]. -/
  ttry : Prog
  /-- (A) `[n] ↦ [m, k]` with `n = m^k`, `m` not a perfect power (§2.1) [`perfPow_spec`]. -/
  perfPow : Prog
  /-- (A, sampler) `[N] ↦ [g₀, g₁]` uniform on `G_box`, capped (Lemma 4.3, Def. 6.1 Step 1)
  [`gbox_spec`]. -/
  gbox : Prog
  /-- (A, sampler) `[N] ↦ [h̄₀, …, h̄_{d−1}]` uniform among monic irreducible `h₀ ∈ 𝔽₃[X]` of
  degree `d`, capped (§2.1, Def. 6.1 Step 1; `Phase.irrF3`) [`irrF3_spec`]. -/
  irrF3 : Prog
  /-- (B, sampler) `C.input ↦ c̃` (`C.encVec`), the capped LLL sampler of Lemma 4.2(2)
  [`lemma_4_2_2_sampler`]. -/
  palg : Prog
  /-- (B) `C.input ++ c̃⁽¹⁾ ++ c̃⁽²⁾ ↦ Phase.gates C c₁ c₂` (the four gcds of Step 1)
  [`gates_spec`]. -/
  gates : Prog
  /-- (C, sampler) scalars `[N, K_ch]`, array `0` = `F.input` `↦ [ℓ, s]`, the character sampler
  of Lemma 5.1(3) (`F.input` = the coefficients `c(c̃) = c̄ + 3c̃`) [`lemma_5_1_3_sampler`]. -/
  ich : Prog
  /-- (B) setup word `↦ [D_row, R_tot, M_cap]` (`Phase.Drow`, `Phase.Rtot`, `Phase.Mcap`)
  [`dims_spec`]. -/
  dims : Prog
  /-- (A) `[w₁₁, w₁₂, w₂₁, w₂₂] ↦` the Lagrange–Gauss reduced basis [`prop_2_3_1_cost`]. -/
  lg : Prog
  /-- (A) `[q, r_q, S_skew] ↦ [1]` iff `(q, r_q)` is non-skewed [`lemma_3_6_2_alg`, test]. -/
  nonSkew : Prog
  /-- (A, sampler) `[q, r_q, E_q] ↦ [a, b] ∈ Λ_{q,r_q} ∩ B_q` or `[]` (one proposal of the exact
  rejection sampler) [`lemma_3_6_2_alg`, proposal]. -/
  boxProp : Prog
  /-- (B) `C.input ++ c̃ ++ [a, b] ↦ [f_{c̃}(a, b)]` (`PolyCtx.f`) [`formEval_spec`]. -/
  formEval : Prog
  /-- (A) `[N, x, y, k] ↦ [u₀, y*] = Params.tuned (x / y) k` (Def. 2.7(3)) [`tuned_spec`]. -/
  tuned : Prog
  /-- (C) scalars `[y₁, u₀]`, array `0` = `fac` `↦ [num, den]` of `w̃_{y₁,u₀}(n)`,
  `n = decodeFactored fac` [`lemma_3_5_1_eval`]. -/
  wt : Prog
  /-- (B) mode `0`: `0 :: [N, g₀, g₁, q, r_q, a, b, r] ++ H ↦ [1]` iff `1 ≤ Δ_t ≤ ⌊½√N⌋` and
  `a*_t E_q ≤ M_wed Δ_t` (condition (i)) for all `t` (the checks the paper makes BEFORE calling
  `Factor` on `Δ′_t`). Mode `1`: `1 :: [N, g₀, g₁, q, r_q, a, b, r] ++ H ++ F ↦ [1]` iff the
  range check and `(a, b) ∈ A_alg(g₀, g₁; D)` (`Params.Aalg`), where `H` is the history (four
  entries `a*, b*, y*₁, y*₂` per ancestor) and `F` the factorizations of the `Δ′_t`, each
  preceded by its length [`aalg_spec`]. -/
  aalg : Prog
  /-- (B) setup word `++` relation word `↦` the parity vector `v_m` (`Phase.parityL`:
  `Phase.parity` with the factor bases enumerated by `(p, s)` increasing) [`parityRow_spec`]. -/
  parityRow : Prog
  /-- (B) `[R, D] ++ V ↦` three linearly independent right-null-space vectors of the `R × D`
  parity matrix `V` (row-major) mod 2, flattened (`3R` entries), or `[]` if there are none (some
  admissible value of `Phase.kernel3`; deterministic Gaussian elimination) [`kernel3_spec`]. -/
  kernel3 : Prog
  /-- (B) setup word `++ [ι] ++` selected relations (each preceded by its length) `↦` the pairs
  `[a₁, b₁, a₂, b₂, …]` of the side-`ι` list (`Phase.sideList`, signs dropped)
  [`sideList_spec`]. -/
  sideList : Prog
  /-- (C) scalars `[N, M]`, arrays `F.input` and `[a₁, b₁, …]` `↦ [0]` or `1 :: β̂`, the 3-adic
  square root of Lemma 5.2 (some admissible value of `Phase.sqrtPoly`) [`lemma_5_2_prog`]. -/
  sqrt : Prog
  /-- (B) setup word `++` selected relations (each preceded by its length) `++ [d + 1] ++ β₁ ++
  β₂ ↦ [Y]`, `Y ∈ [0, N)` (`Phase.Yval`), where `βᵢ = 1 :: b̂₀ … b̂_{d−1}` are the output words of
  `sqrt` (tag first, length `d + 1`) [`yval_spec`]. -/
  yval : Prog

/-- Entry indices of the linked leaf subroutines in the table. -/
structure LibIx where
  efun : ℕ
  params : ℕ
  ttry : ℕ
  perfPow : ℕ
  gbox : ℕ
  irrF3 : ℕ
  palg : ℕ
  gates : ℕ
  ich : ℕ
  dims : ℕ
  lg : ℕ
  nonSkew : ℕ
  boxProp : ℕ
  formEval : ℕ
  tuned : ℕ
  wt : ℕ
  aalg : ℕ
  parityRow : ℕ
  kernel3 : ℕ
  sideList : ℕ
  sqrt : ℕ
  yval : ℕ

/-- The libraries in link order: `pp.Ef` first, then the fields of `FactorLib`. -/
def FactorLib.progs (pp : ParamProgs) (lib : FactorLib) : List Prog :=
  [pp.Ef, lib.params, lib.ttry, lib.perfPow, lib.gbox, lib.irrF3, lib.palg, lib.gates, lib.ich,
    lib.dims, lib.lg, lib.nonSkew, lib.boxProp, lib.formEval, lib.tuned, lib.wt, lib.aalg,
    lib.parityRow, lib.kernel3, lib.sideList, lib.sqrt, lib.yval]

/-- Entry indices from a list in link order. -/
def LibIx.ofList (l : List ℕ) : LibIx :=
  let g := fun i => l.getD i 0
  ⟨g 0, g 1, g 2, g 3, g 4, g 5, g 6, g 7, g 8, g 9, g 10, g 11, g 12, g 13, g 14, g 15, g 16,
    g 17, g 18, g 19, g 20, g 21⟩

/-- **Linking.** Relocate the libraries `qs` behind a block of `k` procedures: the concatenated
relocated tables, and the entry index of each library. Library `qᵢ` occupies the block
`[kᵢ, kᵢ + |qᵢ.close.procs|)`, `kᵢ = k + ∑_{j<i} |q_j.close.procs|`, its calls shifted by `kᵢ`
(`Stmt.shiftCalls`). Each library is first closed (`Prog.close`): the leaf specifications only
describe `Prog.runFr q`, so an out-of-range call of `q` (which runs `skip` standalone) must not
reach a neighbouring block; `exec_block` then transfers standalone behaviour to the table. -/
def linkLibs : ℕ → List Prog → List Stmt × List ℕ
  | _, [] => ([], [])
  | k, q :: qs =>
    let r := linkLibs (k + q.close.procs.length) qs
    (q.close.procs.map (Stmt.shiftCalls k) ++ r.1, (k + q.close.main) :: r.2)

theorem linkLibs_length_snd (k : ℕ) (qs : List Prog) : (linkLibs k qs).2.length = qs.length := by
  induction qs generalizing k with
  | nil => rfl
  | cons q qs ih => simp [linkLibs, ih]

/-! ### Helper procedures (indices 5–14), written out -/

/-- **gcd** (5), (A) `[a, b] ↦ [gcd(|a|, |b|)]` (Euclid).
Scalars: `0 a, 1 b, 2 t`. -/
def gcdS : Stmt :=
  seqs [assignAbs 0 (V 0), assignAbs 1 (V 1),
    .while (neE (V 1) (C 0)) (seqs [.assign 2 (.mod (V 0) (V 1)), .assign 0 (V 1),
      .assign 1 (V 2)]),
    setOut [V 0]]

/-- **modInv** (6), (A) `[a, m] ↦ [x]` with `x ∈ [0, m)` and `a x ≡ gcd(a, m) (mod m)`; for
`gcd(a, m) = 1` this is `((a : ZMod m)⁻¹).val` (extended Euclid on `(a mod m, m)`).
Scalars: `0 a, 1 m, 2 r₀, 3 r₁, 4 s₀, 5 s₁, 6 quotient, 7 t` (invariant `rᵢ ≡ sᵢ a (mod m)`). -/
def modInvS : Stmt :=
  seqs [.assign 2 (.mod (V 0) (V 1)), .assign 3 (V 1), .assign 4 (C 1), .assign 5 (C 0),
    .while (neE (V 3) (C 0)) (seqs [
      .assign 6 (.div (V 2) (V 3)),
      .assign 7 (.sub (V 2) (.mul (V 6) (V 3))), .assign 2 (V 3), .assign 3 (V 7),
      .assign 7 (.sub (V 4) (.mul (V 6) (V 5))), .assign 4 (V 5), .assign 5 (V 7)]),
    setOut [.mod (V 4) (V 1)]]

/-- **trialDiv** (7), (A) `[n, lo, hi, step] ↦ [t]`, the least `t = lo + k·step ≤ hi` with
`t ∣ n`, or `[]` if there is none.
Scalars: `0 n, 1 lo, 2 hi, 3 step, 4 t, 5 found`. -/
def trialDivS : Stmt :=
  seqs [.assign 4 (V 1), .assign 5 (C 0),
    .while (andE (.eq (V 5) (C 0)) (le (V 4) (V 2)))
      (.ite (.eq (.mod (V 0) (V 4)) (C 0)) (.assign 5 (C 1)) (.assign 4 (.add (V 4) (V 3)))),
    .clear 0, when (V 5) (.push 0 (V 4))]

/-- **tdFactor** (8), (A) `[n] ↦` the prime factors of `n ≥ 1` with multiplicity, increasing
(complete trial division, Def. 6.1 `Factor` (1)).
Scalars: `0 n, 1 t`. -/
def tdFactorS : Stmt :=
  seqs [.clear 0, .assign 1 (C 2),
    .while (.lt (C 1) (V 0))
      (.ite (.eq (.mod (V 0) (V 1)) (C 0)) (.seq (.push 0 (V 1)) (.assign 0 (.div (V 0) (V 1))))
        (.assign 1 (.add (V 1) (C 1))))]

/-- **unif** (9), (A, sampler) `[K, cap] ↦ [x]`, `x` uniform on `{0, …, K − 1}` (`K ≥ 1`), by
rejection from `⌈log₂ K⌉` fair coins with at most `cap` attempts; `[]` on timeout (§2.1, uniform
integers; each attempt succeeds with probability `> 1/2`).
Scalars: `0 K, 1 cap, 2 nb, 3 t, 4 x, 5 att, 6 got, 7 coin, 8 i`. -/
def unifS : Stmt :=
  seqs [.assign 2 (C 0), .assign 3 (.sub (V 0) (C 1)),
    .while (.lt (C 0) (V 3)) (.seq (.assign 3 (.div (V 3) (C 2))) (.assign 2 (.add (V 2) (C 1)))),
    .assign 5 (C 0), .assign 6 (C 0),
    .while (andE (.eq (V 6) (C 0)) (.lt (V 5) (V 1))) (seqs [
      .assign 4 (C 0),
      forS 8 (C 0) (V 2) (.seq (.coin 7) (.assign 4 (.add (.mul (C 2) (V 4)) (V 7)))),
      when (.lt (V 4) (V 0)) (.assign 6 (C 1)),
      .assign 5 (.add (V 5) (C 1))]),
    .clear 0, when (V 6) (.push 0 (V 4))]

/-- **bern** (10), (A, sampler) `[num, den, cap] ↦ [b]`, `Pr[b = 1] = min(1, max(0, num/den))`
(`den ≥ 1`), via `unif(den) < num`; `[]` on timeout (the exact `Bernoulli(p_acc)` coin of
Def. 4.5, capped).
Scalars: `0 num, 1 den, 2 cap`. Arrays: `1 tmp`. -/
def bernS : Stmt :=
  seqs [callA Idx.unif [1, 2] 1, .clear 0,
    when (.lt (C 0) (.len 1)) (.push 0 (.lt (ix 1 (C 0)) (V 0)))]

/-- **FactorPos** (11), (A) `[m] ↦` the factorization word of `m` if `m ≥ 2` (a call of `Factor`),
`[]` otherwise (the empty factorization of `m = 1`; also returned for `m ≤ 0`, which the callers
never factor) (§4.5, `FactorPos`). Scalars: `0 m`. -/
def factorPosS : Stmt :=
  seqs [.clear 0, when (.lt (C 1) (V 0)) (callA Idx.factor [0] 0)]

/-- **childPrimes** (12) `[lo, hi, c]`, array `1` = a factorization word of `n` `↦` the primes
`p ∈ (lo, hi]` with `p ∣ n`, `p ∤ c`, `v_p(n)` odd, increasing (`DescCtx.childPrimes`).
Scalars: `0 lo, 1 hi, 2 c, 3 i, 4 p, 5 e`. Arrays: `0 out, 1 fac`. -/
def childPrimesS : Stmt :=
  seqs [.clear 0,
    forS 3 (C 0) (.div (.len 1) (C 2)) (seqs [
      .assign 4 (ix 1 (.mul (C 2) (V 3))), .assign 5 (ix 1 (.add (.mul (C 2) (V 3)) (C 1))),
      when (andE (andE (.lt (V 0) (V 4)) (le (V 4) (V 1)))
          (andE (neE (.mod (V 2) (V 4)) (C 0)) (.eq (.mod (V 5) (C 2)) (C 1))))
        (.push 0 (V 4))])]

/-- **sortGroup** (13), array `1` = a multiset of primes `↦ [p₁, e₁, …, p_k, e_k]`,
`p₁ < ⋯ < p_k` (Def. 6.1 `Factor` (3), "sort and group").
Scalars: `0 m, 1 e, 2 i, 3 x`. Arrays: `0 out, 1 O, 2 rest`. -/
def sortGroupS : Stmt :=
  seqs [.clear 0,
    .while (.lt (C 0) (.len 1)) (seqs [
      .assign 0 (ix 1 (C 0)),
      forS 2 (C 0) (.len 1) (when (.lt (ix 1 (V 2)) (V 0)) (.assign 0 (ix 1 (V 2)))),
      .assign 1 (C 0), .clear 2,
      forS 2 (C 0) (.len 1) (seqs [.assign 3 (ix 1 (V 2)),
        .ite (.eq (V 3) (V 0)) (.assign 1 (.add (V 1) (C 1))) (.push 2 (V 3))]),
      .push 0 (V 0), .push 0 (V 1),
      copyA 1 2 2])]

/-- **relCheck** (14) `[N, g₀, g₁, Q₀, r₀, cdp]`, arrays `1, 2` = factorization words of `x₁, y₁`
`↦ [1]` iff `x₁, y₁` are squarefree with exactly `r₀` prime factors each, all in
`P₀(g₀, g₁) = {q prime : Q₀/2 < q ≤ Q₀, q ∤ 3 N g₀ g₁}`, the two sets are disjoint, and no prime
divides `cdp = c_{1,d} c_{2,d}` (Def. 6.1 Step 3(b); `Phase.trialLaw`). The primes of a
factorization word are prime, so primality is not re-tested.
Scalars: `0 N, 1 g₀, 2 g₁, 3 Q₀, 4 r₀, 5 cdp, 6 ok, 7 i, 8 j, 9 q`. Arrays: `0 out, 1 facX,
2 facY`. -/
def relCheckS : Stmt :=
  let chk (arr : ℕ) : Stmt :=
    forS 7 (C 0) (.div (.len arr) (C 2)) (seqs [
      .assign 9 (ix arr (.mul (C 2) (V 7))),
      when (neE (ix arr (.add (.mul (C 2) (V 7)) (C 1))) (C 1)) (.assign 6 (C 0)),
      when (notE (andE (.lt (.div (V 3) (C 2)) (V 9)) (le (V 9) (V 3)))) (.assign 6 (C 0)),
      when (.eq (.mod (.mul (.mul (.mul (C 3) (V 0)) (V 1)) (V 2)) (V 9)) (C 0)) (.assign 6 (C 0)),
      when (.eq (.mod (V 5) (V 9)) (C 0)) (.assign 6 (C 0))])
  seqs [.assign 6 (C 1),
    when (neE (.len 1) (.mul (C 2) (V 4))) (.assign 6 (C 0)),
    when (neE (.len 2) (.mul (C 2) (V 4))) (.assign 6 (C 0)),
    chk 1, chk 2,
    forS 7 (C 0) (.div (.len 1) (C 2)) (forS 8 (C 0) (.div (.len 2) (C 2))
      (when (.eq (ix 1 (.mul (C 2) (V 7))) (ix 2 (.mul (C 2) (V 8)))) (.assign 6 (C 0)))),
    setOut [V 6]]

end FP

end IntegerFactorization
