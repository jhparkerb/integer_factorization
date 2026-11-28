import IntegerFactorization.Sec6.FactorProgramProcs
import IntegerFactorization.Sec6.Phase
import IntegerFactorization.Sec4.Sampler
import IntegerFactorization.Sec5.Algorithms
import IntegerFactorization.Sec6.Leaf.PerfPow

/-!
# Specifications of the leaf subroutines of the factoring program (items D4.5, D6.1)

`FP.FactorLib` (Sec6/FactorProgramBase.lean) lists the leaf subroutines of `factorProgram`.
This file states the specification of the fourteen leaves that have no lemma in §2–§5. Each
statement gives a `Prog` with

* halting from every start frame of its calling convention, on every coin sequence;
* its output on the inputs passed by the procedures of Sec6/FactorProgramProcs.lean, as the
  value of the abstract object of Sec6/Descent.lean or Sec6/Phase.lean;
* its cost in the model of Model/Prog.lean, where `|x|` below is `Frame.listSize` of the input.

`FP.stdLib` (Sec6/FactorProgram.lean) takes each leaf to be `Classical.choose` of its statement.
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-- `p` started from `fr` halts on every coin sequence with output `out`, within time `T` and
space `S` (the form of `prop_2_3_1_cost`). -/
def Model.Prog.DetFr (p : Prog) (fr : Frame) (out : List ℤ) (T S : ℝ) : Prop :=
  ∀ ω, ∃ r, p.runFr fr ω = some r ∧ r.out = out ∧ (r.time : ℝ) ≤ T ∧
    (r.space : ℝ) ≤ S

/-! ### Data words -/

/-- Encode a side as `0`/`1`. -/
def encodeSide : Side → ℤ
  | .one => 0
  | .two => 1

/-- Encode one visited algebraic node `(side, a, σ)` as four integers. -/
def encodeNodeRec (r : NodeRec) : List ℤ := [encodeSide r.side, r.a.1, r.a.2, r.σ]

/-- Encode the relations of a successful descent: root pair, `n_rat`, then the nodes. -/
def encodeDescRel (r : DescRel) : List ℤ :=
  r.a0.1 :: r.a0.2 :: r.nrat :: r.nodes.flatMap encodeNodeRec

/-- The descent output word: `[0]` (FAIL), `[1, g]` (SPLIT), or `2 :: relations` (success). -/
def encodeDOut : DOut DescRel → List ℤ
  | .fail => [0]
  | .split g => [1, (g : ℤ)]
  | .ok r => 2 :: encodeDescRel r

/-- `a` on side 1, `b` on side 2. -/
def sidePick {α : Type} (a b : α) : Side → α
  | .one => a
  | .two => b

namespace FP

/-- The factorization word `[p₁, e₁, …, p_k, e_k]`, `p₁ < ⋯ < p_k`, of `n` (`[]` for
the output of `FactorPos`. -/
noncomputable def facWord (n : ℕ) : List ℤ :=
  (n.primeFactors.sort (· ≤ ·)).flatMap fun p : ℕ => [(p : ℤ), (n.factorization p : ℤ)]

/-- The history word: `a*, b*, y*₁, y*₂` per ancestor. -/
def histWord (H : List HEntry) : List ℤ := H.flatMap fun e => [e.1.1, e.1.2, e.2.1, e.2.2]

/-- Input of the `aalg` leaf without the factorizations:
`mode :: [N, g₀, g₁, q, r_q, a, b, r] ++ H`. -/
def aalgIn (mode : ℤ) (N g₀ g₁ q rq : ℕ) (w : ℤ × ℤ) (H : List HEntry) : List ℤ :=
  mode :: [(N : ℤ), (g₀ : ℤ), (g₁ : ℤ), (q : ℤ), (rq : ℤ), w.1, w.2, (H.length : ℤ)] ++
    histWord H

/-- The factorization words of `Δ′_t(a)`, `t < r`, each preceded by its length. -/
noncomputable def facsWord (D : AncestorData) (w : ℤ × ℤ) : List ℤ :=
  (List.ofFn fun t : Fin D.r =>
    ((facWord (D.Δ' t w)).length : ℤ) :: facWord (D.Δ' t w)).flatten

/-- The relation word of an accepted trial: `|A| :: A ++ |B| :: B ++ trees`, with
`q₀ :: len :: (descent output without its tag)` for each tree. -/
def relWord (r : Phase.PRel) : List ℤ :=
  (r.A.card : ℤ) :: (r.A.sort (· ≤ ·)).map (fun q : ℕ => (q : ℤ)) ++
    (r.B.card : ℤ) :: (r.B.sort (· ≤ ·)).map (fun q : ℕ => (q : ℤ)) ++
    r.trees.flatMap fun x =>
      (x.1 : ℤ) :: ((encodeDescRel x.2).length : ℤ) :: encodeDescRel x.2

/-- Relation words, each preceded by its length. -/
def selWord (rs : List Phase.PRel) : List ℤ :=
  rs.flatMap fun r => ((relWord r).length : ℤ) :: relWord r

/-- The setup word of Steps 1–2: `C.input ++ c̃⁽¹⁾ ++ c̃⁽²⁾ ++ ch₁ ++ ch₂`. -/
noncomputable def setupWord {P : Params} (σ : Phase.Setup P) : List ℤ :=
  σ.C.input ++ σ.C.encVec σ.c₁ ++ σ.C.encVec σ.c₂ ++
    (List.ofFn σ.ch₁).flatMap (fun p => [(p.1 : ℤ), (p.2 : ℤ)]) ++
    (List.ofFn σ.ch₂).flatMap (fun p => [(p.1 : ℤ), (p.2 : ℤ)])

/-- The coefficient word `[b₀, …, b_{d−1}]` of `β`. -/
noncomputable def coeffWord (d : ℕ) (β : ℤ[X]) : List ℤ := (List.range d).map β.coeff

end FP

/-! ### The parity vector with an explicit column order -/

namespace Phase

variable {P : Params} (σ : Setup P)

open Classical in
/-- The factor base `F_ι(B)` in the order the program enumerates it: `p` increasing, then `s`
increasing. `Phase.factorBase` is the same set as a list in an unspecified order
(`Finset.toList`), which no program can be shown to reproduce. -/
noncomputable def factorBaseL (ι : Side) : List (ℕ × ℕ) :=
  (primesB (P := P)).flatMap fun p : ℕ =>
    ((List.range p).filter fun s : ℕ =>
      ¬ (p : ℤ) ∣ cdS σ ι ∧ (p : ℤ) ∣ (σ.C.ftil (σ.X.vec ι)).eval (s : ℤ)).map
      fun s : ℕ => (p, s)

/-- `factorBaseL` enumerates `factorBase`. -/
theorem factorBaseL_perm (ι : Side) : (factorBaseL σ ι).Perm (factorBase σ ι) := by
  sorry

open Classical in
/-- The parity vector `v_m` as the program writes it: `Phase.parity` with the factor-base
coordinates in the order of `factorBaseL`. -/
noncomputable def parityL (r : PRel) : List (ZMod 2) :=
  [(expC r .one : ZMod 2), (expC r .two : ZMod 2), (expG r : ZMod 2)] ++
  (primesB (P := P)).map (fun p => (expU r p : ZMod 2)) ++
  (factorBaseL σ .one).map (fun ps =>
    (((sideList r .one).map fun x => (lval σ .one ps x.1 : ZMod 2)).sum)) ++
  (factorBaseL σ .two).map (fun ps =>
    (((sideList r .two).map fun x => (lval σ .two ps x.1 : ZMod 2)).sum)) ++
  (List.ofFn fun j => if charProd σ r .one (σ.ch₁ j) = -1 then (1 : ZMod 2) else 0) ++
  (List.ofFn fun j => if charProd σ r .two (σ.ch₂ j) = -1 then (1 : ZMod 2) else 0)

/-- Every row has `D_row` entries. -/
theorem parityL_length (r : PRel) : (parityL σ r).length = Drow σ := by
  sorry

end Phase

/-! ### Parameters (Definition 2.7) -/

/-- **Leaf `params`** (convention (A)). `[N] ↦ FP.paramWord (pp.toParams N)` for `N > N_alg`, in
`(log₂ N)^{O(1)}` time and space (Lemma 2.8(0)). -/
theorem params_spec (pp : ParamProgs) : ∃ prog : Prog,
    (∀ x ω, prog.HaltsFr ⟨x, []⟩ ω) ∧
    ∀ K, pp.Good K → ∃ K' : ℝ, ∀ N : ℕ, Nalg < N →
      prog.DetFr ⟨[(N : ℤ)], []⟩ (FP.paramWord (pp.toParams N))
        ((logb 2 N) ^ K') ((logb 2 N) ^ K') := by
  sorry

/-- **Leaf `ttry`** (convention (A)). `[N, q, κ] ↦ [T_try(q)]` (`Params.Ttry`) with exponent
`2.75` for `κ = 0` (root) and `2` for `κ = 1` (algebraic node), for `B < q ≤ Q₀` (the range on
which `E_q` is specified), in `(log₂ N)^{O(1)}` time and space. `Params.Ttry` is the windowed
value `P.Tfun` (any value in `[TtryLo, 2·TtryLo]`, `Spec.Ttry_win`), computed by `pp.Tf`
(`ParamProgs.Good`); the exact ceiling `TtryLo` is not computed. -/
theorem ttry_spec (pp : ParamProgs) : ∃ prog : Prog,
    (∀ x ω, prog.HaltsFr ⟨x, []⟩ ω) ∧
    ∀ K, pp.Good K → ∃ K' : ℝ, ∀ N : ℕ, Nalg < N →
      let P := pp.toParams N
      ∀ q : ℕ, P.B < q → q ≤ P.Q0 →
        prog.DetFr ⟨[(N : ℤ), (q : ℤ), 0], []⟩ [(P.Ttry q 2.75 : ℤ)]
          ((logb 2 N) ^ K') ((logb 2 N) ^ K') ∧
        prog.DetFr ⟨[(N : ℤ), (q : ℤ), 1], []⟩ [(P.Ttry q 2 : ℤ)]
          ((logb 2 N) ^ K') ((logb 2 N) ^ K') := by
  sorry

/-- **Leaf `tuned`** (convention (A)). `[N, x, y, k] ↦ [u₀, y*] = Params.tuned (x / y) k`
(Definition 2.7(3)) for integers `x ≥ 1`, `1 ≤ y ≤ N` (the callers pass `y = 1` or a special
prime `q ≤ Q₀`; with `y ≤ N` the reduced fraction is in the domain of `ln̂` whenever
`2 ≤ x / y ≤ N`), in time and space polynomial in the input length. -/
theorem tuned_spec (pp : ParamProgs) : ∃ prog : Prog,
    (∀ x ω, prog.HaltsFr ⟨x, []⟩ ω) ∧
    ∀ K, pp.Good K → ∃ K' : ℝ, ∀ N : ℕ, Nalg < N →
      let P := pp.toParams N
      ∀ x y k : ℕ, 1 ≤ x → 1 ≤ y → y ≤ N →
        let inp : List ℤ := [(N : ℤ), (x : ℤ), (y : ℤ), (k : ℤ)]
        let t := P.tuned ((x : ℚ) / (y : ℚ)) k
        prog.DetFr ⟨inp, []⟩ [(t.1 : ℤ), (t.2 : ℤ)]
          ((Frame.listSize inp : ℝ) ^ K') ((Frame.listSize inp : ℝ) ^ K') := by
  sorry

/-! ### §2.1 primitives -/

/-- **Leaf `perfPow`** (convention (A); §2.1, perfect-power extraction). `[n] ↦ [m, k]` with
`n = m^k` and `m` not a perfect power, in `O((log₂ n)⁴)` time and `O(log₂ n)` space. -/
theorem perfPow_spec : ∃ (prog : Prog) (K : ℝ),
    (∀ x ω, prog.HaltsFr ⟨x, []⟩ ω) ∧
    ∀ n : ℕ, 2 ≤ n → ∃ m k : ℕ, m ^ k = n ∧ (∀ a b : ℕ, 2 ≤ b → a ^ b ≠ m) ∧
      prog.DetFr ⟨[(n : ℤ)], []⟩ [(m : ℤ), (k : ℤ)]
        (K * (logb 2 n) ^ 4 + K) (K * logb 2 n + K) := by
  obtain ⟨K, hK⟩ := Leaf.PerfPow.perfPow_main
  refine ⟨Leaf.PerfPow.prog, K, Leaf.PerfPow.prog_halts, fun n hn => ?_⟩
  obtain ⟨m, k, h1, h2, h3⟩ := hK n hn
  exact ⟨m, k, h1, h2, h3⟩

/-- **Leaf `irrF3`** (convention (A), sampler; §2.1, Definition 6.1 Step 1). `[N] ↦` the
coefficients `[h̄₀, …, h̄_{d−1}]` of a monic irreducible `h₀ ∈ 𝔽₃[X]` of degree `d`, uniform
on `Phase.irrF3 d` given no timeout; `[]` on timeout (the paper caps at `⌈20 d (L̂₁+1)²⌉`
each accepted with probability `≥ 1/(2d)`), which has probability `≤ e^{−5(ln N)²}`.
`(log₂ N)^{O(1)}` expected time and worst-case space. -/
theorem irrF3_spec (pp : ParamProgs) : ∃ prog : Prog,
    (∀ x ω, prog.HaltsFr ⟨x, []⟩ ω) ∧
    ∀ K, pp.Good K → ∃ (K' : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      let P := pp.toParams N
      let fr : Frame := ⟨[(N : ℤ)], []⟩
      let enc : (Fin P.d → Fin 3) → List ℤ := fun h => List.ofFn fun i => ((h i : ℕ) : ℤ)
      (∀ ω r, prog.runFr fr ω = some r →
        r.out = [] ∨ ∃ h ∈ Phase.irrF3 P.d, r.out = enc h) ∧
      (∀ h ∈ Phase.irrF3 P.d,
        prog.probFr fr {enc h} * (Phase.irrF3 P.d).card = prog.probFr fr {o | o ≠ []}) ∧
      (prog.probFr fr {[]}).toReal ≤ exp (-5 * log N ^ 2) ∧
      prog.expTimeFr fr ≤ ENNReal.ofReal ((logb 2 N) ^ K') ∧
      (prog.worstSpaceFr fr : ℝ≥0∞) ≤ ENNReal.ofReal ((logb 2 N) ^ K') := by
  sorry

/-! ### Definition 6.1, Step 1 -/

/-- **Leaf `gbox`** (convention (A), sampler; Lemma 4.3, Definition 6.1 Step 1).
uniform on `G_box` given no timeout (rejection from `[G, 2G]²`, acceptance probability `> 1/4`;
the paper caps at `⌈10³(L̂₁+1)²⌉` proposals); `[]` on timeout, which has probability
`≤ e^{−5(ln N)²}`. `(log₂ N)^{O(1)}` expected time and worst-case space. -/
theorem gbox_spec (pp : ParamProgs) : ∃ prog : Prog,
    (∀ x ω, prog.HaltsFr ⟨x, []⟩ ω) ∧
    ∀ K, pp.Good K → ∃ (K' : ℝ) (N₀ : ℕ), ∀ N : ℕ, N₀ ≤ N →
      let P := pp.toParams N
      let fr : Frame := ⟨[(N : ℤ)], []⟩
      (∀ ω r, prog.runFr fr ω = some r →
        r.out = [] ∨ ∃ g ∈ P.Gbox, r.out = [(g.1 : ℤ), (g.2 : ℤ)]) ∧
      (∀ g ∈ P.Gbox,
        prog.probFr fr {[(g.1 : ℤ), (g.2 : ℤ)]} * P.Gbox.card =
          prog.probFr fr {o | o ≠ []}) ∧
      (prog.probFr fr {[]}).toReal ≤ exp (-5 * log N ^ 2) ∧
      prog.expTimeFr fr ≤ ENNReal.ofReal ((logb 2 N) ^ K') ∧
      (prog.worstSpaceFr fr : ℝ≥0∞) ≤ ENNReal.ofReal ((logb 2 N) ^ K') := by
  sorry

/-- **Leaf `gates`** (convention (B); Definition 6.1 Step 1).
`C.input ++ c̃⁽¹⁾ ++ c̃⁽²⁾ ↦` the four gcds `gcd(c_{ι,d}, N)`,
space polynomial in the input length. -/
theorem gates_spec (pp : ParamProgs) : ∃ prog : Prog,
    (∀ x ω, prog.HaltsFr ⟨[], [x]⟩ ω) ∧
    ∀ K, pp.Good K → ∃ K' : ℝ, ∀ C : PolyCtx, Nalg < C.N → C.P = pp.toParams C.N →
      ∀ c₁ c₂ : C.Vec,
        let x := C.input ++ C.encVec c₁ ++ C.encVec c₂
        prog.DetFr ⟨[], [x]⟩ ((Phase.gates C c₁ c₂).map fun g : ℕ => (g : ℤ))
          ((Frame.listSize x : ℝ) ^ K') ((Frame.listSize x : ℝ) ^ K') := by
  sorry

/-! ### Definition 4.5 -/

/-- **Leaf `formEval`** (convention (B)). `C.input ++ c̃ ++ [a, b] ↦ [f_{c̃}(a, b)]`
(`PolyCtx.f`), in time and space polynomial in the input length. -/
theorem formEval_spec (pp : ParamProgs) : ∃ prog : Prog,
    (∀ x ω, prog.HaltsFr ⟨[], [x]⟩ ω) ∧
    ∀ K, pp.Good K → ∃ K' : ℝ, ∀ C : PolyCtx, Nalg < C.N → C.P = pp.toParams C.N →
      ∀ (c : C.Vec) (a b : ℤ),
        let x := C.input ++ C.encVec c ++ [a, b]
        prog.DetFr ⟨[], [x]⟩ [C.f c a b]
          ((Frame.listSize x : ℝ) ^ K') ((Frame.listSize x : ℝ) ^ K') := by
  sorry

open Classical in
/-- **Leaf `aalg`** (convention (B); Definition 4.5(2), first bullet, and Lemma 3.6(4)), for a
drawn `a = (a, b) ∈ Λ_{q,r_q} ∩ B_q`, `B < q ≤ Q₀`, and the history `H`
(`D = DescCtx.ancData q r_q H`).
* Mode `0`, input `FP.aalgIn 0 …`: `[1]` iff `1 ≤ Δ_t(a) ≤ ⌊½√N⌋` and
  `a*_t E_q ≤ M_wed Δ_t(a)` for every `t` (the checks before `FactorPos(Δ′_t)`), else `[0]`.
* Mode `1`, input `FP.aalgIn 1 … ++ FP.facsWord D a` (the factorizations of the `Δ′_t(a)`):
  `[1]` iff `1 ≤ Δ_t(a) ≤ ⌊½√N⌋` for every `t` and `a ∈ A_alg(g₀, g₁; D)` (`Params.Aalg`),
  `[0]`.
Time and space polynomial in the input length. -/
theorem aalg_spec (pp : ParamProgs) : ∃ prog : Prog,
    (∀ x ω, prog.HaltsFr ⟨[], [x]⟩ ω) ∧
    ∀ K, pp.Good K → ∃ K' : ℝ, ∀ N : ℕ, Nalg < N →
      let P := pp.toParams N
      ∀ (g₀ g₁ q rq : ℕ) (w : ℤ × ℤ) (H : List HEntry), P.B < q → q ≤ P.Q0 →
        w ∈ P.latBox q rq →
        let D := DescCtx.ancData q rq H
        let x₀ := FP.aalgIn 0 N g₀ g₁ q rq w H
        let x₁ := FP.aalgIn 1 N g₀ g₁ q rq w H ++ FP.facsWord D w
        prog.DetFr ⟨[], [x₀]⟩
          [if ∀ t : Fin D.r, 1 ≤ D.Δ t w ∧ D.Δ t w ≤ P.sqrtHalf ∧
              (D.astar t).1 * P.Efun q ≤ P.Mwed * D.Δ t w then 1 else 0]
          ((Frame.listSize x₀ : ℝ) ^ K') ((Frame.listSize x₀ : ℝ) ^ K') ∧
        prog.DetFr ⟨[], [x₁]⟩
          [if (∀ t : Fin D.r, 1 ≤ D.Δ t w ∧ D.Δ t w ≤ P.sqrtHalf) ∧
              w ∈ P.Aalg g₀ g₁ D
            then 1 else 0]
          ((Frame.listSize x₁ : ℝ) ^ K') ((Frame.listSize x₁ : ℝ) ^ K') := by
  sorry

/-! ### Definition 6.1, Steps 2–4 -/

/-- **Leaf `dims`** (convention (B); Definition 6.1 Steps 2–3). Setup word
`↦ [D_row, R_tot, M_cap]` (`Phase.Drow`, `Phase.Rtot`, `Phase.Mcap = R_tot · Mcf`, `Mcf` the
windowed `Spec.Mcf_win` value from `pp.scalars`, index 26): the primes `p ≤ B` and the
roots of `f̃_ι mod p` are enumerated and counted, `O(B²)` evaluations (paper, Theorem 1.1
Step 4: `O(d B² (ln N)²)`), in space polynomial in the input length. -/
theorem dims_spec (pp : ParamProgs) : ∃ prog : Prog,
    (∀ x ω, prog.HaltsFr ⟨[], [x]⟩ ω) ∧
    ∀ K, pp.Good K → ∃ K' : ℝ, ∀ N : ℕ, Nalg < N →
      ∀ σ : Phase.Setup (pp.toParams N),
      let x := FP.setupWord σ
      prog.DetFr ⟨[], [x]⟩ [(Phase.Drow σ : ℤ), (Phase.Rtot σ : ℤ), (Phase.Mcap σ : ℤ)]
        ((Frame.listSize x : ℝ) ^ K' * ((pp.toParams N).B : ℝ) ^ 2)
        ((Frame.listSize x : ℝ) ^ K') := by
  sorry

/-- **Leaf `parityRow`** (convention (B); Definition 6.1 Step 3(c)). Setup word `++` relation
word `↦` the parity vector `v_m` (`Phase.parityL`, entries `0/1`). The factor bases are
recomputed for each row (`O(B²)` evaluations) and the row of `D_row ≤ 4 d B` entries is held in
the frame. -/
theorem parityRow_spec (pp : ParamProgs) : ∃ prog : Prog,
    (∀ x ω, prog.HaltsFr ⟨[], [x]⟩ ω) ∧
    ∀ K, pp.Good K → ∃ K' : ℝ, ∀ N : ℕ, Nalg < N →
      ∀ (σ : Phase.Setup (pp.toParams N))
      (r : Phase.PRel),
      let x := FP.setupWord σ ++ FP.relWord r
      prog.DetFr ⟨[], [x]⟩ ((Phase.parityL σ r).map fun z => ((z.val : ℕ) : ℤ))
        ((Frame.listSize x : ℝ) ^ K' * ((pp.toParams N).B : ℝ) ^ 3)
        ((Frame.listSize x : ℝ) ^ K' * ((pp.toParams N).B : ℝ)) := by
  sorry

/-- **Leaf `kernel3`** (convention (B); Definition 6.1 Step 4, deterministic Gaussian
elimination over `𝔽₂`). `[R, D] ++ V` (the `R × D` matrix `V`, row-major, entries `0/1`) `↦`
three linearly independent `x⁽ˢ⁾ ∈ 𝔽₂^R` with `∑_r x⁽ˢ⁾_r V_r = 0`, flattened (`3R` entries),
there are none. The output depends only on the input, but it is *some* such triple: it need not
be the one chosen by `Phase.kernel3`. Cost: `O(R²(R + D))` bit operations on the `R × (D + R)`
augmented matrix held in the frame (paper: `O(R_tot³)` time, `O(R_tot²)` space). -/
theorem kernel3_spec : ∃ (prog : Prog) (K : ℝ),
    (∀ x ω, prog.HaltsFr ⟨[], [x]⟩ ω) ∧
    ∀ (R D : ℕ) (V : Fin R → Fin D → ZMod 2),
      let x : List ℤ := [(R : ℤ), (D : ℤ)] ++
        (List.ofFn fun r => List.ofFn fun i => (((V r i).val : ℕ) : ℤ)).flatten
      let Null : (Fin 3 → Fin R → ZMod 2) → Prop := fun xs =>
        LinearIndependent (ZMod 2) xs ∧ ∀ s, ∑ r, xs s r • V r = 0
      ∃ out : List ℤ,
        prog.DetFr ⟨[], [x]⟩ out (K * ((R : ℝ) + 1) ^ 3 * ((R : ℝ) + D + 1) ^ 2)
          (K * ((R : ℝ) + 1) * ((R : ℝ) + D + 1)) ∧
        ((¬ ∃ xs, Null xs) → out = []) ∧
        ((∃ xs, Null xs) → ∃ xs, Null xs ∧
          out = (List.ofFn fun s => List.ofFn fun r => (((xs s r).val : ℕ) : ℤ)).flatten) := by
  sorry

/-- **Leaf `sideList`** (convention (B); Definition 6.1 Step 3(c)). Setup word `++ [ι] ++`
selected relation words (each preceded by its length) `↦` the pairs `[a₁, b₁, a₂, b₂, …]` of
side-`ι` lists of the selected relations (`Phase.sideList`, signs dropped). One pass over the
input, which is held in the frame. -/
theorem sideList_spec (pp : ParamProgs) : ∃ prog : Prog,
    (∀ x ω, prog.HaltsFr ⟨[], [x]⟩ ω) ∧
    ∀ K, pp.Good K → ∃ K' : ℝ, ∀ N : ℕ, Nalg < N →
      ∀ (σ : Phase.Setup (pp.toParams N))
      (ι : Side) (rs : List Phase.PRel),
      let x := FP.setupWord σ ++ [encodeSide ι] ++ FP.selWord rs
      prog.DetFr ⟨[], [x]⟩
        ((rs.flatMap fun r => Phase.sideList r ι).flatMap fun e => [e.1.1, e.1.2])
        ((logb 2 N) ^ K' * (Frame.listSize x : ℝ) ^ 2)
        ((logb 2 N) ^ K' * (Frame.listSize x : ℝ)) := by
  sorry

/-- **Leaf `yval`** (convention (B); Definition 6.1 Step 4). Setup word `++` selected relation
words (each preceded by its length) `++ [d + 1] ++ (1 :: β₁) ++ (1 :: β₂)` (the two output
Lemma 5.2) `↦ [Y]`, the representative in `[0, N)` of `Phase.Yval`. The exponents `U_p`
(`p ≤ B`) are recomputed from the relation words (`O(B |x|)` divisibility tests), the input is
held in the frame (paper: `L_N(1/3, 19)`, with the exponents recorded in Step 3). -/
theorem yval_spec (pp : ParamProgs) : ∃ prog : Prog,
    (∀ x ω, prog.HaltsFr ⟨[], [x]⟩ ω) ∧
    ∀ K, pp.Good K → ∃ K' : ℝ, ∀ N : ℕ, Nalg < N →
      ∀ (σ : Phase.Setup (pp.toParams N))
      (rs : List Phase.PRel) (β₁ β₂ : ℤ[X]), β₁.natDegree < σ.C.d → β₂.natDegree < σ.C.d →
      let x := FP.setupWord σ ++ FP.selWord rs ++ [(σ.C.d : ℤ) + 1] ++
        (1 :: FP.coeffWord σ.C.d β₁) ++ (1 :: FP.coeffWord σ.C.d β₂)
      prog.DetFr ⟨[], [x]⟩ [(((Phase.Yval σ rs (sidePick β₁ β₂)).val : ℕ) : ℤ)]
        ((logb 2 N) ^ K' * ((pp.toParams N).B : ℝ) * (Frame.listSize x : ℝ) ^ 2)
        ((logb 2 N) ^ K' * (Frame.listSize x : ℝ)) := by
  sorry

/-! ### The `palg` leaf as a program of `pp` alone

`lemma_4_2_2_sampler` takes the goodness proof `hpp : pp.Good K` as a hypothesis before producing
the sampler program, but `FP.stdLib pp` has only `pp`. This wrapper exposes the Lemma 4.2(2)
sampler program as a function of `pp` alone (the program exists unconditionally; its correctness is
stated under `pp.Good K`, as for `params_spec`), so `stdLib` can choose it like the other leaves.
The other three convention-(C)/scalar leaves (`ich`, `wt`, `sqrt`) are chosen directly from
`lemma_5_1_3_sampler`, `lemma_3_5_1_eval`, `lemma_5_2_prog`, whose program existence needs no `pp`.
-/
theorem palg_spec (pp : ParamProgs) : ∃ samp : Prog,
    ∀ K, pp.Good K → ∃ (K' : ℝ) (N₀ : ℕ), ∀ C : PolyCtx, C.P = pp.toParams C.N → N₀ ≤ C.N →
      C.Hyp →
      let fr : Frame := ⟨[], [C.input]⟩
      (∀ ω, samp.HaltsFr fr ω) ∧
      (∀ ω r, samp.runFr fr ω = some r → r.out = [] ∨ ∃ c ∈ C.LNBt, r.out = C.encVec c) ∧
      samp.expTimeFr fr ≤ ENNReal.ofReal ((logb 2 C.N) ^ K') ∧
      (samp.worstSpaceFr fr : ℝ≥0∞) ≤ ENNReal.ofReal ((logb 2 C.N) ^ K') ∧
      (samp.probFr fr {[]}).toReal ≤ exp (-5 * log C.N ^ 2) ∧
      ∀ S ⊆ C.LNBt,
        |(samp.probFr fr (C.encVec '' S)).toReal - C.P0 C.LNBt S| ≤
          L23 C.N (-1 / 2) + exp (-5 * log C.N ^ 2) := by
  sorry

end IntegerFactorization
