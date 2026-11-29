import IntegerFactorization.Sec6.Lemma46
import IntegerFactorization.Sec6.PhaseCore
import IntegerFactorization.Sec5.Certification

/-!
# Definition 6.1 — one outer phase of `SingleSplit`, abstract version (PDF pp. 44–46),
item D6.1

Steps 1–4 of the outer phase written as an instance of `Phase.OuterPhase` (`Sec6/PhaseCore.lean`):

* **Steps 1–2** (`setupLaw`): `(g₀, g₁) ∼ Unif(G_box)`, `h₀` uniform among the monic irreducible
  polynomials of degree `d` over `𝔽₃`, `c̃⁽¹⁾, c̃⁽²⁾ ∼ P_alg` (any law `palg`, see below), the gcd
  gates, and `2 L_ch` characters `(ℓ, s) ∼ Unif(I_ch(ι))`. The factor bases are deterministic and
  are recomputed in Step 4.
* **Step 3(b–c)** (`trialLaw`): Lagrange–Gauss on `L_w`, the factorization check of `x₁, y₁`, and
  the `2r₀` descent trees (`DescCtx.descentTree`, Definition 4.5). Step 3(a) (draws, the unit test,
  the sealed `z_m`) and the stopping rule are the generic collector of `PhaseCore`.
* **Step 4** (`finish`): sign assembly, the exponents of (6.1), parity vectors, three independent
  null-space vectors, the 3-adic square roots (as the existence of `β ∈ ℤ[X]` with
  `β² ≡ Γ̃ (mod f̃)`), and `Y`. Step 5 is the generic `gcd(∏_T z − Y, N)` of `PhaseCore`.

Modelling choices (deviations from the paper's text):
* exact uniform draws, no timeouts (the capped draws are the refinement step's `o(1)`);
* `P_alg` is a parameter `palg` (the output law of the Lemma 4.2(2) sampler);
* `Factor` (zero-error) and the Lemma 5.2 algorithm are replaced by their outputs: the true
  factorization, and a chosen `β` (any square root; the paper's `β̂` is one of `±β`);
* "deterministic Gaussian elimination" is a fixed choice of three linearly independent
  null-space vectors;
* the step is stated field-free: `I_ch`, the lengths `l_{p,A}` (Lemma 5.1(1)) and the characters
  (`jacobiSym`, Lemma 5.1(3)) are read from `f̃` and the pairs `(a, b)`, as the algorithm does.
-/

namespace IntegerFactorization

open Real Polynomial Finset

namespace Phase

/-! ### Parameters of Definition 6.1 -/

/-- Monic irreducible `h₀ ∈ 𝔽₃[X]` of degree `d`, as coefficient vectors `(h̄₀, …, h̄_{d−1})`. -/
noncomputable def irrF3 (d : ℕ) : Finset (Fin d → Fin 3) := by
  classical exact univ.filter fun h =>
    Irreducible (X ^ d + ∑ i : Fin d, Polynomial.C ((h i : ℕ) : ZMod 3) * X ^ (i : ℕ))

/-- `h̄ : ℕ → ℕ` from a coefficient vector. -/
def hbarOf {d : ℕ} (h : Fin d → Fin 3) (i : ℕ) : ℕ := if hi : i < d then h ⟨i, hi⟩ else 0

/-- `I_ch(ι)` read from `f̃`: primes `x_ch/2 < ℓ ≤ x_ch`, `ℓ ∤ 2NΔ̃`, roots `s < ℓ` of `f̃ mod ℓ`
(equal to `FormField.Ich` when `minpoly θ = f̃`). -/
noncomputable def IchV (C : PolyCtx) (c : C.Vec) : Finset (ℕ × ℕ) := by
  classical exact (Finset.Ioc (C.P.xch / 2) C.P.xch ×ˢ Finset.range C.P.xch).filter fun ls =>
    ls.2 < ls.1 ∧ ls.1.Prime ∧ ¬ (ls.1 : ℤ) ∣ 2 * C.N * (C.ftil c).discr ∧
      (ls.1 : ℤ) ∣ (C.ftil c).eval (ls.2 : ℤ)

/-- The setup produced by Steps 1–2. -/
structure Setup (P : Params) where
  C : PolyCtx
  hP : C.P = P
  c₁ : C.Vec
  c₂ : C.Vec
  ch₁ : Fin (Lch P) → ℕ × ℕ
  ch₂ : Fin (Lch P) → ℕ × ℕ

/-- The descent context of a setup. -/
def Setup.X {P : Params} (σ : Setup P) : DescCtx := ⟨σ.C, σ.c₁, σ.c₂⟩

/-- The gcd gates of Step 1, in the order `g*₁, g*′₁, g*₂, g*′₂`: the first value `≠ 1` decides
(a proper value is returned, `N` restarts the phase). -/
def gate (N : ℕ) : List ℕ → Option (SetupOut Unit)
  | [] => none
  | g :: gs => if g = 1 then gate N gs else if g < N then some (.early g) else some .restart

/-- The four gcds of Step 1. -/
noncomputable def gates (C : PolyCtx) (c₁ c₂ : C.Vec) : List ℕ :=
  [c₁, c₂].flatMap fun c =>
    [Int.gcd (C.cd c) C.N,
     Int.gcd (C.g₁ ^ (C.d - 1) * (derivative (C.ftil c)).eval (C.cd c * C.mN)) C.N]

open Classical in
/-- **Steps 1–2** of an outer phase, for a sampler law `palg`. -/
noncomputable def setupLaw (P : Params) (palg : (C : PolyCtx) → Dist C.Vec) :
    Dist (SetupOut (Setup P)) :=
  if ¬ P.Gbox.Nonempty then Dist.pure .restart else
  Dist.bind (Dist.uniform P.Gbox) fun g =>
  if ¬ (irrF3 P.d).Nonempty then Dist.pure .restart else
  Dist.bind (Dist.uniform (irrF3 P.d)) fun h =>
    let C : PolyCtx := ⟨P, g.1, g.2, hbarOf h⟩
    Dist.bind (palg C) fun c₁ => Dist.bind (palg C) fun c₂ =>
      match gate P.N (gates C c₁ c₂) with
      | some (.early d) => Dist.pure (.early d)
      | some _ => Dist.pure .restart
      | none =>
        if ¬ (IchV C c₁).Nonempty ∨ ¬ (IchV C c₂).Nonempty then Dist.pure .restart else
        Dist.bind (Dist.uniform (Fintype.piFinset fun _ : Fin (Lch P) => IchV C c₁)) fun ch₁ =>
        Dist.bind (Dist.uniform (Fintype.piFinset fun _ : Fin (Lch P) => IchV C c₂)) fun ch₂ =>
          Dist.pure (.ok ⟨C, rfl, c₁, c₂, ch₁, ch₂⟩)

/-! ### Step 3(b–c): one trial -/

/-- Data of an accepted trial: the root sets `A_m, B_m` and the descent outputs `(q₀, tree)`. -/
structure PRel where
  A : Finset ℕ
  B : Finset ℕ
  trees : List (ℕ × DescRel)
  deriving DecidableEq

open Classical in
/-- **Step 3(b–c)** on a unit `w`: blind smoothing and the `2r₀` descent trees. -/
noncomputable def trialLaw {P : Params} (σ : Setup P) (w : ZMod P.N) : Dist (TrialOut PRel) :=
  let N := P.N
  let v := lgOut N (w.val : ℤ)
  let g := Int.gcd v.1 N
  let g' := Int.gcd v.2 N
  if 1 < g ∧ g < N then Dist.pure (.split g) else
  if 1 < g' ∧ g' < N then Dist.pure (.split g') else
  if ¬ (2 ≤ v.1 ∧ v.1 ≤ P.sqrtHalf ∧ 2 ≤ v.2 ∧ v.2 ≤ P.sqrtHalf ∧ g = 1 ∧ g' = 1) then
    Dist.pure .reject else
  let A := v.1.toNat.primeFactors
  let B := v.2.toNat.primeFactors
  if ¬ (Squarefree v.1.toNat ∧ Squarefree v.2.toNat ∧ A.card = P.r0 ∧ B.card = P.r0 ∧
      A ⊆ P.rootPrimes σ.C.g₀ σ.C.g₁ ∧ B ⊆ P.rootPrimes σ.C.g₀ σ.C.g₁ ∧ Disjoint A B ∧
      ∀ q ∈ A ∪ B, ¬ (q : ℤ) ∣ σ.C.cd σ.c₁ * σ.C.cd σ.c₂) then Dist.pure .reject else
  Dist.map (fun r => match r with
      | .fail => .reject
      | .split d => if Proper N d then .split d else .reject
      | .ok l => .accept ⟨A, B, l⟩)
    (DOut.seqList (A.sort (· ≤ ·) ++ B.sort (· ≤ ·)) fun q =>
      DOut.bindD (σ.X.descentTree q) fun t => Dist.pure (.ok [(q, t)]))

/-! ### Step 4 -/

section Step4

variable {P : Params} (σ : Setup P)

/-- `c_{ι,d}` of the setup. -/
def cdS (ι : Side) : ℤ := σ.X.cds ι

/-- The signed list `((a, b), σ)` of side `ι` of an accepted relation (Step 3(c)). Root `q₀ ∈ A_m`
has sign `+1`, `q₀ ∈ B_m` sign `−1`; a node `(ι₀, a, σ_par)` of a tree with root sign `σ₀`
appends `(a, −σ₀σ_par)` to side `ι₀` and `(a, +σ₀σ_par)` to the other side. -/
def sideList (r : PRel) (ι : Side) : List ((ℤ × ℤ) × ℤ) :=
  r.trees.flatMap fun x =>
    let σ₀ : ℤ := if x.1 ∈ r.A then 1 else -1
    (if ι = .one then [(x.2.a0, σ₀)] else []) ++
      x.2.nodes.map fun nd => (nd.a, if nd.side = ι then -(σ₀ * nd.σ) else σ₀ * nd.σ)

/-- Exponent `e_{m,ι}` of `c_{ι,d}` in (6.1). -/
def expC (r : PRel) (ι : Side) : ℤ :=
  (r.trees.map fun x =>
    let σ₀ : ℤ := if x.1 ∈ r.A then 1 else -1
    (if ι = .one then -σ₀ else 0) +
      (x.2.nodes.map fun nd => if nd.side = ι then σ₀ * nd.σ else -(σ₀ * nd.σ)).sum).sum

/-- Exponent `e_{m,g}` of `g₁` in (6.1). -/
def expG (r : PRel) : ℤ := (r.trees.map fun x => if x.1 ∈ r.A then (1 : ℤ) else -1).sum

/-- Exponent `u_{m,p}` in (6.1). -/
def expU (r : PRel) (p : ℕ) : ℤ :=
  (r.trees.map fun x =>
    -(if x.1 ∈ r.A then (1 : ℤ) else -1) * (x.2.nrat.natAbs.factorization p : ℤ)).sum

open Classical in
/-- The primes `p ≤ B`, increasing. -/
noncomputable def primesB : List ℕ :=
  ((Finset.range (P.B + 1)).filter Nat.Prime).sort (· ≤ ·)

open Classical in
/-- The degree-1 factor base `F_ι(B)`: `(p, s)`, `p ≤ B` prime, `p ∤ c_{ι,d}`,
`f̃_ι(s) ≡ 0 (mod p)`. -/
noncomputable def factorBase (ι : Side) : List (ℕ × ℕ) :=
  (((Finset.range (P.B + 1)) ×ˢ Finset.range (P.B + 1)).filter fun ps =>
    ps.1.Prime ∧ ¬ (ps.1 : ℤ) ∣ cdS σ ι ∧ ps.2 < ps.1 ∧
      (ps.1 : ℤ) ∣ (σ.C.ftil (σ.X.vec ι)).eval (ps.2 : ℤ)).toList

open Classical in
/-- `l_{p,A_ι}(γ_ι(a, b))` read via Lemma 5.1(1): `v_p(f_ι(a, b))` at the prime `(p, θ − s)` with
`s ≡ c_d a b⁻¹`, `0` at the others. -/
noncomputable def lval (ι : Side) (ps : ℕ × ℕ) (w : ℤ × ℤ) : ℕ :=
  let n := σ.X.fs ι w
  if (ps.1 : ℤ) ∣ n ∧ ((ps.2 : ZMod ps.1) = (cdS σ ι * w.1 : ZMod ps.1) * (w.2 : ZMod ps.1)⁻¹)
  then n.natAbs.factorization ps.1 else 0

/-- The characters of side `ι`. -/
def chars (ι : Side) : Fin (Lch P) → ℕ × ℕ :=
  match ι with
  | .one => σ.ch₁
  | .two => σ.ch₂

/-- `χ_{ℓ,s}(Γ_{m,ι}) = ∏_ν ((c_d a_ν − b_ν s)/ℓ)` (Lemma 5.1(3); signs do not matter). -/
def charProd (r : PRel) (ι : Side) (ls : ℕ × ℕ) : ℤ :=
  ((sideList r ι).map fun x => jacobiSym (cdS σ ι * x.1.1 - x.1.2 * ls.2) ls.1).prod

open Classical in
/-- The parity vector `v_m ∈ 𝔽₂^{D_row}` of an accepted relation (Step 3(c)), as a list. -/
noncomputable def parity (r : PRel) : List (ZMod 2) :=
  [(expC r .one : ZMod 2), (expC r .two : ZMod 2), (expG r : ZMod 2)] ++
  (primesB (P := P)).map (fun p => (expU r p : ZMod 2)) ++
  (factorBase σ .one).map (fun ps =>
    (((sideList r .one).map fun x => (lval σ .one ps x.1 : ZMod 2)).sum)) ++
  (factorBase σ .two).map (fun ps =>
    (((sideList r .two).map fun x => (lval σ .two ps x.1 : ZMod 2)).sum)) ++
  (List.ofFn fun j => if charProd σ r .one (σ.ch₁ j) = -1 then (1 : ZMod 2) else 0) ++
  (List.ofFn fun j => if charProd σ r .two (σ.ch₂ j) = -1 then (1 : ZMod 2) else 0)

/-- `D_row = 3 + π(B) + |F₁(B)| + |F₂(B)| + 2 L_ch`. -/
noncomputable def Drow : ℕ :=
  3 + (primesB (P := P)).length + (factorBase σ .one).length + (factorBase σ .two).length +
    2 * Lch P

/-- `R_tot = D_row + 3`. -/
noncomputable def Rtot : ℕ := Drow σ + 3

/-- `M_cap = R_tot · Mcf`, `Mcf ≈ 16 exp(3.1 Λ̂_{1/3})` computed to the window `Spec.Mcf_win`
(owner-approved change 2026-11-27); this is `≥ ⌈8 R_tot exp(3.1 Λ̂_{1/3})⌉` (`Mcap_ge`). -/
noncomputable def Mcap : ℕ := Rtot σ * P.Mcf

/-- The window lower bound: `8 R_tot exp(3.1 Λ̂_{1/3}) ≤ M_cap` (for `Λ̂_{1/3} ≥ 0`). -/
theorem Mcap_ge (hP : P.Spec) (hΛ : 0 ≤ (P.Λ13h : ℝ)) :
    8 * (Rtot σ : ℝ) * exp (3.1 * P.Λ13h) ≤ Mcap σ := by
  obtain ⟨h1, -⟩ := hP.Mcf_win
  have hη := Params.eta_le (P := P)
  have hE : 1 ≤ exp (3.1 * (P.Λ13h : ℝ)) := one_le_exp (by positivity)
  have h16 : exp (log 16 + 3.1 * (P.Λ13h : ℝ)) = 16 * exp (3.1 * P.Λ13h) := by
    rw [exp_add, exp_log (by norm_num)]
  rw [h16] at h1
  have hM : 8 * exp (3.1 * (P.Λ13h : ℝ)) ≤ P.Mcf := by nlinarith only [h1, hη, hE]
  have hR : (0 : ℝ) ≤ Rtot σ := Nat.cast_nonneg _
  unfold Mcap
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hM hR]

open Classical in
/-- Three linearly independent right-null-space vectors of the parity matrix (Gaussian
elimination; any fixed choice). -/
noncomputable def kernel3 {R : ℕ} (V : Fin R → Fin (Drow σ) → ZMod 2) :
    Option (Fin 3 → Fin R → ZMod 2) :=
  if h : ∃ x : Fin 3 → Fin R → ZMod 2, LinearIndependent (ZMod 2) x ∧
      ∀ s, ∑ r, x s r • V r = 0 then some h.choose else none

/-- The nonzero `λ ∈ 𝔽₂³` in lexicographic order. -/
def lambdas : List (Fin 3 → ZMod 2) :=
  [![0, 0, 1], ![0, 1, 0], ![0, 1, 1], ![1, 0, 0], ![1, 0, 1], ![1, 1, 0], ![1, 1, 1]]

/-- `Γ̃_{x,ι} = f̃_ι′(X)² ∏_{m ∈ T} ∏_ν (c_d a − b X)` as a polynomial. -/
noncomputable def Γpoly (ι : Side) (rs : List PRel) : ℤ[X] :=
  (derivative (σ.C.ftil (σ.X.vec ι))) ^ 2 *
    (rs.flatMap fun r => sideList r ι).foldr
      (fun x acc => (Polynomial.C (cdS σ ι * x.1.1) - Polynomial.C x.1.2 * X) * acc) 1

open Classical in
/-- Lemma 5.2: a square root `β ∈ ℤ[X]`, `deg β < d`, of `Γ̃` modulo `f̃`, if one exists. -/
noncomputable def sqrtPoly (ι : Side) (Γ : ℤ[X]) : Option ℤ[X] :=
  if h : ∃ β : ℤ[X], β.natDegree < P.d ∧ σ.C.ftil (σ.X.vec ι) ∣ β ^ 2 - Γ then some h.choose
  else none

/-- `x^e` in `ℤ/N` for `e ∈ ℤ` (inverse for `e < 0`). -/
def zpowN {N : ℕ} (x : ZMod N) (e : ℤ) : ZMod N :=
  if 0 ≤ e then x ^ e.toNat else x⁻¹ ^ (-e).toNat

/-- `Y` of Step 4 for the accepted relations `rs` (the `T_x` part) and square roots `β₁, β₂`. -/
noncomputable def Yval (rs : List PRel) (β : Side → ℤ[X]) : ZMod P.N :=
  let E (f : PRel → ℤ) : ℤ := (rs.map f).sum
  let mN : ℤ := σ.C.mN
  zpowN ((cdS σ .one : ℤ) : ZMod P.N) (E (expC · .one) / 2) *
  zpowN ((cdS σ .two : ℤ) : ZMod P.N) (E (expC · .two) / 2) *
  zpowN ((σ.C.g₁ : ℤ) : ZMod P.N) (E expG / 2) *
  ((primesB (P := P)).map fun (p : ℕ) => zpowN ((p : ℤ) : ZMod P.N) (E (expU · p) / 2)).prod *
  ([Side.one, Side.two].map fun ι =>
    let t : ℤ := cdS σ ι * mN
    (((β ι).eval t : ℤ) : ZMod P.N) *
      (((derivative (σ.C.ftil (σ.X.vec ι))).eval t : ℤ) : ZMod P.N)⁻¹ *
      ((rs.flatMap fun r => sideList r ι).filter (fun x => x.2 = -1) |>.map fun x =>
        ((cdS σ ι * (x.1.1 - x.1.2 * mN) : ℤ) : ZMod P.N)⁻¹).prod).prod

end Step4

/-! ### Lemma 5.2's input (PDF p. 43) -/

/-- `c̃` is the coefficient vector of a `FormField`. -/
def Matches (C : PolyCtx) (c : C.Vec) (F : FormField) : Prop :=
  F.d = C.d ∧ (∀ i : Fin (C.d + 1), F.c i = C.coeff c i) ∧ ∀ i, C.d < i → F.c i = 0

/-- Lemma 5.2's hypothesis on a pair (PDF p. 43): "primitive pairs `(a_ν, b_ν) ∈ [1, N]²`". -/
def PairOK (N : ℕ) (w : ℤ × ℤ) : Prop :=
  1 ≤ w.1 ∧ w.1 ≤ N ∧ 1 ≤ w.2 ∧ w.2 ≤ N ∧ Int.gcd w.1 w.2 = 1

/-- The pairs `(a_{m,ι,ν}, b_{m,ι,ν})` of side `ι` over the relations `rs`, in order (signs
dropped): the input of Lemma 5.2 in Step 4, `Γ̃_{x,ι} = f̃′_ι(θ_ι)² ∏_{m ∈ T_x} ∏_ν γ_ι(a, b)`
(PDF p. 46). -/
def pairs (rs : List PRel) (ι : Side) : List (ℤ × ℤ) :=
  (rs.flatMap fun r => sideList r ι).map Prod.fst

/-- `Γ̃ = f̃′(X)² ∏_ν (c_d a_ν − b_ν X)` as a polynomial, for a list of pairs. -/
noncomputable def Γof {P : Params} (σ : Setup P) (ι : Side) (ab : List (ℤ × ℤ)) : ℤ[X] :=
  (derivative (σ.C.ftil (σ.X.vec ι))) ^ 2 *
    ab.foldr (fun x acc => (Polynomial.C (cdS σ ι * x.1) - Polynomial.C x.2 * X) * acc) 1

theorem Γpoly_eq {P : Params} (σ : Setup P) (ι : Side) (rs : List PRel) :
    Γpoly σ ι rs = Γof σ ι (pairs rs ι) := by
  simp only [Γpoly, Γof, pairs, List.foldr_map]

/-- Lemma 5.2's hypotheses on side `ι` of a setup (PDF p. 43: "Let `f_ι = f_{c̃⁽ι⁾}` satisfy
Lemma 4.2(1), with monic minimal polynomial `f̃_ι(X) ∈ ℤ[X]` of `θ_ι` (odd degree `d ≥ 3`)"), in
the form `lemma_5_2_alg` (Sec6/Lemma52Main.lean) takes them: a form field of `c̃⁽ι⁾`, `M ≥ 1`, the
Lemma 4.2(1) coefficient bound `|c_i| ≤ 2M`, and `f̃_ι` irreducible mod 3. -/
def Setup.SqrtHyp {P : Params} (σ : Setup P) (ι : Side) : Prop :=
  (∃ F : FormField, F.Hyp ∧ Matches σ.C (σ.X.vec ι) F) ∧ 1 ≤ P.M ∧
    (∀ i, |σ.C.coeff (σ.X.vec ι) i| ≤ 2 * (P.M : ℤ)) ∧
    Irreducible ((σ.C.ftil (σ.X.vec ι)).map (Int.castRingHom (ZMod 3)))

/-! ### The Step 4 finisher as a parameter (2026-11-27) -/

/-- A **finisher** for Step 4: the two choices the paper leaves unspecified — a right null-space
triple of the parity matrix (Step 4, "deterministic Gaussian elimination") and a square root
`β` of `Γ̃` modulo `f̃` (Lemma 5.2). It replaces the earlier fixed choices `kernel3`/`sqrtPoly`.

Generalised (2026-11-27, finisher parameter) — deviates from the earlier fixed-choice model,
matches the paper's unspecified choices (Sec. 6, Steps 4–5, and Lemma 5.2); can be undone. -/
structure Finisher (P : Params) where
  /-- The null-space chooser: three right-null-space vectors of the `R × D_row` parity matrix. -/
  kernel : (σ : Setup P) → {R : ℕ} → (Fin R → Fin (Drow σ) → ZMod 2) →
    Option (Fin 3 → Fin R → ZMod 2)
  /-- The square-root chooser (Lemma 5.2), given the pairs of `Γ̃` (PDF p. 43): `β ∈ ℤ[X]` with
  `f̃ ∣ β² − Γ̃`. -/
  sqrt : (σ : Setup P) → Side → List (ℤ × ℤ) → Option ℤ[X]

/-- **Admissibility of a finisher** (2026-11-27): its null-space triple is linearly independent and
annihilates the parity matrix, its square root really is one modulo `f̃`, and each chooser returns
a value whenever an admissible one exists. These are exactly the leaf specifications
`kernel3_spec` / `lemma_5_2_alg` (Sec6/Step3.lean, Sec6/Lemma52Main.lean): "some admissible
value". The square-root clauses are required only where Lemma 5.2's hypotheses hold
(`Setup.SqrtHyp`, `PairOK`, PDF p. 43), which is all Step 3 of the proof uses (good setups,
PDF p. 48). The fixed-choice `canonicalFinisher` satisfies them (`canonicalFinisher_admissible`,
Sec6/Step3.lean); so does the paper's finisher (Gaussian elimination and Lemma 5.2,
`paperFinisher_admissible`, Sec6/Finisher.lean).

Generalised (2026-11-27, finisher parameter) — matches the paper's unspecified choices;
can be undone. -/
structure Admissible {P : Params} (fin : Finisher P) : Prop where
  /-- The chosen triple is linearly independent and in the right null space. -/
  kernel_sound : ∀ (σ : Setup P) {R : ℕ} (V : Fin R → Fin (Drow σ) → ZMod 2)
    {xs : Fin 3 → Fin R → ZMod 2}, fin.kernel σ V = some xs →
      LinearIndependent (ZMod 2) xs ∧ ∀ s, ∑ r, xs s r • V r = 0
  /-- Whenever an admissible triple exists, the chooser returns one. -/
  kernel_complete : ∀ (σ : Setup P) {R : ℕ} (V : Fin R → Fin (Drow σ) → ZMod 2),
    (∃ xs : Fin 3 → Fin R → ZMod 2, LinearIndependent (ZMod 2) xs ∧
      ∀ s, ∑ r, xs s r • V r = 0) → (fin.kernel σ V).isSome
  /-- Under Lemma 5.2's hypotheses (setup and pairs, PDF p. 43), the chosen polynomial is a
  square root of `Γ̃` modulo `f̃`. -/
  sqrt_sound : ∀ (σ : Setup P) (ι : Side), σ.SqrtHyp ι → ∀ (ab : List (ℤ × ℤ)),
    (∀ w ∈ ab, PairOK P.N w) → ∀ {β : ℤ[X]}, fin.sqrt σ ι ab = some β →
      σ.C.ftil (σ.X.vec ι) ∣ β ^ 2 - Γof σ ι ab
  /-- Under Lemma 5.2's hypotheses, whenever a reduced square root exists, the chooser returns
  one. -/
  sqrt_complete : ∀ (σ : Setup P) (ι : Side), σ.SqrtHyp ι → ∀ (ab : List (ℤ × ℤ)),
    (∀ w ∈ ab, PairOK P.N w) →
    (∃ β : ℤ[X], β.natDegree < P.d ∧ σ.C.ftil (σ.X.vec ι) ∣ β ^ 2 - Γof σ ι ab) →
      (fin.sqrt σ ι ab).isSome

/-- The fixed-choice finisher of the earlier model (`kernel3`, `sqrtPoly`); a canonical admissible
witness (`canonicalFinisher_admissible`, Sec6/Step3.lean). -/
noncomputable def canonicalFinisher (P : Params) : Finisher P where
  kernel σ {_R} V := kernel3 σ V
  sqrt σ ι ab := sqrtPoly σ ι (Γof σ ι ab)

section Step4b

variable {P : Params} (fin : Finisher P) (σ : Setup P)

open Classical in
/-- **Step 4** on the `R_tot` accepted pairs `(w_m, rel_m)`, for a finisher `fin`: positions `T_x`
and `Y`, or `none` (restart). -/
noncomputable def finish (L : List (ZMod P.N × PRel)) : Option (Finset ℕ × ZMod P.N) :=
  let R := L.length
  let V : Fin R → Fin (Drow σ) → ZMod 2 := fun r i => (parity σ (L[r]).2).getD i 0
  match fin.kernel σ V with
  | none => none
  | some xs =>
    let cands := lambdas.filterMap fun lam =>
      let x : Fin R → ZMod 2 := fun r => ∑ s, lam s * xs s r
      let T : Finset ℕ := (univ.filter fun r : Fin R => x r = 1).map Fin.valEmbedding
      let rs := (List.finRange R).filter (fun r => x r = 1) |>.map fun r => (L[r]).2
      match fin.sqrt σ .one (pairs rs .one), fin.sqrt σ .two (pairs rs .two) with
      | some β₁, some β₂ => some (T, Yval σ rs fun ι => match ι with | .one => β₁ | .two => β₂)
      | _, _ => none
    match cands.head? with
    | none => none
    | some (T, Y) =>
      if IsUnit Y ∧ Y ^ 2 = ∏ i ∈ T, (L.map Prod.fst).getD i 1 then some (T, Y) else none

end Step4b

end Phase

end IntegerFactorization

namespace IntegerFactorization

namespace Phase

open Dist

theorem valid_trialLaw {P : Params} (σ : Setup P) (w : ZMod P.N) : (trialLaw σ w).Valid := by
  classical
  unfold trialLaw
  repeat valid_step
  all_goals first
    | exact valid_map _ (DOut.valid_seqList _ fun _ =>
        DOut.valid_bindD (σ.X.valid_descentTree _) fun _ => valid_pure _)

theorem valid_setupLaw (P : Params) {palg : (C : PolyCtx) → Dist C.Vec}
    (hpalg : ∀ C, (palg C).Valid) : (setupLaw P palg).Valid := by
  classical
  unfold setupLaw
  repeat valid_step
  refine valid_bind_all (hpalg _) fun c₁ => valid_bind_all (hpalg _) fun c₂ => ?_
  split
  · exact valid_pure _
  · exact valid_pure _
  · apply valid_ite (fun _ => valid_pure _)
    intro h
    rw [not_or, not_not, not_not] at h
    exact valid_bind_all (valid_uniform (Fintype.piFinset_nonempty.2 fun _ => h.1)) fun _ =>
      valid_bind_all (valid_uniform (Fintype.piFinset_nonempty.2 fun _ => h.2)) fun _ =>
        valid_pure _

end Phase

end IntegerFactorization

namespace IntegerFactorization

namespace Phase

/-- **D6.1** One outer phase of `SingleSplit(N)` (Steps 1–5), abstract, for the sampler law
`palg` and the Step 4 finisher `fin`.

Generalised (2026-11-27, finisher parameter) — deviates from the earlier fixed-choice model,
matches the paper's unspecified choices; can be undone. -/
noncomputable def outerPhase (P : Params) [NeZero P.N] (palg : (C : PolyCtx) → Dist C.Vec)
    (hpalg : ∀ C, (palg C).Valid) (fin : Finisher P) : OuterPhase P.N where
  S := Setup P
  setup := setupLaw P palg
  setup_valid := valid_setupLaw P hpalg
  blind σ := Blind.ofDist PRel (trialLaw σ) (valid_trialLaw σ) (finish fin σ) (Rtot σ)
  M σ := Mcap σ

/-- The certification event of Lemma 5.1(3) for the characters of a setup:
`dim_{𝔽₂}(E₁ × E₂) ≤ 2`, i.e. `|E₁| |E₂| ≤ 4`. -/
def Setup.CertOK {P : Params} (σ : Setup P) : Prop :=
  ∃ (F₁ F₂ : FormField) (h₁ : F₁.Hyp) (h₂ : F₂.Hyp),
    Matches σ.C σ.c₁ F₁ ∧ Matches σ.C σ.c₂ F₂ ∧
    Nat.card (F₁.jointKernel h₁ σ.ch₁) * Nat.card (F₂.jointKernel h₂ σ.ch₂) ≤ 4

/-- A good setup (PDF p. 47): Steps 1–2 produced `(g₀, g₁, f₁, f₂)` with
`(g₀, g₁) ∈ G_box`, `c̃⁽ι⁾ ∈ L̃_N ∩ B̃`, the conclusion of Lemma 4.6(2), and characters with
`dim(E₁ × E₂) ≤ 2`. The characters are drawn from `I_ch(ι)` (last two conjuncts; without them
`CertOK` is about junk characters, e.g. `ℓ = 1`, and the Jacobi-symbol parity coordinates of
Step 4 are unrelated to `χ̄_{ℓ,s}`). -/
def Setup.Good {P : Params} (σ : Setup P) : Prop :=
  σ.C.Hyp ∧ (σ.C.g₀, σ.C.g₁) ∈ P.Gbox ∧ σ.c₁ ∈ σ.C.LNBt ∧ σ.c₂ ∈ σ.C.LNBt ∧
    σ.C.DescentReady σ.c₁ σ.c₂ ∧ σ.CertOK ∧
    (∀ j, σ.ch₁ j ∈ IchV σ.C σ.c₁) ∧ (∀ j, σ.ch₂ j ∈ IchV σ.C σ.c₂)

/-- The part of `Setup.Good` that Step 4 uses (PDF p. 47–48): `Good` with only the coprimality
conjuncts of Lemma 4.6(2)'s conclusion (`gcd(c_{1,d}c_{2,d}, N) = 1`,
`gcd(g₁^{d−1} f̃′_ι(c_{ι,d} m_N), N) = 1`); the count `|Q_good| ≥ ¾|P₀|` enters Step 3's rate, not
Step 4. The exact-draw `Good` (`Good.toF`) and the Comp setup's good event both give it. -/
def Setup.GoodF {P : Params} (σ : Setup P) : Prop :=
  σ.C.Hyp ∧ (σ.C.g₀, σ.C.g₁) ∈ P.Gbox ∧ σ.c₁ ∈ σ.C.LNBt ∧ σ.c₂ ∈ σ.C.LNBt ∧
    (Int.gcd (σ.C.cd σ.c₁ * σ.C.cd σ.c₂) σ.C.N = 1 ∧
      Int.gcd (σ.C.g₁ ^ (σ.C.d - 1) *
        (Polynomial.derivative (σ.C.ftil σ.c₁)).eval (σ.C.cd σ.c₁ * σ.C.mN)) σ.C.N = 1 ∧
      Int.gcd (σ.C.g₁ ^ (σ.C.d - 1) *
        (Polynomial.derivative (σ.C.ftil σ.c₂)).eval (σ.C.cd σ.c₂ * σ.C.mN)) σ.C.N = 1) ∧ σ.CertOK ∧
    (∀ j, σ.ch₁ j ∈ IchV σ.C σ.c₁) ∧ (∀ j, σ.ch₂ j ∈ IchV σ.C σ.c₂)

theorem Setup.Good.toF {P : Params} {σ : Setup P} (h : σ.Good) : σ.GoodF :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ⟨h.2.2.2.2.1.1, h.2.2.2.2.1.2.1, h.2.2.2.2.1.2.2.1⟩,
    h.2.2.2.2.2⟩

end Phase

end IntegerFactorization
