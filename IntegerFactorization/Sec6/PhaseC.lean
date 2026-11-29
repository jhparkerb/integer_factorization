import IntegerFactorization.Sec6.PhaseTrialC
import IntegerFactorization.Sec6.Finisher

/-!
# Definition 6.1 — one outer phase of `SingleSplit`, over `Comp` (PDF pp. 45–46)

Steps 1–2 (`setupC`, Sec6/PhaseSetupC.lean), Step 3 (`step3C`, Sec6/PhaseTrialC.lean), and here
Steps 4–5 and the whole phase `phaseC`.

**Step 4** (PDF p. 46): "*Linear algebra and 3-adic square roots.* Let `m₁ < ⋯ < m_{R_tot}` be
the accepted indices. By deterministic `𝔽₂` Gaussian elimination on the `D_row × R_tot` matrix
`[v_{m₁}, …, v_{m_{R_tot}}]` (`R_tot = D_row + 3`), compute 3 linearly independent
right-nullspace vectors `x⁽¹⁾, x⁽²⁾, x⁽³⁾ ∈ 𝔽₂^{R_tot}`. For each nonzero
`λ = (λ₁, λ₂, λ₃) ∈ 𝔽₂³ \ {0}` in lexicographic order, set `x := ∑_{s=1}^3 λ_s x⁽ˢ⁾`,
`T_x := {m_r : x_r = 1} ≠ ∅`, and
`Γ̃_{x,ι} := f̃′_ι(θ_ι)² ∏_{m ∈ T_x} ∏_ν γ_ι(a_{m,ι,ν}, b_{m,ι,ν})`
(`ι = 1, 2`), and invoke Lemma 5.2 on `Γ̃_{x,1}` and `Γ̃_{x,2}`. Pick the first `λ` for which both
return `β̂₁(X), β̂₂(X) ∈ ℤ[X]` (restart if none succeeds). Putting `Ẽ_s := ∑_{m ∈ T_x} e_{m,s}`
(`s ∈ {1, 2, g}`) and `U_p := ∑_{m ∈ T_x} u_{m,p}` (`p ≤ B`), compute in `G_N` [the value `Y`]
and check `gcd(Y, N) = 1` and `Y² ≡ ∏_{m ∈ T_x} w_m (mod N)` (restart if either fails)."

**Step 5** (PDF p. 46): "*Unsealing and splitting.* Unseal `(z_m)_{m ∈ T_x}`, compute
`Z := ∏_{m ∈ T_x} z_m mod N` and `d* := gcd(Z − Y, N)`. If `1 < d* < N`, return `d*`; otherwise
restart the outer phase."

## Charges (PDF p. 49, Step 4 of the proof of Theorem 1.1)
"*Steps 4 and 5:* Gaussian elimination takes `O(R_tot³) ≤ L_N(1/3, 55)`, at most 14 invocations
of Lemma 5.2 take `≤ L_N(1/3, 38)`, and evaluating `Y, Z, gcd(Z − Y, N)` takes
`≤ L_N(1/3, 19)`." Space (PDF p. 47): "Step 4 performs Gaussian elimination in
`O(R_tot²) ≤ L_N(1/3, 37)` space and calls Lemma 5.2 … in space `≤ L_N(1/3, 19)`."
* Gaussian elimination (`Gauss.gaussKernel`, Sec6/Gauss.lean): `C R_tot³` time, `C R_tot²` space;
* each Lemma 5.2 invocation: `lemma52Comp` (its stated cost, Sec6/Finisher.lean), run on the form
  field of `c̃⁽ι⁾` (`formOf`, as `paperFinisher`); 2 invocations per `λ`, at most 14;
* `Y`, the two checks, `Z` and `gcd(Z − Y, N)`: one charge `⌈L_N(1/3, 19)⌉` time (p. 49). The
  paper states no space for this evaluation (pp. 46–49 checked; p. 47's space list names Step 4's
  Gaussian elimination and Lemma 5.2 only); its space is that of the §2.1 primitives computing it
  (`yzSpace`): every input integer `v` (the coefficients of `β̂₁, β̂₂`, of `f_ι`, the pairs
  `(a, b)` of `Γ̃`, `c_{ι,d}`, `g₁`) is reduced mod `N` by one `divmod` (space `C·ilg v`), and all
  further `mul`, `divmod`, `modpow`, `xgcd` act on residues mod `N` and their products (at most
  `2 lg N` bits, space `C·2 lg N`); the work space is overwritten, so the space is the maximum.
* the matrix, `x`, `T_x`, `Γ̃`'s pairs, the exponent sums' arrangement: data movement and
  `𝔽₂` bookkeeping inside the stated costs (not charged separately).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open Phase Polynomial

namespace PhaseC

/-- A polynomial in `ℤ[X]` is stored as its coefficients. -/
noncomputable instance : Sized ℤ[X] :=
  ⟨fun f => ((List.range (f.natDegree + 1)).map fun i => Sized.bits (f.coeff i)).sum + 1⟩

variable (prim : Primitives) {P : Params} (σ : Setup P)

/-- **Gaussian elimination** (Step 4) at its stated cost, `O(R_tot³)` time (PDF p. 49) and
`O(R_tot²)` space (PDF p. 47), returning `Gauss.gaussKernel`'s three null vectors. -/
noncomputable def gaussC {R D : ℕ} (V : Fin R → Fin D → ZMod 2) :
    Comp (Option (Fin 3 → Fin R → ZMod 2)) :=
  Comp.charge (prim.C * R ^ 3 : ℕ) (prim.C * R ^ 2 : ℕ) (Gauss.gaussKernel V)

/-- One invocation of **Lemma 5.2** on side `ι` with the pairs `ab` of `Γ̃_{x,ι}`: the algorithm of
Lemma 5.2 at its cost (`lemma52Comp`), on the form field of `c̃⁽ι⁾` (`formOf`, as in
`paperFinisher`; without one there is no square root to return). -/
noncomputable def sqrtSideC (ι : Side) (ab : List (ℤ × ℤ)) : Comp (Option ℤ[X]) :=
  match formOf σ ι with
  | none => Comp.pure none
  | some F => lemma52Comp F P.N P.M ab.length fun ν => ab.get ν

theorem ok_sqrtSideC (ι : Side) (ab : List (ℤ × ℤ)) : (sqrtSideC σ ι ab).Ok := by
  unfold sqrtSideC
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_charge _ _ _

/-- The relation of an accepted record. -/
def accRel (a : Acc) : PRel := relOf a.2.1.1.1 a.2.1.1.2 a.2.1.2

/-- The accepted pairs `(w_m, rel_m)` of Step 3, in order (`m₁ < ⋯ < m_{R_tot}`). -/
def accList (acc : List (ℕ × Acc)) : List (ZMod P.N × PRel) :=
  acc.map fun x => ((x.2.1 : ZMod P.N), accRel x.2)

/-- One pass of the `λ` loop on the state "first successful `λ` so far, with `β̂₁, β̂₂`": unless
found, set `x = ∑_s λ_s x⁽ˢ⁾` (`xvec`), take the relations of `T_x` (`rsOf`) and invoke Lemma 5.2
on `Γ̃_{x,1}` and `Γ̃_{x,2}` (`sqrtSideC`). -/
noncomputable def lamPass (L : List (ZMod P.N × PRel)) (xs : Fin 3 → Fin L.length → ZMod 2)
    (lam : Fin 3 → ZMod 2) :
    Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X])) → Comp (Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X])))
  | some f => Comp.pure (some f)
  | none =>
    let rs := rsOf L (xvec xs lam)
    sqrtSideC σ .one (pairs rs .one) >>=ᶜ fun o₁ => sqrtSideC σ .two (pairs rs .two) >>=ᶜ fun o₂ =>
      match o₁, o₂ with
      | some β₁, some β₂ => Comp.pure (some (lam, (β₁, β₂)))
      | _, _ => Comp.pure none

theorem ok_lamPass (L : List (ZMod P.N × PRel)) (xs : Fin 3 → Fin L.length → ZMod 2)
    (lam : Fin 3 → ZMod 2) (st : Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X]))) :
    (lamPass σ L xs lam st).Ok := by
  rcases st with _ | f
  · simp only [lamPass]
    refine Comp.ok_bind (ok_sqrtSideC σ _ _) fun o₁ =>
      Comp.ok_bind (ok_sqrtSideC σ _ _) fun o₂ => ?_
    rcases o₁ with _ | β₁ <;> rcases o₂ with _ | β₂ <;> exact Comp.ok_pure _
  · exact Comp.ok_pure _

open Classical in
/-- The value of Step 4's `Y` with its checks and Step 5, for `x = ∑_s λ_s x⁽ˢ⁾`: `Y`
(`Phase.Yval`) for the relations of `T_x` and `β̂₁, β̂₂`; if `gcd(Y, N) = 1` and
`Y² = ∏_{m ∈ T_x} w_m`, then `Z = ∏_{m ∈ T_x} z_m` (`zs` the sealed array, `ms` the accepted
indices), `d* = gcd(Z − Y, N)`, returned if `1 < d* < N`; otherwise restart. -/
noncomputable def yzVal (zs ms : List ℕ) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (lam : Fin 3 → ZMod 2) (β₁ β₂ : ℤ[X]) : DOut Bool :=
  let x := xvec xs lam
  let Y : ZMod P.N := Yval σ (rsOf L x) fun ι => match ι with | .one => β₁ | .two => β₂
  if IsUnit Y ∧ Y ^ 2 = ∏ i ∈ Tset x, (L.map Prod.fst).getD i 1 then
    let Z : ZMod P.N := ∏ i ∈ Tset x, ((zs.getD (ms.getD i 0) 0 : ℕ) : ZMod P.N)
    let d := Nat.gcd (Z - Y).val P.N
    if 1 < d ∧ d < P.N then .split d else .fail
  else .fail

/-- The input integers of the evaluation of `Y`, `Z`, `gcd(Z − Y, N)`: the coefficients of
`β̂₁, β̂₂`, of `f₁, f₂`, the pairs `(a, b)` of the relations `rs` of `T_x`, `c_{1,d}, c_{2,d}`,
`g₁`. -/
noncomputable def yzInputs (rs : List PRel) (β₁ β₂ : ℤ[X]) : List ℤ :=
  (List.range (β₁.natDegree + 1)).map β₁.coeff ++ (List.range (β₂.natDegree + 1)).map β₂.coeff ++
    List.ofFn (σ.C.coeff σ.c₁) ++ List.ofFn (σ.C.coeff σ.c₂) ++
    (rs.flatMap fun r => (sideList r .one ++ sideList r .two).flatMap fun x => [x.1.1, x.1.2]) ++
    [cdS σ .one, cdS σ .two, (σ.C.g₁ : ℤ)]

/-- The space of the §2.1 primitives evaluating `Y`, `Z`, `gcd(Z − Y, N)` (the paper states none):
`C·n` for the largest operand, `n` the bits of an input integer (reduced mod `N` by `divmod`) or
`2 lg N` (a product of two residues mod `N`). -/
noncomputable def yzSpace (rs : List PRel) (β₁ β₂ : ℤ[X]) : ℕ :=
  prim.C * ((yzInputs σ rs β₁ β₂).map ilg).foldr max (2 * lg P.N)

/-- "evaluating `Y, Z, gcd(Z − Y, N)` takes `≤ L_N(1/3, 19)`" (PDF p. 49): one charge of that
time, with the space of the §2.1 primitives computing it (`yzSpace`). -/
noncomputable def yzC (zs ms : List ℕ) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (lam : Fin 3 → ZMod 2) (β₁ β₂ : ℤ[X]) :
    Comp (DOut Bool) :=
  Comp.charge (⌈L13 P.N 19⌉₊ : ℕ) (yzSpace prim σ (rsOf L (xvec xs lam)) β₁ β₂)
    (yzVal σ zs ms L xs lam β₁ β₂)

/-- The stored parity matrix: column `r` is the stored `v_{m_r}` (of length `D_row`). -/
def storedV (acc : List (ℕ × Acc)) (Dr : ℕ) :
    Fin (accList (P := P) acc).length → Fin Dr → ZMod 2 :=
  fun r i => ((acc.map fun x => x.2.2.2).getD r []).getD i 0

/-- **Steps 4–5** of Definition 6.1 (PDF p. 46) on the stored data `D`, the sealed array `zs` and
the `R_tot` accepted records `acc`. The matrix has the `R_tot` stored parity vectors as columns,
of length `D_row = R_tot − 3`. -/
noncomputable def step45C (D : SetupData P) (zs : List ℕ) (acc : List (ℕ × Acc)) :
    Comp (DOut Bool) :=
  let L := accList (P := P) acc
  gaussC prim (storedV acc (D.2.1.1 - 3)) >>=ᶜ fun ok => match ok with
  | none => Comp.pure .fail
  | some xs => Comp.iterate (lamPass D.1 L xs) lambdas none >>=ᶜ fun found => match found with
    | none => Comp.pure .fail
    | some (lam, (β₁, β₂)) => yzC prim D.1 zs (acc.map Prod.fst) L xs lam β₁ β₂

theorem ok_step45C (D : SetupData P) (zs : List ℕ) (acc : List (ℕ × Acc)) :
    (step45C prim D zs acc).Ok := by
  unfold step45C
  refine Comp.ok_bind (Comp.ok_charge _ _ _) fun ok => ?_
  rcases ok with _ | xs
  · exact Comp.ok_pure _
  refine Comp.ok_bind (Comp.ok_iterate (ok_lamPass D.1 _ xs) _ _) fun found => ?_
  rcases found with _ | ⟨lam, β₁, β₂⟩
  · exact Comp.ok_pure _
  · exact Comp.ok_charge _ _ _

theorem allOut_step45C (D : SetupData P) (zs : List ℕ) (acc : List (ℕ × Acc)) :
    (step45C prim D zs acc).AllOut (SplitOK P.N) := by
  unfold step45C
  refine Comp.allOut_bind_any fun ok => ?_
  rcases ok with _ | xs
  · exact Comp.allOut_pure (splitOK_fail _)
  refine Comp.allOut_bind_any fun found => ?_
  rcases found with _ | ⟨lam, β₁, β₂⟩
  · exact Comp.allOut_pure (splitOK_fail _)
  · intro ω v hv
    simp only [yzC, Comp.out, Comp.charge, Option.map_some, Option.some.injEq] at hv
    subst hv
    unfold yzVal
    dsimp only
    split_ifs with h₁ h₂
    · exact splitOK_split (proper_of_gcd h₂ (Nat.gcd_dvd_right _ _))
    · exact splitOK_fail _
    · exact splitOK_fail _

/-! ### The outer phase -/

variable (P) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- **One outer phase of `SingleSplit(N)`** (Definition 6.1, Steps 1–5, PDF pp. 45–46) for the
parameters `P` of `N = P.N` and the recursive `Factor` `fac`: `some d` returns the divisor `d`,
`none` restarts the phase (the paper's "restart"; a timeout of any capped draw restarts it,
p. 45). -/
noncomputable def phaseC : Comp (Option ℕ) :=
  Comp.bindDC (setupC prim P) (fun D => Comp.bindDC (step3C prim fac D) fun za =>
    step45C prim D za.1 za.2) >>=ᶜ fun o => Comp.pure (match o with
      | .split d => some d
      | _ => none)

/-- **The outer phase halts on every coin sequence and is measurable**, given that `Factor`
does on every input. -/
theorem ok_phaseC (hfac : ∀ m, (fac m).Ok) : (phaseC prim P fac).Ok :=
  Comp.ok_bind (Comp.ok_bindDC (ok_setupC prim P) fun D =>
    Comp.ok_bindDC (ok_step3C prim fac hfac D) fun _ => ok_step45C prim D _ _) fun _ =>
      Comp.ok_pure _

/-- **Zero error** (PDF p. 46, proof of Theorem 1.1, Step 1: "ensuring zero error"): on every coin
sequence, a divisor the outer phase returns is a proper divisor of `N`. -/
theorem phaseC_proper (ω : ℕ → Bool) (d : ℕ) (h : (phaseC prim P fac).out ω = some (some d)) :
    Proper P.N d := by
  have hall : (Comp.bindDC (setupC prim P) fun D => Comp.bindDC (step3C prim fac D) fun za =>
      step45C prim D za.1 za.2).AllOut (SplitOK P.N) :=
    allOut_bindDC (allOut_setupC prim P) fun D =>
      allOut_bindDC (allOut_step3C prim fac D) fun _ => allOut_step45C prim D _ _
  have key : (phaseC prim P fac).AllOut fun o => ∀ d, o = some d → Proper P.N d := by
    unfold phaseC
    refine Comp.allOut_bind hall fun o ho => Comp.allOut_pure fun d hd => ?_
    rcases o with _ | g | b
    · cases hd
    · cases hd; exact ho _ rfl
    · cases hd
  exact key ω _ h d rfl

end PhaseC

end IntegerFactorization
