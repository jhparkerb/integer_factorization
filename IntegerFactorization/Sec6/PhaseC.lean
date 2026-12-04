module

public import IntegerFactorization.Sec6.PhaseTrialC
public import IntegerFactorization.Sec6.Finisher
public import IntegerFactorization.Sec6.GaussComp
import IntegerFactorization.AuditAttr

@[expose] public section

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
* Gaussian elimination (`gaussC`, Sec6/GaussComp.lean): `Gauss.gaussKernel` computed by bitwise
  XORs of stored `𝔽₂` vectors (`prim.xorVec`), time `≤ 2C R_tot³`, space `≤ (2C + 9) R_tot² + 2`
  (`detB_gaussC_of_le`);
* each Lemma 5.2 invocation: `sqrtChargeC` (the algorithm `prim.sqrtC` at the cost of its one run,
  `sqrtChargeC_eq`, Sec6/Finisher.lean), run on the form
  field of `c̃⁽ι⁾` (`formOf`, as `paperFinisher`); 2 invocations per `λ`, at most 14;
* `Y`, the two checks, `Z` and `gcd(Z − Y, N)`: the §2.1 primitives computing them (`yzComp`:
  `mul`, `divmod`, `xgcd`, `modpow`, `add` calls combined by `bind` and the overwrite loop
  `iterate`), at their own time and space. The paper states `≤ L_N(1/3, 19)` time (p. 49) for the
  evaluation from the recorded exponents; `yzComp` recomputes the exponents from the stored trees,
  which takes more; the time bound is `tm_yzComp` (`Sec6/Step45TimeC.lean`).
  The paper states no space for it (pp. 46–49 checked).
* `x = ∑_s λ_s x⁽ˢ⁾`: at most three bitwise XORs (`xvecC`, Sec6/GaussComp.lean), once per `λ`
  in the `λ` loop and once more in `yzComp`;
* the matrix, `T_x`, `Γ̃`'s pairs, the exponent sums' arrangement: data movement (not charged,
  `docs/costs.md` §A).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open Phase Polynomial

namespace PhaseC

/-- A polynomial in `ℤ[X]` is stored as its coefficients. -/
noncomputable instance : Sized ℤ[X] :=
  ⟨fun f => ((List.range (f.natDegree + 1)).map fun i => Sized.bits (f.coeff i)).sum + 1⟩

variable (prim : Primitives) {P : Params} (σ : Setup P)

/-- One invocation of **Lemma 5.2** on side `ι` with the pairs `ab` of `Γ̃_{x,ι}`: the algorithm of
Lemma 5.2 at its cost (`sqrtChargeC`), on the form field of `c̃⁽ι⁾` (`formOf`, as in
`paperFinisher`; without one there is no square root to return). -/
@[glue_allow List.get rMove, glue_allow List.length rCount]
noncomputable def sqrtSideC [StatedStepCosts prim.C] (ι : Side)
    (ab : List (ℤ × ℤ)) : Comp (Option ℤ[X]) :=
  match formOf σ ι with
  | none => Comp.pure none
  | some F => sqrtChargeC prim F P.N P.M ab.length fun ν => ab.get ν

theorem ok_sqrtSideC [StatedStepCosts prim.C] (ι : Side)
    (ab : List (ℤ × ℤ)) : (sqrtSideC prim σ ι ab).Ok := by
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
found, compute `x = ∑_s λ_s x⁽ˢ⁾` by bitwise XORs (`xvecC`), take the relations of `T_x` (`rsOf`)
and invoke Lemma 5.2 on `Γ̃_{x,1}` and `Γ̃_{x,2}` (`sqrtSideC`). -/
@[glue_allow Phase.pairs rMove, glue_allow Phase.rsOf rMove]
noncomputable def lamPass [StatedStepCosts prim.C] (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2)
    (lam : Fin 3 → ZMod 2) :
    Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X])) → Comp (Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X])))
  | some f => Comp.pure (some f)
  | none =>
    xvecC prim xs lam >>=ᶜ fun x =>
    let rs := rsOf L x
    sqrtSideC prim σ .one (pairs rs .one) >>=ᶜ fun o₁ =>
      sqrtSideC prim σ .two (pairs rs .two) >>=ᶜ fun o₂ =>
        match o₁, o₂ with
        | some β₁, some β₂ => Comp.pure (some (lam, (β₁, β₂)))
        | _, _ => Comp.pure none

theorem ok_lamPass [StatedStepCosts prim.C] (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2)
    (lam : Fin 3 → ZMod 2) (st : Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X]))) :
    (lamPass prim σ L xs lam st).Ok := by
  rcases st with _ | f
  · simp only [lamPass]
    refine Comp.ok_bind (ok_xvecC prim xs lam) fun x => ?_
    refine Comp.ok_bind (ok_sqrtSideC prim σ _ _) fun o₁ =>
      Comp.ok_bind (ok_sqrtSideC prim σ _ _) fun o₂ => ?_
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

/-! ### `Y`, its checks, `Z`, `gcd(Z − Y, N)` by §2.1 primitives

The paper states the time of this evaluation from the exponents recorded in Step 3(c),
"evaluating `Y, Z, gcd(Z − Y, N)` takes `≤ L_N(1/3, 19)`" (PDF p. 49), and no space for it
(pp. 46–49). Here it is the composition of the §2.1 primitives that computes it (`yzComp`), at
their own time and space: residues mod `N` by `mul` and `divmod`
(`mulModC`, `prodModC`, Horner `hornModC`), inverses mod `N` by `xgcd` (`invModC`), powers by
`modpow` (`modpowC`, `zpowC`), the exponent sums by `add` (`sumC`) halved by `divmod`
(`halfSumC`), `v_p(|n_rat|)` by `divmod` (`vpC`), `m_N` by `mNC`, `f̃′_ι(t)` by `fdC`, the gcds by
`xgcd` (`gcdC`); comparisons and the reading of stored data are not charged (as everywhere). -/

section Residues

variable (N : ℕ)

/-- `a b mod N`: §2.1 `mul`, `divmod`. -/
noncomputable def mulModC (a b : ℤ) : Comp ℤ :=
  (prim.mul a b).run >>=ᶜ fun p => prim.modC p N

/-- `a⁻¹ mod N`: §2.1 `xgcd(a, N)` gives `s` with `s a + t N = gcd(a, N)`, then `s mod N`
(`divmod`). -/
noncomputable def invModC (a : ℤ) : Comp ℤ :=
  (prim.xgcd a N).run >>=ᶜ fun v => prim.modC v.2.1 N

/-- `bᵏ mod N` for `b ∈ {0, …, N − 1}`: §2.1 `modpow` (the `dite` only supplies its
hypotheses). -/
noncomputable def modpowC (b : ℤ) (k : ℕ) : Comp ℤ :=
  if h : 2 ≤ N ∧ b.toNat < N then
    (prim.modpow b.toNat k N h.1 h.2).run >>=ᶜ fun r => Comp.pure (r : ℤ)
  else Comp.pure 0

/-- `xᵉ` in `ℤ/N` (`Phase.zpowN`), `e ∈ ℤ`: `x mod N` (`divmod`) or `x⁻¹ mod N` (`invModC`) by
the sign of `e` (not charged), then `modpow` with `|e|`. -/
noncomputable def zpowC (x e : ℤ) : Comp ℤ :=
  (if 0 ≤ e then prim.modC x N else invModC prim N x) >>=ᶜ fun b => modpowC prim N b e.natAbs

/-- `(∑ l) / 2`: the sum by §2.1 `add` (`sumC`), halved by `divmod`. -/
noncomputable def halfSumC (l : List ℤ) : Comp ℤ :=
  sumC prim l >>=ᶜ fun E => (prim.divmod E 2 two_ne_zero).run >>=ᶜ fun qr => Comp.pure qr.1

/-- One pass of `prodModC`: `acc ← acc · x mod N`. -/
noncomputable def prodModPass (x acc : ℤ) : Comp ℤ := mulModC prim N acc x

/-- `∏ l mod N` (an overwrite loop of `mulModC`). -/
noncomputable def prodModC (l : List ℤ) : Comp ℤ := Comp.iterate (prodModPass prim N) l 1

/-- `β(t) mod N` by Horner from the top coefficient (an overwrite loop of `hornModPass`,
`Sec6/PhaseSetupC.lean`). -/
@[glue_allow DFunLike.coe@Int rMove,
  glue_allow HAdd.hAdd@Nat rCount,
  glue_allow List.map rMove,
  glue_allow List.reverse rMove,
  glue_allow Polynomial.natDegree rCount]
noncomputable def hornModC (β : ℤ[X]) (t : ℤ) : Comp ℤ :=
  Comp.iterate (hornModPass prim N t) ((List.range (β.natDegree + 1)).reverse.map β.coeff) 0

end Residues

/-- `(c_{ι,d}(a − b m_N))⁻¹ mod N` for a pair `(a, b)` (`mul`, `subC`, `mul`, `invModC`). -/
noncomputable def gamInvC (m : ℤ) (ι : Side) (ab : ℤ × ℤ) : Comp ℤ :=
  (prim.mul ab.2 m).run >>=ᶜ fun u => prim.subC ab.1 u >>=ᶜ fun v =>
    (prim.mul (cdS σ ι) v).run >>=ᶜ fun w => invModC prim P.N w

/-- Side `ι`'s factor of `Y`: `β̂_ι(t) f̃′_ι(t)⁻¹ ∏_{σ = −1} (c_{ι,d}(a − b m_N))⁻¹ mod N`,
`t = c_{ι,d} m_N` (`mul`; `hornModC`; `fdC`, `invModC`; `gamInvC` per pair; `prodModC`). -/
@[glue_allow List.filter rMove, glue_allow List.flatMap rMove, glue_allow Phase.sideList rSign]
noncomputable def sideYC (m : ℤ) (rs : List PRel) (ι : Side) (β : ℤ[X]) : Comp ℤ :=
  (prim.mul (cdS σ ι) m).run >>=ᶜ fun t => hornModC prim P.N β t >>=ᶜ fun bv =>
    fdC prim σ.C (σ.X.vec ι) t >>=ᶜ fun fd => invModC prim P.N fd >>=ᶜ fun fi =>
    listC (fun y : (ℤ × ℤ) × ℤ => gamInvC prim σ m ι y.1)
      ((rs.flatMap fun r => sideList r ι).filter fun y => y.2 = -1) >>=ᶜ fun gs =>
    prodModC prim P.N (bv :: fi :: gs)

/-- `p^{U_p/2} mod N` for a prime `p ≤ B`: `v_p(|n_rat|)` per tree (`vpC`), signed (not
charged), summed and halved (`halfSumC`), raised (`zpowC`). -/
@[glue_allow Finset.decidableMem rTest,
  glue_allow HMul.hMul@Int rSign,
  glue_allow List.flatMap rMove,
  glue_allow List.map rMove]
noncomputable def primeYC (rs : List PRel) (p : ℕ) : Comp ℤ :=
  listC (fun x : PRel × (ℕ × DescRel) => vpC prim p x.2.2.nrat >>=ᶜ fun v =>
      Comp.pure (-(if x.2.1 ∈ x.1.A then (1 : ℤ) else -1) * v))
    (rs.flatMap fun r => r.trees.map fun x => (r, x)) >>=ᶜ fun ts =>
    halfSumC prim ts >>=ᶜ fun e => zpowC prim P.N p e

/-- `Y mod N` (Step 4, PDF p. 46) for the relations `rs` of `T_x` and `β̂₁, β̂₂`, by §2.1
primitives: `m_N` (`mNC`); `c_{1,d}^{Ẽ₁/2}`, `c_{2,d}^{Ẽ₂/2}`, `g₁^{Ẽ_g/2}`, `p^{U_p/2}`
(`halfSumC`, `zpowC`, `primeYC`); the two side factors (`sideYC`); their product (`prodModC`). -/
@[glue_allow List.flatMap rMove,
  glue_allow PhaseC.cdExponentTerms rSign,
  glue_allow PhaseC.expGTerms rSign]
noncomputable def yC (pl : List ℕ) (rs : List PRel) (β₁ β₂ : ℤ[X]) : Comp ℤ :=
  σ.C.mNC prim >>=ᶜ fun m =>
  halfSumC prim (rs.flatMap (cdExponentTerms · .one)) >>=ᶜ fun e₁ =>
  zpowC prim P.N (cdS σ .one) e₁ >>=ᶜ fun y₁ =>
  halfSumC prim (rs.flatMap (cdExponentTerms · .two)) >>=ᶜ fun e₂ =>
  zpowC prim P.N (cdS σ .two) e₂ >>=ᶜ fun y₂ =>
  halfSumC prim (rs.flatMap expGTerms) >>=ᶜ fun eg =>
  zpowC prim P.N σ.C.g₁ eg >>=ᶜ fun yg =>
  listC (primeYC prim (P := P) rs) pl >>=ᶜ fun yp =>
  sideYC prim σ m rs .one β₁ >>=ᶜ fun s₁ => sideYC prim σ m rs .two β₂ >>=ᶜ fun s₂ =>
  prodModC prim P.N (y₁ :: y₂ :: yg :: s₁ :: s₂ :: yp)

/-- The positions `T_x` of `x`, increasing. -/
def tList {R : ℕ} (x : Fin R → ZMod 2) : List ℕ :=
  ((List.finRange R).filter fun r => x r = 1).map Fin.val

/-- **`Y`, its two checks, `Z`, `d* = gcd(Z − Y, N)`** (Steps 4–5, PDF p. 46) by §2.1
primitives, for `x = ∑_s λ_s x⁽ˢ⁾` (`xvecC`, bitwise XORs): `Y` (`yC`); `gcd(Y, N)` (`gcdC`);
`Y² mod N` (`mulModC`); `∏_{m ∈ T_x} w_m mod N` (`prodModC` on the stored residues); if
`gcd(Y, N) = 1` and `Y² ≡ ∏ w_m`, then `Z = ∏_{m ∈ T_x} z_m mod N` (`prodModC`), `Z − Y`
(`subC`), `d* = gcd(Z − Y, N)` (`gcdC`), returned if `1 < d* < N`; otherwise restart. -/
@[glue_allow List.getD rMove,
  glue_allow List.map rMove,
  glue_allow Phase.rsOf rMove,
  glue_allow PhaseC.tList rMove,
  glue_allow ZMod.val rMove]
noncomputable def yzComp (pl zs ms : List ℕ) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (lam : Fin 3 → ZMod 2) (β₁ β₂ : ℤ[X]) :
    Comp (DOut Bool) :=
  xvecC prim xs lam >>=ᶜ fun x =>
  yC prim σ pl (rsOf L x) β₁ β₂ >>=ᶜ fun Y => prim.gcdC Y P.N >>=ᶜ fun gY =>
  mulModC prim P.N Y Y >>=ᶜ fun Y2 =>
  prodModC prim P.N ((tList x).map fun i => (((L.map Prod.fst).getD i 1).val : ℤ))
    >>=ᶜ fun W =>
  if gY = 1 ∧ Y2 = W then
    prodModC prim P.N ((tList x).map fun i => ((zs.getD (ms.getD i 0) 0 : ℕ) : ℤ))
      >>=ᶜ fun Z => prim.subC Z Y >>=ᶜ fun D => prim.gcdC D P.N >>=ᶜ fun d =>
    Comp.pure (if 1 < d ∧ d < P.N then .split d else .fail)
  else Comp.pure .fail

theorem ok_modC' (p : ℤ) (N : ℕ) : (prim.modC p N).Ok := ⟨prim.meas_modC p N, prim.returns_modC p N⟩

theorem ok_mulModC (N : ℕ) (a b : ℤ) : (mulModC prim N a b).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => ok_modC' prim _ _

theorem ok_invModC (N : ℕ) (a : ℤ) : (invModC prim N a).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => ok_modC' prim _ _

theorem ok_modpowC (N : ℕ) (b : ℤ) (k : ℕ) : (modpowC prim N b k).Ok := by
  unfold modpowC
  split
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _
  · exact Comp.ok_pure _

theorem ok_zpowC (N : ℕ) (x e : ℤ) : (zpowC prim N x e).Ok := by
  unfold zpowC
  refine Comp.ok_bind ?_ fun _ => ok_modpowC prim _ _ _
  split
  · exact ok_modC' prim _ _
  · exact ok_invModC prim _ _

theorem ok_halfSumC (l : List ℤ) : (halfSumC prim l).Ok :=
  Comp.ok_bind (ok_sumC prim _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

theorem ok_prodModC (N : ℕ) (l : List ℤ) : (prodModC prim N l).Ok :=
  Comp.ok_iterate (fun _ _ => ok_mulModC prim _ _ _) _ _

theorem ok_hornModC (N : ℕ) (β : ℤ[X]) (t : ℤ) : (hornModC prim N β t).Ok :=
  Comp.ok_iterate (fun _ _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => ok_modC' prim _ _) _ _

theorem ok_gamInvC (m : ℤ) (ι : Side) (ab : ℤ × ℤ) : (gamInvC prim σ m ι ab).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_subC _ _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => ok_invModC prim _ _

theorem ok_sideYC (m : ℤ) (rs : List PRel) (ι : Side) (β : ℤ[X]) : (sideYC prim σ m rs ι β).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (ok_hornModC prim _ _ _) fun _ =>
    Comp.ok_bind (ok_fdC prim _ _ _) fun _ => Comp.ok_bind (ok_invModC prim _ _) fun _ =>
    Comp.ok_bind (ok_listC (fun _ => ok_gamInvC prim σ _ _ _) _) fun _ => ok_prodModC prim _ _

theorem ok_primeYC (rs : List PRel) (p : ℕ) : (primeYC prim (P := P) rs p).Ok :=
  Comp.ok_bind (ok_listC (fun _ => Comp.ok_bind (ok_vpC prim _ _) fun _ => Comp.ok_pure _) _)
    fun _ => Comp.ok_bind (ok_halfSumC prim _) fun _ => ok_zpowC prim _ _ _

theorem ok_yC (pl : List ℕ) (rs : List PRel) (β₁ β₂ : ℤ[X]) : (yC prim σ pl rs β₁ β₂).Ok :=
  Comp.ok_bind ⟨σ.C.meas_mNC prim, σ.C.returns_mNC prim⟩ fun _ =>
    Comp.ok_bind (ok_halfSumC prim _) fun _ => Comp.ok_bind (ok_zpowC prim _ _ _) fun _ =>
    Comp.ok_bind (ok_halfSumC prim _) fun _ => Comp.ok_bind (ok_zpowC prim _ _ _) fun _ =>
    Comp.ok_bind (ok_halfSumC prim _) fun _ => Comp.ok_bind (ok_zpowC prim _ _ _) fun _ =>
    Comp.ok_bind (ok_listC (fun _ => ok_primeYC prim _ _) _) fun _ =>
    Comp.ok_bind (ok_sideYC prim σ _ _ _ _) fun _ => Comp.ok_bind (ok_sideYC prim σ _ _ _ _)
      fun _ => ok_prodModC prim _ _

theorem ok_yzComp (pl zs ms : List ℕ) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (lam : Fin 3 → ZMod 2) (β₁ β₂ : ℤ[X]) :
    (yzComp prim σ pl zs ms L xs lam β₁ β₂).Ok := by
  unfold yzComp
  refine Comp.ok_bind (ok_xvecC prim xs lam) fun _ => ?_
  refine Comp.ok_bind (ok_yC prim σ _ _ _ _) fun _ => Comp.ok_bind (prim.ok_gcdC _ _) fun _ =>
    Comp.ok_bind (ok_mulModC prim _ _ _) fun _ => Comp.ok_bind (ok_prodModC prim _ _) fun _ => ?_
  split
  · exact Comp.ok_bind (ok_prodModC prim _ _) fun _ => Comp.ok_bind (prim.ok_subC _ _) fun _ =>
      Comp.ok_bind (prim.ok_gcdC _ _) fun _ => Comp.ok_pure _
  · exact Comp.ok_pure _

/-- Zero error of `yzComp`: a returned `d*` is a proper divisor of `N`. -/
theorem allOut_yzComp (pl zs ms : List ℕ) (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (lam : Fin 3 → ZMod 2) (β₁ β₂ : ℤ[X]) :
    (yzComp prim σ pl zs ms L xs lam β₁ β₂).AllOut (SplitOK P.N) := by
  unfold yzComp
  refine Comp.allOut_bind_any fun _ => ?_
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind_any fun _ => Comp.allOut_ite (fun _ => ?_) fun _ =>
      Comp.allOut_pure (splitOK_fail _)
  refine Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind (allOut_gcdC prim _ _) fun d hd => Comp.allOut_pure ?_
  split_ifs with h
  · exact splitOK_split (proper_of_gcd h hd)
  · exact splitOK_fail _

/-- The stored parity matrix: column `r` is the stored `v_{m_r}` (of length `D_row`). -/
def storedV (acc : List (ℕ × Acc)) (Dr : ℕ) :
    Fin (accList (P := P) acc).length → Fin Dr → ZMod 2 :=
  fun r i => ((acc.map fun x => x.2.2.2).getD r []).getD i 0

/-- **Steps 4–5** of Definition 6.1 (PDF p. 46) on the stored data `D`, the sealed array `zs` and
the `R_tot` accepted records `acc`. The matrix has the `R_tot` stored parity vectors as columns,
of length `D_row = R_tot − 3`, computed once by the §2.1 subtraction (`prim.subC`). -/
@[glue_allow List.map rMove,
  glue_allow Phase.lambdas rConst,
  glue_allow PhaseC.accList rMove,
  glue_allow PhaseC.storedV rMove]
noncomputable def step45C [StatedStepCosts prim.C] (D : SetupData P) (zs : List ℕ)
    (acc : List (ℕ × Acc)) :
    Comp (DOut Bool) :=
  let L := accList (P := P) acc
  prim.subC (D.2.1.1 : ℤ) 3 >>=ᶜ fun dr =>
  gaussC prim (storedV acc dr.toNat) >>=ᶜ fun ok => match ok with
  | none => Comp.pure .fail
  | some xs => Comp.iterate (lamPass prim D.1 L xs) lambdas none >>=ᶜ fun found => match found with
    | none => Comp.pure .fail
    | some (lam, (β₁, β₂)) => yzComp prim D.1 D.2.2.1 zs (acc.map Prod.fst) L xs lam β₁ β₂

theorem ok_step45C [StatedStepCosts prim.C] (D : SetupData P) (zs : List ℕ) (acc : List (ℕ × Acc)) :
    (step45C prim D zs acc).Ok := by
  unfold step45C
  refine Comp.ok_bind (prim.ok_subC _ _) fun dr => ?_
  refine Comp.ok_bind (ok_gaussC prim _) fun ok => ?_
  rcases ok with _ | xs
  · exact Comp.ok_pure _
  refine Comp.ok_bind (Comp.ok_iterate (ok_lamPass prim D.1 _ xs) _ _) fun found => ?_
  rcases found with _ | ⟨lam, β₁, β₂⟩
  · exact Comp.ok_pure _
  · exact ok_yzComp prim D.1 _ _ _ _ _ _ _ _

theorem allOut_step45C [StatedStepCosts prim.C] (D : SetupData P) (zs : List ℕ)
    (acc : List (ℕ × Acc)) :
    (step45C prim D zs acc).AllOut (SplitOK P.N) := by
  unfold step45C
  refine Comp.allOut_bind_any fun dr => ?_
  refine Comp.allOut_bind_any fun ok => ?_
  rcases ok with _ | xs
  · exact Comp.allOut_pure (splitOK_fail _)
  refine Comp.allOut_bind_any fun found => ?_
  rcases found with _ | ⟨lam, β₁, β₂⟩
  · exact Comp.allOut_pure (splitOK_fail _)
  · exact allOut_yzComp prim D.1 _ _ _ _ _ _ _ _

/-! ### The outer phase -/

variable (P) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- **One outer phase of `SingleSplit(N)`** (Definition 6.1, Steps 1–5, PDF pp. 45–46) for the
parameters `P` of `N = P.N` and the recursive `Factor` `fac`: `some d` returns the divisor `d`,
`none` restarts the phase (the paper's "restart"; a timeout of any capped draw restarts it,
p. 45). -/
noncomputable def phaseC [StatedStepCosts prim.C] : Comp (Option ℕ) :=
  Comp.bindDC (setupC prim P) (fun D => Comp.bindDC (step3C prim fac D) fun za =>
    step45C prim D za.1 za.2) >>=ᶜ fun o => Comp.pure (match o with
      | .split d => some d
      | _ => none)

/-- **The outer phase returns a value on every coin sequence and is measurable**, given that
`Factor` does on every input. -/
theorem ok_phaseC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) : (phaseC prim P fac).Ok :=
  Comp.ok_bind (Comp.ok_bindDC (ok_setupC prim P) fun D =>
    Comp.ok_bindDC (ok_step3C prim fac hfac D) fun _ => ok_step45C prim D _ _) fun _ =>
      Comp.ok_pure _

/-- **Zero error** (PDF p. 46, proof of Theorem 1.1, Step 1: "ensuring zero error"): on every coin
sequence, a divisor the outer phase returns is a proper divisor of `N`. -/
theorem phaseC_proper [StatedStepCosts prim.C] (ω : ℕ → Bool) (d : ℕ)
    (h : (phaseC prim P fac).out ω = some (some d)) :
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
