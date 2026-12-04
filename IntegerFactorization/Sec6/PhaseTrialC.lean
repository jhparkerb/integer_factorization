module

public import IntegerFactorization.Sec6.PhaseSetupC
public import IntegerFactorization.Sec6.LagrangeGaussComp
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# Definition 6.1, Step 3, over `Comp` (PDF pp. 45–46)

Step 3 (PDF p. 45): "*Blinded relation collection and descent.* Set
`M_cap := ⌈8R_tot exp(3.1 Λ̂_{1/3})⌉`. For `m = 1, …, M_cap` (stopping early once `R_tot`
relations have been accepted):

(a) Draw `z_m ∼ Unif({1, …, N − 1})`. If `g* := gcd(z_m, N) > 1`, return `g*` (note
`1 < g* < N`). Store `z_m ∈ G_N` in a sealed array not read until Step 5, and compute
`w_m := z_m² mod N`.

(b) *Blind smoothing of `w_m`.* Run Lagrange–Gauss reduction (Proposition 2.3(1)) on
`L_{w_m} = {(x, y) ∈ ℤ² : x ≡ w_m y (mod N)}` to find a shortest nonzero vector `(x₁, y₁)` with
`x₁ > 0`. Compute `g* := gcd(x₁, N)` and `g*′ := gcd(y₁, N)`, returning either if it lies in
`(1, N)`. Check `2 ≤ x₁, y₁ ≤ ⌊½√N⌋` and `g* = g*′ = 1` (else reject `m`). Call `Factor(x₁)` and
`Factor(y₁)`, and verify that `x₁ = ∏_{q₀ ∈ A_m} q₀` and `y₁ = ∏_{q₀ ∈ B_m} q₀` for disjoint
`r₀`-element sets `A_m, B_m ⊆ P₀(g₀, g₁)` disjoint from `{p : p ∣ c_{1,d} c_{2,d}}` (else reject
`m`).

(c) *Tree descent and sign assembly.* For each `q₀ ∈ A_m ∪ B_m`, run `DescentTree(q₀)`
(Definition 4.5; if `SPLIT(g*)` is returned, verify and return `g*`; if `FAIL` is returned,
abort and reject `m`). If all `2r₀` trees succeed, accept `m`: assign sign `σ = +1` to each root
`q₀ ∈ A_m` … and `σ = −1` to each root `q₀ ∈ B_m` … Record these lists, the integer exponents
`e_{m,1}, e_{m,2}, e_{m,g}, (u_{m,p})_{p ≤ B} ∈ ℤ` satisfying (6.1) and the parity vector
`v_m ∈ 𝔽₂^{D_row}` consisting of `(e_{m,1}, e_{m,2}, e_{m,g}) mod 2`, `(u_{m,p} mod 2)_{p ≤ B}`,
`(∑_ν l_{𝔭,A_ι}(γ_ι(a_{m,ι,ν}, b_{m,ι,ν})) mod 2)_{𝔭 ∈ F_ι(B)}` (read directly via Lemma 5.1(1)),
and `(1_{∏_ν χ_{ℓ_{ι,j}, s_{ι,j}}(γ_ι(a_{m,ι,ν}, b_{m,ι,ν})) = −1})_{ι, j}`.

If fewer than `R_tot` trials are accepted after `m = M_cap`, restart the outer phase."

(PDF p. 46 for the part of (c) after "assign sign".)

`M_cap` is `R_tot · M_cf` (`Phase.Mcap`, deviation (c) of `docs/DEVIATIONS.md`;
`≥ ⌈8R_tot exp(3.1Λ̂_{1/3})⌉`, `Phase.Mcap_ge`).

## Charges
* the draw of `z_m`: the §2.1 uniform primitive on `{0, …, N − 2}` capped at `⌈10(L̂₁+1)²⌉`
  attempts (p. 45: "capping every elementary uniform-integer draw"), then `z_m = u + 1` (§2.1
  `add`); a timeout restarts the phase (p. 45: "restarting on timeout");
* `gcd`s by §2.1 `xgcd`; `w_m = z_m² mod N` by §2.1 `mul` and `divmod`;
* Lagrange–Gauss within the stated cost of Proposition 2.3(1) (`lgOutC`,
  Sec6/LagrangeGaussComp.lean);
* `⌊½√N⌋` once per phase (`sqrtHalfC`, Sec6/DescentTreeComp.lean, paper silent);
* `Factor(x₁)`, `Factor(y₁)`: the recursive call `fac` (Theorem 1.1's induction supplies it);
* the verification: `∏ q₀` by §2.1 `mul` (`prodC`), `q₀ ∤ 3Ng₀g₁` and `q₀ ∤ c_{1,d}c_{2,d}` by
  §2.1 `mul` (the products) and `divmod` (`dvdC`); the other conditions (`r₀` elements, disjoint,
  `Q₀/2 < q₀ ≤ Q₀`, exponents `1`) are comparisons, not charged (the paper charges none);
* `DescentTree(q₀)`: `descentTreeC` (Definition 4.5 with the paper's caps); a returned split is
  verified by §2.1 `divmod` (`dvdC`) and comparisons;
* the sign assembly is not charged (signs and negations, which the paper does not charge); the
  parity vector is paper silent (pp. 46, 48–49 state no cost for it) and is computed by §2.1
  primitives (`parityC`): the exponents are sums (§2.1 `add`); `v_p(n_rat)` by repeated division
  (`vcapC`, §2.1 `divmod`); `l_{𝔭,A_ι}(γ_ι(a, b))` read via Lemma 5.1(1) as `v_p(f_ι(a, b))` when
  `p ∣ f_ι(a, b)` and `s ≡ c_{ι,d} a b⁻¹ (mod p)`, else `0` (`f_ι(a, b)` by Horner `fC`, the
  residue by `resC`, §2.1 `xgcd`, `mul`, `divmod`); the characters `χ_{ℓ,s}(γ_ι(a, b))` are the
  Legendre symbols `((c_{ι,d} a − b s)/ℓ)` (Lemma 5.1(3), PDF p. 41), each by Euler's criterion
  with the §2.1 `modpow` (and `mul`, `add`, `divmod`); the product of the signs is not charged.
  **Reported** (docs/costs.md §C).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open Phase

namespace PhaseC

/-- A successful descent's output without the factorizations (the relation data of Step 3(c)). -/
def treeRel (t : TreeOut) : DescRel := ⟨t.a0, t.nrat, t.nodes.map fun n => ⟨n.side, n.a, n.σ⟩⟩

/-- The accepted relation `(A_m, B_m, trees)`. -/
def relOf (A B : List ℕ) (ts : List (ℕ × TreeOut)) : PRel :=
  ⟨A.toFinset, B.toFinset, ts.map fun x => (x.1, treeRel x.2)⟩

/-! ### Small loops built from §2.1 primitives -/

variable (prim : Primitives)

/-- One pass of `sumC`: `acc ← acc + x` (§2.1 `add`). -/
noncomputable def sumPass (x acc : ℤ) : Comp ℤ := (prim.add acc x).run

/-- `∑ l` by §2.1 additions (an overwrite loop). -/
noncomputable def sumC (l : List ℤ) : Comp ℤ := Comp.iterate (sumPass prim) l 0

theorem ok_sumC (l : List ℤ) : (sumC prim l).Ok :=
  Comp.ok_iterate (fun _ _ => DetCost.ok_run _) l 0

/-- One pass of `listC`: append `f x`. -/
@[glue_allow HAppend.hAppend@List rMove]
noncomputable def listPass {γ β : Type} [Sized β] (f : γ → Comp β) (x : γ) (acc : List β) :
    Comp (List β) :=
  f x >>=ᶜ fun b => Comp.pure (acc ++ [b])

/-- `[f x | x ∈ l]`, each value by the computation `f x` (an overwrite loop on the list built so
far; the loop counter is not charged). -/
noncomputable def listC {γ β : Type} [Sized β] (f : γ → Comp β) (l : List γ) : Comp (List β) :=
  Comp.iterate (listPass f) l []

theorem ok_listC {γ β : Type} [Sized β] {f : γ → Comp β} (h : ∀ x, (f x).Ok) (l : List γ) :
    (listC f l).Ok :=
  Comp.ok_iterate (fun x _ => Comp.ok_bind (h x) fun _ => Comp.ok_pure _) l []

/-- `v_p(n)` by repeated division (`vcapC`, at most `lg |n|` passes, each one §2.1 `divmod`);
`0` for `n = 0` (the zero test is not charged). -/
@[glue_allow lg rCount]
noncomputable def vpC (p : ℕ) (n : ℤ) : Comp ℕ :=
  if n = 0 then Comp.pure 0 else prim.vcapC p (lg n.natAbs) n 0

theorem ok_vpC (p : ℕ) (n : ℤ) : (vpC prim p n).Ok := by
  unfold vpC
  split
  · exact Comp.ok_pure _
  · exact prim.ok_vcapC _ _ _ _

/-- The Legendre symbol `(t/ℓ)` by Euler's criterion: `t mod ℓ` (§2.1 `divmod`), `(ℓ − 1)/2`
(§2.1 `add`, `divmod`), `(t mod ℓ)^{(ℓ−1)/2} mod ℓ` (§2.1 `modpow`); the result `1`, `0`, `ℓ − 1`
is read as `1`, `0`, `−1` (comparisons, not charged). The `dite` only supplies `ℓ ≥ 2` to the
primitive. -/
noncomputable def legC (t : ℤ) (ℓ : ℕ) : Comp ℤ :=
  prim.divC t ℓ >>=ᶜ fun qr => prim.subC ℓ 1 >>=ᶜ fun l1 => prim.divC l1 2 >>=ᶜ fun e =>
    if h : 2 ≤ ℓ ∧ qr.2.toNat < ℓ then
      (prim.modpow qr.2.toNat e.1.toNat ℓ h.1 h.2).run >>=ᶜ fun r =>
        Comp.pure (if r = 1 then 1 else if r = 0 then 0 else -1)
    else Comp.pure 0

theorem ok_legC (t : ℤ) (ℓ : ℕ) : (legC prim t ℓ).Ok := by
  unfold legC
  refine Comp.ok_bind (prim.ok_divC _ _) fun _ => Comp.ok_bind (prim.ok_subC _ _) fun _ =>
    Comp.ok_bind (prim.ok_divC _ _) fun _ => ?_
  split
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _
  · exact Comp.ok_pure _

/-! ### The parity vector of an accepted relation (Step 3(c)) -/

variable {P : Params} (σ : Setup P)

/-- `l_{𝔭,A_ι}(γ_ι(a, b))` for `𝔭 = (p, θ_ι − s)` read via Lemma 5.1(1): `n = f_ι(a, b)` (Horner,
`fC`); if `p ∣ n` (`dvdC`) and `s = c_{ι,d} a b⁻¹ mod p` (`mul`, `resC`), `v_p(n)` (`vpC`), else
`0`. -/
noncomputable def lvalC (ι : Side) (ps : ℕ × ℕ) (w : ℤ × ℤ) : Comp ℤ :=
  σ.X.fC prim ι w >>=ᶜ fun n => prim.dvdC ps.1 n >>=ᶜ fun b =>
    if b then (prim.mul (cdS σ ι) w.1).run >>=ᶜ fun ca => prim.resC ca w.2 ps.1 >>=ᶜ fun r =>
      if r = ps.2 then vpC prim ps.1 n >>=ᶜ fun v => Comp.pure (v : ℤ) else Comp.pure 0
    else Comp.pure 0

theorem ok_lvalC (ι : Side) (ps : ℕ × ℕ) (w : ℤ × ℤ) : (lvalC prim σ ι ps w).Ok := by
  unfold lvalC
  refine Comp.ok_bind (σ.X.ok_fC prim _ _) fun _ => Comp.ok_bind (prim.ok_dvdC _ _) fun b => ?_
  split
  · refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_resC _ _ _) fun _ => ?_
    split
    · exact Comp.ok_bind (ok_vpC prim _ _) fun _ => Comp.ok_pure _
    · exact Comp.ok_pure _
  · exact Comp.ok_pure _

/-- The `𝔭`-coordinate of side `ι`: `(∑_ν l_{𝔭,A_ι}(γ_ι(a_ν, b_ν))) mod 2` over the side's pairs
`xs` (`sumC`). -/
@[glue_allow Int.cast@ZMod rSign]
noncomputable def fbEntryC (ι : Side) (xs : List ((ℤ × ℤ) × ℤ)) (ps : ℕ × ℕ) : Comp (ZMod 2) :=
  listC (fun x => lvalC prim σ ι ps x.1) xs >>=ᶜ fun ls => sumC prim ls >>=ᶜ fun t =>
    Comp.pure (t : ZMod 2)

theorem ok_fbEntryC (ι : Side) (xs : List ((ℤ × ℤ) × ℤ)) (ps : ℕ × ℕ) :
    (fbEntryC prim σ ι xs ps).Ok :=
  Comp.ok_bind (ok_listC (fun _ => ok_lvalC prim σ _ _ _) _) fun _ =>
    Comp.ok_bind (ok_sumC prim _) fun _ => Comp.ok_pure _

/-- `χ_{ℓ,s}(γ_ι(a, b)) = ((c_{ι,d} a − b s)/ℓ)` (`mul`, `mul`, subtraction, `legC`). -/
noncomputable def chiC (ι : Side) (ls : ℕ × ℕ) (w : ℤ × ℤ) : Comp ℤ :=
  (prim.mul (cdS σ ι) w.1).run >>=ᶜ fun ca => (prim.mul w.2 ls.2).run >>=ᶜ fun bs =>
    prim.subC ca bs >>=ᶜ fun t => legC prim t ls.1

theorem ok_chiC (ι : Side) (ls : ℕ × ℕ) (w : ℤ × ℤ) : (chiC prim σ ι ls w).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_subC _ _) fun _ => ok_legC prim _ _

/-- The character coordinate `1_{∏_ν χ_{ℓ,s}(γ_ι(a_ν, b_ν)) = −1}` (the product of the signs is
not charged). -/
@[glue_allow List.prod rSign]
noncomputable def chEntryC (ι : Side) (xs : List ((ℤ × ℤ) × ℤ)) (ls : ℕ × ℕ) : Comp (ZMod 2) :=
  listC (fun x => chiC prim σ ι ls x.1) xs >>=ᶜ fun cs =>
    Comp.pure (if cs.prod = -1 then 1 else 0)

theorem ok_chEntryC (ι : Side) (xs : List ((ℤ × ℤ) × ℤ)) (ls : ℕ × ℕ) :
    (chEntryC prim σ ι xs ls).Ok :=
  Comp.ok_bind (ok_listC (fun _ => ok_chiC prim σ _ _ _) _) fun _ => Comp.ok_pure _

/-- The terms of `e_{m,ι}` (Phase.cdExponent): `−σ₀` for the root on side 1, `±σ₀σ_par` for the
nodes. -/
def cdExponentTerms (r : PRel) (ι : Side) : List ℤ :=
  r.trees.flatMap fun x =>
    let σ₀ : ℤ := if x.1 ∈ r.A then 1 else -1
    [if ι = .one then -σ₀ else 0] ++
      x.2.nodes.map fun nd => if nd.side = ι then σ₀ * nd.σ else -(σ₀ * nd.σ)

/-- The terms of `e_{m,g}` (Phase.expG). -/
def expGTerms (r : PRel) : List ℤ := r.trees.map fun x => if x.1 ∈ r.A then (1 : ℤ) else -1

/-- `u_{m,p} mod 2` (Phase.expU): `v_p(|n_rat|)` per tree (`vpC`), signed (not charged), summed. -/
@[glue_allow Finset.decidableMem rTest,
  glue_allow HMul.hMul@Int rSign,
  glue_allow Int.cast@ZMod rSign]
noncomputable def uEntryC (r : PRel) (p : ℕ) : Comp (ZMod 2) :=
  listC (fun x : ℕ × DescRel => vpC prim p x.2.nrat.natAbs >>=ᶜ fun v =>
      Comp.pure (-(if x.1 ∈ r.A then (1 : ℤ) else -1) * v)) r.trees >>=ᶜ fun ts =>
    sumC prim ts >>=ᶜ fun t => Comp.pure (t : ZMod 2)

theorem ok_uEntryC (r : PRel) (p : ℕ) : (uEntryC prim r p).Ok :=
  Comp.ok_bind (ok_listC (fun _ => Comp.ok_bind (ok_vpC prim _ _) fun _ => Comp.ok_pure _) _)
    fun _ => Comp.ok_bind (ok_sumC prim _) fun _ => Comp.ok_pure _

/-- A sum read off mod 2. -/
@[glue_allow Int.cast@ZMod rSign]
noncomputable def sum2C (l : List ℤ) : Comp (ZMod 2) :=
  sumC prim l >>=ᶜ fun t => Comp.pure (t : ZMod 2)

theorem ok_sum2C (l : List ℤ) : (sum2C prim l).Ok :=
  Comp.ok_bind (ok_sumC prim _) fun _ => Comp.ok_pure _

/-- **The parity vector `v_m`** of an accepted relation `r` (Step 3(c), PDF p. 46), in the
coordinate order of `Phase.parity`: `(e_{m,1}, e_{m,2}, e_{m,g}) mod 2`, `(u_{m,p} mod 2)_{p ≤ B}`
over the stored primes `ps`, the `F₁(B)` and `F₂(B)` coordinates over the stored factor bases,
and the `2L_ch` character coordinates. -/
@[glue_allow HAppend.hAppend@List rMove,
  glue_allow List.ofFn rMove,
  glue_allow Phase.sideList rSign,
  glue_allow PhaseC.cdExponentTerms rSign,
  glue_allow PhaseC.expGTerms rSign]
noncomputable def parityC (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) (r : PRel) :
    Comp (List (ZMod 2)) :=
  sum2C prim (cdExponentTerms r .one) >>=ᶜ fun e₁ => sum2C prim
      (cdExponentTerms r .two) >>=ᶜ fun e₂ =>
  sum2C prim (expGTerms r) >>=ᶜ fun eg =>
  listC (uEntryC prim r) ps >>=ᶜ fun us =>
  listC (fbEntryC prim σ .one (sideList r .one)) fb₁ >>=ᶜ fun l₁ =>
  listC (fbEntryC prim σ .two (sideList r .two)) fb₂ >>=ᶜ fun l₂ =>
  listC (chEntryC prim σ .one (sideList r .one)) (List.ofFn σ.ch₁) >>=ᶜ fun x₁ =>
  listC (chEntryC prim σ .two (sideList r .two)) (List.ofFn σ.ch₂) >>=ᶜ fun x₂ =>
    Comp.pure ([e₁, e₂, eg] ++ us ++ l₁ ++ l₂ ++ x₁ ++ x₂)

theorem ok_parityC (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) (r : PRel) :
    (parityC prim σ ps fb₁ fb₂ r).Ok := by
  unfold parityC
  refine Comp.ok_bind (ok_sum2C prim _) fun _ => Comp.ok_bind (ok_sum2C prim _) fun _ =>
    Comp.ok_bind (ok_sum2C prim _) fun _ => ?_
  refine Comp.ok_bind (ok_listC (fun _ => ok_uEntryC prim _ _) _) fun _ => ?_
  refine Comp.ok_bind (ok_listC (fun _ => ok_fbEntryC prim σ _ _ _) _) fun _ => ?_
  refine Comp.ok_bind (ok_listC (fun _ => ok_fbEntryC prim σ _ _ _) _) fun _ => ?_
  refine Comp.ok_bind (ok_listC (fun _ => ok_chEntryC prim σ _ _ _) _) fun _ => ?_
  exact Comp.ok_bind (ok_listC (fun _ => ok_chEntryC prim σ _ _ _) _) fun _ => Comp.ok_pure _

/-! ### One trial (Step 3(a)–(c)) -/

/-- An accepted trial's record: `w_m`, `(A_m, B_m)` (as the lists `Factor` returned), the trees
`(q₀, DescentTree(q₀))`, and the parity vector `v_m`. -/
abbrev Acc := ℕ × ((List ℕ × List ℕ) × List (ℕ × TreeOut)) × List (ZMod 2)

/-- The outcome of one trial: restart the phase (a capped draw timed out), return a split, reject
`m` (with `z_m`, which is stored in the sealed array), or accept `m`. -/
inductive TrOut
  | restart
  | split (g : ℕ)
  | reject (z : ℕ)
  | accept (z : ℕ) (a : Acc)

instance : Sized TrOut :=
  ⟨fun o => match o with
    | .restart => 1
    | .split g => 1 + Sized.bits g
    | .reject z => 1 + Sized.bits z
    | .accept z a => 1 + Sized.bits z + Sized.bits a⟩

/-- The draw of `z_m ∼ Unif({1, …, N − 1})` from the bound `K = N − 1`: `u ∼ Unif({0, …, K − 1})`
by the §2.1 uniform primitive capped at `⌈10(L̂₁+1)²⌉` attempts (`none` on timeout), and
`z_m = u + 1` (§2.1 `add`). -/
noncomputable def drawZTail (K : ℕ) : Comp (Option ℕ) :=
  prim.drawU K P.Tel >>=ᶜ fun o => match o with
  | none => Comp.pure none
  | some u => (prim.add u 1).run >>=ᶜ fun z => Comp.pure (some z.toNat)

/-- `z_m ∼ Unif({1, …, N − 1})`: the bound `N − 1` by the §2.1 subtraction (`prim.subC`), then
`drawZTail`. -/
noncomputable def drawZC : Comp (Option ℕ) :=
  prim.subC (P.N : ℤ) 1 >>=ᶜ fun nm => drawZTail prim (P := P) nm.toNat

theorem ok_drawZTail (K : ℕ) : (drawZTail prim (P := P) K).Ok := by
  unfold drawZTail
  refine Comp.ok_bind (prim.ok_drawU _ _) fun o => ?_
  rcases o with _ | u
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

theorem ok_drawZC : (drawZC prim (P := P)).Ok :=
  Comp.ok_bind (prim.ok_subC _ _) fun _ => ok_drawZTail prim _

/-- `w_m = z_m² mod N` (§2.1 `mul`, `divmod`). -/
noncomputable def sqModC (z : ℕ) : Comp ℕ :=
  (prim.mul z z).run >>=ᶜ fun zz => prim.divC zz P.N >>=ᶜ fun qr => Comp.pure qr.2.toNat

theorem ok_sqModC (z : ℕ) : (sqModC prim (P := P) z).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_divC _ _) fun _ => Comp.ok_pure _

/-- The shape conditions of Step 3(b)'s verification that need no arithmetic: every exponent of
the factorizations is `1`, `|A| = |B| = r₀`, `A`, `B` disjoint with distinct elements, and every
`q₀ ∈ (Q₀/2, Q₀]`. -/
def RelShape (P : Params) (fa fb : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ fa ++ fb, e.2 = 1) ∧ fa.length = P.r0 ∧ fb.length = P.r0 ∧
    (fa.map Prod.fst ++ fb.map Prod.fst).Nodup ∧
    ∀ q ∈ fa.map Prod.fst ++ fb.map Prod.fst, P.Q0 / 2 < q ∧ q ≤ P.Q0

/-- `RelShape` is decided by comparisons, counts and equality tests on the stored lists (the
conjunction of its clauses), not by classical choice. -/
instance (P : Params) (fa fb : List (ℕ × ℕ)) : Decidable (RelShape P fa fb) := instDecidableAnd

/-- Step 3(b)'s verification on `(x₁, y₁)` and the factorizations `fa`, `fb` returned by
`Factor`: `x₁ = ∏_{q₀ ∈ A} q₀`, `y₁ = ∏_{q₀ ∈ B} q₀` (`prodC`), `q₀ ∤ 3Ng₀g₁` and
`q₀ ∤ c_{1,d}c_{2,d}` (`mul`, `dvdC`), and `RelShape`. -/
@[glue_allow HAppend.hAppend@List rMove,
  glue_allow List.map rMove,
  glue_allow PhaseC.instDecidableRelShape rRelShape]
noncomputable def relCheckC (v : ℤ × ℤ) (fa fb : List (ℕ × ℕ)) : Comp Bool :=
  let qs := fa.map Prod.fst ++ fb.map Prod.fst
  prim.prodC (fun e : ℕ × ℕ => Comp.pure (e.1 : ℤ)) fa 1 >>=ᶜ fun px =>
  prim.prodC (fun e : ℕ × ℕ => Comp.pure (e.1 : ℤ)) fb 1 >>=ᶜ fun py =>
  (prim.mul 3 P.N).run >>=ᶜ fun t₁ => (prim.mul t₁ σ.C.g₀).run >>=ᶜ fun t₂ =>
  (prim.mul t₂ σ.C.g₁).run >>=ᶜ fun t =>
  (prim.mul (cdS σ .one) (cdS σ .two)).run >>=ᶜ fun cc =>
  Comp.anyC (fun q : ℕ => prim.dvdC q t) qs >>=ᶜ fun b₁ =>
  Comp.anyC (fun q : ℕ => prim.dvdC q cc) qs >>=ᶜ fun b₂ =>
    Comp.pure (decide (px = v.1 ∧ py = v.2 ∧ b₁ = false ∧ b₂ = false ∧ RelShape P fa fb))

theorem ok_relCheckC (v : ℤ × ℤ) (fa fb : List (ℕ × ℕ)) : (relCheckC prim σ v fa fb).Ok := by
  unfold relCheckC
  refine Comp.ok_bind (prim.ok_prodC (fun _ => Comp.ok_pure _) _ _) fun _ =>
    Comp.ok_bind (prim.ok_prodC (fun _ => Comp.ok_pure _) _ _) fun _ => ?_
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
  exact Comp.ok_bind (Comp.ok_anyC (fun _ => prim.ok_dvdC _ _) _) fun _ =>
    Comp.ok_bind (Comp.ok_anyC (fun _ => prim.ok_dvdC _ _) _) fun _ => Comp.ok_pure _

variable (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- `DescentTree(q₀)` for `q₀ ∈ A_m ∪ B_m` in order, stopping at the first `FAIL` or `SPLIT`. -/
noncomputable def treesC [StatedStepCosts prim.C]
    (qs : List ℕ) : Comp (DOut (List (ℕ × TreeOut))) :=
  Comp.seqC (fun q => Comp.bindDC (σ.X.descentTreeC prim fac q) fun t =>
    Comp.pure (.ok [(q, t)])) qs

theorem ok_treesC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok)
    (qs : List ℕ) : (treesC prim σ fac qs).Ok :=
  Comp.ok_seqC (fun _ => Comp.ok_bindDC (σ.X.ok_descentTreeC prim hfac _) fun _ =>
    Comp.ok_pure _) qs

/-- **One trial** `m` of Step 3 (PDF pp. 45–46), with `s = ⌊½√N⌋` and the stored primes and factor
bases `D`. The check `g* < N` after `g* = gcd(z_m, N) > 1` is the paper's note `1 < g* < N`
(true whenever `1 ≤ z_m ≤ N − 1`); it is a comparison, not charged. -/
@[glue_allow HAppend.hAppend@List rMove, glue_allow List.map rMove, glue_allow PhaseC.relOf rMove]
noncomputable def trialC [StatedStepCosts prim.C] (s : ℤ) (ps : List ℕ)
    (fb₁ fb₂ : List (ℕ × ℕ)) : Comp TrOut :=
  let N := P.N
  drawZC prim (P := P) >>=ᶜ fun oz => match oz with
  | none => Comp.pure .restart
  | some z => prim.gcdC z N >>=ᶜ fun g =>
    if 1 < g ∧ g < N then Comp.pure (.split g) else if 1 < g then Comp.pure .restart else
    sqModC prim (P := P) z >>=ᶜ fun w => prim.lgOutC N w >>=ᶜ fun v =>
    prim.gcdC v.1 N >>=ᶜ fun g₁ => prim.gcdC v.2 N >>=ᶜ fun g₂ =>
    if 1 < g₁ ∧ g₁ < N then Comp.pure (.split g₁) else
    if 1 < g₂ ∧ g₂ < N then Comp.pure (.split g₂) else
    if ¬ (2 ≤ v.1 ∧ v.1 ≤ s ∧ 2 ≤ v.2 ∧ v.2 ≤ s ∧ g₁ = 1 ∧ g₂ = 1) then
      Comp.pure (.reject z) else
    fac v.1.toNat >>=ᶜ fun fa => fac v.2.toNat >>=ᶜ fun fb =>
    relCheckC prim σ v fa fb >>=ᶜ fun ok => if ok = false then Comp.pure (.reject z) else
    treesC prim σ fac (fa.map Prod.fst ++ fb.map Prod.fst) >>=ᶜ fun o => match o with
    | .fail => Comp.pure (.reject z)
    | .split d => prim.dvdC d N >>=ᶜ fun b =>
        if b = true ∧ 1 < d ∧ d < N then Comp.pure (.split d) else Comp.pure (.reject z)
    | .ok ts =>
      parityC prim σ ps fb₁ fb₂ (relOf (fa.map Prod.fst) (fb.map Prod.fst) ts) >>=ᶜ fun pv =>
        Comp.pure (.accept z (w, ((fa.map Prod.fst, fb.map Prod.fst), ts), pv))

theorem ok_trialC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) (s : ℤ) (ps : List ℕ)
    (fb₁ fb₂ : List (ℕ × ℕ)) :
    (trialC prim σ fac s ps fb₁ fb₂).Ok := by
  unfold trialC
  refine Comp.ok_bind (ok_drawZC prim) fun oz => ?_
  rcases oz with _ | z
  · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_gcdC _ _) fun g => ?_
  split
  · exact Comp.ok_pure _
  split
  · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_sqModC prim z) fun w => ?_
  refine Comp.ok_bind ⟨prim.meas_lgOutC _ _, prim.returns_lgOutC _ _⟩ fun v => ?_
  refine Comp.ok_bind (prim.ok_gcdC _ _) fun g₁ => Comp.ok_bind (prim.ok_gcdC _ _) fun g₂ => ?_
  split
  · exact Comp.ok_pure _
  split
  · exact Comp.ok_pure _
  split
  · exact Comp.ok_pure _
  refine Comp.ok_bind (hfac _) fun fa => Comp.ok_bind (hfac _) fun fb => ?_
  refine Comp.ok_bind (ok_relCheckC prim σ _ _ _) fun ok => ?_
  split
  · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_treesC prim σ fac hfac _) fun o => ?_
  rcases o with _ | d | ts
  · exact Comp.ok_pure _
  · refine Comp.ok_bind (prim.ok_dvdC _ _) fun b => ?_
    split
    · exact Comp.ok_pure _
    · exact Comp.ok_pure _
  · exact Comp.ok_bind (ok_parityC prim σ _ _ _ _) fun _ => Comp.ok_pure _

/-- A trial is zero-error: every split it returns is a proper divisor of `N`. -/
def TrSplitOK (N : ℕ) (o : TrOut) : Prop := ∀ g, o = .split g → Proper N g

theorem allOut_trialC [StatedStepCosts prim.C] (s : ℤ) (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) :
    (trialC prim σ fac s ps fb₁ fb₂).AllOut (TrSplitOK P.N) := by
  have hpure : ∀ o : TrOut, (∀ g, o ≠ .split g) → (Comp.pure o).AllOut (TrSplitOK P.N) :=
    fun o ho => Comp.allOut_pure fun g hg => absurd hg (ho g)
  have hsplit : ∀ g, 1 < g ∧ g < P.N → g ∣ P.N →
      (Comp.pure (TrOut.split g)).AllOut (TrSplitOK P.N) := fun g h hd =>
    Comp.allOut_pure fun g' hg' => by cases hg'; exact proper_of_gcd h hd
  unfold trialC
  refine Comp.allOut_bind_any fun oz => ?_
  rcases oz with _ | z
  · exact hpure _ fun _ h => by cases h
  refine Comp.allOut_bind (allOut_gcdC prim _ _) fun g hg => ?_
  split
  · next h => exact hsplit g h hg
  split
  · exact hpure _ fun _ h => by cases h
  refine Comp.allOut_bind_any fun w => Comp.allOut_bind_any fun v => ?_
  refine Comp.allOut_bind (allOut_gcdC prim _ _) fun g₁ hg₁ =>
    Comp.allOut_bind (allOut_gcdC prim _ _) fun g₂ hg₂ => ?_
  split
  · next h => exact hsplit g₁ h hg₁
  split
  · next h => exact hsplit g₂ h hg₂
  split
  · exact hpure _ fun _ h => by cases h
  refine Comp.allOut_bind_any fun fa => Comp.allOut_bind_any fun fb =>
    Comp.allOut_bind_any fun ok => ?_
  split
  · exact hpure _ fun _ h => by cases h
  refine Comp.allOut_bind_any fun o => ?_
  rcases o with _ | d | ts
  · exact hpure _ fun _ h => by cases h
  · refine Comp.allOut_bind (Comp.allOut_of_out (prim.out_dvdC _ _)) fun b hb => ?_
    split
    · next h =>
      subst hb
      have hd : (d : ℤ) ∣ (P.N : ℤ) := of_decide_eq_true h.1
      exact hsplit d h.2 (Int.ofNat_dvd.1 hd)
    · exact hpure _ fun _ h => by cases h
  · exact Comp.allOut_bind_any fun _ => hpure _ fun _ h => by cases h

/-! ### The collection loop (Step 3) -/

/-- The loop state: `ok (zs, acc)` while running, `zs` the sealed array of the `z_m` drawn so far
and `acc` the accepted trials with their indices `m`; `fail` = restart the phase; `split g`. -/
abbrev LSt := DOut (List ℕ × List (ℕ × Acc))

/-- One pass `m` of Step 3: unless `R_tot` relations have been accepted (or the loop has stopped),
run trial `m` and overwrite the state. -/
@[glue_allow HAppend.hAppend@List rMove, glue_allow List.length rCount]
noncomputable def collectPass [StatedStepCosts prim.C] (s : ℤ) (ps : List ℕ)
    (fb₁ fb₂ : List (ℕ × ℕ)) (R : ℕ) (m : ℕ) :
    LSt → Comp LSt
  | .ok (zs, acc) =>
    if R ≤ acc.length then Comp.pure (.ok (zs, acc)) else
    trialC prim σ fac s ps fb₁ fb₂ >>=ᶜ fun t => match t with
      | .restart => Comp.pure .fail
      | .split g => Comp.pure (.split g)
      | .reject z => Comp.pure (.ok (zs ++ [z], acc))
      | .accept z a => Comp.pure (.ok (zs ++ [z], acc ++ [(m, a)]))
  | .fail => Comp.pure .fail
  | .split g => Comp.pure (.split g)

/-- **Step 3** (PDF pp. 45–46) for the stored data `D` (setup, `(R_tot, M_cap)`, primes and
factor bases): `s = ⌊½√N⌋` (`sqrtHalfC`), then the overwrite loop `collectPass` over
`m = 0, …, M_cap − 1`; "If fewer than `R_tot` trials are accepted after `m = M_cap`, restart the
outer phase." -/
@[glue_allow List.length rCount]
noncomputable def step3C [StatedStepCosts prim.C] (D : SetupData P) : Comp LSt :=
  D.1.X.sqrtHalfC prim >>=ᶜ fun s =>
  Comp.iterate (collectPass prim D.1 fac s D.2.2.1 D.2.2.2.1 D.2.2.2.2 D.2.1.1)
    (List.range D.2.1.2) (.ok ([], [])) >>=ᶜ fun st => match st with
  | .ok (zs, acc) => if acc.length < D.2.1.1 then Comp.pure .fail else Comp.pure (.ok (zs, acc))
  | o => Comp.pure o

theorem ok_collectPass [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) (s : ℤ) (ps : List ℕ)
    (fb₁ fb₂ : List (ℕ × ℕ))
    (R m : ℕ) (st : LSt) : (collectPass prim σ fac s ps fb₁ fb₂ R m st).Ok := by
  rcases st with _ | g | ⟨zs, acc⟩
  · exact Comp.ok_pure _
  · exact Comp.ok_pure _
  · by_cases h : R ≤ acc.length
    · simp only [collectPass, h, ↓reduceIte]; exact Comp.ok_pure _
    · simp only [collectPass, h, ↓reduceIte]
      refine Comp.ok_bind (ok_trialC prim σ fac hfac _ _ _ _) fun t => ?_
      rcases t with _ | g | z | ⟨z, a⟩ <;> exact Comp.ok_pure _

theorem ok_step3C [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok)
    (D : SetupData P) : (step3C prim fac D).Ok := by
  unfold step3C
  refine Comp.ok_bind (D.1.X.ok_sqrtHalfC prim) fun s => ?_
  refine Comp.ok_bind (Comp.ok_iterate (ok_collectPass prim D.1 fac hfac s _ _ _ _) _ _)
    fun st => ?_
  rcases st with _ | g | ⟨zs, acc⟩
  · exact Comp.ok_pure _
  · exact Comp.ok_pure _
  · dsimp only
    split
    · exact Comp.ok_pure _
    · exact Comp.ok_pure _

theorem allOut_collectPass [StatedStepCosts prim.C] (s : ℤ) (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ))
    (R m : ℕ) (st : LSt)
    (hst : SplitOK P.N st) : (collectPass prim σ fac s ps fb₁ fb₂ R m st).AllOut (SplitOK P.N) := by
  rcases st with _ | g | ⟨zs, acc⟩
  · exact Comp.allOut_pure hst
  · exact Comp.allOut_pure hst
  · by_cases h : R ≤ acc.length
    · simp only [collectPass, h, ↓reduceIte]; exact Comp.allOut_pure hst
    · simp only [collectPass, h, ↓reduceIte]
      refine Comp.allOut_bind (allOut_trialC prim σ fac _ _ _ _) fun t ht => ?_
      rcases t with _ | g | z | ⟨z, a⟩
      · exact Comp.allOut_pure (splitOK_fail _)
      · exact Comp.allOut_pure (splitOK_split (ht g rfl))
      · exact Comp.allOut_pure (splitOK_ok _ _)
      · exact Comp.allOut_pure (splitOK_ok _ _)

/-- **Step 3 is zero-error.** -/
theorem allOut_step3C [StatedStepCosts prim.C]
    (D : SetupData P) : (step3C prim fac D).AllOut (SplitOK P.N) := by
  unfold step3C
  refine Comp.allOut_bind_any fun s => ?_
  refine Comp.allOut_bind (Comp.allOut_iterate (fun m st hst =>
    allOut_collectPass prim D.1 fac s _ _ _ _ m st hst) _ _ (splitOK_ok _ _)) fun st hst => ?_
  rcases st with _ | g | ⟨zs, acc⟩
  · exact Comp.allOut_pure hst
  · exact Comp.allOut_pure hst
  · dsimp only
    split
    · exact Comp.allOut_pure (splitOK_fail _)
    · exact Comp.allOut_pure hst

end PhaseC

end IntegerFactorization
