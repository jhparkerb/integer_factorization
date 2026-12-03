import IntegerFactorization.Sec6.TreeLocalCBase
import IntegerFactorization.Sec6.CharSampler
import IntegerFactorization.Sec6.CharTuple
import IntegerFactorization.Sec6.Phase

/-!
# Definition 6.1, Steps 1–2, over `Comp` (PDF p. 45)

Definition 6.1 (PDF p. 45): "Each iteration of the outer-phase loop overwrites its phase
workspace (capping every elementary uniform-integer draw at `⌈10(L̂₁+1)²⌉` attempts and
restarting on timeout) and executes five steps:"

**Step 1** (PDF p. 45): "*Base pair and polynomial setup.* Draw `(g₀, g₁) ∼ Unif(G_box)`
(Lemma 4.3; capped at `⌈10³(L̂₁+1)²⌉` proposals), draw a monic irreducible `h₀ ∈ 𝔽₃[X]` of odd
degree `d` (Section 2.1; capped at `⌈20d(L̂₁+1)²⌉` proposals), and draw `c̃⁽¹⁾, c̃⁽²⁾`
independently from `P_alg` via Lemma 4.2(2) (capping each LLL-box rejection loop at
`⌈10(L̂₁+1)²⌉` proposals), restarting the phase on any timeout. Set `f_ι := f_{c̃⁽ι⁾}`
(`ι = 1, 2`). For `ι ∈ {1, 2}`, compute `g* := gcd(c_{ι,d}, N)` and
`g*′ := gcd(g₁^{d−1} f̃′_ι(c_{ι,d} m_N), N)`; if either lies in `(1, N)`, return it, and if either
equals `N`, restart the phase."

**Step 2** (PDF p. 45): "*Factor base and quadratic characters.* Enumerate all primes `p ≤ B` by
trial division. For each `ι ∈ {1, 2}` and each prime `p ≤ B` with `p ∤ c_{ι,d}`, enumerate all
roots `s ∈ {0, …, p − 1}` of `f̃_ι(s) ≡ 0 (mod p)` to build the degree-1 factor base `F_ι(B)`
(`|F_ι(B)| ≤ dπ(B)`). Sample `2L_ch` character pairs `(ℓ_{ι,j}, s_{ι,j}) ∈ I_ch(ι)`
(`ι ∈ {1, 2}`, `1 ≤ j ≤ L_ch`) via Lemma 5.1(3) (capped at `⌈exp(2Λ̂_{1/3})⌉` proposals and
`⌈20d(L̂₁+1)²⌉` Cantor–Zassenhaus splits; restart on timeout). Set
`D_row := 3 + π(B) + |F₁(B)| + |F₂(B)| + 2L_ch` and `R_tot := D_row + 3`."

The phase's intermediate results are `DOut`: `.fail` is "restart the phase", `.split g` is
"return `g`", `.ok a` continues with `a`.

## Charges
* the draws: `gboxDraw` (Lemma 4.3 with the p. 45 caps, Sec6/GboxDraw.lean), the §2.1 `irredF3`
  primitive capped at `⌈20d(L̂₁+1)²⌉` proposals, `lapSampler` (Lemma 4.2(2), Sec6/LapSampler.lean),
  the character sampler `chDraw` (Lemma 5.1(3), Sec6/CharSampler.lean) `L_ch` times per side
  (`Comp.iidDraw`, Sec6/CharTuple.lean);
* the gcds `g*`, `g*′` by the §2.1 extended Euclidean primitive;
* the value `g₁^{d−1} f̃′_ι(c_{ι,d} m_N)`: the paper states no cost for it (pp. 45, 47–48 state
  costs only for the whole of Step 1); it is the composition of §2.1 primitives that computes it
  (`gateValC`): `m_N` by `xgcd`, `mul`, `divmod` (`mNC`, as in Lemma 4.2(2)'s sampler), `x =
  c_{ι,d} m_N` by `mul`, `f̃′_ι(x)` by Horner from the stored coefficients `c_i` (`fdC`: per
  coefficient `i c_i c_d^{d−1−i}` two `mul`, the Horner step one `mul` and one `add`, the power
  `c_d^{d−1−i}` carried by one `mul`), `g₁^{d−1}` by `d − 1` `mul` (`powC`), and one `mul`
  (docs/costs.md §C).
* the enumeration of the primes `p ≤ B` and of `F₁(B)`, `F₂(B)`: PDF p. 48, "enumerating `F_ι(B)`
  uses `O(dB²(ln N)²)`", and p. 47, "Step 2 uses `O(dB ln N) + L_N(1/3, 4)` space": one charge
  `C d B² (lg N)²` time, `C d B lg N` space, returning the three lists.
* `D_row`, `R_tot`, `M_cap = R_tot · M_cf`: §2.1 additions and one multiplication.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open Phase

namespace PhaseC

/-- A phase outcome is **zero-error** when every split it returns is a proper divisor of `N`. -/
def SplitOK (N : ℕ) {α : Type} (o : DOut α) : Prop := ∀ g, o = .split g → Proper N g

theorem splitOK_fail (N : ℕ) {α : Type} : SplitOK N (DOut.fail : DOut α) := by
  intro g h; cases h

theorem splitOK_ok (N : ℕ) {α : Type} (a : α) : SplitOK N (DOut.ok a) := by
  intro g h; cases h

theorem splitOK_split {N g : ℕ} {α : Type} (h : Proper N g) :
    SplitOK N (DOut.split g : DOut α) := by
  intro g' h'; cases h'; exact h

/-- `bindDC` keeps zero error. -/
theorem allOut_bindDC {α β : Type} [Sized α] {N : ℕ} {c : Comp (DOut α)}
    {f : α → Comp (DOut β)} (hc : c.AllOut (SplitOK N)) (hf : ∀ a, (f a).AllOut (SplitOK N)) :
    (Comp.bindDC c f).AllOut (SplitOK N) := by
  unfold Comp.bindDC
  refine Comp.allOut_bind hc fun o ho => ?_
  rcases o with _ | g | a
  · exact Comp.allOut_pure (splitOK_fail N)
  · exact Comp.allOut_pure (splitOK_split (ho g rfl))
  · exact hf a

theorem proper_of_gcd {N g : ℕ} (h : 1 < g ∧ g < N) (hd : g ∣ N) : Proper N g :=
  ⟨h.1, h.2, hd⟩

/-! ### Step 1 -/

variable (prim : Primitives) (P : Params)

/-- The cap `⌈20d(L̂₁+1)²⌉` on the proposals of the `h₀` draw (Definition 6.1 Step 1, PDF p. 45). -/
noncomputable def Th0 : ℕ := ⌈20 * (P.d : ℝ) * ((P.L1h : ℝ) + 1) ^ 2⌉₊

/-- "draw a monic irreducible `h₀ ∈ 𝔽₃[X]` of odd degree `d` (Section 2.1; capped at
`⌈20d(L̂₁+1)²⌉` proposals)" (PDF p. 45): the §2.1 primitive `irredF3` (p. 8). The `dite` only
supplies `d ≥ 3` to the primitive (a `d < 3` record times out). -/
noncomputable def drawH0 : Comp (Option (Polynomial (ZMod 3))) :=
  if h : 3 ≤ P.d then (prim.irredF3 P.d (Th0 P) h ((Params.d_odd (P := P)))).1 else Comp.pure none

theorem ok_drawH0 : (drawH0 prim P).Ok := by
  unfold drawH0
  split
  · next h =>
    obtain ⟨⟨hm, -, hv⟩, -⟩ := (prim.irredF3 P.d (Th0 P) h ((Params.d_odd (P := P)))).2
    refine ⟨hm, fun ω => ?_⟩
    obtain ⟨v, hv, -⟩ := hv ω
    simp only [Comp.out, Option.map_eq_some_iff] at hv
    obtain ⟨p, hp, -⟩ := hv
    rw [hp]; rfl
  · exact Comp.ok_pure _

/-- The Definition 4.1 context of a base pair `g = (g₀, g₁)` and `h₀`: `h̄ᵢ` are the coefficients
of `h₀` read as integers in `{0, 1, 2}`. -/
noncomputable def ctxOf (g : ℕ × ℕ) (h : Polynomial (ZMod 3)) : PolyCtx :=
  ⟨P, g.1, g.2, fun i => (h.coeff i).val⟩

/-- The integer whose gcd with `N` is `g*′`: `g₁^{d−1} f̃′_ι(c_{ι,d} m_N)`. -/
noncomputable def gateVal (C : PolyCtx) (c : C.Vec) : ℤ :=
  (C.g₁ : ℤ) ^ (C.d - 1) * (Polynomial.derivative (C.ftil c)).eval (C.cd c * C.mN)

/-- The decision of Step 1 on one side from `g*` and `g*′`: "if either lies in `(1, N)`, return
it, and if either equals `N`, restart the phase". -/
def gateRes (N g g' : ℕ) : DOut Bool :=
  if 1 < g ∧ g < N then .split g else if 1 < g' ∧ g' < N then .split g'
  else if g = N ∨ g' = N then .fail else .ok true

/-- The stored coefficient `c_i` of `f_{c̃}` indexed by `ℕ` (`0` past `d`). -/
def cfN (C : PolyCtx) (c : C.Vec) (i : ℕ) : ℤ :=
  if h : i < C.d + 1 then C.coeff c ⟨i, h⟩ else 0

/-- One Horner pass of `fdC` for the index `i` (`1 ≤ i ≤ d − 1`, from the top down) on the state
`(acc, pw)`, `pw = c_d^{d−1−i}`: the coefficient `i c_i pw` of `X^{i−1}` in `f̃′` (two §2.1
`mul`), `acc ← acc · x + i c_i pw` (`mul`, `add`), `pw ← pw · c_d` (`mul`). -/
noncomputable def fdPass (C : PolyCtx) (c : C.Vec) (x : ℤ) (k : ℕ) (st : ℤ × ℤ) :
    Comp (ℤ × ℤ) :=
  (prim.mul (cfN C c (k + 1)) st.2).run >>=ᶜ fun a => (prim.mul ((k : ℤ) + 1) a).run >>=ᶜ fun b =>
    (prim.mul st.1 x).run >>=ᶜ fun y => (prim.add y b).run >>=ᶜ fun acc' =>
    (prim.mul st.2 (C.cd c)).run >>=ᶜ fun pw' => Comp.pure (acc', pw')

/-- `f̃′_ι(x) = d x^{d−1} + ∑_{1 ≤ i < d} i c_i c_d^{d−1−i} x^{i−1}` by Horner from the leading
coefficient `d` (the overwrite loop `fdPass` over `i = d − 1, …, 1`; the loop counter is not
charged). -/
noncomputable def fdC (C : PolyCtx) (c : C.Vec) (x : ℤ) : Comp ℤ :=
  Comp.iterate (fdPass prim C c x) (List.range (C.d - 1)).reverse ((C.d : ℤ), 1) >>=ᶜ fun st =>
    Comp.pure st.1

/-- The value `g₁^{d−1} f̃′_ι(c_{ι,d} m_N)` of Step 1 by §2.1 primitives: `m_N` (`mNC`),
`x = c_{ι,d} m_N` (`mul`), `f̃′_ι(x)` (`fdC`), `g₁^{d−1}` (`powC`), their product (`mul`). -/
noncomputable def gateValC (C : PolyCtx) (c : C.Vec) : Comp ℤ :=
  C.mNC prim >>=ᶜ fun m => (prim.mul (C.cd c) m).run >>=ᶜ fun x => fdC prim C c x >>=ᶜ fun v =>
    prim.powC C.g₁ (C.d - 1) >>=ᶜ fun gp => (prim.mul gp v).run

/-- One pass of `coeffC` on the index `i`: `c_i = c̄_i + 3 c̃_i` (§2.1 `mul`, `add`), appended;
`c̄_i` is the stored `h̄_i` for `i < d` and `top = M + 3W + 1` for `i = d` (the comparison
`i < d` is not charged). -/
noncomputable def coeffPass (C : PolyCtx) (c : C.Vec) (top : ℤ) (i : Fin (C.d + 1))
    (acc : List ℤ) : Comp (List ℤ) :=
  (prim.mul 3 (c i)).run >>=ᶜ fun t =>
    (prim.add (if (i : ℕ) < C.d then (C.hbar i : ℤ) else top) t).run >>=ᶜ fun ci =>
      Comp.pure (acc ++ [ci])

/-- **The coefficient vector `c(c̃) = c̄ + 3c̃`** of `f_{c̃}` (Lemma 4.2(1), PDF p. 28:
`c̄ = (h̄₀, …, h̄_{d−1}, M + 3W + 1)`; Definition 6.1 Step 1, PDF p. 45: "Set `f_ι := f_{c̃⁽ι⁾}`"):
`M + 3W + 1` by `mul`, `add`, `add`, then one `coeffPass` per index `i = 0, …, d`. The setup
stores the result (`Setup.storedBits`), and later steps read it as `PolyCtx.coeff`. -/
noncomputable def coeffC (C : PolyCtx) (c : C.Vec) : Comp (List ℤ) :=
  (prim.mul 3 (C.P.W : ℤ)).run >>=ᶜ fun w3 => (prim.add (C.P.M : ℤ) w3).run >>=ᶜ fun a =>
  (prim.add a 1).run >>=ᶜ fun top =>
    Comp.iterate (coeffPass prim C c top) (List.finRange (C.d + 1)) []

/-- One pass of `ftilC` for the index `k` (from `d − 1` down) on `(acc, pw)`, `pw = c_d^{d−1−k}`:
the coefficient `c_k pw` of `X^k` in `f̃` (§2.1 `mul`) prepended, `pw ← pw · c_d` (`mul`). -/
noncomputable def ftilPass (C : PolyCtx) (c : C.Vec) (k : ℕ) (st : List ℤ × ℤ) :
    Comp (List ℤ × ℤ) :=
  (prim.mul (cfN C c k) st.2).run >>=ᶜ fun a => (prim.mul st.2 (C.cd c)).run >>=ᶜ fun pw' =>
    Comp.pure (a :: st.1, pw')

/-- **The lower coefficients `c_k c_d^{d−1−k}` (`k < d`) of `f̃_ι`** (Section 4: `f̃_ι(X) = X^d +
∑_{i<d} c_i c_d^{d−1−i} X^i`): the overwrite loop `ftilPass` over `k = d − 1, …, 0`, from the
stored `c⁽ι⁾` (the loop counter is not charged). The setup stores the result
(`Setup.storedBits`), and later steps read it as `PolyCtx.ftil`. -/
noncomputable def ftilC (C : PolyCtx) (c : C.Vec) : Comp (List ℤ) :=
  Comp.iterate (ftilPass prim C c) (List.range C.d).reverse ([], 1) >>=ᶜ fun st =>
    Comp.pure st.1

/-- Step 1 on side `ι` (`c = c̃⁽ι⁾`): "Set `f_ι := f_{c̃⁽ι⁾}`" (PDF p. 45), that is the coefficient
vector `c⁽ι⁾ = c̄ + 3c̃⁽ι⁾` (`coeffC`) and the coefficients of `f̃_ι` (`ftilC`), computed once here
and stored with the setup (`Setup.storedBits`); then the gate: `g* = gcd(c_{ι,d}, N)` (§2.1
`xgcd`), the value `g₁^{d−1} f̃′_ι(c_{ι,d} m_N)` (`gateValC`), and `g*′ = gcd(·, N)` (§2.1
`xgcd`). -/
noncomputable def gateSideC (C : PolyCtx) (c : C.Vec) : Comp (DOut Bool) :=
  coeffC prim C c >>=ᶜ fun _ => ftilC prim C c >>=ᶜ fun _ =>
  prim.gcdC (C.cd c) C.N >>=ᶜ fun g => gateValC prim C c >>=ᶜ fun v =>
    prim.gcdC v C.N >>=ᶜ fun g' => Comp.pure (gateRes C.N g g')

/-- The data Step 1 produces: `(g₀, g₁)`, `h₀`, `c̃⁽¹⁾`, `c̃⁽²⁾`. -/
abbrev S1 := ((ℕ × ℕ) × Polynomial (ZMod 3)) × ((Fin (P.d + 1) → ℤ) × (Fin (P.d + 1) → ℤ))

/-- **Step 1** of Definition 6.1 (PDF p. 45). -/
noncomputable def step1C [StatedStepCosts prim.C] : Comp (DOut (S1 P)) :=
  P.gboxDraw prim >>=ᶜ fun og => match og with
  | none => Comp.pure .fail
  | some g => drawH0 prim P >>=ᶜ fun oh => match oh with
    | none => Comp.pure .fail
    | some h => (ctxOf P g h).lapSampler prim >>=ᶜ fun o₁ => match o₁ with
      | none => Comp.pure .fail
      | some c₁ => (ctxOf P g h).lapSampler prim >>=ᶜ fun o₂ => match o₂ with
        | none => Comp.pure .fail
        | some c₂ =>
          Comp.bindDC (gateSideC prim (ctxOf P g h) c₁) fun _ =>
          Comp.bindDC (gateSideC prim (ctxOf P g h) c₂) fun _ =>
            Comp.pure (.ok ((g, h), (c₁, c₂)))

/-! ### Step 2 -/

open Classical in
/-- The degree-1 factor base `F_ι(B)` of `c̃⁽ι⁾` as Definition 6.1 Step 2 builds it: `(p, s)`,
`p ≤ B` prime, `p ∤ c_{ι,d}`, `0 ≤ s < p`, `f̃_ι(s) ≡ 0 (mod p)` (equal to `Phase.factorBase`,
`fbV_eq`). -/
noncomputable def fbV (C : PolyCtx) (c : C.Vec) : List (ℕ × ℕ) :=
  (((Finset.range (C.P.B + 1)) ×ˢ Finset.range (C.P.B + 1)).filter fun ps =>
    ps.1.Prime ∧ ¬ (ps.1 : ℤ) ∣ C.cd c ∧ ps.2 < ps.1 ∧
      (ps.1 : ℤ) ∣ (C.ftil c).eval (ps.2 : ℤ)).toList

theorem fbV_eq (σ : Setup P) (ι : Side) : fbV σ.C (σ.X.vec ι) = factorBase σ ι := by
  obtain ⟨C, hP, c₁, c₂, ch₁, ch₂⟩ := σ
  subst hP
  rfl

/-- "Enumerate all primes `p ≤ B` by trial division. For each `ι ∈ {1, 2}` and each prime `p ≤ B`
with `p ∤ c_{ι,d}`, enumerate all roots … to build the degree-1 factor base `F_ι(B)`" (PDF p. 45),
within its stated cost: "enumerating `F_ι(B)` uses `O(dB²(ln N)²)`" (PDF p. 48) bit operations and
"Step 2 uses `O(dB ln N) + L_N(1/3, 4)`" space (PDF p. 47; the `L_N(1/3, 4)` is the character
sampler's); the field `factorBase` of `StatedStepCosts`. Returns `(primes ≤ B, F₁(B), F₂(B))`. -/
noncomputable def enumC [sc : StatedStepCosts prim.C] (C : PolyCtx) (c₁ c₂ : C.Vec) :
    Comp (List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) :=
  Comp.charge (sc.factorBase C.d C.P.B C.N).time (sc.factorBase C.d C.P.B C.N).space
    (primesB (P := C.P), fbV C c₁, fbV C c₂)

/-- The `L_ch` character pairs of side `ι` (`f = f̃_ι`): `L_ch` i.i.d. capped draws of Lemma
5.1(3) (`none` on a timeout). -/
noncomputable def charsC (f : Polynomial ℤ) : Comp (Option (Fin (Lch P) → ℕ × ℕ)) :=
  Comp.iidDraw (prim.chDraw P f) (Lch P)

/-- **The bits a setup holds** (what Steps 1–2 store, PDF p. 45): the base pair `g₀, g₁`, `h̄`,
`c̃⁽¹⁾, c̃⁽²⁾`, the characters, and for each side `ι` the coefficient vector `c⁽ι⁾ = c̄ + 3c̃⁽ι⁾`
(`PolyCtx.coeff`) and the lower coefficients of `f̃_ι` (`PolyCtx.ftil`), which Step 1 computes
(`coeffC`, `ftilC`). The later steps read the stored `c⁽ι⁾` and `f̃_ι` through `PolyCtx.coeff`,
`PolyCtx.cd`, `PolyCtx.ftil` and the helpers built from them alone (checked by the glue audit,
`setupStored`). -/
noncomputable def _root_.IntegerFactorization.Phase.Setup.storedBits {P : Params}
    (σ : Setup P) : ℕ :=
  Sized.bits (σ.C.g₀, σ.C.g₁) + Sized.bits (List.ofFn fun i : Fin σ.C.d => σ.C.hbar i) +
    Sized.bits σ.c₁ + Sized.bits σ.c₂ + Sized.bits σ.ch₁ + Sized.bits σ.ch₂ +
    (Sized.bits (List.ofFn (σ.C.coeff σ.c₁)) + Sized.bits (List.ofFn (σ.C.coeff σ.c₂)) +
      (Sized.bits ((List.range σ.C.d).map (σ.C.ftil σ.c₁).coeff) +
        Sized.bits ((List.range σ.C.d).map (σ.C.ftil σ.c₂).coeff)))

/-- `Sized` for a setup: the bits it holds, `Setup.storedBits`. -/
noncomputable instance (P : Params) : Sized (Setup P) := ⟨fun σ => σ.storedBits⟩

/-- `D_row = 3 + π(B) + |F₁(B)| + |F₂(B)| + 2L_ch`, `R_tot = D_row + 3`, and
`M_cap = R_tot · M_cf` (Steps 2 and 3, PDF p. 45; `M_cap` as in `Phase.Mcap`), by §2.1 additions
and multiplications. Returns `(R_tot, M_cap)`. -/
noncomputable def capsC (np n₁ n₂ : ℕ) : Comp (ℕ × ℕ) :=
  (prim.mul 2 (Lch P)).run >>=ᶜ fun l2 => (prim.add 3 np).run >>=ᶜ fun a =>
  (prim.add a n₁).run >>=ᶜ fun b => (prim.add b n₂).run >>=ᶜ fun c =>
  (prim.add c l2).run >>=ᶜ fun drow => (prim.add drow 3).run >>=ᶜ fun rtot =>
  (prim.mul rtot P.Mcf).run >>=ᶜ fun mcap => Comp.pure (rtot.toNat, mcap.toNat)

/-- What Steps 1–2 store for the rest of the phase: the setup `σ` (`g₀, g₁, h₀, c̃⁽¹⁾, c̃⁽²⁾` and
the characters), `(R_tot, M_cap)`, and the enumerated primes `p ≤ B`, `F₁(B)`, `F₂(B)`. -/
abbrev SetupData (P : Params) :=
  Setup P × ((ℕ × ℕ) × (List ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))

/-- **Step 2** of Definition 6.1 (PDF p. 45) on Step 1's data. -/
noncomputable def step2C [StatedStepCosts prim.C] (s : S1 P) : Comp (DOut (SetupData P)) :=
  let C := ctxOf P s.1.1 s.1.2
  let c₁ : C.Vec := s.2.1
  let c₂ : C.Vec := s.2.2
  enumC prim C c₁ c₂ >>=ᶜ fun en =>
  charsC prim P (C.ftil c₁) >>=ᶜ fun o₁ => match o₁ with
  | none => Comp.pure .fail
  | some ch₁ => charsC prim P (C.ftil c₂) >>=ᶜ fun o₂ => match o₂ with
    | none => Comp.pure .fail
    | some ch₂ => capsC prim P en.1.length en.2.1.length en.2.2.length >>=ᶜ fun rm =>
      Comp.pure (.ok (⟨C, rfl, c₁, c₂, ch₁, ch₂⟩, (rm, en)))

/-- **Steps 1–2** of Definition 6.1. -/
noncomputable def setupC [StatedStepCosts prim.C] : Comp (DOut (SetupData P)) :=
  Comp.bindDC (step1C prim P) (step2C prim P)

/-! ### Measurable, returning a value, zero-error -/

theorem ok_fdC (C : PolyCtx) (c : C.Vec) (x : ℤ) : (fdC prim C c x).Ok :=
  Comp.ok_bind_pure (Comp.ok_iterate (fun _ _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_pure _) _ _) _

theorem ok_coeffC (C : PolyCtx) (c : C.Vec) : (coeffC prim C c).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_iterate (fun _ _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_pure _) _ _

theorem ok_ftilC (C : PolyCtx) (c : C.Vec) : (ftilC prim C c).Ok :=
  Comp.ok_bind_pure (Comp.ok_iterate (fun _ _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _) _ _) _

/-! ### The values of `coeffC` and `ftilC` -/

/-- **`coeffC` computes `c(c̃) = c̄ + 3c̃`**, as the list `c₀, …, c_d`. -/
theorem out_coeffC (C : PolyCtx) (c : C.Vec) (ω : ℕ → Bool) :
    (coeffC prim C c).out ω = some (List.ofFn (C.coeff c)) := by
  have hp : ∀ (top : ℤ) (i : Fin (C.d + 1)) (acc : List ℤ) (ω : ℕ → Bool),
      (coeffPass prim C c top i acc).out ω =
        some (acc ++ [(if (i : ℕ) < C.d then (C.hbar i : ℤ) else top) + 3 * c i]) :=
    fun _ _ _ _ => rfl
  simp only [coeffC, Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [Comp.out_iterate_foldl _ _ (hp _), Comp.foldl_append_map, List.nil_append,
    List.ofFn_eq_map]
  rfl

theorem out_ftilPass (C : PolyCtx) (c : C.Vec) (k : ℕ) (st : List ℤ × ℤ) (ω : ℕ → Bool) :
    (ftilPass prim C c k st).out ω = some (cfN C c k * st.2 :: st.1, st.2 * C.cd c) := rfl

theorem foldl_ftil (C : PolyCtx) (c : C.Vec) : ∀ (m : ℕ) (acc : List ℤ) (p : ℤ),
    (List.range m).reverse.foldl (fun (st : List ℤ × ℤ) (k : ℕ) =>
        (cfN C c k * st.2 :: st.1, st.2 * C.cd c)) (acc, p) =
      ((List.range m).map (fun k => cfN C c k * (p * C.cd c ^ (m - 1 - k))) ++ acc,
        p * C.cd c ^ m)
  | 0, acc, p => by simp
  | m + 1, acc, p => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, foldl_ftil C c m]
    simp only [Prod.mk.injEq]
    refine ⟨?_, by ring⟩
    rw [List.map_append, List.append_assoc]
    congr 1
    · refine List.map_congr_left fun k hk => ?_
      have hk' := List.mem_range.1 hk
      have e : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
      rw [e, pow_succ]; ring
    · simp

/-- The coefficient `k < d` of `f̃_{c̃}` is `c_k c_d^{d−1−k}`. -/
theorem ftil_coeff_lt (C : PolyCtx) (c : C.Vec) {k : ℕ} (hk : k < C.d) :
    (C.ftil c).coeff k = cfN C c k * C.cd c ^ (C.d - 1 - k) := by
  unfold PolyCtx.ftil
  rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add,
    Polynomial.finsetSum_coeff, Finset.sum_eq_single (⟨k, by omega⟩ : Fin (C.d + 1))]
  · simp only [hk, ↓reduceIte, Polynomial.coeff_C_mul_X_pow]
    simp [cfN, PolyCtx.cd, show k < C.d + 1 by omega]
  · intro j _ hj
    split_ifs
    · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
      intro h; exact hj (Fin.ext h.symm)
    · simp
  · simp

/-- **`ftilC` computes the lower coefficients of `f̃_{c̃}`**, as the list of `c_k c_d^{d−1−k}`,
`k = 0, …, d − 1`. -/
theorem out_ftilC (C : PolyCtx) (c : C.Vec) (ω : ℕ → Bool) :
    (ftilC prim C c).out ω = some ((List.range C.d).map (C.ftil c).coeff) := by
  unfold ftilC
  rw [Comp.out_bind, Comp.out_iterate_foldl _ _ (out_ftilPass prim C c), foldl_ftil]
  show some _ = _
  simp only [List.append_nil]
  congr 1
  refine List.map_congr_left fun k hk => ?_
  rw [ftil_coeff_lt C c (List.mem_range.1 hk), one_mul]

theorem ok_gateValC (C : PolyCtx) (c : C.Vec) : (gateValC prim C c).Ok :=
  Comp.ok_bind ⟨C.meas_mNC prim, C.returns_mNC prim⟩ fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (ok_fdC prim C c _) fun _ =>
    Comp.ok_bind ⟨prim.meas_powC _ _, prim.returns_powC _ _⟩ fun _ => DetCost.ok_run _

/-! ### The value of `gateValC` -/

theorem out_fdPass (C : PolyCtx) (c : C.Vec) (x : ℤ) (k : ℕ) (st : ℤ × ℤ) (ω : ℕ → Bool) :
    (fdPass prim C c x k st).out ω =
      some (st.1 * x + ((k : ℤ) + 1) * (cfN C c (k + 1) * st.2), st.2 * C.cd c) := rfl

theorem foldl_fd (C : PolyCtx) (c : C.Vec) (x : ℤ) : ∀ (n : ℕ) (a p : ℤ),
    (List.range n).reverse.foldl
        (fun st (k : ℕ) => (st.1 * x + ((k : ℤ) + 1) * (cfN C c (k + 1) * st.2), st.2 * C.cd c))
        (a, p) =
      (a * x ^ n + ∑ k ∈ Finset.range n,
          ((k : ℤ) + 1) * (cfN C c (k + 1) * (p * C.cd c ^ (n - 1 - k))) * x ^ k,
        p * C.cd c ^ n)
  | 0, a, p => by simp
  | n + 1, a, p => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, foldl_fd C c x n]
    simp only [Prod.mk.injEq]
    refine ⟨?_, by ring⟩
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hs : ∀ k ∈ Finset.range n,
        ((k : ℤ) + 1) * (cfN C c (k + 1) * (p * C.cd c * C.cd c ^ (n - 1 - k))) * x ^ k =
          ((k : ℤ) + 1) * (cfN C c (k + 1) * (p * C.cd c ^ (n - k))) * x ^ k := by
      intro k hk
      have : n - k = (n - 1 - k) + 1 := by have := Finset.mem_range.1 hk; omega
      rw [this, pow_succ]; ring
    rw [Finset.sum_congr rfl hs]
    ring

theorem out_fdC (C : PolyCtx) (c : C.Vec) (x : ℤ) (ω : ℕ → Bool) :
    (fdC prim C c x).out ω = some ((C.d : ℤ) * x ^ (C.d - 1) + ∑ k ∈ Finset.range (C.d - 1),
      ((k : ℤ) + 1) * (cfN C c (k + 1) * (1 * C.cd c ^ (C.d - 1 - 1 - k))) * x ^ k) := by
  unfold fdC
  rw [Comp.out_bind_pure_of (Comp.out_iterate_foldl _ _ (out_fdPass prim C c x) _ _), foldl_fd]

/-- `f̃′_{c̃}(x) = d x^{d−1} + ∑_{1 ≤ i < d} i c_i c_d^{d−1−i} x^{i−1}`. -/
theorem eval_derivative_ftil (C : PolyCtx) (c : C.Vec) (x : ℤ) (hd : 1 ≤ C.d) :
    (Polynomial.derivative (C.ftil c)).eval x =
      (C.d : ℤ) * x ^ (C.d - 1) + ∑ k ∈ Finset.range (C.d - 1),
        ((k : ℤ) + 1) * (cfN C c (k + 1) * (1 * C.cd c ^ (C.d - 1 - 1 - k))) * x ^ k := by
  have hterm : ∀ i : Fin (C.d + 1), Polynomial.eval x (Polynomial.derivative
      (if (i : ℕ) < C.d then Polynomial.C (C.coeff c i * C.coeff c (Fin.last _) ^ (C.d - 1 - i)) *
        Polynomial.X ^ (i : ℕ) else 0)) =
      (fun j : ℕ => if j < C.d then cfN C c j * C.cd c ^ (C.d - 1 - j) * j * x ^ (j - 1) else 0)
        i := by
    intro i
    have hc : C.coeff c i = cfN C c i := by simp [cfN, i.2]
    by_cases h : (i : ℕ) < C.d
    · rw [if_pos h, Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, hc]
      show _ = if (i : ℕ) < C.d then _ else _
      rw [if_pos h]
      rfl
    · rw [if_neg h]
      show _ = if (i : ℕ) < C.d then _ else _
      rw [if_neg h]
      simp
  unfold PolyCtx.ftil
  rw [Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_sum,
    Polynomial.eval_add, Polynomial.eval_finsetSum, Finset.sum_congr rfl fun i _ => hterm i,
    Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < C.d then
      cfN C c j * C.cd c ^ (C.d - 1 - j) * j * x ^ (j - 1) else 0) (C.d + 1),
    Finset.sum_range_succ, if_neg (lt_irrefl _), add_zero]
  obtain ⟨e, he⟩ : ∃ e, C.d = e + 1 := ⟨C.d - 1, by omega⟩
  rw [he, Finset.sum_range_succ', if_pos (Nat.succ_pos e)]
  simp only [Nat.add_sub_cancel, Nat.cast_zero, mul_zero, zero_mul]
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp only [Nat.cast_add, Nat.cast_one, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  rw [if_pos (by omega)]
  have : e - (k + 1) = e - 1 - k := by omega
  rw [this]
  ring

/-- **The value of `gateValC`** is `g₁^{d−1} f̃′_ι(c_{ι,d} m_N)` (`gateVal`), for `N ≠ 0` and
`gcd(g₁, N) = 1` (so that `mNC` computes `m_N`). -/
theorem out_gateValC (C : PolyCtx) (c : C.Vec) (hN : C.N ≠ 0) (hcop : Nat.Coprime C.g₁ C.N)
    (ω : ℕ → Bool) : (gateValC prim C c).out ω = some (gateVal C c) := by
  have hd : 1 ≤ C.d := by
    show 1 ≤ C.P.d
    unfold Params.d; omega
  simp only [gateValC, Comp.out_bind, C.out_mNC prim hN hcop, Option.bind_some, DetCost.out_run,
    out_fdC, prim.out_powC]
  unfold gateVal
  rw [eval_derivative_ftil C c _ hd]

theorem ok_gateSideC (C : PolyCtx) (c : C.Vec) : (gateSideC prim C c).Ok :=
  Comp.ok_bind (ok_coeffC prim C c) fun _ => Comp.ok_bind (ok_ftilC prim C c) fun _ =>
  Comp.ok_bind (prim.ok_gcdC _ _) fun _ => Comp.ok_bind (ok_gateValC prim _ _) fun _ =>
    Comp.ok_bind (prim.ok_gcdC _ _) fun _ => Comp.ok_pure _

theorem ok_lapSampler [StatedStepCosts prim.C] (C : PolyCtx) : (C.lapSampler prim).Ok :=
  ⟨C.meas_lapSampler prim, C.returns_lapSampler prim⟩

theorem ok_step1C [StatedStepCosts prim.C] : (step1C prim P).Ok := by
  unfold step1C
  refine Comp.ok_bind ⟨P.meas_gboxDraw prim, P.returns_gboxDraw prim⟩ fun og => ?_
  rcases og with _ | g
  · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_drawH0 prim P) fun oh => ?_
  rcases oh with _ | h
  · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_lapSampler prim _) fun o₁ => ?_
  rcases o₁ with _ | c₁
  · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_lapSampler prim _) fun o₂ => ?_
  rcases o₂ with _ | c₂
  · exact Comp.ok_pure _
  exact Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ =>
    Comp.ok_bindDC (ok_gateSideC prim _ _) fun _ => Comp.ok_pure _

theorem ok_charsC (f : Polynomial ℤ) : (charsC prim P f).Ok :=
  ⟨Comp.meas_iidDraw (prim.meas_chDraw P f) _, Comp.returns_iidDraw (prim.returns_chDraw P f) _⟩

theorem ok_capsC (np n₁ n₂ : ℕ) : (capsC prim P np n₁ n₂).Ok := by
  unfold capsC
  repeat (first | exact Comp.ok_pure _ | refine Comp.ok_bind (DetCost.ok_run _) fun _ => ?_)

theorem ok_step2C [StatedStepCosts prim.C] (s : S1 P) : (step2C prim P s).Ok := by
  unfold step2C
  refine Comp.ok_bind (Comp.ok_charge _ _ _) fun en => ?_
  refine Comp.ok_bind (ok_charsC prim P _) fun o₁ => ?_
  rcases o₁ with _ | ch₁
  · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_charsC prim P _) fun o₂ => ?_
  rcases o₂ with _ | ch₂
  · exact Comp.ok_pure _
  exact Comp.ok_bind (ok_capsC prim P _ _ _) fun _ => Comp.ok_pure _

/-- **Steps 1–2 halt on every coin sequence and are measurable.** -/
theorem ok_setupC [StatedStepCosts prim.C] : (setupC prim P).Ok :=
  Comp.ok_bindDC (ok_step1C prim P) (ok_step2C prim P)

theorem splitOK_gateRes (N g g' : ℕ) (hg : g ∣ N) (hg' : g' ∣ N) : SplitOK N (gateRes N g g') := by
  unfold gateRes
  split_ifs with h1 h2 h3
  · exact splitOK_split (proper_of_gcd h1 hg)
  · exact splitOK_split (proper_of_gcd h2 hg')
  · exact splitOK_fail N
  · exact splitOK_ok N _

theorem allOut_gcdC (a : ℤ) (N : ℕ) : (prim.gcdC a N).AllOut (· ∣ N) := by
  intro ω v hv
  rw [prim.out_gcdC] at hv
  cases hv
  exact Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)

theorem allOut_gateSideC (C : PolyCtx) (c : C.Vec) : (gateSideC prim C c).AllOut (SplitOK C.N) :=
  Comp.allOut_bind_any fun _ => Comp.allOut_bind_any fun _ =>
  Comp.allOut_bind (allOut_gcdC prim _ _) fun _ hg => Comp.allOut_bind_any fun _ =>
    Comp.allOut_bind (allOut_gcdC prim _ _) fun _ hg' =>
      Comp.allOut_pure (splitOK_gateRes _ _ _ hg hg')

theorem allOut_step1C [StatedStepCosts prim.C] : (step1C prim P).AllOut (SplitOK P.N) := by
  unfold step1C
  refine Comp.allOut_bind_any fun og => ?_
  rcases og with _ | g
  · exact Comp.allOut_pure (splitOK_fail _)
  refine Comp.allOut_bind_any fun oh => ?_
  rcases oh with _ | h
  · exact Comp.allOut_pure (splitOK_fail _)
  refine Comp.allOut_bind_any fun o₁ => ?_
  rcases o₁ with _ | c₁
  · exact Comp.allOut_pure (splitOK_fail _)
  refine Comp.allOut_bind_any fun o₂ => ?_
  rcases o₂ with _ | c₂
  · exact Comp.allOut_pure (splitOK_fail _)
  exact allOut_bindDC (allOut_gateSideC prim _ _) fun _ =>
    allOut_bindDC (allOut_gateSideC prim _ _) fun _ => Comp.allOut_pure (splitOK_ok _ _)

theorem allOut_step2C [StatedStepCosts prim.C]
    (s : S1 P) : (step2C prim P s).AllOut (SplitOK P.N) := by
  unfold step2C
  refine Comp.allOut_bind_any fun en => Comp.allOut_bind_any fun o₁ => ?_
  rcases o₁ with _ | ch₁
  · exact Comp.allOut_pure (splitOK_fail _)
  refine Comp.allOut_bind_any fun o₂ => ?_
  rcases o₂ with _ | ch₂
  · exact Comp.allOut_pure (splitOK_fail _)
  exact Comp.allOut_bind_any fun _ => Comp.allOut_pure (splitOK_ok _ _)

/-- **Steps 1–2 are zero-error**: a split they return is a proper divisor of `N`. -/
theorem allOut_setupC [StatedStepCosts prim.C] : (setupC prim P).AllOut (SplitOK P.N) :=
  allOut_bindDC (allOut_step1C prim P) (allOut_step2C prim P)

end PhaseC

end IntegerFactorization
