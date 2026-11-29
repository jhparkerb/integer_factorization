import IntegerFactorization.Sec6.Descent
import IntegerFactorization.Sec6.LatticeDraw
import IntegerFactorization.Sec6.LapSampler

/-!
# Definition 4.5 — `DescentTree` with the paper's caps, over `Comp` (PDF pp. 38–39)

Definition 4.5 (PDF p. 38): "Given `(N, g₀, g₁, f₁, f₂)` with `ParamsValid(N)` holding and
`gcd(c_{1,d} c_{2,d}, N) = 1`, and a prime `q₀ ∈ P₀(g₀, g₁)` with `q₀ ∤ c_{1,d} c_{2,d}`, define
`DescentTree(q₀)` recursively. Every internal coordinate or Bernoulli uniform draw is capped at
`⌈10(L̂₁+1)²⌉` attempts, returning `FAIL` on timeout."

Every step is written as in the paper, over the cost-and-coins monad `Comp`:
* the §2.1 primitives (`add`, `mul`, `divmod`, `xgcd`) are charged their §2.1 costs; every
  comparison, equality or zero test and negation is charged as the §2.1 subtraction (`leC`,
  `ltC`, `eqC`, `negC`); every loop counter is charged (`loopStep`, `loopStop`); every charged
  test's bit is consumed by a branch (stop at the first failing test);
* steps whose cost the paper states without deriving it are charged at that cost:
  - the non-skewness test, "`O((ln N)³)` time and `O(ln N)` space" (Lemma 3.6(2), PDF p. 21):
    `nonSkewC`;
  - "evaluating `E_q`, `e_{H₀}(p)`, and `(y*(X*, Y_k), u₀(X*, Y_k))` on demand … in
    `(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space" (Lemma 2.8, PDF p. 12), and "given
    the complete prime factorization of `n ∈ [1, N]`, the exact reduced fraction `w̃_{y₁,u₀}(n)` is
    deterministically computable in `(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space"
    (Lemma 3.5(1), PDF p. 18): `polyLogC` (`(ln N)^{O(1)}` read as `C (lg N)^C`, with the one
    constant `C` of `Primitives`, as in `Sec6/RadiusDraw.lean`);
  - `T_try(q)` (Definition 4.5, PDF p. 38) is the arithmetic expression
    `⌈8(L̂₁+1)³⌈E_q²/(31q)⌉/exp(κ Λ̂_{1/3})⌉` in `E_q` and Definition 2.7 quantities; the paper
    states no separate cost for it. It is evaluated on demand together with `E_q` and charged
    like it (`polyLogC`), with the computed value `Params.Ttry` (the window of `Params.Spec`).
    **This is the one charge not stated by the paper; it is reported.**
* the draws: `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` by the exact rejection sampler of Lemma 3.6(2) (proof,
  PDF p. 21: "putting `K_i := ⌊2E_q/‖v_i‖₂⌋ ≥ 1` … Drawing `(x₁, x₂) ∼ Unif([−K₁, K₁] × [−K₂, K₂])`
  and accepting iff `x₁v₁ + x₂v₂ ∈ B_q` yields the exact rejection sampler", `(v₁, v₂)` the
  Lagrange–Gauss reduced basis of `(q, 0), (r_q, 1)`, Proposition 2.3(1)), each coordinate draw
  capped at `⌈10(L̂₁+1)²⌉` attempts and the proposals capped at `⌈10⁴(L̂₁+1)³⌉` ("capped at
  `⌈10⁴(L̂₁+1)³⌉` proposals; output `FAIL` if exceeded"); the exact `Bernoulli(p_acc)` coin by
  the capped §2.1 Bernoulli primitive (cap `⌈10(L̂₁+1)²⌉`).
* `FactorPos(m)` (PDF p. 38: "the trivial empty factorization if `m = 1`, and a recursive call to
  our main procedure `Factor(m)` (Definition 6.1) if `m ≥ 2`") takes the recursive `Factor` as
  the parameter `fac` (the phase is built the same way; Theorem 1.1's induction supplies it).

Values the phase has already computed and stored (`N`, `g₀`, `g₁`, the coefficient vectors of
`f₁, f₂` set in Definition 6.1 Step 1, and the Definition 2.7 parameters `B`, `J`, `Y_j`, `M`,
`M_wed`, `E_gcd`, `H₀`, `K₀`) are read, not recomputed (passing a stored value is free).

The signs: as in Definition 6.1 Step 3(c) (PDF p. 46), each visited node carries the sign of its
parent's side-`ι` factor relative to the root, `−σ_par` to children on side `ι` (a charged
negation) and `+σ_par` on side `ι′`.

`AlgNode`'s recursion carries a natural-number bound `fuel` (`J` at the root) only so that Lean
accepts it as terminating; the bucket index rises by at least `2` per level (Lemma 4.6(1),
PDF p. 39), so the bound is never reached. The `Δ'_t` loop carries `fuel = Δ_t` for the same
reason (each pass divides by `q ≥ 2`).

## Statements
* `ok_descentTreeC`: the capped `DescentTree` is measurable and halts on every coin sequence
  (given that `Factor` does on every input it is called on).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

/-! ### Bit sizes of the stored values -/

instance instSizedList {α : Type} [Sized α] : Sized (List α) :=
  ⟨fun l => 1 + (l.map Sized.bits).sum⟩

instance : Sized Side := ⟨fun _ => 1⟩

instance {α : Type} [Sized α] : Sized (DOut α) :=
  ⟨fun o => match o with
    | .fail => 1
    | .split g => 1 + Sized.bits g
    | .ok a => 1 + Sized.bits a⟩

instance {α : Type} [Sized α] : Sized (TrialStep α) :=
  ⟨fun o => match o with
    | .skip => 1
    | .fail => 1
    | .split g => 1 + Sized.bits g
    | .accept a => 1 + Sized.bits a⟩

/-- A visited algebraic node: side `ι`, accepted pair `a`, the sign `σ_par` of the parent's
side-`ι` factor relative to the root, and the factorizations of `C_ι` and `C_{ι′}` returned by
`FactorPos` (Definition 4.5(2)). -/
structure NodeOut where
  side : Side
  a : ℤ × ℤ
  σ : ℤ
  facS : List (ℕ × ℕ)
  facO : List (ℕ × ℕ)

instance : Sized NodeOut :=
  ⟨fun r => 1 + Sized.bits r.a + Sized.bits r.σ + Sized.bits r.facS + Sized.bits r.facO⟩

/-- Output of a successful `DescentTree(q₀)`: the root pair `a₀`, `n_rat`, the factorizations of
`n_rat`, `n_alg`, `n′_alg`, and the visited algebraic nodes. -/
structure TreeOut where
  a0 : ℤ × ℤ
  nrat : ℤ
  facRat : List (ℕ × ℕ)
  facAlg : List (ℕ × ℕ)
  facAlg' : List (ℕ × ℕ)
  nodes : List NodeOut

instance : Sized TreeOut :=
  ⟨fun r => Sized.bits r.a0 + Sized.bits r.nrat + Sized.bits r.facRat + Sized.bits r.facAlg +
    Sized.bits r.facAlg' + Sized.bits r.nodes⟩

namespace Params

/-- The cap `⌈10⁴(L̂₁ + 1)³⌉` on the proposals of each `Unif(Λ_{q,r_q} ∩ B_q)` draw
(Definition 4.5, PDF p. 38). -/
noncomputable def Tbox (P : Params) : ℕ := ⌈10 ^ 4 * ((P.L1h : ℝ) + 1) ^ 3⌉₊

end Params

/-! ### `Ok`: measurable and halting -/

namespace Comp

/-- A computation that is measurable and halts on every coin sequence. -/
def Ok {α : Type} (c : Comp α) : Prop := c.Meas ∧ c.Halts

theorem ok_pure {α : Type} (a : α) : (Comp.pure a).Ok := ⟨meas_pure a, fun _ => rfl⟩

theorem ok_charge {α : Type} (t s : ℕ∞) (a : α) : (Comp.charge t s a).Ok :=
  ⟨meas_charge _ _ _, fun _ => rfl⟩

theorem ok_bind {α β : Type} [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Ok)
    (hf : ∀ x, (f x).Ok) : (c >>=ᶜ f).Ok :=
  ⟨meas_bind hc.1 fun x => (hf x).1, halts_bind hc.2 fun x => (hf x).2⟩

theorem ok_of_out {α : Type} {c : Comp α} (hm : c.Meas) {v : α} (h : ∀ ω, c.out ω = some v) :
    c.Ok := ⟨hm, halts_of_out h⟩

end Comp

theorem DetCost.ok_run {α : Type} [Sized α] {v : α} {t s : ℕ} (k : DetCost v t s) : k.run.Ok :=
  ⟨k.meas_run, k.halts_run⟩

/-! ### Charged helpers -/

namespace Primitives

variable (prim : Primitives)

theorem ok_subC (a b : ℤ) : (prim.subC a b).Ok := DetCost.ok_run _
theorem ok_leC (a b : ℤ) : (prim.leC a b).Ok :=
  Comp.ok_of_out (prim.meas_leC a b) (prim.out_leC a b)
theorem ok_ltC (a b : ℤ) : (prim.ltC a b).Ok :=
  Comp.ok_of_out (prim.meas_ltC a b) (prim.out_ltC a b)
theorem ok_eqC (a b : ℤ) : (prim.eqC a b).Ok :=
  Comp.ok_of_out (prim.meas_eqC a b) (prim.out_eqC a b)
theorem ok_negC (a : ℤ) : (prim.negC a).Ok := DetCost.ok_run _

theorem ok_loopStep {α : Type} (k : ℕ) {c : Comp α} (hc : c.Ok) : (prim.loopStep k c).Ok :=
  ⟨prim.meas_loopStep k hc.1, prim.halts_loopStep k hc.2⟩

theorem ok_loopStop {α : Type} {c : Comp α} (hc : c.Ok) : (prim.loopStop c).Ok :=
  ⟨prim.meas_loopStop hc.1, prim.halts_loopStop hc.2⟩

theorem ok_drawU (K T : ℕ) : (prim.drawU K T).Ok := ⟨prim.meas_drawU K T, prim.halts_drawU K T⟩

theorem ok_powC (a : ℤ) (k : ℕ) : (prim.powC a k).Ok := ⟨prim.meas_powC a k, prim.halts_powC a k⟩

theorem ok_lgC (w₁ w₂ : ℤ × ℤ) : (prim.lgC w₁ w₂).Ok := by
  refine ⟨?_, Comp.halts_of_out (prim.out_lgC w₁ w₂)⟩
  unfold lgC
  refine Comp.meas_bind (prim.meas_ipC _ _) fun _ => Comp.meas_bind (prim.meas_ipC _ _) fun _ =>
    Comp.meas_bind (prim.meas_leC _ _) fun _ => ?_
  split_ifs
  · exact prim.meas_lgAuxC _ _ _
  · exact prim.meas_lgAuxC _ _ _

/-- A step the paper prices at "`(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space"
(Lemma 2.8, PDF p. 12; Lemma 3.5(1), PDF p. 18), returning its value `v`: charged
`C (lg N)^C` time and space. -/
noncomputable def polyLogC {α : Type} (N : ℕ) (v : α) : Comp α :=
  Comp.charge (prim.C * lg N ^ prim.C : ℕ) (prim.C * lg N ^ prim.C : ℕ) v

theorem ok_polyLogC {α : Type} (N : ℕ) (v : α) : (prim.polyLogC N v).Ok := Comp.ok_charge _ _ _

/-- `(a div b, a mod b)` (`Int.ediv`, `Int.emod`): the zero test of `b` (charged as a
subtraction), then the §2.1 `divmod`; `b = 0` returns `(0, a)` (Lean's `a / 0`, `a % 0`). The
`dite` only supplies `b ≠ 0` to `divmod`. -/
noncomputable def divC (a b : ℤ) : Comp (ℤ × ℤ) :=
  prim.eqC b 0 >>=ᶜ fun z => if z then Comp.pure (0, a) else
    if h : b = 0 then Comp.pure (0, a) else (prim.divmod a b h).run

theorem ok_divC (a b : ℤ) : (prim.divC a b).Ok := by
  unfold divC
  refine Comp.ok_bind (prim.ok_eqC _ _) fun z => ?_
  split
  · exact Comp.ok_pure _
  · split
    · exact Comp.ok_pure _
    · exact DetCost.ok_run _

theorem out_divC (a b : ℤ) (ω : ℕ → Bool) : (prim.divC a b).out ω = some (a / b, a % b) := by
  unfold divC
  rw [Comp.out_bind, prim.out_eqC]
  simp only [Option.bind_some]
  by_cases h : b = 0
  · subst h; simp [Comp.out, Comp.pure]
  · simp [h, DetCost.out_run]

/-- `p ∣ n`: `n mod p` by `divC`, then a zero test. -/
noncomputable def dvdC (p n : ℤ) : Comp Bool :=
  prim.divC n p >>=ᶜ fun qr => prim.eqC qr.2 0

theorem ok_dvdC (p n : ℤ) : (prim.dvdC p n).Ok :=
  Comp.ok_bind (prim.ok_divC _ _) fun _ => prim.ok_eqC _ _

/-- The value of `dvdC`: `p ∣ n`. -/
theorem out_dvdC (p n : ℤ) (ω : ℕ → Bool) : (prim.dvdC p n).out ω = some (decide (p ∣ n)) := by
  unfold dvdC
  rw [Comp.out_bind, prim.out_divC]
  simp only [Option.bind_some, prim.out_eqC, Int.dvd_iff_emod_eq_zero]

/-- `gcd(a, b)` by the §2.1 extended Euclidean primitive. -/
noncomputable def gcdC (a b : ℤ) : Comp ℕ :=
  (prim.xgcd a b).run >>=ᶜ fun v => Comp.pure v.1

theorem ok_gcdC (a b : ℤ) : (prim.gcdC a b).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

theorem out_gcdC (a b : ℤ) (ω : ℕ → Bool) : (prim.gcdC a b).out ω = some (Int.gcd a b) := by
  simp only [gcdC, Comp.out_bind, DetPrim.run, DetCost.out_run, Option.bind_some]
  have h := (prim.xgcd a b).spec.1
  simp only [Comp.out, Comp.pure, Option.map_some, h]

/-- `a b⁻¹ mod p`: `xgcd(b, p)` gives `s` with `s b + t p = gcd(b, p)`; then `a s` (`mul`) and
its residue mod `p` (`divC`). -/
noncomputable def resC (a b : ℤ) (p : ℕ) : Comp ℕ :=
  (prim.xgcd b p).run >>=ᶜ fun v => (prim.mul a v.2.1).run >>=ᶜ fun x =>
    prim.divC x p >>=ᶜ fun qr => Comp.pure qr.2.toNat

theorem ok_resC (a b : ℤ) (p : ℕ) : (prim.resC a b p).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_divC _ _) fun _ => Comp.ok_pure _

/-- `|x|`: the sign test `x < 0` (charged as a subtraction) and, if negative, the negation. -/
noncomputable def absC (x : ℤ) : Comp ℤ :=
  prim.ltC x 0 >>=ᶜ fun s => if s then prim.negC x else Comp.pure x

theorem ok_absC (x : ℤ) : (prim.absC x).Ok :=
  Comp.ok_bind (prim.ok_ltC _ _) fun s => by
    split
    · exact prim.ok_negC _
    · exact Comp.ok_pure _

theorem out_absC (x : ℤ) (ω : ℕ → Bool) : (prim.absC x).out ω = some |x| := by
  unfold absC
  rw [Comp.out_bind, prim.out_ltC]
  simp only [Option.bind_some, decide_eq_true_eq]
  by_cases h : x < 0
  · simp only [h, ↓reduceIte, prim.out_negC, abs_of_neg h]
  · simp only [h, ↓reduceIte, abs_of_nonneg (not_lt.1 h)]; rfl

/-- `⌊√X⌋` for `X ≥ 1`: `c = ⌈√X⌉` by the binary search `csqrtC` (lower end `0`), then the test
`c² ≤ X` (`mul`, `leC`) and, if it fails, `c − 1`; `X ≤ 0` (charged test) gives `0`. -/
noncomputable def fsqrtC (X : ℤ) : Comp ℤ :=
  prim.leC X 0 >>=ᶜ fun z => if z then Comp.pure 0 else
    prim.csqrtC X X.toNat 0 X >>=ᶜ fun c => (prim.mul c c).run >>=ᶜ fun c2 =>
      prim.leC c2 X >>=ᶜ fun t => if t then Comp.pure c else prim.subC c 1

theorem ok_fsqrtC (X : ℤ) : (prim.fsqrtC X).Ok := by
  unfold fsqrtC
  refine Comp.ok_bind (prim.ok_leC _ _) fun z => ?_
  split
  · exact Comp.ok_pure _
  · refine Comp.ok_bind ⟨prim.meas_csqrtC _ _ _ _,
      Comp.halts_of_out (prim.out_csqrtC _ _ _ _)⟩ fun _ => ?_
    refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_leC _ _) fun t => ?_
    split
    · exact Comp.ok_pure _
    · exact prim.ok_subC _ _

/-- A capped `Bernoulli(P/Q)` coin (§2.1, cap `T`). The `dite` only supplies `P ≤ Q`, `1 ≤ Q`,
`1 ≤ T` to the primitive. -/
noncomputable def drawB (P Q T : ℕ) : Comp (Option Bool) :=
  if h : P ≤ Q ∧ 1 ≤ Q ∧ 1 ≤ T then (prim.bernoulli P Q T h.1 h.2.1 h.2.2).1 else Comp.pure none

theorem ok_drawB (P Q T : ℕ) : (prim.drawB P Q T).Ok := by
  unfold drawB
  split
  · next h =>
    obtain ⟨⟨hm, -, hv⟩, -⟩ := (prim.bernoulli P Q T h.1 h.2.1 h.2.2).2
    refine ⟨hm, fun ω => ?_⟩
    obtain ⟨v, hv, -⟩ := hv ω
    simp only [Comp.out, Option.map_eq_some_iff] at hv
    obtain ⟨p, hp, -⟩ := hv
    rw [hp]; rfl
  · exact Comp.ok_pure _

/-- A counted loop over a list, stopping at the first element whose test fails: `true` iff every
test passes. The loop counter is charged (`loopStep`, `loopStop`). -/
noncomputable def allC {γ : Type} (test : γ → Comp Bool) : List γ → Comp Bool
  | [] => prim.loopStop (Comp.pure true)
  | x :: xs => prim.loopStep (xs.length + 1)
      (test x >>=ᶜ fun b => if b then allC test xs else Comp.pure false)

theorem ok_allC {γ : Type} {test : γ → Comp Bool} (h : ∀ x, (test x).Ok) :
    ∀ l, (prim.allC test l).Ok
  | [] => prim.ok_loopStop (Comp.ok_pure _)
  | x :: xs => prim.ok_loopStep _ (Comp.ok_bind (h x) fun b => by
      split
      · exact ok_allC h xs
      · exact Comp.ok_pure _)

/-- A counted loop over a list, stopping at the first element whose test passes: `true` iff
some test passes. -/
noncomputable def anyC {γ : Type} (test : γ → Comp Bool) : List γ → Comp Bool
  | [] => prim.loopStop (Comp.pure false)
  | x :: xs => prim.loopStep (xs.length + 1)
      (test x >>=ᶜ fun b => if b then Comp.pure true else anyC test xs)

theorem ok_anyC {γ : Type} {test : γ → Comp Bool} (h : ∀ x, (test x).Ok) :
    ∀ l, (prim.anyC test l).Ok
  | [] => prim.ok_loopStop (Comp.ok_pure _)
  | x :: xs => prim.ok_loopStep _ (Comp.ok_bind (h x) fun b => by
      split
      · exact Comp.ok_pure _
      · exact ok_anyC h xs)

/-- Over the pairs `x_{t₁}, x_{t₂}` (`t₁ < t₂`) of a list, stopping at the first pair whose test
passes: `true` iff some pair's test passes. -/
noncomputable def anyPairC {γ : Type} (test : γ → γ → Comp Bool) : List γ → Comp Bool
  | [] => prim.loopStop (Comp.pure false)
  | x :: xs => prim.loopStep (xs.length + 1)
      (prim.anyC (test x) xs >>=ᶜ fun b => if b then Comp.pure true else anyPairC test xs)

theorem ok_anyPairC {γ : Type} {test : γ → γ → Comp Bool} (h : ∀ x y, (test x y).Ok) :
    ∀ l, (prim.anyPairC test l).Ok
  | [] => prim.ok_loopStop (Comp.ok_pure _)
  | x :: xs => prim.ok_loopStep _ (Comp.ok_bind (prim.ok_anyC (h x) xs) fun b => by
      split
      · exact Comp.ok_pure _
      · exact ok_anyPairC h xs)

/-- `acc · ∏_{x ∈ l} term(x)`: one `mul` per element; the loop counter is charged. -/
noncomputable def prodC {γ : Type} (term : γ → Comp ℤ) : List γ → ℤ → Comp ℤ
  | [], acc => prim.loopStop (Comp.pure acc)
  | x :: xs, acc => prim.loopStep (xs.length + 1)
      (term x >>=ᶜ fun t => (prim.mul acc t).run >>=ᶜ fun acc' => prodC term xs acc')

theorem ok_prodC {γ : Type} {term : γ → Comp ℤ} (h : ∀ x, (term x).Ok) :
    ∀ l acc, (prim.prodC term l acc).Ok
  | [], _ => prim.ok_loopStop (Comp.ok_pure _)
  | x :: xs, _ => prim.ok_loopStep _ (Comp.ok_bind (h x) fun _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => ok_prodC h xs _)

/-- `min(e, v_p(Y))`: up to `e` passes, each `divC Y p` and a zero test of the remainder; the
count is kept by `add` and the loop counter is charged. -/
noncomputable def vcapC (p : ℤ) : ℕ → ℤ → ℕ → Comp ℕ
  | 0, _, m => prim.loopStop (Comp.pure m)
  | k + 1, Y, m => prim.loopStep (k + 1) (prim.divC Y p >>=ᶜ fun qr =>
      prim.eqC qr.2 0 >>=ᶜ fun z => if z then
        (prim.add m 1).run >>=ᶜ fun m' => vcapC p k qr.1 m'.toNat
      else Comp.pure m)

theorem ok_vcapC (p : ℤ) : ∀ k Y m, (prim.vcapC p k Y m).Ok
  | 0, _, _ => prim.ok_loopStop (Comp.ok_pure _)
  | k + 1, _, _ => prim.ok_loopStep _ (Comp.ok_bind (prim.ok_divC _ _) fun _ =>
      Comp.ok_bind (prim.ok_eqC _ _) fun z => by
        split
        · exact Comp.ok_bind (DetCost.ok_run _) fun _ => ok_vcapC p k _ _
        · exact Comp.ok_pure _)

/-- `Δ / q^{v_q(Δ)}`: divide by `q` while divisible (each pass `divC` and a zero test of the
remainder). `fuel` only bounds the recursion for Lean (each pass divides by `q ≥ 2`). -/
noncomputable def stripC (q : ℤ) : ℕ → ℤ → Comp ℤ
  | 0, x => Comp.pure x
  | f + 1, x => prim.divC x q >>=ᶜ fun qr => prim.eqC qr.2 0 >>=ᶜ fun z =>
      if z then stripC q f qr.1 else Comp.pure x

theorem ok_stripC (q : ℤ) : ∀ f x, (prim.stripC q f x).Ok
  | 0, _ => Comp.ok_pure _
  | f + 1, _ => Comp.ok_bind (prim.ok_divC _ _) fun _ => Comp.ok_bind (prim.ok_eqC _ _) fun z => by
      split
      · exact ok_stripC q f _
      · exact Comp.ok_pure _

/-- Homogeneous Horner for `f(a, b) = ∑ᵢ cf(i) aⁱ b^{d−i}`, from the top coefficient down: with
`k + 1` passes left, `bp ← bp · b` and `acc ← acc · a + cf(k) · bp` (three `mul`, one `add`); the
loop counter is charged. Start: `hornerC cf a b d (cf d) 1`. -/
noncomputable def hornerC (cf : ℕ → ℤ) (a b : ℤ) : ℕ → ℤ → ℤ → Comp ℤ
  | 0, acc, _ => prim.loopStop (Comp.pure acc)
  | k + 1, acc, bp => prim.loopStep (k + 1) ((prim.mul bp b).run >>=ᶜ fun bp' =>
      (prim.mul acc a).run >>=ᶜ fun x => (prim.mul (cf k) bp').run >>=ᶜ fun y =>
      (prim.add x y).run >>=ᶜ fun acc' => hornerC cf a b k acc' bp')

theorem ok_hornerC (cf : ℕ → ℤ) (a b : ℤ) : ∀ k acc bp, (prim.hornerC cf a b k acc bp).Ok
  | 0, _, _ => prim.ok_loopStop (Comp.ok_pure _)
  | k + 1, _, _ => prim.ok_loopStep _ (Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => ok_hornerC cf a b k _ _)

/-- The `gcd` gate of Definition 4.5: "if `1 < g* < N`, output `SPLIT(g*)`; if `g* = N`, …":
the comparison `1 < g*`, then (if it holds) `g* < N`, then the test `g* = N`; each bit is
consumed by a branch. -/
noncomputable def gateC {γ : Type} (N g : ℕ) (mkSplit : ℕ → γ) (onN : γ) (k : Comp γ) :
    Comp γ :=
  prim.ltC 1 g >>=ᶜ fun t₁ =>
    if t₁ then prim.ltC g N >>=ᶜ fun t₂ => if t₂ then Comp.pure (mkSplit g) else
      prim.eqC g N >>=ᶜ fun t₃ => if t₃ then Comp.pure onN else k
    else prim.eqC g N >>=ᶜ fun t₃ => if t₃ then Comp.pure onN else k

theorem ok_gateC {γ : Type} (N g : ℕ) (mkSplit : ℕ → γ) (onN : γ) {k : Comp γ} (hk : k.Ok) :
    (prim.gateC N g mkSplit onN k).Ok := by
  unfold gateC
  refine Comp.ok_bind (prim.ok_ltC _ _) fun t₁ => ?_
  split
  · refine Comp.ok_bind (prim.ok_ltC _ _) fun t₂ => ?_
    split
    · exact Comp.ok_pure _
    · refine Comp.ok_bind (prim.ok_eqC _ _) fun t₃ => ?_
      split
      · exact Comp.ok_pure _
      · exact hk
  · refine Comp.ok_bind (prim.ok_eqC _ _) fun t₃ => ?_
    split
    · exact Comp.ok_pure _
    · exact hk

/-- "Repeat up to `T` independent trials": the counted loop (counter charged); a skip runs the
next trial; `FAIL` (a capped draw timed out) and `SPLIT` are output immediately; an accept exits
the loop; "If no trial accepts, output `FAIL`". -/
noncomputable def trialLoopC {α : Type} [Sized α] (trial : Comp (TrialStep α)) :
    ℕ → Comp (DOut α)
  | 0 => prim.loopStop (Comp.pure .fail)
  | T + 1 => prim.loopStep (T + 1) (trial >>=ᶜ fun o => match o with
      | .skip => trialLoopC trial T
      | .fail => Comp.pure .fail
      | .split g => Comp.pure (.split g)
      | .accept a => Comp.pure (.ok a))

theorem ok_trialLoopC {α : Type} [Sized α] {trial : Comp (TrialStep α)} (h : trial.Ok) :
    ∀ T, (prim.trialLoopC trial T).Ok
  | 0 => prim.ok_loopStop (Comp.ok_pure _)
  | T + 1 => prim.ok_loopStep _ (Comp.ok_bind h fun o => by
      rcases o with _ | _ | g | a
      · exact ok_trialLoopC h T
      · exact Comp.ok_pure _
      · exact Comp.ok_pure _
      · exact Comp.ok_pure _)

/-- Continue on success; propagate `FAIL` and `SPLIT` immediately (reading the tag is free). -/
noncomputable def bindDC {α β : Type} [Sized α] (c : Comp (DOut α)) (f : α → Comp (DOut β)) :
    Comp (DOut β) :=
  c >>=ᶜ fun o => match o with
    | .fail => Comp.pure .fail
    | .split g => Comp.pure (.split g)
    | .ok a => f a

theorem ok_bindDC {α β : Type} [Sized α] {c : Comp (DOut α)} {f : α → Comp (DOut β)}
    (hc : c.Ok) (hf : ∀ a, (f a).Ok) : (bindDC c f).Ok :=
  Comp.ok_bind hc fun o => by
    rcases o with _ | g | a
    · exact Comp.ok_pure _
    · exact Comp.ok_pure _
    · exact hf a

/-- Run `body` on the elements of a list in order, concatenating the results and stopping at the
first `FAIL` or `SPLIT`; the loop counter is charged. -/
noncomputable def seqC {γ β : Type} [Sized β] (body : γ → Comp (DOut (List β))) :
    List γ → Comp (DOut (List β))
  | [] => prim.loopStop (Comp.pure (.ok []))
  | x :: xs => prim.loopStep (xs.length + 1) (bindDC (body x) fun r =>
      bindDC (seqC body xs) fun rs => Comp.pure (.ok (r ++ rs)))

theorem ok_seqC {γ β : Type} [Sized β] {body : γ → Comp (DOut (List β))}
    (h : ∀ x, (body x).Ok) : ∀ l, (prim.seqC body l).Ok
  | [] => prim.ok_loopStop (Comp.ok_pure _)
  | x :: xs => prim.ok_loopStep _ (ok_bindDC (h x) fun _ =>
      ok_bindDC (ok_seqC h xs) fun _ => Comp.ok_pure _)

end Primitives

/-! ### The steps of Definition 4.5 -/

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) (fac : ℕ → Comp (List (ℕ × ℕ)))

open Primitives

/-- The stored coefficients `c_i` of `f_ι` (Definition 6.1 Step 1 sets `f_ι := f_{c̃^{(ι)}}`),
indexed by `ℕ` (`0` past `d`). -/
def cf (ι : Side) (i : ℕ) : ℤ :=
  if h : i < X.C.d + 1 then X.C.coeff (X.vec ι) ⟨i, h⟩ else 0

/-- `f_ι(a, b)` by homogeneous Horner from the stored coefficients. -/
noncomputable def fC (ι : Side) (w : ℤ × ℤ) : Comp ℤ :=
  prim.hornerC (X.cf ι) w.1 w.2 X.C.d (X.cf ι X.C.d) 1

theorem ok_fC (ι : Side) (w : ℤ × ℤ) : (X.fC prim ι w).Ok := prim.ok_hornerC _ _ _ _ _ _

/-- `FactorPos(m)` (PDF p. 38): the test `m = 1` (charged), then the empty factorization or the
recursive call `Factor(m)`. -/
noncomputable def factorPosC (m : ℤ) : Comp (List (ℕ × ℕ)) :=
  prim.eqC m 1 >>=ᶜ fun t => if t then Comp.pure [] else fac m.toNat

theorem ok_factorPosC (hfac : ∀ m, (fac m).Ok) (m : ℤ) : (factorPosC prim fac m).Ok :=
  Comp.ok_bind (prim.ok_eqC _ _) fun t => by
    split
    · exact Comp.ok_pure _
    · exact hfac _

/-- The non-skewness test of Lemma 3.6(2) (PDF p. 21): "A deterministic algorithm tests
non-skewness in `O((ln N)³)` time and `O(ln N)` space." Charged at that cost. -/
noncomputable def nonSkewC (q rq : ℕ) : Comp Bool :=
  haveI := Classical.dec (X.C.P.NonSkewed q rq)
  Comp.charge (prim.C * lg X.C.N ^ 3 : ℕ) (prim.C * lg X.C.N : ℕ) (decide (X.C.P.NonSkewed q rq))

theorem ok_nonSkewC (q rq : ℕ) : (X.nonSkewC prim q rq).Ok := Comp.ok_charge _ _ _

/-- `⌊½√N⌋`: `⌊√N⌋` (`fsqrtC`) then `divC` by `2`. -/
noncomputable def sqrtHalfC : Comp ℤ :=
  prim.fsqrtC X.C.N >>=ᶜ fun s => prim.divC s 2 >>=ᶜ fun qr => Comp.pure qr.1

theorem ok_sqrtHalfC : (X.sqrtHalfC prim).Ok :=
  Comp.ok_bind (prim.ok_fsqrtC _) fun _ => Comp.ok_bind (prim.ok_divC _ _) fun _ =>
    Comp.ok_pure _

/-! #### The draw `a ∼ Unif(Λ_{q,r_q} ∩ B_q)` (Lemma 3.6(2), PDF p. 21) -/

/-- The sampler's data: the reduced basis `(v₁, v₂)` and `(K₁, K₂)`. -/
abbrev BoxData := ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ)

/-- `K = ⌊2E_q/‖v‖₂⌋ = ⌊√⌊4E_q²/‖v‖²⌋⌋` (`nsqC`, `mul`, `divC`, `fsqrtC`). -/
noncomputable def kC (E : ℤ) (v : ℤ × ℤ) : Comp ℤ :=
  prim.nsqC v >>=ᶜ fun n => (prim.mul 4 E).run >>=ᶜ fun e4 => (prim.mul e4 E).run >>=ᶜ fun e2 =>
    prim.divC e2 n >>=ᶜ fun qr => prim.fsqrtC qr.1

theorem ok_kC (E : ℤ) (v : ℤ × ℤ) : (kC prim E v).Ok :=
  Comp.ok_bind ⟨prim.meas_ipC _ _, Comp.halts_of_out (prim.out_ipC _ _)⟩ fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_bind (prim.ok_divC _ _) fun _ => prim.ok_fsqrtC _

/-- The sampler's setup: Lagrange–Gauss reduction (Proposition 2.3(1)) of `(q, 0), (r_q, 1)`,
then `K₁, K₂`. -/
noncomputable def boxSetupC (q rq : ℕ) (E : ℤ) : Comp BoxData :=
  prim.lgC ((q : ℤ), 0) ((rq : ℤ), 1) >>=ᶜ fun v => kC prim E v.1 >>=ᶜ fun K₁ =>
    kC prim E v.2 >>=ᶜ fun K₂ => Comp.pure (v, (K₁, K₂))

theorem ok_boxSetupC (q rq : ℕ) (E : ℤ) : (boxSetupC prim q rq E).Ok :=
  Comp.ok_bind (prim.ok_lgC _ _) fun _ => Comp.ok_bind (ok_kC prim _ _) fun _ =>
    Comp.ok_bind (ok_kC prim _ _) fun _ => Comp.ok_pure _

/-- The membership test `(a, b) ∈ B_q = (ℤ ∩ [¾E_q, E_q]) × (ℤ ∩ [⅛E_q, ¼E_q])` (Definition 2.7(4),
PDF p. 11): `3E_q ≤ 4a`, `a ≤ E_q`, `E_q ≤ 8b`, `4b ≤ E_q` (`mul`, `leC`), stopping at the first
failing comparison. -/
noncomputable def inBoxC (E : ℤ) (w : ℤ × ℤ) : Comp Bool :=
  (prim.mul 3 E).run >>=ᶜ fun e3 => (prim.mul 4 w.1).run >>=ᶜ fun a4 =>
  prim.leC e3 a4 >>=ᶜ fun t₁ =>
  if t₁ then prim.leC w.1 E >>=ᶜ fun t₂ => if t₂ then
    (prim.mul 8 w.2).run >>=ᶜ fun b8 => prim.leC E b8 >>=ᶜ fun t₃ => if t₃ then
      (prim.mul 4 w.2).run >>=ᶜ fun b4 => prim.leC b4 E
    else Comp.pure false
  else Comp.pure false
  else Comp.pure false

theorem ok_inBoxC (E : ℤ) (w : ℤ × ℤ) : (inBoxC prim E w).Ok := by
  unfold inBoxC
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_leC _ _) fun t₁ => ?_
  split
  · refine Comp.ok_bind (prim.ok_leC _ _) fun t₂ => ?_
    split
    · refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_leC _ _) fun t₃ => ?_
      split
      · exact Comp.ok_bind (DetCost.ok_run _) fun _ => prim.ok_leC _ _
      · exact Comp.ok_pure _
    · exact Comp.ok_pure _
  · exact Comp.ok_pure _

/-- One proposal: `x_i = u_i − K_i` with `u_i` a capped uniform draw on `{0, …, 2K_i}` (cap
`⌈10(L̂₁+1)²⌉`; a timeout is `none`), the point `x₁v₁ + x₂v₂` (`mul`, `add`), accepted iff it
lies in `B_q`. -/
noncomputable def boxPropC (E : ℤ) (bd : BoxData) : Comp (Option (Option (ℤ × ℤ))) :=
  prim.drawU (2 * bd.2.1.toNat + 1) X.C.P.Tel >>=ᶜ fun o₁ => match o₁ with
  | none => Comp.pure none
  | some u₁ => prim.drawU (2 * bd.2.2.toNat + 1) X.C.P.Tel >>=ᶜ fun o₂ => match o₂ with
    | none => Comp.pure none
    | some u₂ => prim.subC u₁ bd.2.1 >>=ᶜ fun x₁ => prim.subC u₂ bd.2.2 >>=ᶜ fun x₂ =>
      (prim.mul x₁ bd.1.1.1).run >>=ᶜ fun p₁ => (prim.mul x₂ bd.1.2.1).run >>=ᶜ fun p₂ =>
      (prim.add p₁ p₂).run >>=ᶜ fun a => (prim.mul x₁ bd.1.1.2).run >>=ᶜ fun s₁ =>
      (prim.mul x₂ bd.1.2.2).run >>=ᶜ fun s₂ => (prim.add s₁ s₂).run >>=ᶜ fun b =>
      inBoxC prim E (a, b) >>=ᶜ fun t => Comp.pure (if t then some (some (a, b)) else some none)

theorem ok_boxPropC (E : ℤ) (bd : BoxData) : (X.boxPropC prim E bd).Ok := by
  unfold boxPropC
  refine Comp.ok_bind (prim.ok_drawU _ _) fun o₁ => ?_
  rcases o₁ with _ | u₁
  · exact Comp.ok_pure _
  · refine Comp.ok_bind (prim.ok_drawU _ _) fun o₂ => ?_
    rcases o₂ with _ | u₂
    · exact Comp.ok_pure _
    · exact Comp.ok_bind (prim.ok_subC _ _) fun _ => Comp.ok_bind (prim.ok_subC _ _) fun _ =>
        Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
        Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
        Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
        Comp.ok_bind (ok_inBoxC prim _ _) fun _ => Comp.ok_pure _

/-- **The capped draw `a ∼ Unif(Λ_{q,r_q} ∩ B_q)`** ("capped at `⌈10⁴(L̂₁+1)³⌉` proposals; output
`FAIL` if exceeded", PDF p. 38): `none` on timeout. -/
noncomputable def boxDrawC (E : ℤ) (bd : BoxData) : Comp (Option (ℤ × ℤ)) :=
  Comp.capLoop prim X.C.P.Tbox (X.boxPropC prim E bd)

theorem ok_boxDrawC (E : ℤ) (bd : BoxData) : (X.boxDrawC prim E bd).Ok :=
  ⟨Comp.meas_capLoop prim (X.ok_boxPropC prim E bd).1 _,
    Comp.halts_capLoop prim (X.ok_boxPropC prim E bd).2 _⟩

/-! #### Checks read from a prime factorization -/

/-- "`v_p(n) ≤ 1` for all `p ∈ P(y)`" (`P(y) = {p prime : y/2 < p ≤ y}`), over the
factorization of `n`: for each `(p, e)`, the comparisons `y/2 < p`, `p ≤ y` and, if both hold,
`e ≤ 1`. -/
noncomputable def sqfreeDyC (y : ℤ) (fac' : List (ℕ × ℕ)) : Comp Bool :=
  prim.divC y 2 >>=ᶜ fun h => prim.allC (fun pe : ℕ × ℕ =>
    prim.ltC h.1 pe.1 >>=ᶜ fun t₁ => if t₁ then prim.leC pe.1 y >>=ᶜ fun t₂ =>
      if t₂ then prim.leC pe.2 1 else Comp.pure true
    else Comp.pure true) fac'

theorem ok_sqfreeDyC (y : ℤ) (fac' : List (ℕ × ℕ)) : (sqfreeDyC prim y fac').Ok :=
  Comp.ok_bind (prim.ok_divC _ _) fun _ => prim.ok_allC (fun pe => Comp.ok_bind
    (prim.ok_ltC _ _) fun t₁ => by
      split
      · exact Comp.ok_bind (prim.ok_leC _ _) fun t₂ => by
          split
          · exact prim.ok_leC _ _
          · exact Comp.ok_pure _
      · exact Comp.ok_pure _) _

/-- `w̃_{y,u}(n)` as a reduced fraction `(numerator, denominator)`, from the factorization of `n`
(Lemma 3.5(1), PDF p. 18): charged `(ln N)^{O(1)}`. -/
noncomputable def wtC (y u : ℕ) (n : ℤ) : Comp (ℕ × ℕ) :=
  prim.polyLogC X.C.N ((wt y u n).num.toNat, (wt y u n).den)

/-- `(y*(X*, Y_k), u₀(X*, Y_k))` for the rational scale `X* = num/den` (Definition 2.7(3),
Lemma 2.8, PDF pp. 11–12): charged `(ln N)^{O(1)}`; returned as `(u₀, y*)`. -/
noncomputable def tunedC (num den : ℤ) (k : ℕ) : Comp (ℕ × ℕ) :=
  prim.polyLogC X.C.N (X.C.P.tuned ((num : ℚ) / den) k)

/-- `E_q` (Definition 2.7(4)) and `T_try(q, κ)` (Definition 4.5), evaluated on demand: charged
`(ln N)^{O(1)}` (Lemma 2.8; `T_try` see the module docstring). -/
noncomputable def eqTtryC (q : ℕ) (κ : ℝ) : Comp (ℕ × ℕ) :=
  prim.polyLogC X.C.N (X.C.P.Efun q, X.C.P.Ttry q κ)

/-! #### The root step (Definition 4.5(1), PDF p. 38) -/

/-- What an accepted root trial carries: `a₀`, `n_rat`, `n_alg`, `n′_alg` and the factorizations
of `n_rat`, `n_alg`. -/
abbrev RootAccC := ((ℤ × ℤ) × ℤ) × (ℤ × ℤ) × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- "Check `n ∈ ℤ ∩ [1, ⌊½√N⌋]`": `1 ≤ n`, then `n ≤ ⌊½√N⌋`. -/
noncomputable def rangeC (s n : ℤ) : Comp Bool :=
  prim.leC 1 n >>=ᶜ fun t => if t then prim.leC n s else Comp.pure false

theorem ok_rangeC (s n : ℤ) : (rangeC prim s n).Ok :=
  Comp.ok_bind (prim.ok_leC _ _) fun t => by
    split
    · exact prim.ok_leC _ _
    · exact Comp.ok_pure _

theorem out_rangeC (s n : ℤ) (ω : ℕ → Bool) :
    (rangeC prim s n).out ω = some (decide (1 ≤ n ∧ n ≤ s)) := by
  unfold rangeC
  rw [Comp.out_bind, prim.out_leC]
  simp only [Option.bind_some, decide_eq_true_eq]
  by_cases h : 1 ≤ n
  · simp [h, prim.out_leC]
  · simp [h, Comp.out, Comp.pure]

/-- One trial of the root step (the two bullets of Definition 4.5(1)):
* draw `a₀` (capped; `FAIL` on timeout); check `gcd(a₀, b₀) = 1` (else skip); `g* = gcd(a₀g₁ −
  b₀g₀, N)` (`SPLIT` if proper, skip if `N`);
* `n_rat = (a₀g₁ − b₀g₀)/q₀` (`divC`; "`∈ ℤ`" is the zero test of the remainder), `n_alg = f₁(a₀)`,
  `n′_alg = f₂(a₀)`; the range checks; `FactorPos(n_rat)`, `FactorPos(n_alg)`;
  `(y_r, u_r) = (y*(n_rat, B), u₀(n_rat, B))`, `(y_a, u_a) = (y*(M a₀ᵈ, Y₂), u₀(M a₀ᵈ, Y₂))`;
  `y_r, y_a ≥ 2¹⁰⁰`; `w̃_{y_r,u_r}(n_rat) > 0` and `v_p(n_rat) ≤ 1` for `p ∈ P(y_r)`;
  `p_acc = w̃_{y_a,u_a}(n_alg)` and the capped exact `Bernoulli(p_acc)` coin (`FAIL` on timeout). -/
noncomputable def rootTrialC (s : ℤ) (q₀ : ℕ) (E : ℤ) (bd : BoxData) :
    Comp (TrialStep RootAccC) :=
  let P := X.C.P
  X.boxDrawC prim E bd >>=ᶜ fun o => match o with
  | none => Comp.pure .fail
  | some w =>
  prim.gcdC w.1 w.2 >>=ᶜ fun g₁ => prim.eqC g₁ 1 >>=ᶜ fun cop => if cop then
  (prim.mul w.1 X.C.g₁).run >>=ᶜ fun x₁ => (prim.mul w.2 X.C.g₀).run >>=ᶜ fun x₂ =>
  prim.subC x₁ x₂ >>=ᶜ fun x => prim.gcdC x P.N >>=ᶜ fun g =>
  prim.gateC P.N g TrialStep.split .skip (
  prim.divC x q₀ >>=ᶜ fun qr => prim.eqC qr.2 0 >>=ᶜ fun ex => if ex then
  X.fC prim .one w >>=ᶜ fun na => X.fC prim .two w >>=ᶜ fun na' =>
  rangeC prim s qr.1 >>=ᶜ fun r₁ => if r₁ then rangeC prim s na >>=ᶜ fun r₂ => if r₂ then
  rangeC prim s na' >>=ᶜ fun r₃ => if r₃ then
  factorPosC prim fac qr.1 >>=ᶜ fun fr => factorPosC prim fac na >>=ᶜ fun fa =>
  X.tunedC prim qr.1 1 P.J >>=ᶜ fun tr =>
  prim.powC w.1 X.C.d >>=ᶜ fun ad => (prim.mul P.M ad).run >>=ᶜ fun Mad =>
  X.tunedC prim Mad 1 2 >>=ᶜ fun ta =>
  prim.leC (2 ^ 100) tr.2 >>=ᶜ fun y₁ => if y₁ then prim.leC (2 ^ 100) ta.2 >>=ᶜ fun y₂ =>
  if y₂ then
  X.wtC prim tr.2 tr.1 qr.1 >>=ᶜ fun wr => prim.ltC 0 wr.1 >>=ᶜ fun pos => if pos then
  sqfreeDyC prim tr.2 fr >>=ᶜ fun sq => if sq then
  X.wtC prim ta.2 ta.1 na >>=ᶜ fun pa =>
  prim.drawB pa.1 pa.2 P.Tel >>=ᶜ fun c => match c with
    | none => Comp.pure .fail
    | some true => Comp.pure (.accept ((w, qr.1), (na, na'), fr, fa))
    | some false => Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip else Comp.pure .skip
  else Comp.pure .skip)
  else Comp.pure .skip

/-! #### `AlgNode` (Definition 4.5(2), PDF pp. 38–39) -/

/-- What an accepted node trial carries: `a`, `f_ι(a)`, `C_{ι′} = f_{ι′}(a)`, `C_ι = f_ι(a)/q`,
and the factorizations of `C_ι`, `C_{ι′}`. -/
abbrev NodeAccC := ((ℤ × ℤ) × ℤ × ℤ × ℤ) × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- `y*_{t,ι}`. -/
def hyS (ι : Side) (e : HEntry) : ℤ := DescCtx.hy ι e

/-- `b*_{t₁} a*_{t₂} − a*_{t₁} b*_{t₂}` (two `mul`, one subtraction). -/
noncomputable def crossC (e₁ e₂ : HEntry) : Comp ℤ :=
  (prim.mul e₁.1.2 e₂.1.1).run >>=ᶜ fun x => (prim.mul e₁.1.1 e₂.1.2).run >>=ᶜ fun y =>
    prim.subC x y

theorem ok_crossC (e₁ e₂ : HEntry) : (crossC prim e₁ e₂).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    prim.ok_subC _ _

/-- The three checks "from its prime factorization" on `Δ′_t` (Definition 4.5(2), second
bullet): `gcd(Δ′_t, y*_{t,1}y*_{t,2}) = ∏_{(p,e)} p^{min(e, v_p(y*_{t,1}y*_{t,2}))} ≤ E_gcd`;
`∏_{p ∣ Δ′_t : ∃ t₁<t₂<r, p ∣ (b*_{t₁}a*_{t₂} − a*_{t₁}b*_{t₂})} p ≤ E_gcd`;
`∏_{p ∣ Δ′_t : p² ≤ H₀, v_p(Δ′_t) ≥ 2} p^{min(v_p(Δ′_t), e_{H₀}(p))} ≤ K₀`. -/
noncomputable def facChecksC (H : List HEntry) (e : HEntry) (fd : List (ℕ × ℕ)) : Comp Bool :=
  let P := X.C.P
  (prim.mul e.2.1 e.2.2).run >>=ᶜ fun Y =>
  prim.prodC (fun pe : ℕ × ℕ => prim.vcapC pe.1 pe.2 Y 0 >>=ᶜ fun m => prim.powC pe.1 m) fd 1
    >>=ᶜ fun G => prim.leC G P.Egcd >>=ᶜ fun c₁ => if c₁ then
  prim.prodC (fun pe : ℕ × ℕ =>
      prim.anyPairC (fun e₁ e₂ => crossC prim e₁ e₂ >>=ᶜ fun D => prim.dvdC pe.1 D) H
        >>=ᶜ fun t => if t then Comp.pure (pe.1 : ℤ) else Comp.pure 1) fd 1
    >>=ᶜ fun R => prim.leC R P.Egcd >>=ᶜ fun c₂ => if c₂ then
  prim.prodC (fun pe : ℕ × ℕ =>
      (prim.mul pe.1 pe.1).run >>=ᶜ fun p2 => prim.leC p2 P.H0 >>=ᶜ fun t₁ => if t₁ then
        prim.leC 2 pe.2 >>=ᶜ fun t₂ => if t₂ then
          prim.polyLogC X.C.N (P.eH0 pe.1) >>=ᶜ fun eh => prim.leC pe.2 eh >>=ᶜ fun t₃ =>
            prim.powC pe.1 (if t₃ then pe.2 else eh)
        else Comp.pure 1
      else Comp.pure 1) fd 1
    >>=ᶜ fun K => prim.leC K P.K0
  else Comp.pure false else Comp.pure false

/-- The per-ancestor checks of the second bullet for one `t`: `Δ_t = |b*_t a − a*_t b|`,
`1 ≤ Δ_t ≤ ⌊½√N⌋`, `M_wed Δ_t ≥ a*_t E_q`, `Δ′_t = Δ_t/q^{v_q(Δ_t)}`, `FactorPos(Δ′_t)` and the
checks from its factorization. -/
noncomputable def ancCheckC (s : ℤ) (q : ℕ) (E : ℤ) (H : List HEntry) (w : ℤ × ℤ) (e : HEntry) :
    Comp Bool :=
  (prim.mul e.1.2 w.1).run >>=ᶜ fun x => (prim.mul e.1.1 w.2).run >>=ᶜ fun y =>
  prim.subC x y >>=ᶜ fun D => prim.absC D >>=ᶜ fun Δ =>
  rangeC prim s Δ >>=ᶜ fun r => if r then
  (prim.mul X.C.P.Mwed Δ).run >>=ᶜ fun l => (prim.mul e.1.1 E).run >>=ᶜ fun rr =>
  prim.leC rr l >>=ᶜ fun t => if t then
  prim.stripC q Δ.toNat Δ >>=ᶜ fun Δ' => factorPosC prim fac Δ' >>=ᶜ fun fd =>
    X.facChecksC prim H e fd
  else Comp.pure false else Comp.pure false

/-- One trial of `AlgNode(ι, q, r_q; H)` in bucket `j` (the three bullets of Definition 4.5(2)). -/
noncomputable def nodeTrialC (s : ℤ) (ι : Side) (j q : ℕ) (E : ℤ) (bd : BoxData)
    (H : List HEntry) : Comp (TrialStep NodeAccC) :=
  let P := X.C.P
  X.boxDrawC prim E bd >>=ᶜ fun o => match o with
  | none => Comp.pure .fail
  | some w =>
  prim.gcdC w.1 w.2 >>=ᶜ fun g₁ => prim.eqC g₁ 1 >>=ᶜ fun cop => if cop then
  (prim.mul w.1 X.C.g₁).run >>=ᶜ fun x₁ => (prim.mul w.2 X.C.g₀).run >>=ᶜ fun x₂ =>
  prim.subC x₁ x₂ >>=ᶜ fun x => prim.gcdC x P.N >>=ᶜ fun g =>
  prim.gateC P.N g TrialStep.split .skip (
  prim.allC (X.ancCheckC prim fac s q E H w) H >>=ᶜ fun anc => if anc then
  X.fC prim ι w >>=ᶜ fun fι => prim.divC fι q >>=ᶜ fun qr => prim.eqC qr.2 0 >>=ᶜ fun ex =>
  if ex then X.fC prim ι.other w >>=ᶜ fun Co =>
  rangeC prim s qr.1 >>=ᶜ fun r₁ => if r₁ then rangeC prim s Co >>=ᶜ fun r₂ => if r₂ then
  (prim.add j 2).run >>=ᶜ fun j2 => prim.leC j2 P.J >>=ᶜ fun tk =>
  prim.powC w.1 X.C.d >>=ᶜ fun ad => (prim.mul P.M ad).run >>=ᶜ fun Mad =>
  X.tunedC prim Mad q (if tk then j + 2 else P.J) >>=ᶜ fun t₁ =>
  X.tunedC prim Mad 1 (if tk then j + 2 else P.J) >>=ᶜ fun t₂ =>
  prim.leC (2 ^ 100) t₁.2 >>=ᶜ fun y₁ => if y₁ then prim.leC (2 ^ 100) t₂.2 >>=ᶜ fun y₂ =>
  if y₂ then
  factorPosC prim fac qr.1 >>=ᶜ fun fS => factorPosC prim fac Co >>=ᶜ fun fO =>
  X.wtC prim t₁.2 t₁.1 qr.1 >>=ᶜ fun w₁ => X.wtC prim t₂.2 t₂.1 Co >>=ᶜ fun w₂ =>
  (prim.mul w₁.1 w₂.1).run >>=ᶜ fun pn => (prim.mul w₁.2 w₂.2).run >>=ᶜ fun pd =>
  prim.drawB pn.toNat pd.toNat P.Tel >>=ᶜ fun c => match c with
    | none => Comp.pure .fail
    | some true => Comp.pure (.accept ((w, fι, Co, qr.1), fS, fO))
    | some false => Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip)
  else Comp.pure .skip

/-- The bucket index `j` with `q ∈ I_j = (Y_{j+1}, Y_j]`: the comparisons `Y_{j+1} < q` for
`j = 0, 1, …` (the `Y_j` are stored Definition 2.7 parameters); the loop counter is charged. -/
noncomputable def bucketC (q : ℕ) : ℕ → ℕ → Comp ℕ
  | 0, j => prim.loopStop (Comp.pure j)
  | k + 1, j => prim.loopStep (k + 1) (prim.ltC (X.C.P.Y (j + 1)) q >>=ᶜ fun t =>
      if t then Comp.pure j else bucketC q k (j + 1))

theorem ok_bucketC (q : ℕ) : ∀ k j, (X.bucketC prim q k j).Ok
  | 0, _ => prim.ok_loopStop (Comp.ok_pure _)
  | k + 1, _ => prim.ok_loopStep _ (Comp.ok_bind (prim.ok_ltC _ _) fun t => by
      split
      · exact Comp.ok_pure _
      · exact ok_bucketC q k _)

/-- The gate before a child call: `g* = gcd(p, N)` (`SPLIT` if proper, `FAIL` if `N`), then
`p ∤ b` (else `FAIL`), then `call`. -/
noncomputable def childGateC {β : Type} (p : ℕ) (w : ℤ × ℤ) (call : Comp (DOut β)) :
    Comp (DOut β) :=
  prim.gcdC p X.C.N >>=ᶜ fun g => prim.gateC X.C.N g DOut.split .fail (
    prim.dvdC p w.2 >>=ᶜ fun t => if t then Comp.pure .fail else call)

theorem ok_childGateC {β : Type} (p : ℕ) (w : ℤ × ℤ) {call : Comp (DOut β)} (h : call.Ok) :
    (X.childGateC prim p w call).Ok :=
  Comp.ok_bind (prim.ok_gcdC _ _) fun _ => prim.ok_gateC _ _ _ _ (Comp.ok_bind (prim.ok_dvdC _ _)
    fun t => by
      split
      · exact Comp.ok_pure _
      · exact h)

/-- The child filter on a factorization entry `(p, e)` of `C_s`: `B < p`, `p ≤ y`, `p ∤ c_{s,d}`,
`e` odd (`divC e 2` and the test `rem = 1`). -/
noncomputable def childOkC (y : ℕ) (cd : ℤ) (pe : ℕ × ℕ) : Comp Bool :=
  prim.ltC X.C.P.B pe.1 >>=ᶜ fun t₁ => if t₁ then prim.leC pe.1 y >>=ᶜ fun t₂ => if t₂ then
    prim.dvdC pe.1 cd >>=ᶜ fun t₃ => if t₃ then Comp.pure false else
      prim.divC pe.2 2 >>=ᶜ fun qr => prim.eqC qr.2 1
  else Comp.pure false else Comp.pure false

theorem ok_childOkC (y : ℕ) (cd : ℤ) (pe : ℕ × ℕ) : (X.childOkC prim y cd pe).Ok := by
  unfold childOkC
  refine Comp.ok_bind (prim.ok_ltC _ _) fun t₁ => ?_
  split
  · refine Comp.ok_bind (prim.ok_leC _ _) fun t₂ => ?_
    split
    · refine Comp.ok_bind (prim.ok_dvdC _ _) fun t₃ => ?_
      split
      · exact Comp.ok_pure _
      · exact Comp.ok_bind (prim.ok_divC _ _) fun _ => prim.ok_eqC _ _
    · exact Comp.ok_pure _
  · exact Comp.ok_pure _

/-- The children of a node: for each factorization entry `(p, e)` of `C_s` in order, the child
filter, the gate, and `call p (a b⁻¹ mod p)` (`resC`). -/
noncomputable def kidsC {β : Type} [Sized β] (y : ℕ) (cd : ℤ) (w : ℤ × ℤ) (fs : List (ℕ × ℕ))
    (call : ℕ → ℕ → Comp (DOut (List β))) : Comp (DOut (List β)) :=
  prim.seqC (fun pe : ℕ × ℕ => X.childOkC prim y cd pe >>=ᶜ fun t => if t then
      X.childGateC prim pe.1 w (prim.resC w.1 w.2 pe.1 >>=ᶜ fun r => call pe.1 r)
    else Comp.pure (.ok [])) fs

theorem ok_kidsC {β : Type} [Sized β] (y : ℕ) (cd : ℤ) (w : ℤ × ℤ) (fs : List (ℕ × ℕ))
    {call : ℕ → ℕ → Comp (DOut (List β))} (h : ∀ p r, (call p r).Ok) :
    (X.kidsC prim y cd w fs call).Ok :=
  prim.ok_seqC (fun pe => Comp.ok_bind (X.ok_childOkC prim _ _ _) fun t => by
    split
    · exact X.ok_childGateC prim _ _ (Comp.ok_bind (prim.ok_resC _ _ _) fun _ => h _ _)
    · exact Comp.ok_pure _) fs

/-- **`AlgNode(ι, q, r_q; H)`** with sign `σ_par` (Definition 4.5(2)): the gate `gcd(q, N)`;
non-skewness, `q ∤ y*_{t,ι′}`, `q ∤ |b*_{t₁}a*_{t₂} − a*_{t₁}b*_{t₂}|` ("if any check fails,
output `FAIL`"); `E_q`, `T_try(q)`; the trials; on acceptance, if `j ≤ J − 3`, the children on
side `ι` (sign `−σ_par`, a charged negation) then side `ι′` (sign `σ_par`), primes in the order of
the factorization. `fuel` bounds the depth for Lean only. -/
noncomputable def algNodeC (s : ℤ) : ℕ → Side → ℕ → ℕ → List HEntry → ℤ →
    Comp (DOut (List NodeOut))
  | 0, _, _, _, _, _ => Comp.pure .fail
  | fuel + 1, ι, q, rq, H, σ =>
    let P := X.C.P
    prim.gcdC q P.N >>=ᶜ fun g => prim.gateC P.N g DOut.split .fail (
    X.nonSkewC prim q rq >>=ᶜ fun ns => if ns then
    prim.anyC (fun e => prim.dvdC q (hyS ι.other e)) H >>=ᶜ fun b₁ => if b₁ then Comp.pure .fail
    else
    prim.anyPairC (fun e₁ e₂ => crossC prim e₁ e₂ >>=ᶜ fun D => prim.absC D >>=ᶜ fun aD =>
      prim.dvdC q aD) H >>=ᶜ fun b₂ => if b₂ then Comp.pure .fail else
    X.bucketC prim q P.J 0 >>=ᶜ fun j =>
    X.eqTtryC prim q 2 >>=ᶜ fun ET =>
    boxSetupC prim q rq ET.1 >>=ᶜ fun bd =>
    bindDC (prim.trialLoopC (X.nodeTrialC prim fac s ι j q ET.1 bd H) ET.2) fun acc =>
    let w := acc.1.1
    let me : NodeOut := ⟨ι, w, σ, acc.2.1, acc.2.2⟩
    (prim.add j 3).run >>=ᶜ fun j3 => prim.leC j3 P.J >>=ᶜ fun deep => if deep then
      prim.negC σ >>=ᶜ fun nσ =>
      let H' := H ++ [(w, if ι = .one then acc.1.2.1 else acc.1.2.2.1,
        if ι = .one then acc.1.2.2.1 else acc.1.2.1)]
      bindDC (X.kidsC prim (P.ycap j) (X.cds ι) w acc.2.1 fun p r =>
          algNodeC s fuel ι p r H' nσ) fun rs₁ =>
      bindDC (X.kidsC prim (P.ycap j) (X.cds ι.other) w acc.2.2 fun p r =>
          algNodeC s fuel ι.other p r H' σ) fun rs₂ =>
      Comp.pure (.ok (me :: (rs₁ ++ rs₂)))
    else Comp.pure (.ok [me])
    else Comp.pure .fail)

/-- **`DescentTree(q₀)`** with the paper's caps (Definition 4.5(1)). Preconditions (not checked,
as in the paper): `gcd(c_{1,d} c_{2,d}, N) = 1`, `q₀ ∈ P₀(g₀, g₁)`, `q₀ ∤ c_{1,d} c_{2,d}`. -/
noncomputable def descentTreeC (q₀ : ℕ) : Comp (DOut TreeOut) :=
  let P := X.C.P
  X.sqrtHalfC prim >>=ᶜ fun s =>
  prim.resC X.C.g₀ X.C.g₁ q₀ >>=ᶜ fun rr =>
  X.nonSkewC prim q₀ rr >>=ᶜ fun ns => if ns then
  X.eqTtryC prim q₀ 2.75 >>=ᶜ fun ET =>
  boxSetupC prim q₀ rr ET.1 >>=ᶜ fun bd =>
  bindDC (prim.trialLoopC (X.rootTrialC prim fac s q₀ ET.1 bd) ET.2) fun acc =>
    let w := acc.1.1
    factorPosC prim fac acc.2.1.2 >>=ᶜ fun fa' =>
    bindDC (X.kidsC prim (P.Y 2) (X.cds .one) w acc.2.2.2 fun p r =>
        X.algNodeC prim fac s P.J .one p r [(w, acc.2.1.1, acc.2.1.2)] 1) fun rs =>
    Comp.pure (.ok ⟨w, acc.1.2, acc.2.2.1, acc.2.2.2, fa', rs⟩)
  else Comp.pure .fail

/-! ### The capped `DescentTree` halts on every coin sequence and is measurable -/

variable {fac}

theorem ok_rootTrialC (hfac : ∀ m, (fac m).Ok) (s : ℤ) (q₀ : ℕ) (E : ℤ) (bd : BoxData) :
    (X.rootTrialC prim fac s q₀ E bd).Ok := by
  unfold rootTrialC
  refine Comp.ok_bind (X.ok_boxDrawC prim E bd) fun o => ?_
  rcases o with _ | w
  · exact Comp.ok_pure _
  dsimp only
  refine Comp.ok_bind (prim.ok_gcdC _ _) fun _ => Comp.ok_bind (prim.ok_eqC _ _) fun cop => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_subC _ _) fun _ => Comp.ok_bind (prim.ok_gcdC _ _) fun _ =>
    prim.ok_gateC _ _ _ _ ?_
  refine Comp.ok_bind (prim.ok_divC _ _) fun _ => Comp.ok_bind (prim.ok_eqC _ _) fun ex => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (X.ok_fC prim _ _) fun _ => Comp.ok_bind (X.ok_fC prim _ _) fun _ =>
    Comp.ok_bind (ok_rangeC prim _ _) fun r₁ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_rangeC prim _ _) fun r₂ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_rangeC prim _ _) fun r₃ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_factorPosC prim fac hfac _) fun _ =>
    Comp.ok_bind (ok_factorPosC prim fac hfac _) fun _ =>
    Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => Comp.ok_bind (prim.ok_powC _ _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_polyLogC _ _) fun _ =>
    Comp.ok_bind (prim.ok_leC _ _) fun y₁ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_leC _ _) fun y₂ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => Comp.ok_bind (prim.ok_ltC _ _) fun pos => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_sqfreeDyC prim _ _) fun sq => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => Comp.ok_bind (prim.ok_drawB _ _ _) fun c => ?_
  rcases c with _ | _ | _ <;> exact Comp.ok_pure _

theorem ok_facChecksC (H : List HEntry) (e : HEntry)
    (fd : List (ℕ × ℕ)) : (X.facChecksC prim H e fd).Ok := by
  unfold facChecksC
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_prodC (fun _ =>
    Comp.ok_bind (prim.ok_vcapC _ _ _ _) fun _ => prim.ok_powC _ _) _ _) fun _ =>
    Comp.ok_bind (prim.ok_leC _ _) fun c₁ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_prodC (fun _ => Comp.ok_bind (prim.ok_anyPairC (fun _ _ =>
    Comp.ok_bind (ok_crossC prim _ _) fun _ => prim.ok_dvdC _ _) _) fun t => ?_) _ _) fun _ =>
    Comp.ok_bind (prim.ok_leC _ _) fun c₂ => ?_
  · split
    · exact Comp.ok_pure _
    · exact Comp.ok_pure _
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_prodC (fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_leC _ _) fun t₁ => ?_) _ _) fun _ => prim.ok_leC _ _
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_leC _ _) fun t₂ => ?_
  split
  swap; · exact Comp.ok_pure _
  exact Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => Comp.ok_bind (prim.ok_leC _ _) fun _ =>
    prim.ok_powC _ _

theorem ok_ancCheckC (hfac : ∀ m, (fac m).Ok) (s : ℤ) (q : ℕ) (E : ℤ) (H : List HEntry)
    (w : ℤ × ℤ) (e : HEntry) : (X.ancCheckC prim fac s q E H w e).Ok := by
  unfold ancCheckC
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_subC _ _) fun _ => Comp.ok_bind (prim.ok_absC _) fun _ =>
    Comp.ok_bind (ok_rangeC prim _ _) fun r => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_leC _ _) fun t => ?_
  split
  swap; · exact Comp.ok_pure _
  exact Comp.ok_bind (prim.ok_stripC _ _ _) fun _ => Comp.ok_bind (ok_factorPosC prim fac hfac _)
    fun _ => X.ok_facChecksC prim _ _ _

theorem ok_nodeTrialC (hfac : ∀ m, (fac m).Ok) (s : ℤ) (ι : Side) (j q : ℕ) (E : ℤ)
    (bd : BoxData) (H : List HEntry) : (X.nodeTrialC prim fac s ι j q E bd H).Ok := by
  unfold nodeTrialC
  refine Comp.ok_bind (X.ok_boxDrawC prim E bd) fun o => ?_
  rcases o with _ | w
  · exact Comp.ok_pure _
  dsimp only
  refine Comp.ok_bind (prim.ok_gcdC _ _) fun _ => Comp.ok_bind (prim.ok_eqC _ _) fun cop => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_subC _ _) fun _ => Comp.ok_bind (prim.ok_gcdC _ _) fun _ =>
    prim.ok_gateC _ _ _ _ ?_
  refine Comp.ok_bind (prim.ok_allC (X.ok_ancCheckC prim hfac s q E H w) _) fun anc => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (X.ok_fC prim _ _) fun _ => Comp.ok_bind (prim.ok_divC _ _) fun _ =>
    Comp.ok_bind (prim.ok_eqC _ _) fun ex => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (X.ok_fC prim _ _) fun _ => Comp.ok_bind (ok_rangeC prim _ _) fun r₁ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_rangeC prim _ _) fun r₂ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_leC _ _) fun _ =>
    Comp.ok_bind (prim.ok_powC _ _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => Comp.ok_bind (prim.ok_polyLogC _ _) fun _ =>
    Comp.ok_bind (prim.ok_leC _ _) fun y₁ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_leC _ _) fun y₂ => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (ok_factorPosC prim fac hfac _) fun _ =>
    Comp.ok_bind (ok_factorPosC prim fac hfac _) fun _ =>
    Comp.ok_bind (prim.ok_polyLogC _ _) fun _ => Comp.ok_bind (prim.ok_polyLogC _ _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (prim.ok_drawB _ _ _) fun c => ?_
  rcases c with _ | _ | _ <;> exact Comp.ok_pure _

theorem ok_algNodeC (hfac : ∀ m, (fac m).Ok) (s : ℤ) :
    ∀ fuel ι q rq H σ, (X.algNodeC prim fac s fuel ι q rq H σ).Ok
  | 0, _, _, _, _, _ => Comp.ok_pure _
  | fuel + 1, ι, q, rq, H, σ => by
    unfold algNodeC
    refine Comp.ok_bind (prim.ok_gcdC _ _) fun _ => prim.ok_gateC _ _ _ _ ?_
    refine Comp.ok_bind (X.ok_nonSkewC prim _ _) fun ns => ?_
    split
    swap; · exact Comp.ok_pure _
    refine Comp.ok_bind (prim.ok_anyC (fun _ => prim.ok_dvdC _ _) _) fun b₁ => ?_
    split
    · exact Comp.ok_pure _
    refine Comp.ok_bind (prim.ok_anyPairC (fun _ _ => Comp.ok_bind (ok_crossC prim _ _) fun _ =>
      Comp.ok_bind (prim.ok_absC _) fun _ => prim.ok_dvdC _ _) _) fun b₂ => ?_
    split
    · exact Comp.ok_pure _
    refine Comp.ok_bind (X.ok_bucketC prim _ _ _) fun j => Comp.ok_bind (prim.ok_polyLogC _ _)
      fun ET => Comp.ok_bind (ok_boxSetupC prim _ _ _) fun bd =>
      ok_bindDC (prim.ok_trialLoopC (X.ok_nodeTrialC prim hfac s ι j q _ bd H) _)
        fun acc => ?_
    refine Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_leC _ _) fun deep => ?_
    split
    swap; · exact Comp.ok_pure _
    exact Comp.ok_bind (prim.ok_negC _) fun _ => ok_bindDC (X.ok_kidsC prim _ _ _ _
      fun p r => ok_algNodeC hfac s fuel _ _ _ _ _) fun _ => ok_bindDC (X.ok_kidsC prim
        _ _ _ _ fun p r => ok_algNodeC hfac s fuel _ _ _ _ _) fun _ => Comp.ok_pure _

/-- **The capped `DescentTree` is measurable and halts on every coin sequence** (given that the
recursive `Factor` calls are). -/
theorem ok_descentTreeC (hfac : ∀ m, (fac m).Ok) (q₀ : ℕ) : (X.descentTreeC prim fac q₀).Ok := by
  unfold descentTreeC
  refine Comp.ok_bind (X.ok_sqrtHalfC prim) fun s => Comp.ok_bind (prim.ok_resC _ _ _) fun rr =>
    Comp.ok_bind (X.ok_nonSkewC prim _ _) fun ns => ?_
  split
  swap; · exact Comp.ok_pure _
  refine Comp.ok_bind (prim.ok_polyLogC _ _) fun ET => Comp.ok_bind (ok_boxSetupC prim _ _ _)
    fun bd =>
    ok_bindDC (prim.ok_trialLoopC (X.ok_rootTrialC prim hfac s q₀ _ bd) _) fun acc => ?_
  exact Comp.ok_bind (ok_factorPosC prim fac hfac _) fun _ => ok_bindDC (X.ok_kidsC prim _ _
    _ _ fun p r => X.ok_algNodeC prim hfac s _ _ _ _ _ _) fun _ => Comp.ok_pure _

end DescCtx

/-! ### `Q_good` for the algorithm actually run (Lemma 4.6(2), PDF p. 39) -/

/-- `DescentTree(q₀) ≠ FAIL`. -/
def DOut.NotFail {α : Type} : DOut α → Prop
  | .fail => False
  | _ => True

namespace PolyCtx

open Real

/-- `Q_good` (Lemma 4.6(2), PDF p. 39) for the capped `DescentTree` (`descentTreeC`):
"`Q_good := {q₀ ∈ Q₀(g₀, g₁) : q₀ ∤ c_{1,d} c_{2,d}, Pr_{ω_tree}[DescentTree(q₀) ≠ FAIL] ≥
1 − (ln N)^{−2}}`". The probability is over the coins of the whole call (the recursive `Factor`
calls included; `Factor` has zero error, so their outputs do not depend on their coins). -/
noncomputable def QgoodC (C : PolyCtx) (prim : Primitives) (fac : ℕ → Comp (List (ℕ × ℕ)))
    (c₁ c₂ : C.Vec) : Finset ℕ := by
  classical exact (C.P.goodRootPrimes C.g₀ C.g₁).filter fun (q₀ : ℕ) =>
    ¬ (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂ ∧
      ENNReal.ofReal (1 - (log C.N) ^ (-(2 : ℝ))) ≤
        ((DescCtx.mk C c₁ c₂).descentTreeC prim fac q₀).outProb DOut.NotFail

/-- The conclusion of Lemma 4.6(2) (PDF p. 39) for a pair `(c̃⁽¹⁾, c̃⁽²⁾)`, with `Q_good` for the
capped `DescentTree`: "`gcd(c_{1,d} c_{2,d}, N) = 1`, `gcd(g₁^{d−1} f̃′_ι(c_{ι,d} m_N), N) = 1`
(`ι = 1, 2`), and the subset `Q_good` … satisfies `|Q_good| ≥ ¾|P₀(g₀, g₁)|`". -/
def DescentReadyC (C : PolyCtx) (prim : Primitives) (fac : ℕ → Comp (List (ℕ × ℕ)))
    (c₁ c₂ : C.Vec) : Prop :=
  Int.gcd (C.cd c₁ * C.cd c₂) C.N = 1 ∧
    Int.gcd (C.g₁ ^ (C.d - 1) * (Polynomial.derivative (C.ftil c₁)).eval (C.cd c₁ * C.mN)) C.N = 1 ∧
    Int.gcd (C.g₁ ^ (C.d - 1) * (Polynomial.derivative (C.ftil c₂)).eval (C.cd c₂ * C.mN)) C.N = 1 ∧
    3 * (C.P.rootPrimes C.g₀ C.g₁).card ≤ 4 * (C.QgoodC prim fac c₁ c₂).card

end PolyCtx

end IntegerFactorization
