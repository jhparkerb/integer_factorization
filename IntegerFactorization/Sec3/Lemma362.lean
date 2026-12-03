import IntegerFactorization.PrimSteps
import IntegerFactorization.Sec3.LatticeBox
import IntegerFactorization.Sec6.Descent
import IntegerFactorization.Sec6.Caps
import IntegerFactorization.Elementary

/-!
# Lemma 3.6(2): the non-skewed special-q box count and the exact sampler (PDF pp. 24–25)

Lemma 3.6(2) (PDF p. 24): "For any prime `q ∈ (B, Q₀]` and `r_q ∈ {0, …, q − 1}`, put
`Λ_{q,r_q} := {(a, b) ∈ ℤ² : a ≡ b r_q (mod q)}` (`det Λ_{q,r_q} = q`). Call `(q, r_q)`
non-skewed if `λ₁(Λ_{q,r_q}) ≥ √q/S_skew`. If `(q, r_q)` is non-skewed, then
`E_q²/(33q) ≤ |Λ_{q,r_q} ∩ B_q| ≤ E_q²/(31q)`,
`#{(a, b) ∈ Λ_{q,r_q} ∩ B_q : gcd(a, b) = 1} = (6/π²)(E_q²/(32q))(1 + O(L_N(1/3, −1/2)))`.
A deterministic algorithm tests non-skewness in `O((ln N)³)` time and `O(ln N)` space. When
`(q, r_q)` is non-skewed, an exact rejection sampler draws from `Unif(Λ_{q,r_q} ∩ B_q)` with
per-proposal acceptance probability `≥ 1/825`, taking `O((ln N)²)` time and deterministic
`O(ln N)` space per proposal."

The statement is `lemma_3_6_2`, at the end of this file. The programs it is about are defined
here, before the proofs of Lemma 3.6(4) (`Sec3/Lemma364.lean`) and Lemma 4.3 (`Sec4/Lemma43`),
which use its counts:

* `DescCtx.nonSkewC`: the test with the reduced basis it computes (one charge within the stated
  cost, the field `nonSkew` of `StatedStepCosts`);
* the sampler from the reduced basis `(v₁, v₂)`: the setup `boxSetupC` (`K_i = ⌊2E_q/‖v_i‖₂⌋`,
  `kC`) and one proposal: the paper's `boxPropU` (two uncapped §2.1 uniform coordinate draws,
  `uniformUncapped`, then `boxPtC`, the rest of the proposal, one charge within the stated
  per-proposal cost, the field `boxPoint`), and the algorithm's `boxPropC`, the same with each
  coordinate draw capped at `⌈10(L̂₁+1)²⌉` attempts (Definition 6.1). Definition 4.5 runs the
  capped proposals in a capped loop (`DescCtx.boxDrawC`, `Sec6/DescentTreeComp.lean`).

Proof steps (PDF p. 25: "Apply Proposition 2.3(1) to the basis `(q, 0), (r_q, 1)` … Finally,
putting `K_i := ⌊2E_q/‖v_i‖₂⌋ ≥ 1`, every point of `Λ_{q,r_q} ∩ B_q` has `|x_i| ≤ K_i`, and
`∏_{i=1}^2 (2K_i + 1) ≤ 25E_q²/q ≤ 825|Λ_{q,r_q} ∩ B_q|`. Drawing
`(x₁, x₂) ∼ Unif([−K₁, K₁] × [−K₂, K₂])` and accepting iff `x₁v₁ + x₂v₂ ∈ B_q` yields the exact
rejection sampler"):

* the counts: `card_latBox_bounds_of_nonSkewed` (Sec3/LatticeBox.lean);
* `redBasis_lg`: `lagrangeGauss((q,0), (r_q,1))` is a reduced basis (Proposition 2.3(1));
* `out_kC`: `kC` computes `K = ⌊√⌊4E²/‖v‖²⌋⌋ = ⌊2E/‖v‖⌋` (`kVal`);
* `coord_le_K`, `prodK_le`, `prodK_le_825`: `|x_i| ≤ K_i` and `∏(2K_i + 1) ≤ 825|Λ_{q,r_q} ∩ B_q|`;
* `boxPropU_accept`: the paper's proposal accepts every point of `Λ_{q,r_q} ∩ B_q` with
  probability `1/∏(2K_i + 1)` and nothing else; `boxPropU_accept_ge`: acceptance `≥ 1/825`;
* `expTime_boxPropC_le`, `space_boxPropC_le`: the per-proposal cost of the capped proposal.

For the capped proposal of the algorithm: `outProb_boxPropAt_eq` (off a timeout its law is the
paper's, thinned by the probability that neither coordinate draw times out), `boxPropC_timeout`
(a timeout has probability `≤ 2 · 2^{−T_el}`). Sec6/BoxSampler.lean derives Definition 4.5's
facts from these.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp


namespace DescCtx

variable (X : DescCtx) (prim : Primitives)

open Primitives

/-- The non-skewness test of Lemma 3.6(2) together with the reduced basis it computes, at the
cost the paper states. Lemma 3.6(2) (PDF p. 24): "A deterministic algorithm tests non-skewness in
`O((ln N)³)` time and `O(ln N)` space." Its proof (PDF p. 25): "Apply Proposition 2.3(1) to the
basis `(q, 0), (r_q, 1)` of `Λ_{q,r_q}` to obtain a reduced basis `(v₁, v₂)` in deterministic
`O((ln N)³)` time and `O(ln N)` space, and test non-skewness by checking
`‖v₁‖₂² S_skew² ≥ q`." One charge, the field `nonSkew` of `StatedStepCosts` (within
`C · (lg N)³` time and `C · lg N` space), returns the test's bit and the reduced basis `(v₁, v₂)`
(reused by the sampler, as in the proof). -/
noncomputable def nonSkewC [sc : StatedStepCosts prim.C] (q rq : ℕ) :
    Comp (Bool × ((ℤ × ℤ) × (ℤ × ℤ))) :=
  haveI := Classical.dec (X.C.P.NonSkewed q rq)
  Comp.charge (sc.nonSkew X.C.N).time (sc.nonSkew X.C.N).space
    (decide (X.C.P.NonSkewed q rq), lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1))

theorem ok_nonSkewC [StatedStepCosts prim.C]
    (q rq : ℕ) : (X.nonSkewC prim q rq).Ok := Comp.ok_charge _ _ _

/-- The sampler's data: the reduced basis `(v₁, v₂)` and `(K₁, K₂)`. -/
abbrev BoxData := ((ℤ × ℤ) × (ℤ × ℤ)) × (ℤ × ℤ)

/-- `K = ⌊2E_q/‖v‖₂⌋ = ⌊√⌊4E_q²/‖v‖²⌋⌋` (proof of Lemma 3.6(2), PDF p. 25: "putting
`K_i := ⌊2E_q/‖v_i‖₂⌋ ≥ 1`"). The paper states no cost for this step, so its §2.1 arithmetic is
charged at §2.1 cost: `‖v‖²` (two `mul`, one `add`), `4E_q²` (two `mul`), the quotient (`divC`),
the integer square root (`fsqrtC`). -/
noncomputable def kC (E : ℤ) (v : ℤ × ℤ) : Comp ℤ :=
  (prim.mul v.1 v.1).run >>=ᶜ fun a => (prim.mul v.2 v.2).run >>=ᶜ fun b =>
  (prim.add a b).run >>=ᶜ fun n => (prim.mul 4 E).run >>=ᶜ fun e4 =>
  (prim.mul e4 E).run >>=ᶜ fun e2 => prim.divC e2 n >>=ᶜ fun qr => prim.fsqrtC qr.1

theorem ok_kC (E : ℤ) (v : ℤ × ℤ) : (kC prim E v).Ok :=
  Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (prim.ok_divC _ _) fun _ =>
    prim.ok_fsqrtC _

/-- The sampler's setup from the reduced basis `v = (v₁, v₂)` that `nonSkewC` returned (no
second reduction: the proof of Lemma 3.6(2), PDF p. 25, reuses it): `K₁, K₂`. -/
noncomputable def boxSetupC (v : (ℤ × ℤ) × (ℤ × ℤ)) (E : ℤ) : Comp BoxData :=
  kC prim E v.1 >>=ᶜ fun K₁ => kC prim E v.2 >>=ᶜ fun K₂ => Comp.pure (v, (K₁, K₂))

theorem ok_boxSetupC (v : (ℤ × ℤ) × (ℤ × ℤ)) (E : ℤ) : (boxSetupC prim v E).Ok :=
  Comp.ok_bind (ok_kC prim _ _) fun _ => Comp.ok_bind (ok_kC prim _ _) fun _ => Comp.ok_pure _

/-- The deterministic part of one proposal, within the cost the paper states per proposal. Lemma
3.6(2) (PDF p. 24): "an exact rejection sampler draws from `Unif(Λ_{q,r_q} ∩ B_q)` with
per-proposal acceptance probability `≥ 1/825`, taking `O((ln N)²)` time and deterministic
`O(ln N)` space per proposal." From the draws `u₁, u₂`: `x_i = u_i − K_i`, the point
`(a, b) = x₁v₁ + x₂v₂`, accepted iff `(a, b) ∈ B_q = (ℤ ∩ [¾E_q, E_q]) × (ℤ ∩ [⅛E_q, ¼E_q])`
(Definition 2.7(4), PDF p. 11). One charge, the field `boxPoint` of `StatedStepCosts` (within
`C · (lg N)²` time and `C · lg N` space). -/
noncomputable def boxPtC [sc : StatedStepCosts prim.C] (E : ℤ) (bd : BoxData) (u₁ u₂ : ℕ) :
    Comp (Option (Option (ℤ × ℤ))) :=
  let x₁ : ℤ := (u₁ : ℤ) - bd.2.1
  let x₂ : ℤ := (u₂ : ℤ) - bd.2.2
  let a : ℤ := x₁ * bd.1.1.1 + x₂ * bd.1.2.1
  let b : ℤ := x₁ * bd.1.1.2 + x₂ * bd.1.2.2
  Comp.charge (sc.boxPoint X.C.N).time (sc.boxPoint X.C.N).space
    (if 3 * E ≤ 4 * a ∧ a ≤ E ∧ E ≤ 8 * b ∧ 4 * b ≤ E then some (some (a, b)) else some none)

theorem ok_boxPtC [StatedStepCosts prim.C] (E : ℤ) (bd : BoxData)
    (u₁ u₂ : ℕ) : (X.boxPtC prim E bd u₁ u₂).Ok :=
  Comp.ok_charge _ _ _

/-- One proposal (proof of Lemma 3.6(2), PDF p. 25: "Drawing `(x₁, x₂) ∼ Unif([−K₁, K₁] ×
[−K₂, K₂])` and accepting iff `x₁v₁ + x₂v₂ ∈ B_q` yields the exact rejection sampler"): the two
coordinate draws `u_i` uniform on `{0, …, 2K_i}` are the §2.1 capped uniform primitive (cap
`⌈10(L̂₁+1)²⌉`; a timeout is `none`); the rest of the proposal is `boxPtC`, within the stated
per-proposal cost. -/
noncomputable def boxPropC [StatedStepCosts prim.C] (E : ℤ)
    (bd : BoxData) (k₁ k₂ : ℕ) : Comp (Option (Option (ℤ × ℤ))) :=
  prim.drawU k₁ X.C.P.Tel >>=ᶜ fun o₁ => match o₁ with
  | none => Comp.pure none
  | some u₁ => prim.drawU k₂ X.C.P.Tel >>=ᶜ fun o₂ => match o₂ with
    | none => Comp.pure none
    | some u₂ => X.boxPtC prim E bd u₁ u₂

/-- The proposal at the draw bounds `2K_i + 1` that `boxDrawC` computes. -/
noncomputable abbrev boxPropAt [StatedStepCosts prim.C] (E : ℤ)
    (bd : BoxData) : Comp (Option (Option (ℤ × ℤ))) :=
  X.boxPropC prim E bd (2 * bd.2.1.toNat + 1) (2 * bd.2.2.toNat + 1)

theorem ok_boxPropC [StatedStepCosts prim.C] (E : ℤ)
    (bd : BoxData) (k₁ k₂ : ℕ) : (X.boxPropC prim E bd k₁ k₂).Ok := by
  unfold boxPropC
  refine Comp.ok_bind (prim.ok_drawU _ _) fun o₁ => ?_
  rcases o₁ with _ | u₁
  · exact Comp.ok_pure _
  · refine Comp.ok_bind (prim.ok_drawU _ _) fun o₂ => ?_
    rcases o₂ with _ | u₂
    · exact Comp.ok_pure _
    · exact X.ok_boxPtC prim _ _ _ _

/-- **One proposal of the paper's sampler** (proof of Lemma 3.6(2), PDF p. 25: "Drawing
`(x₁, x₂) ∼ Unif([−K₁, K₁] × [−K₂, K₂])` and accepting iff `x₁v₁ + x₂v₂ ∈ B_q`"): the two
coordinates `u_i = x_i + K_i` are the uncapped §2.1 uniform draw on `{0, …, 2K_i}`
(`uniformUncapped`, PDF p. 8), then `boxPtC`; `some none` is a rejection. The algorithm of
Definitions 4.5 and 6.1 runs the capped form `boxPropC`. -/
noncomputable def boxPropU [StatedStepCosts prim.C] (E : ℤ) (bd : BoxData) :
    Comp (Option (Option (ℤ × ℤ))) :=
  (prim.uniformUncapped (2 * bd.2.1.toNat + 1) (by omega)).1 >>=ᶜ fun u₁ =>
    (prim.uniformUncapped (2 * bd.2.2.toNat + 1) (by omega)).1 >>=ᶜ fun u₂ =>
      X.boxPtC prim E bd u₁ u₂

end DescCtx

/-- `K = ⌊√⌊4E²/‖v‖²⌋⌋`, the value `kC` computes (`= ⌊2E/‖v‖₂⌋`). -/
def kVal (E : ℤ) (v : ℤ × ℤ) : ℤ := (Nat.sqrt ((4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat) : ℤ)

theorem kVal_nonneg (E : ℤ) (v : ℤ × ℤ) : 0 ≤ kVal E v := Int.natCast_nonneg _

/-- The proposal's point `x₁v₁ + x₂v₂` for the draws `u_i` (`x_i = u_i − K_i`). -/
def boxPt (bd : DescCtx.BoxData) (u₁ u₂ : ℕ) : ℤ × ℤ :=
  (((u₁ : ℤ) - bd.2.1) * bd.1.1.1 + ((u₂ : ℤ) - bd.2.2) * bd.1.2.1,
    ((u₁ : ℤ) - bd.2.1) * bd.1.1.2 + ((u₂ : ℤ) - bd.2.2) * bd.1.2.2)

/-- The acceptance test of `boxPtC`, `a ∈ B_q`. -/
def boxTest (E : ℤ) (w : ℤ × ℤ) : Prop := 3 * E ≤ 4 * w.1 ∧ w.1 ≤ E ∧ E ≤ 8 * w.2 ∧ 4 * w.2 ≤ E

instance (E : ℤ) (w : ℤ × ℤ) : Decidable (boxTest E w) := by unfold boxTest; infer_instance

namespace DescCtx

variable (X : DescCtx) (prim : Primitives)

/-- `kC` computes `kVal`. -/
theorem out_kC (E : ℤ) (v : ℤ × ℤ) (ω : ℕ → Bool) : (kC prim E v).out ω = some (kVal E v) := by
  simp only [kC, Comp.out_bind, DetCost.out_run, Option.bind_some, prim.out_divC,
    prim.out_fsqrtC]
  rfl

/-- The sampler's setup computes `(v, (kVal E v₁, kVal E v₂))`. -/
theorem out_boxSetupC (v : (ℤ × ℤ) × (ℤ × ℤ)) (E : ℤ) (ω : ℕ → Bool) :
    (boxSetupC prim v E).out ω = some (v, (kVal E v.1, kVal E v.2)) := by
  simp only [boxSetupC, Comp.out_bind, out_kC, Option.bind_some]
  rfl

/-- `boxPtC` returns the point if it passes the test, `some none` otherwise. -/
theorem out_boxPtC [StatedStepCosts prim.C] (E : ℤ) (bd : BoxData) (u₁ u₂ : ℕ) (ω : ℕ → Bool) :
    (X.boxPtC prim E bd u₁ u₂).out ω =
      some (if boxTest E (boxPt bd u₁ u₂) then some (some (boxPt bd u₁ u₂)) else some none) := by
  rfl

end DescCtx

/-- `w ∈ B_q` is the test of `boxPtC` (Definition 2.7(4), PDF p. 11). -/
theorem mem_Bq_iff (P : Params) (q : ℕ) (w : ℤ × ℤ) :
    w ∈ P.Bq q ↔ boxTest (P.Efun q) w := by
  obtain ⟨a, b⟩ := w
  simp only [Params.Bq, Finset.mem_product, Finset.mem_Icc, boxTest, Int.ceil_le, Int.le_floor]
  have e1 : ((3 : ℚ) * P.Efun q / 4 ≤ (a : ℚ)) ↔ 3 * (P.Efun q : ℤ) ≤ 4 * a := by
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 4)]
    constructor <;> intro h
    · have : ((3 * (P.Efun q : ℤ) : ℤ) : ℚ) ≤ ((4 * a : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((3 * (P.Efun q : ℤ) : ℤ) : ℚ) ≤ ((4 * a : ℤ) : ℚ) := by exact_mod_cast h
      push_cast at this; linarith
  have e2 : ((P.Efun q : ℚ) / 8 ≤ (b : ℚ)) ↔ (P.Efun q : ℤ) ≤ 8 * b := by
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 8)]
    constructor <;> intro h
    · have : ((P.Efun q : ℤ) : ℚ) ≤ ((8 * b : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((P.Efun q : ℤ) : ℚ) ≤ ((8 * b : ℤ) : ℚ) := by exact_mod_cast h
      push_cast at this; linarith
  have e3 : ((b : ℚ) ≤ (P.Efun q : ℚ) / 4) ↔ 4 * b ≤ (P.Efun q : ℤ) := by
    rw [le_div_iff₀ (by norm_num : (0 : ℚ) < 4)]
    constructor <;> intro h
    · have : ((4 * b : ℤ) : ℚ) ≤ ((P.Efun q : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((4 * b : ℤ) : ℚ) ≤ ((P.Efun q : ℤ) : ℚ) := by exact_mod_cast h
      push_cast at this; linarith
  rw [e1, e2, e3]
  tauto

/-- `lagrangeGauss((q, 0), (r_q, 1))` is a reduced basis of `Λ_{q,r_q}` (Proposition 2.3(1), as
in the proof of Lemma 3.6(2), PDF p. 25). -/
theorem redBasis_lg (q rq : ℕ) (hq : 0 < q) :
    RedBasis q rq (lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1)).1
      (lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1)).2 := by
  have hdq : det2 ((q : ℤ), 0) ((rq : ℤ), 1) = q := by simp [det2]
  obtain ⟨⟨hred, hspan⟩, -, -⟩ :=
    prop_2_3_1 _ _ (det2_qr_ne q rq hq) _ (le_max_left _ _) (nsq_qr_le q rq)
  exact ⟨hred, fun w => (inLam_iff_inSpan q rq w).trans (hspan w).symm,
    by rw [det2_sq_eq_of_span (det2_qr_ne q rq hq) hspan, hdq]⟩

/-- Proposition 2.3(1): `x_i² ‖v_i‖² ≤ 2 ‖x₁v₁ + x₂v₂‖²` for a reduced basis of
`Λ_{q,r_q}`. -/
theorem coord_sq_le {q rq : ℕ} (hq : 0 < q) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂)
    (x₁ x₂ : ℤ) :
    x₁ ^ 2 * nsq v₁ ≤ 2 * nsq (x₁ • v₁ + x₂ • v₂) ∧
      x₂ ^ 2 * nsq v₂ ≤ 2 * nsq (x₁ • v₁ + x₂ • v₂) := by
  have hsp : ∀ v, InSpan v₁ v₂ v ↔ InSpan ((q : ℤ), 0) ((rq : ℤ), 1) v := fun v =>
    (hb.span v).symm.trans (inLam_iff_inSpan q rq v)
  have hq2 := ((prop_2_3_1 _ _ (det2_qr_ne q rq hq) _ (le_max_left _ _)
    (nsq_qr_le q rq)).2.2 v₁ v₂ hb.red hsp).1 x₁ x₂
  have hn : ∀ v : ℤ × ℤ, norm2 v ^ 2 = (nsq v : ℝ) := fun v =>
    Real.sq_sqrt (by exact_mod_cast nsq_nonneg v)
  rw [hn, hn] at hq2
  have hb' : x₁ ^ 2 * nsq v₁ + x₂ ^ 2 * nsq v₂ ≤ 2 * nsq (x₁ • v₁ + x₂ • v₂) := by
    have : ((x₁ ^ 2 * nsq v₁ + x₂ ^ 2 * nsq v₂ : ℤ) : ℝ) ≤
        ((2 * nsq (x₁ • v₁ + x₂ • v₂) : ℤ) : ℝ) := by
      simp only [nsq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hq2 ⊢
      push_cast at hq2 ⊢
      linarith
    exact_mod_cast this
  have h1 : 0 ≤ x₁ ^ 2 * nsq v₁ := mul_nonneg (sq_nonneg _) (nsq_nonneg _)
  have h2 : 0 ≤ x₂ ^ 2 * nsq v₂ := mul_nonneg (sq_nonneg _) (nsq_nonneg _)
  exact ⟨by linarith, by linarith⟩

/-- `x² ‖v‖² ≤ 4E²` gives `|x| ≤ K = kVal E v` (`v ≠ 0`). -/
theorem abs_le_kVal {E x : ℤ} {v : ℤ × ℤ} (hv : v ≠ 0) (h : x ^ 2 * nsq v ≤ 4 * E * E) :
    |x| ≤ kVal E v := by
  have hn : 0 < v.1 * v.1 + v.2 * v.2 := by
    rw [show v.1 * v.1 + v.2 * v.2 = nsq v by unfold nsq; ring]
    exact lt_of_le_of_ne (nsq_nonneg v) (Ne.symm (nsq_eq_zero.not.2 hv))
  have hn' : nsq v = v.1 * v.1 + v.2 * v.2 := by unfold nsq; ring
  rw [hn'] at h
  have hq : x ^ 2 ≤ 4 * E * E / (v.1 * v.1 + v.2 * v.2) :=
    (Int.le_ediv_iff_mul_le hn).2 h
  unfold kVal
  have hx : (x.natAbs : ℤ) = |x| := Int.natCast_natAbs x
  rw [← hx]
  have : x.natAbs * x.natAbs ≤ (4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat := by
    have : ((x.natAbs * x.natAbs : ℕ) : ℤ) ≤ 4 * E * E / (v.1 * v.1 + v.2 * v.2) := by
      push_cast; rw [abs_mul_abs_self, ← sq]; exact hq
    omega
  exact_mod_cast Nat.le_sqrt.2 this

/-- "Every point of `Λ_{q,r_q} ∩ B_q` has `|x_i| ≤ K_i`" (proof of Lemma 3.6(2), PDF p. 25). -/
theorem coord_le_K {q rq : ℕ} (hq : 0 < q) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    {E x₁ x₂ : ℤ} (hw : boxTest E (x₁ • v₁ + x₂ • v₂)) :
    |x₁| ≤ kVal E v₁ ∧ |x₂| ≤ kVal E v₂ := by
  obtain ⟨h1, h2⟩ := coord_sq_le hq hb x₁ x₂
  set w := x₁ • v₁ + x₂ • v₂
  obtain ⟨ha1, ha2, hb1, hb2⟩ := hw
  have hw16 : 2 * nsq w ≤ 4 * E * E := by
    unfold nsq; nlinarith
  exact ⟨abs_le_kVal hv₁ (by linarith), abs_le_kVal hv₂ (by linarith)⟩

/-- "`∏_{i=1}^2 (2K_i + 1) ≤ 25E_q²/q`" (proof of Lemma 3.6(2), PDF p. 25), for `K_i ≥ 2`:
`K_i² ‖v_i‖² ≤ 4E²` and `‖v₁‖²‖v₂‖² ≥ det² = q²`. -/
theorem prodK_le {v₁ v₂ : ℤ × ℤ} {q : ℕ} (hq : 0 < q) (hdet : det2 v₁ v₂ ^ 2 = (q : ℤ) ^ 2)
    {E : ℤ} (hK₁ : 2 ≤ kVal E v₁) (hK₂ : 2 ≤ kVal E v₂) :
    (2 * kVal E v₁ + 1) * (2 * kVal E v₂ + 1) * q ≤ 25 * E ^ 2 := by
  -- `K² ‖v‖² ≤ 4E²`
  have hK : ∀ v : ℤ × ℤ, 0 < nsq v → kVal E v ^ 2 * nsq v ≤ 4 * E ^ 2 := by
    intro v hv
    have hn' : nsq v = v.1 * v.1 + v.2 * v.2 := by unfold nsq; ring
    have hs := Nat.sqrt_le' ((4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat)
    have hs' : kVal E v ^ 2 ≤ 4 * E * E / (v.1 * v.1 + v.2 * v.2) := by
      unfold kVal
      have h0 : 0 ≤ 4 * E * E / (v.1 * v.1 + v.2 * v.2) :=
        Int.ediv_nonneg (by nlinarith [sq_nonneg E]) (by rw [← hn']; exact hv.le)
      have : ((Nat.sqrt ((4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat) ^ 2 : ℕ) : ℤ) ≤
          (((4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat : ℕ) : ℤ) := by exact_mod_cast hs
      push_cast at this; rwa [Int.toNat_of_nonneg h0] at this
    rw [hn'] at hv ⊢
    have := Int.mul_le_of_le_ediv hv hs'
    nlinarith
  have hl := lagrange_identity v₁ v₂
  rw [hdet] at hl
  have hq2 : (0 : ℤ) < (q : ℤ) ^ 2 := by positivity
  have h1 := nsq_nonneg v₁
  have h2 := nsq_nonneg v₂
  have hip := sq_nonneg (ip v₁ v₂)
  have hn₁ : 0 < nsq v₁ := by
    by_contra hc; push Not at hc; nlinarith
  have hn₂ : 0 < nsq v₂ := by
    by_contra hc; push Not at hc; nlinarith
  have hqn : (q : ℤ) ^ 2 ≤ nsq v₁ * nsq v₂ := by linarith
  set K₁ := kVal E v₁
  set K₂ := kVal E v₂
  have a := hK v₁ hn₁
  have b := hK v₂ hn₂
  have s1 : K₁ ^ 2 * K₂ ^ 2 * (q : ℤ) ^ 2 ≤ K₁ ^ 2 * K₂ ^ 2 * (nsq v₁ * nsq v₂) :=
    mul_le_mul_of_nonneg_left hqn (by positivity)
  have s2 : (K₁ ^ 2 * nsq v₁) * (K₂ ^ 2 * nsq v₂) ≤ (4 * E ^ 2) * (4 * E ^ 2) :=
    mul_le_mul a b (by positivity) (by positivity)
  have s3 : (K₁ * K₂ * q) ^ 2 ≤ (4 * E ^ 2) ^ 2 := by nlinarith
  have hk : K₁ * K₂ * q ≤ 4 * E ^ 2 :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 s3
  have s4 : (4 * K₁ + 2) * (4 * K₂ + 2) ≤ (5 * K₁) * (5 * K₂) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have hq0 : (0 : ℤ) ≤ q := by positivity
  nlinarith

/-- `K ≥ 2` when `‖v‖² ≤ E²` (`v ≠ 0`). -/
theorem two_le_kVal {E : ℤ} {v : ℤ × ℤ} (hv : 0 < nsq v) (h : nsq v ≤ E ^ 2) : 2 ≤ kVal E v := by
  have hn' : nsq v = v.1 * v.1 + v.2 * v.2 := by unfold nsq; ring
  rw [hn'] at hv h
  have h4 : 4 ≤ 4 * E * E / (v.1 * v.1 + v.2 * v.2) :=
    (Int.le_ediv_iff_mul_le hv).2 (by nlinarith)
  unfold kVal
  have : 2 * 2 ≤ (4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat := by omega
  exact_mod_cast Nat.le_sqrt.2 this

/-- **`∏_{i=1}^2 (2K_i + 1) ≤ 825 |Λ_{q,r_q} ∩ B_q|`** (proof of Lemma 3.6(2), PDF p. 25), for a
non-skewed `(q, r_q)` with `q ∈ (B, Q₀]` prime, `(v₁, v₂)` the reduced basis: `‖v₂‖ ≤ 2√q S_skew ≤
E_q L_N(1/3, −1.49) ≤ E_q` gives `K_i ≥ 2`, then `prodK_le` and `|Λ ∩ B_q| ≥ E_q²/(33q)`. -/
theorem prodK_le_825 {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q rq : ℕ} (hq : q.Prime)
    (hBq : P.B < q) (hqQ : q ≤ P.Q0) (hns : P.NonSkewed q rq) {v₁ v₂ : ℤ × ℤ}
    (hb : RedBasis q rq v₁ v₂) :
    (2 * (kVal (P.Efun q) v₁).toNat + 1) * (2 * (kVal (P.Efun q) v₂).toNat + 1) ≤
      825 * (P.latBox q rq).card := by
  have hq0 : 0 < q := hq.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  obtain ⟨hS1, -⟩ := Sskew_facts hP hL
  have hρ := rho_le_E hP hL hBq hqQ
  have hL13 := L13_neg149_le hL
  have hv2 := hb.nsq_v₂_le hq0 hS1 hns
  have hE0 : (0 : ℝ) ≤ P.Efun q := Nat.cast_nonneg _
  -- `4 q S² = (2√q S)² ≤ E²`
  have hρE : 2 * Real.sqrt (q : ℝ) * P.Sskew ≤ P.Efun q := by
    have : (P.Efun q : ℝ) * L13 P.N (-1.49) ≤ P.Efun q := by
      have := mul_le_mul_of_nonneg_left hL13 hE0; linarith
    linarith
  have hsq : 4 * (q : ℝ) * (P.Sskew : ℝ) ^ 2 ≤ (P.Efun q : ℝ) ^ 2 := by
    have h0 : 0 ≤ 2 * Real.sqrt (q : ℝ) * P.Sskew := by
      have := Real.sqrt_nonneg (q : ℝ); positivity
    have := pow_le_pow_left₀ h0 hρE 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hqR.le] at this
    linarith
  have hv2E : nsq v₂ ≤ ((P.Efun q : ℤ)) ^ 2 := by
    have : (nsq v₂ : ℝ) ≤ ((P.Efun q : ℤ) : ℝ) ^ 2 := by push_cast; linarith
    exact_mod_cast this
  have hdet : det2 v₁ v₂ ≠ 0 := by
    intro h; have := hb.det; rw [h] at this
    have : (q : ℤ) ^ 2 = 0 := by rw [← this]; ring
    have : (q : ℤ) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    omega
  have hn1 : 0 < nsq v₁ := lt_of_le_of_ne (nsq_nonneg _) (Ne.symm (nsq_eq_zero.not.2
    (by rintro rfl; simp [det2] at hdet)))
  have hn2 : 0 < nsq v₂ := lt_of_le_of_ne (nsq_nonneg _) (Ne.symm (nsq_eq_zero.not.2
    (by rintro rfl; simp [det2] at hdet)))
  have hK₁ := two_le_kVal hn1 (hb.red.le.trans hv2E)
  have hK₂ := two_le_kVal hn2 hv2E
  have hprod := prodK_le hq0 hb.det hK₁ hK₂
  have hbox := (latBox_two_sided hP hL hq hBq hqQ hns).1
  rw [div_le_iff₀ (by positivity)] at hbox
  have e1 : ((2 * (kVal (P.Efun q) v₁).toNat + 1 : ℕ) : ℤ) = 2 * kVal (P.Efun q) v₁ + 1 := by
    push_cast; rw [Int.toNat_of_nonneg (kVal_nonneg _ _)]
  have e2 : ((2 * (kVal (P.Efun q) v₂).toNat + 1 : ℕ) : ℤ) = 2 * kVal (P.Efun q) v₂ + 1 := by
    push_cast; rw [Int.toNat_of_nonneg (kVal_nonneg _ _)]
  have hprodR : (((2 * (kVal (P.Efun q) v₁).toNat + 1) * (2 * (kVal (P.Efun q) v₂).toNat + 1) :
      ℕ) : ℝ) * q ≤ 25 * (P.Efun q : ℝ) ^ 2 := by
    have : ((((2 * (kVal (P.Efun q) v₁).toNat + 1) * (2 * (kVal (P.Efun q) v₂).toNat + 1) : ℕ) :
        ℤ) * q : ℤ) ≤ 25 * ((P.Efun q : ℤ)) ^ 2 := by
      push_cast at e1 e2 ⊢; rw [e1, e2]; exact hprod
    exact_mod_cast this
  have : (((2 * (kVal (P.Efun q) v₁).toNat + 1) * (2 * (kVal (P.Efun q) v₂).toNat + 1) :
      ℕ) : ℝ) ≤ 825 * (P.latBox q rq).card := by
    by_contra hc; push Not at hc
    have := mul_lt_mul_of_pos_right hc hqR
    nlinarith
  exact_mod_cast this

/-! ### The proposal's law -/

/-- Exactly one point of a product of ranges satisfies `R`: the double sum of its indicator is
`1`. -/
theorem sum_ind_unique {n₁ n₂ : ℕ} {R : ℕ → ℕ → Prop} [∀ a b, Decidable (R a b)] {a b : ℕ}
    (ha : a < n₁) (hb : b < n₂) (hR : R a b) (huniq : ∀ a' b', R a' b' → a' = a ∧ b' = b) :
    ∑ u₁ ∈ Finset.range n₁, ∑ u₂ ∈ Finset.range n₂, (if R u₁ u₂ then (1 : ℝ≥0∞) else 0) = 1 := by
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [hR]
  · intro b' _ hb'; simp only [ite_eq_right_iff]; intro h; exact absurd (huniq a b' h).2 hb'
  · intro h; exact absurd (Finset.mem_range.2 hb) h
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    simp only [ite_eq_right_iff]; intro h; exact absurd (huniq a' b' h).1 ha'
  · intro h; exact absurd (Finset.mem_range.2 ha) h

/-- Coordinates in a basis with `det ≠ 0` are unique. -/
theorem coord_unique {v₁ v₂ : ℤ × ℤ} (hdet : det2 v₁ v₂ ≠ 0) {x₁ x₂ y₁ y₂ : ℤ}
    (h : x₁ • v₁ + x₂ • v₂ = y₁ • v₁ + y₂ • v₂) : x₁ = y₁ ∧ x₂ = y₂ := by
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  unfold det2 at hdet
  have e1 : (x₁ - y₁) * (v₁.1 * v₂.2 - v₁.2 * v₂.1) = 0 := by
    linear_combination v₂.2 * h1 - v₂.1 * h2
  have e2 : (x₂ - y₂) * (v₁.1 * v₂.2 - v₁.2 * v₂.1) = 0 := by
    linear_combination v₁.1 * h2 - v₁.2 * h1
  rcases mul_eq_zero.1 e1 with h | h
  · rcases mul_eq_zero.1 e2 with h' | h'
    · exact ⟨by linarith, by linarith⟩
    · exact absurd h' hdet
  · exact absurd h hdet

theorem boxPt_eq (v₁ v₂ : ℤ × ℤ) (K₁ K₂ : ℤ) (u₁ u₂ : ℕ) :
    boxPt ((v₁, v₂), (K₁, K₂)) u₁ u₂ = ((u₁ : ℤ) - K₁) • v₁ + ((u₂ : ℤ) - K₂) • v₂ := by
  simp [boxPt, Prod.ext_iff]

namespace DescCtx

variable (X : DescCtx) (prim : Primitives)

/-- The proposal's result for the draws `u₁, u₂`. -/
def boxRes (E : ℤ) (bd : BoxData) (u₁ u₂ : ℕ) : Option (Option (ℤ × ℤ)) :=
  if boxTest E (boxPt bd u₁ u₂) then some (some (boxPt bd u₁ u₂)) else some none

open Classical in
/-- The law of one proposal: average over the two capped coordinate draws (each `none` with
probability `f_i`, else uniform on `{0, …, 2K_i}`). -/
theorem outProb_boxPropC [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) (E : ℤ) (bd : BoxData)
    (Q : Option (Option (ℤ × ℤ)) → Prop) :
    (X.boxPropAt prim E bd).outProb Q =
      (if Q none then 1 else 0) *
          failProb (prim.uniformCapped (2 * bd.2.1.toNat + 1) X.C.P.Tel (by omega) hT).1 +
        ∑ u₁ ∈ Finset.range (2 * bd.2.1.toNat + 1),
          ((if Q none then 1 else 0) *
              failProb (prim.uniformCapped (2 * bd.2.2.toNat + 1) X.C.P.Tel (by omega) hT).1 +
            ∑ u₂ ∈ Finset.range (2 * bd.2.2.toNat + 1),
              (if Q (boxRes E bd u₁ u₂) then 1 else 0) *
                ((1 - failProb (prim.uniformCapped (2 * bd.2.2.toNat + 1) X.C.P.Tel (by omega)
                  hT).1) /
                  (2 * bd.2.2.toNat + 1 : ℕ))) *
          ((1 - failProb (prim.uniformCapped (2 * bd.2.1.toNat + 1) X.C.P.Tel (by omega) hT).1) /
            (2 * bd.2.1.toNat + 1 : ℕ)) := by
  unfold boxPropAt boxPropC
  rw [prim.outProb_drawU_bind _ _ (by omega) hT (fun o => by
    rcases o with _ | u₁
    · exact Comp.meas_pure _
    · exact Comp.meas_bind (prim.meas_drawU _ _) fun o₂ => by
        rcases o₂ with _ | u₂
        · exact Comp.meas_pure _
        · exact (X.ok_boxPtC prim _ _ _ _).1) Q]
  simp only [Comp.outProb_pure]
  congr 1
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  congr 1
  rw [prim.outProb_drawU_bind _ _ (by omega) hT (fun o => by
    rcases o with _ | u₂
    · exact Comp.meas_pure _
    · exact (X.ok_boxPtC prim _ _ _ _).1) Q]
  simp only [Comp.outProb_pure]
  congr 1
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  rw [Comp.outProb_of_out (X.out_boxPtC prim E bd u₁ u₂)]
  rfl

/-- `R u₁ u₂`: the proposal from the draws `u₁, u₂` accepts `w`. -/
theorem boxRes_eq_iff (E : ℤ) (bd : BoxData) (u₁ u₂ : ℕ) (w : ℤ × ℤ) :
    boxRes E bd u₁ u₂ = some (some w) ↔ boxTest E (boxPt bd u₁ u₂) ∧ boxPt bd u₁ u₂ = w := by
  unfold boxRes
  split_ifs with h <;> simp [h]

open Classical in
/-- Exactly one pair of draws accepts each point of `Λ_{q,r_q} ∩ B_q` (its coordinates, by
`|x_i| ≤ K_i`), and no pair accepts a point outside it. -/
theorem sum_boxRes_eq {q rq : ℕ} (hq : 0 < q) {E : ℤ} (hE : E = (X.C.P.Efun q : ℤ))
    {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) (w : ℤ × ℤ) :
    ∑ u₁ ∈ Finset.range (2 * (kVal E v₁).toNat + 1),
      ∑ u₂ ∈ Finset.range (2 * (kVal E v₂).toNat + 1),
        (if boxRes E ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂ = some (some w) then
          (1 : ℝ≥0∞) else 0) = if w ∈ X.C.P.latBox q rq then 1 else 0 := by
  have hdet : det2 v₁ v₂ ≠ 0 := by
    intro h; have := hb.det; rw [h] at this
    have : (q : ℤ) ^ 2 = 0 := by rw [← this]; ring
    have : (q : ℤ) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    omega
  have hv₁ : v₁ ≠ 0 := by rintro rfl; simp [det2] at hdet
  have hv₂ : v₂ ≠ 0 := by rintro rfl; simp [det2] at hdet
  have hspan : ∀ x₁ x₂ : ℤ, Params.InLam q rq (x₁ • v₁ + x₂ • v₂) := fun x₁ x₂ =>
    (hb.span _).2 ⟨x₁, x₂, rfl⟩
  set K₁ := kVal E v₁
  set K₂ := kVal E v₂
  have hK₁ := kVal_nonneg E v₁
  have hK₂ := kVal_nonneg E v₂
  split_ifs with hw
  · obtain ⟨hwB, hwL⟩ := Finset.mem_filter.1 hw
    obtain ⟨x₁, x₂, hx⟩ := (hb.span w).1 hwL
    have htest : boxTest E w := by rw [hE]; exact (mem_Bq_iff _ _ _).1 hwB
    rw [hx] at htest
    obtain ⟨h1, h2⟩ := coord_le_K hq hb hv₁ hv₂ htest
    have hx1 := abs_le.1 h1
    have hx2 := abs_le.1 h2
    refine sum_ind_unique (a := (x₁ + K₁).toNat) (b := (x₂ + K₂).toNat) (by omega) (by omega)
      ?_ ?_
    · rw [boxRes_eq_iff, boxPt_eq, Int.toNat_of_nonneg (by omega),
        Int.toNat_of_nonneg (by omega)]
      simp only [add_sub_cancel_right]
      exact ⟨by rw [← hx] at htest ⊢; exact htest, hx.symm⟩
    · intro a' b' h
      rw [boxRes_eq_iff, boxPt_eq, hx] at h
      obtain ⟨e1, e2⟩ := coord_unique hdet h.2
      omega
  · refine Finset.sum_eq_zero fun u₁ _ => Finset.sum_eq_zero fun u₂ _ => ?_
    rw [ite_eq_right_iff]
    intro h
    rw [boxRes_eq_iff, boxPt_eq] at h
    exfalso; apply hw
    rw [← h.2]
    refine Finset.mem_filter.2 ⟨?_, hspan _ _⟩
    rw [mem_Bq_iff, ← hE]; exact h.1

/-- `(1 − f)/(2K + 1)`: the probability that a capped draw on `{0, …, 2K}` returns a given
value. -/
noncomputable def cU (K T : ℕ) (hT : 1 ≤ T) : ℝ≥0∞ :=
  (1 - failProb (prim.uniformCapped (2 * K + 1) T (by omega) hT).1) / (2 * K + 1 : ℕ)

/-- The timeout probability `f` of a capped draw on `{0, …, 2K}`. -/
noncomputable def fU (K T : ℕ) (hT : 1 ≤ T) : ℝ≥0∞ :=
  failProb (prim.uniformCapped (2 * K + 1) T (by omega) hT).1

/-- The accepting pairs of draws are in bijection with `Λ_{q,r_q} ∩ B_q` (by `x ↦ x₁v₁ + x₂v₂`):
their number is `|Λ_{q,r_q} ∩ B_q|`. -/
theorem card_accept {q rq : ℕ} (hq : 0 < q) {E : ℤ} (hE : E = (X.C.P.Efun q : ℤ))
    {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) :
    ((Finset.range (2 * (kVal E v₁).toNat + 1) ×ˢ Finset.range (2 * (kVal E v₂).toNat + 1)).filter
      (fun u => boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u.1 u.2))).card =
      (X.C.P.latBox q rq).card := by
  classical
  have h := Finset.sum_congr rfl fun w (_ : w ∈ X.C.P.latBox q rq) =>
    X.sum_boxRes_eq hq hE hb w
  simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have h2 : ∀ u₁ ∈ Finset.range (2 * (kVal E v₁).toNat + 1),
      ∑ u₂ ∈ Finset.range (2 * (kVal E v₂).toNat + 1), ∑ w ∈ X.C.P.latBox q rq,
        (if boxRes E ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂ = some (some w) then
          (1 : ℝ≥0∞) else 0) =
      ∑ u₂ ∈ Finset.range (2 * (kVal E v₂).toNat + 1),
        (if boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂) then 1 else 0) := by
    intro u₁ _
    refine Finset.sum_congr rfl fun u₂ _ => ?_
    by_cases ht : boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂)
    · rw [ite_eq_left ht, Finset.sum_eq_single (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂)]
      · simp [boxRes, ht]
      · intro w _ hw; simp [boxRes, ht, Ne.symm hw]
      · intro hw; exfalso; apply hw
        refine Finset.mem_filter.2 ⟨?_, ?_⟩
        · rw [mem_Bq_iff, ← hE]; exact ht
        · rw [boxPt_eq]; exact (hb.span _).2 ⟨_, _, rfl⟩
    · rw [ite_eq_right ht]; exact Finset.sum_eq_zero fun w _ => by simp [boxRes, ht]
  have h3 : (∑ u₁ ∈ Finset.range (2 * (kVal E v₁).toNat + 1),
      ∑ u₂ ∈ Finset.range (2 * (kVal E v₂).toNat + 1),
        (if boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂) then (1 : ℝ≥0∞) else 0)) =
      (X.C.P.latBox q rq).card := by
    rw [← h, Finset.sum_comm (s := X.C.P.latBox q rq)]
    refine Finset.sum_congr rfl fun u₁ hu₁ => ?_
    rw [← h2 u₁ hu₁, Finset.sum_comm (s := X.C.P.latBox q rq)]
  rw [← Finset.sum_product' (f := fun u₁ u₂ =>
    if boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂) then (1 : ℝ≥0∞) else 0),
    Finset.sum_boole] at h3
  exact_mod_cast h3

/-- `(2K + 1) · c = 1 − f`. -/
theorem n_mul_cU (K T : ℕ) (hT : 1 ≤ T) :
    ((2 * K + 1 : ℕ) : ℝ≥0∞) * cU prim K T hT = 1 - fU prim K T hT := by
  unfold cU fU
  rw [ENNReal.mul_div_cancel (by exact_mod_cast (show 2 * K + 1 ≠ 0 by omega))
    (ENNReal.natCast_ne_top _)]

theorem fU_le (K T : ℕ) (hT : 1 ≤ T) : fU prim K T hT ≤ 2⁻¹ ^ T :=
  (prim.uniformCapped (2 * K + 1) T (by omega) hT).2.2.1.le

open Classical in
/-- One proposal times out (an inner coordinate draw timed out) with probability
`≤ f₁ + f₂ ≤ 2 · 2^{−T_el}`. -/
theorem boxPropC_timeout [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) (E : ℤ) (bd : BoxData) :
    (X.boxPropAt prim E bd).outProb (· = none) ≤ 2 * 2⁻¹ ^ X.C.P.Tel := by
  rw [X.outProb_boxPropC prim hT]
  have hn : ∀ u₁ u₂, (boxRes E bd u₁ u₂ = none) = False := by
    intro u₁ u₂; unfold boxRes; split_ifs <;> simp
  simp only [hn, ite_true, one_mul, ite_false, zero_mul, Finset.sum_const_zero,
    add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 := fU_le prim bd.2.1.toNat X.C.P.Tel hT
  have h2 := fU_le prim bd.2.2.toNat X.C.P.Tel hT
  have hc := n_mul_cU prim bd.2.1.toNat X.C.P.Tel hT
  unfold fU cU at *
  have e : ((2 * bd.2.1.toNat + 1 : ℕ) : ℝ≥0∞) *
      (failProb (prim.uniformCapped (2 * bd.2.2.toNat + 1) X.C.P.Tel (by omega) hT).1 *
        ((1 - failProb (prim.uniformCapped (2 * bd.2.1.toNat + 1) X.C.P.Tel (by omega) hT).1) /
          (2 * bd.2.1.toNat + 1 : ℕ))) ≤
      failProb (prim.uniformCapped (2 * bd.2.2.toNat + 1) X.C.P.Tel (by omega) hT).1 := by
    rw [mul_left_comm, hc]
    exact mul_le_of_le_one_right' tsub_le_self
  push_cast at e ⊢
  calc _ ≤ 2⁻¹ ^ X.C.P.Tel + 2⁻¹ ^ X.C.P.Tel := add_le_add h1 (e.trans h2)
    _ = 2 * 2⁻¹ ^ X.C.P.Tel := (two_mul _).symm

/-- **One box proposal has expected time `O((ln N)²)`** (Lemma 3.6(2), PDF p. 24): `≤ 3C (lg N)²`
when `2K_i + 1 ≤ N`. -/
theorem expTime_boxPropC_le [StatedStepCosts prim.C] (E : ℤ) (bd : BoxData) (hT : 1 ≤ X.C.P.Tel)
    (hK₁ : 2 * bd.2.1.toNat + 1 ≤ X.C.N) (hK₂ : 2 * bd.2.2.toNat + 1 ≤ X.C.N) :
    (X.boxPropAt prim E bd).expTime ≤ ((3 * (prim.C * lg X.C.N ^ 2) : ℕ) : ℝ≥0∞) := by
  have hl : lg X.C.N ≤ lg X.C.N ^ 2 := Nat.le_self_pow (by norm_num) _
  have k1 : prim.C * lg (2 * bd.2.1.toNat + 1) ≤ prim.C * lg X.C.N ^ 2 :=
    Nat.mul_le_mul_left _ ((lg_mono hK₁).trans hl)
  have k2 : prim.C * lg (2 * bd.2.2.toNat + 1) ≤ prim.C * lg X.C.N ^ 2 :=
    Nat.mul_le_mul_left _ ((lg_mono hK₂).trans hl)
  unfold boxPropAt boxPropC
  refine (prim.expTime_drawU_bind_le _ _ (by omega) hT
      (B := ((prim.C * lg (2 * bd.2.2.toNat + 1) + prim.C * lg X.C.N ^ 2 : ℕ) : ℝ≥0∞))
      (fun o => ?_) (fun o _ => ?_)).trans ?_
  · rcases o with _ | u₁
    · exact Comp.meas_pure _
    · refine Comp.meas_bind (prim.meas_drawU _ _) fun o₂ => ?_
      rcases o₂ with _ | u₂
      · exact Comp.meas_pure _
      · exact (X.ok_boxPtC prim _ _ _ _).1
  · rcases o with _ | u₁
    · rw [Comp.expTime_pure]; exact zero_le
    · refine (prim.expTime_drawU_bind_le _ _ (by omega) hT
        (B := ((prim.C * lg X.C.N ^ 2 : ℕ) : ℝ≥0∞)) (fun o => ?_) (fun o _ => ?_)).trans ?_
      · rcases o with _ | u₂
        · exact Comp.meas_pure _
        · exact (X.ok_boxPtC prim _ _ _ _).1
      · rcases o with _ | u₂
        · rw [Comp.expTime_pure]; exact zero_le
        · show (X.boxPtC prim E bd u₁ u₂).expTime ≤ _
          exact Comp.expTime_le_of_time_le fun ω => StatedCost.time_charge_le _ _ ω
      · push_cast; exact le_rfl
  · rw [← Nat.cast_add]
    exact_mod_cast (by omega : prim.C * lg (2 * bd.2.1.toNat + 1) +
      (prim.C * lg (2 * bd.2.2.toNat + 1) + prim.C * lg X.C.N ^ 2) ≤
        3 * (prim.C * lg X.C.N ^ 2))

/-- **One box proposal runs in deterministic space `O(ln N)`** (Lemma 3.6(2), PDF p. 24):
`≤ 3C lg N` on every coin sequence when `2K_i + 1 ≤ N`. -/
theorem space_boxPropC_le [StatedStepCosts prim.C] (E : ℤ) (bd : BoxData) (hT : 1 ≤ X.C.P.Tel)
    (hK₁ : 2 * bd.2.1.toNat + 1 ≤ X.C.N) (hK₂ : 2 * bd.2.2.toNat + 1 ≤ X.C.N) (ω : ℕ → Bool) :
    (X.boxPropAt prim E bd).space ω ≤ ((3 * (prim.C * lg X.C.N)) : ℕ) := by
  have k1 : prim.C * lg (2 * bd.2.1.toNat + 1) ≤ prim.C * lg X.C.N :=
    Nat.mul_le_mul_left _ (lg_mono hK₁)
  have k2 : prim.C * lg (2 * bd.2.2.toNat + 1) ≤ prim.C * lg X.C.N :=
    Nat.mul_le_mul_left _ (lg_mono hK₂)
  unfold boxPropAt boxPropC
  refine Comp.space_bind_le (fun ω' => ((prim.drawU_space_le (by omega) hT ω').1).trans
    (by exact_mod_cast (by omega : prim.C * lg (2 * bd.2.1.toNat + 1) ≤
      3 * (prim.C * lg X.C.N)))) (fun ω₁ o₁ ho₁ ω₂ => ?_) ω
  have hb₁ := (prim.drawU_space_le (by omega) hT ω₁).2 o₁ ho₁
  rcases o₁ with _ | u₁
  · simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
    exact_mod_cast (by omega : Sized.bits (none : Option ℕ) ≤ 3 * (prim.C * lg X.C.N))
  · simp only
    have hin : (prim.drawU (2 * bd.2.2.toNat + 1) X.C.P.Tel >>=ᶜ fun o₂ => match o₂ with
        | none => Comp.pure none
        | some u₂ => X.boxPtC prim E bd u₁ u₂).space ω₂ ≤ ((2 * (prim.C * lg X.C.N)) : ℕ) := by
      refine Comp.space_bind_le (fun ω' => ((prim.drawU_space_le (by omega) hT ω').1).trans
        (by exact_mod_cast (by omega : prim.C * lg (2 * bd.2.2.toNat + 1) ≤
          2 * (prim.C * lg X.C.N)))) (fun ω₃ o₂ ho₂ ω₄ => ?_) ω₂
      have hb₂ := (prim.drawU_space_le (by omega) hT ω₃).2 o₂ ho₂
      rcases o₂ with _ | u₂
      · simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
        exact_mod_cast (by omega : Sized.bits (none : Option ℕ) ≤ 2 * (prim.C * lg X.C.N))
      · simp only [boxPtC, Comp.space, Comp.charge, Option.elim_some]
        rw [← Nat.cast_add]
        have := (StatedStepCosts.boxPoint (C := prim.C) X.C.N).space_le
        exact_mod_cast (by omega : Sized.bits (some u₂) +
          (StatedStepCosts.boxPoint (C := prim.C) X.C.N).space ≤ 2 * (prim.C * lg X.C.N))
    calc ((Sized.bits (some u₁) : ℕ) : ℕ∞) + _ ≤
        ((Sized.bits (some u₁) : ℕ) : ℕ∞) + ((2 * (prim.C * lg X.C.N)) : ℕ) := by
          exact add_le_add le_rfl hin
      _ ≤ ((3 * (prim.C * lg X.C.N)) : ℕ) := by
        rw [← Nat.cast_add]
        exact_mod_cast (by omega : Sized.bits (some u₁) + 2 * (prim.C * lg X.C.N) ≤
          3 * (prim.C * lg X.C.N))


open Classical in
/-- The law of the paper's proposal: the average of `boxPtC`'s result over the `(2K₁+1)(2K₂+1)`
coordinate pairs. -/
theorem outProb_boxPropU [StatedStepCosts prim.C] (E : ℤ) (bd : BoxData)
    (Q : Option (Option (ℤ × ℤ)) → Prop) :
    (X.boxPropU prim E bd).outProb Q =
      ∑ u₁ ∈ Finset.range (2 * bd.2.1.toNat + 1),
        (∑ u₂ ∈ Finset.range (2 * bd.2.2.toNat + 1),
          (if Q (boxRes E bd u₁ u₂) then 1 else 0) *
            ((2 * bd.2.2.toNat + 1 : ℕ) : ℝ≥0∞)⁻¹) *
          ((2 * bd.2.1.toNat + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  unfold boxPropU
  rw [prim.outProb_uniformUncapped_bind _ _ (fun _ => Comp.meas_bind
    (prim.uniformUncapped _ _).2.1 fun _ => (X.ok_boxPtC prim _ _ _ _).1) Q]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [prim.outProb_uniformUncapped_bind _ _ (fun _ => (X.ok_boxPtC prim _ _ _ _).1) Q]
  congr 1
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  rw [Comp.outProb_of_out (X.out_boxPtC prim E bd u₁ u₂)]
  rfl

open Classical in
/-- **The paper's proposal is exact** (Lemma 3.6(2), PDF p. 24: "an exact rejection sampler
draws from `Unif(Λ_{q,r_q} ∩ B_q)`"): it accepts every point of `Λ_{q,r_q} ∩ B_q` with
probability `1/((2K₁+1)(2K₂+1))` and nothing else (exactly one coordinate pair gives each
point, `sum_boxRes_eq`). -/
theorem boxPropU_accept [StatedStepCosts prim.C] {q rq : ℕ} (hq : 0 < q) {E : ℤ}
    (hE : E = (X.C.P.Efun q : ℤ)) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) (w : ℤ × ℤ) :
    (X.boxPropU prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb (· = some (some w)) =
      (if w ∈ X.C.P.latBox q rq then 1 else 0) *
        (((2 * (kVal E v₂).toNat + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ((2 * (kVal E v₁).toNat + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  rw [X.outProb_boxPropU prim, ← X.sum_boxRes_eq hq hE hb w, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  rw [mul_assoc]
  split_ifs <;> rfl

open Classical in
/-- The paper's proposal accepts (returns a point) with probability
`|Λ_{q,r_q} ∩ B_q| / ((2K₁+1)(2K₂+1))`. -/
theorem boxPropU_acceptProb [StatedStepCosts prim.C] {q rq : ℕ} (hq : 0 < q) {E : ℤ}
    (hE : E = (X.C.P.Efun q : ℤ)) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂) :
    (X.boxPropU prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb
        (fun o => ∃ w, o = some (some w)) =
      ((X.C.P.latBox q rq).card : ℝ≥0∞) *
        (((2 * (kVal E v₂).toNat + 1 : ℕ) : ℝ≥0∞)⁻¹ *
          ((2 * (kVal E v₁).toNat + 1 : ℕ) : ℝ≥0∞)⁻¹) := by
  rw [X.outProb_boxPropU prim]
  have hcount := X.card_accept hq hE hb
  have hacc : (∑ u₁ ∈ Finset.range (2 * (kVal E v₁).toNat + 1),
      ∑ u₂ ∈ Finset.range (2 * (kVal E v₂).toNat + 1),
        (if ∃ w, boxRes E ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂ = some (some w) then
          (1 : ℝ≥0∞) else 0)) = ((X.C.P.latBox q rq).card : ℝ≥0∞) := by
    have e : ∀ u₁ u₂, (∃ w, boxRes E ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂ = some (some w)) ↔
        boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂) := by
      intro u₁ u₂; unfold boxRes; split_ifs with h <;> simp [h]
    simp only [e]
    rw [← Finset.sum_product' (f := fun u₁ u₂ =>
      if boxTest E (boxPt ((v₁, v₂), (kVal E v₁, kVal E v₂)) u₁ u₂) then (1 : ℝ≥0∞) else 0),
      Finset.sum_boole]
    exact_mod_cast hcount
  rw [← hacc, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  rw [mul_assoc]

/-- **Per-proposal acceptance `≥ 1/825`** (Lemma 3.6(2), PDF p. 24), for the paper's proposal,
given `∏(2K_i + 1) ≤ 825 |Λ_{q,r_q} ∩ B_q|` (`prodK_le_825`). -/
theorem boxPropU_accept_ge [StatedStepCosts prim.C] {q rq : ℕ} (hq : 0 < q)
    {E : ℤ} (hE : E = (X.C.P.Efun q : ℤ)) {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q rq v₁ v₂)
    (h825 : (2 * (kVal E v₁).toNat + 1) * (2 * (kVal E v₂).toNat + 1) ≤
      825 * (X.C.P.latBox q rq).card) :
    1 / 825 ≤ (X.boxPropU prim E ((v₁, v₂), (kVal E v₁, kVal E v₂))).outProb
        (fun o => ∃ w, o = some (some w)) := by
  rw [X.boxPropU_acceptProb prim hq hE hb]
  set n₁ : ℝ≥0∞ := ((2 * (kVal E v₁).toNat + 1 : ℕ) : ℝ≥0∞)
  set n₂ : ℝ≥0∞ := ((2 * (kVal E v₂).toNat + 1 : ℕ) : ℝ≥0∞)
  have h₁ : n₁ ≠ 0 := by simp [n₁]
  have h₂ : n₂ ≠ 0 := by simp [n₂]
  have e : n₁ * n₂ * (n₂⁻¹ * n₁⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc n₂, ENNReal.mul_inv_cancel h₂ (ENNReal.natCast_ne_top _), one_mul,
      ENNReal.mul_inv_cancel h₁ (ENNReal.natCast_ne_top _)]
  have hn : n₁ * n₂ ≤ 825 * ((X.C.P.latBox q rq).card : ℝ≥0∞) := by
    simp only [n₁, n₂]; exact_mod_cast h825
  rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  calc (1 : ℝ≥0∞) = n₁ * n₂ * (n₂⁻¹ * n₁⁻¹) := e.symm
    _ ≤ 825 * ((X.C.P.latBox q rq).card : ℝ≥0∞) * (n₂⁻¹ * n₁⁻¹) := mul_le_mul' hn le_rfl
    _ = ((X.C.P.latBox q rq).card : ℝ≥0∞) * (n₂⁻¹ * n₁⁻¹) * 825 := by ring

open Classical in
/-- **The capped proposal is the paper's proposal thinned by the timeouts**: off `none`, the law
of `boxPropC` is `(1 − f₁)(1 − f₂)` times that of `boxPropU` (`f_i` the timeout probability of
the `i`-th capped coordinate draw; given no timeout the capped draw is uniform, §2.1, PDF p. 8). -/
theorem outProb_boxPropAt_eq [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) (E : ℤ)
    (bd : BoxData) (Q : Option (Option (ℤ × ℤ)) → Prop) (hQ : ¬ Q none) :
    (X.boxPropAt prim E bd).outProb Q =
      (1 - fU prim bd.2.1.toNat X.C.P.Tel hT) * (1 - fU prim bd.2.2.toNat X.C.P.Tel hT) *
        (X.boxPropU prim E bd).outProb Q := by
  rw [X.outProb_boxPropC prim hT, X.outProb_boxPropU prim]
  simp only [hQ, ite_false, zero_mul, zero_add]
  unfold fU
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₁ _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u₂ _ => ?_
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ring

open Classical in
/-- One capped proposal times out with probability `f₁ + f₂(1 − f₁)`. -/
theorem boxPropC_timeout_eq [StatedStepCosts prim.C] (hT : 1 ≤ X.C.P.Tel) (E : ℤ)
    (bd : BoxData) :
    (X.boxPropAt prim E bd).outProb (· = none) =
      fU prim bd.2.1.toNat X.C.P.Tel hT +
        fU prim bd.2.2.toNat X.C.P.Tel hT * (1 - fU prim bd.2.1.toNat X.C.P.Tel hT) := by
  rw [X.outProb_boxPropC prim hT]
  have hn : ∀ u₁ u₂, (boxRes E bd u₁ u₂ = none) = False := by
    intro u₁ u₂; unfold boxRes; split_ifs <;> simp
  simp only [hn, ite_true, one_mul, ite_false, zero_mul, Finset.sum_const_zero,
    add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hc := n_mul_cU prim bd.2.1.toNat X.C.P.Tel hT
  unfold fU cU at *
  congr 1
  rw [mul_left_comm, hc]

end DescCtx

/-! ### The statement -/

/-- **Lemma 3.6(2)** (PDF p. 24), its four parts:

1. from some `N₀` on (with one constant `C` for the `O`), for every prime `q ∈ (B, Q₀]` and
   `r_q < q` with `(q, r_q)` non-skewed: the counts `E_q²/(33q) ≤ |Λ_{q,r_q} ∩ B_q| ≤ E_q²/(31q)`,
   the primitive count `(6/π²)(E_q²/(32q))(1 + O(L_N(1/3, −1/2)))`, and the per-proposal
   acceptance `≥ 1/825` of the sampler built on any reduced basis `(v₁, v₂)` of `Λ_{q,r_q}`
   (the paper's proposal `boxPropU`);
2. the test, for every `q ≥ 1`, `r_q`, every `Primitives` and every cost of the stated steps:
   it returns, on every coin sequence, the bit "`(q, r_q)` is non-skewed" and the reduced basis
   `lagrangeGauss((q, 0), (r_q, 1))` of `Λ_{q,r_q}`, in time `≤ C (lg N)³` and space
   `≤ C lg N` (deterministic `O((ln N)³)` time and `O(ln N)` space);
3. the sampler is exact: from a reduced basis of `Λ_{q,r_q}` the setup computes
   `K_i = ⌊2E_q/‖v_i‖₂⌋`, and the paper's proposal accepts every point of `Λ_{q,r_q} ∩ B_q`
   with the same
   probability and nothing else, so the accepted point is `Unif(Λ_{q,r_q} ∩ B_q)`;
4. a proposal (the algorithm's capped `boxPropC`) takes expected time `≤ 3C (lg N)²` and space
   `≤ 3C lg N` on every coin sequence
   (`O((ln N)²)` time and deterministic `O(ln N)` space), when `2K_i + 1 ≤ N`.

Parts 2–4 hold without the hypotheses of part 1 that they do not use. `T_el ≥ 1` (the cap of a
coordinate draw) holds from some `N₀` on (`Params.one_le_Tel`). -/
theorem lemma_3_6_2 :
    (∃ C : ℝ, EvParams fun P =>
      ∀ q rq : ℕ, q.Prime → P.B < q → q ≤ P.Q0 → rq < q → P.NonSkewed q rq →
        (P.Efun q : ℝ) ^ 2 / (33 * q) ≤ (P.latBox q rq).card ∧
        ((P.latBox q rq).card : ℝ) ≤ (P.Efun q : ℝ) ^ 2 / (31 * q) ∧
        |((P.latBoxPrim q rq).card : ℝ) / (6 / Real.pi ^ 2 * (P.Efun q : ℝ) ^ 2 / (32 * q)) - 1| ≤
          C * L13 P.N (-1 / 2) ∧
        ∀ (X : DescCtx) (prim : Primitives) [StatedStepCosts prim.C], X.C.P = P →
          ∀ v₁ v₂ : ℤ × ℤ, RedBasis q rq v₁ v₂ →
            1 / 825 ≤ (X.boxPropU prim (P.Efun q)
                ((v₁, v₂), (kVal (P.Efun q) v₁, kVal (P.Efun q) v₂))).outProb
                  (fun o => ∃ w, o = some (some w))) ∧
    (∀ q rq : ℕ, 0 < q →
      RedBasis q rq (lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1)).1
        (lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1)).2 ∧
      ∀ (X : DescCtx) (prim : Primitives) [StatedStepCosts prim.C],
        ∃ b : Bool, (b = true ↔ X.C.P.NonSkewed q rq) ∧ ∀ ω,
          (X.nonSkewC prim q rq).out ω = some (b, lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1)) ∧
          (X.nonSkewC prim q rq).time ω ≤ ((prim.C * lg X.C.N ^ 3 : ℕ) : ℕ∞) ∧
          (X.nonSkewC prim q rq).space ω ≤ ((prim.C * lg X.C.N : ℕ) : ℕ∞)) ∧
    (∀ (X : DescCtx) (prim : Primitives) [StatedStepCosts prim.C] (q rq : ℕ) (v₁ v₂ : ℤ × ℤ),
      0 < q → RedBasis q rq v₁ v₂ →
      (∀ ω, (DescCtx.boxSetupC prim (v₁, v₂) (X.C.P.Efun q)).out ω =
        some ((v₁, v₂), (kVal (X.C.P.Efun q) v₁, kVal (X.C.P.Efun q) v₂))) ∧
      ∃ c : ℝ≥0∞, ∀ w, (X.boxPropU prim (X.C.P.Efun q)
          ((v₁, v₂), (kVal (X.C.P.Efun q) v₁, kVal (X.C.P.Efun q) v₂))).outProb
            (· = some (some w)) = if w ∈ X.C.P.latBox q rq then c else 0) ∧
    (∀ (X : DescCtx) (prim : Primitives) [StatedStepCosts prim.C] (E : ℤ) (bd : DescCtx.BoxData),
      1 ≤ X.C.P.Tel → 2 * bd.2.1.toNat + 1 ≤ X.C.N → 2 * bd.2.2.toNat + 1 ≤ X.C.N →
      (X.boxPropAt prim E bd).expTime ≤ ((3 * (prim.C * lg X.C.N ^ 2) : ℕ) : ℝ≥0∞) ∧
      ∀ ω, (X.boxPropAt prim E bd).space ω ≤ ((3 * (prim.C * lg X.C.N)) : ℕ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := card_latBox_bounds_of_nonSkewed
    refine ⟨C, (hC.and Params.evLargeN).mono fun P hP ⟨hCP, hL⟩ => ?_⟩
    intro q rq hq hBq hqQ hrq hns
    obtain ⟨h1, h2, h3⟩ := hCP q rq hq hBq hqQ hrq hns
    refine ⟨h1, h2, h3, fun X prim _ hXP v₁ v₂ hb => ?_⟩
    subst hXP
    exact X.boxPropU_accept_ge prim hq.pos rfl hb (prodK_le_825 hP hL hq hBq hqQ hns hb)
  · intro q rq hq
    refine ⟨redBasis_lg q rq hq, fun X prim _ => ?_⟩
    refine ⟨@decide _ (Classical.dec (X.C.P.NonSkewed q rq)),
      @decide_eq_true_iff _ (Classical.dec _), fun ω => ⟨rfl, ?_, ?_⟩⟩
    · exact StatedCost.time_charge_le _ _ ω
    · exact StatedCost.space_charge_le _ _ ω
  · intro X prim _ q rq v₁ v₂ hq hb
    refine ⟨fun ω => DescCtx.out_boxSetupC prim (v₁, v₂) _ ω,
      ⟨((2 * (kVal (X.C.P.Efun q : ℤ) v₂).toNat + 1 : ℕ) : ℝ≥0∞)⁻¹ *
        ((2 * (kVal (X.C.P.Efun q : ℤ) v₁).toNat + 1 : ℕ) : ℝ≥0∞)⁻¹, fun w => ?_⟩⟩
    rw [X.boxPropU_accept prim hq rfl hb w]
    split_ifs <;> simp
  · intro X prim _ E bd hT hK₁ hK₂
    exact ⟨X.expTime_boxPropC_le prim E bd hT hK₁ hK₂, X.space_boxPropC_le prim E bd hT hK₁ hK₂⟩


end IntegerFactorization
