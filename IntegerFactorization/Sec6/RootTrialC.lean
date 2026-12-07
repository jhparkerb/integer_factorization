module

public import IntegerFactorization.Sec6.NodeTrialC
public import IntegerFactorization.Sec6.TreeRoot

@[expose] public section

/-!
# One trial of the capped root step against the exact trial (Lemma 4.6(2), PDF p. 40)

The proof of Lemma 4.6(2) (PDF p. 40): "Exhausting `T_try(q)` trials or hitting any internal
proposal/coin cap has probability at most `e^{−4(ln N)²}`." At the root the trial is the two
bullets of Definition 4.5(1) (PDF p. 38): "Sample `a₀ ← Unif(Λ_{q₀, r_{q₀}^{rat}} ∩ B_{q₀})` …
Set `n_rat := (a₀g₁ − b₀g₀)/q₀ ∈ ℤ` …".

`rootTrialC_trialLE`: one trial of the capped root step (`rootTrialC`, the draw capped at
`⌈10⁴(L̂₁+1)³⌉` proposals, the Bernoulli coin at `⌈10(L̂₁+1)²⌉` attempts) against the exact trial
`rootTrial` (uniform draw on `Λ_{q₀,r^{rat}_{q₀}} ∩ B_{q₀}`, exact coin), the accepted payload read
as `(a₀, n_rat)`: each accept and the skip are at most as likely, each accept keeps the fraction
`(1 − Pr[draw times out]) (1 − 2^{−T_el})`, and `FAIL` has probability
`≤ Pr[draw times out] + 2^{−T_el}`. The values used:
* `q₀ ∣ a₀g₁ − b₀g₀` on `Λ_{q₀, r^{rat}}` ("`n_rat := (a₀g₁ − b₀g₀)/q₀ ∈ ℤ`": the capped trial
  tests the remainder, which is always `0`; `dvd_rat_of_latBox`, `q₀ ∤ g₁` from
  `q₀ ∈ P₀(g₀, g₁)`);
* `r_{q₀}^{rat} = g₀ g₁⁻¹ mod q₀` is what `resC` returns (`resC_rrat`);
* the check "`v_p(n_rat) ≤ 1` for all `p ∈ P(y_r)`" read from the factorization
  (`sqfreeDy_iff`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

/-- On `Λ_{q₀, r^{rat}_{q₀}}` (`a ≡ b g₀ g₁⁻¹ mod q₀`), `q₀ ∣ a g₁ − b g₀` (`q₀` prime, `q₀ ∤ g₁`):
"`n_rat := (a₀g₁ − b₀g₀)/q₀ ∈ ℤ`" (Definition 4.5(1), PDF p. 38). -/
theorem dvd_rat_of_latBox {P : Params} {g₀ g₁ q : ℕ} (hq : q.Prime) (hg : ¬ q ∣ g₁)
    {w : ℤ × ℤ} (hw : w ∈ P.latBox q (Params.rrat g₀ g₁ q)) :
    (q : ℤ) ∣ w.1 * g₁ - w.2 * g₀ := by
  classical
  have := Fact.mk hq
  have hl : (q : ℤ) ∣ w.1 - (Params.rrat g₀ g₁ q : ℤ) * w.2 := (Finset.mem_filter.1 hw).2
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hl ⊢
  have hg' : (g₁ : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hr : ((Params.rrat g₀ g₁ q : ℕ) : ZMod q) = (g₀ : ZMod q) * (g₁ : ZMod q)⁻¹ := by
    unfold Params.rrat; exact ZMod.natCast_zmod_val _
  push_cast at hl ⊢
  rw [hr] at hl
  have h1 : (w.1 : ZMod q) = g₀ * (g₁ : ZMod q)⁻¹ * w.2 := sub_eq_zero.1 hl
  rw [h1]
  field_simp
  ring

/-- `r_{q₀}^{rat} = g₀ g₁⁻¹ mod q₀` is the residue `resC` computes. -/
theorem resC_rrat {g₀ g₁ q : ℕ} :
    DescCtx.childRes q ((g₀ : ℤ), (g₁ : ℤ)) = Params.rrat g₀ g₁ q := by
  simp [DescCtx.childRes, Params.rrat]

/-- "`v_p(n) ≤ 1` for all `p ∈ P(y)`" read from the factorization of `n` (`sqfreeDyC`). -/
theorem sqfreeDy_iff (y n : ℕ) :
    (∀ pe ∈ facList n, (y : ℤ) / 2 < (pe.1 : ℤ) → (pe.1 : ℤ) ≤ y → (pe.2 : ℤ) ≤ 1) ↔
      ∀ p ∈ dyadicPrimes y, n.factorization p ≤ 1 := by
  constructor
  · intro h p hp
    obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hpI
    by_cases hpn : p ∈ n.primeFactors
    · have := h (p, n.factorization p) (mem_facList.2 ⟨hpn, rfl⟩) (by dsimp only; omega)
        (by dsimp only; omega)
      exact_mod_cast this
    · simp only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hpn
      rw [hpn]; exact zero_le_one
  · intro h pe hpe h1 h2
    obtain ⟨hpf, he⟩ := mem_facList.1 hpe
    have hp := (Nat.mem_primeFactors.1 hpf).1
    have := h pe.1 (Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨by omega, by omega⟩, hp⟩)
    rw [he]; exact_mod_cast this

/-- `0 < num(x)` read as a natural number iff `0 < x` (the test `w̃ > 0` on the reduced
fraction). -/
theorem rat_num_toNat_pos {x : ℚ} (h0 : 0 ≤ x) : (0 : ℤ) < (x.num.toNat : ℤ) ↔ 0 < x := by
  have hn : 0 ≤ x.num := Rat.num_nonneg.2 h0
  rw [Int.toNat_of_nonneg hn, Rat.num_pos]

namespace DescCtx

variable {X : DescCtx} {prim : Primitives}

open Primitives

theorem valid_rootF (q₀ : ℕ) (w : ℤ × ℤ) : (X.rootF q₀ w).Valid := by
  classical
  unfold rootF; repeat valid_step

open Classical in
/-- **One trial of the capped root step against the exact trial** (see the module docstring).
`q₀` prime with `q₀ ∤ g₁` (from `q₀ ∈ P₀(g₀, g₁)`, Definition 4.5(1)), `(v₁, v₂)` the reduced basis
of `Λ_{q₀, r^{rat}_{q₀}}` (Proposition 2.3(1)), `Λ_{q₀, r^{rat}} ∩ B_{q₀}` nonempty, `Factor`
correct below `N` and returning a value. -/
theorem rootTrialC_trialLE [StatedStepCosts prim.C] {fac : ℕ → Comp (List (ℕ × ℕ))}
    (hP : X.C.P.Spec) (hL : LargeN X.C.P.N) (hfac : FacSpec fac X.C.N)
    (hfacOk : ∀ m, (fac m).Ok) (hT : 1 ≤ X.C.P.Tel)
    (hsN : (X.C.P.sqrtHalf : ℤ) < X.C.N) {q₀ : ℕ} (hq : q₀.Prime) (hg : ¬ q₀ ∣ X.C.g₁)
    {v₁ v₂ : ℤ × ℤ} (hb : RedBasis q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) v₁ v₂)
    (hne : (X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)).Nonempty) :
    TrialLE (X.rootTrialC prim fac X.C.P.sqrtHalf q₀ (X.C.P.Efun q₀)
        ((v₁, v₂), (kVal (X.C.P.Efun q₀) v₁, kVal (X.C.P.Efun q₀) v₂)))
      (fun a => (a.1.1, a.1.2)) (X.rootTrial q₀)
      ((1 - (X.boxDrawC prim (X.C.P.Efun q₀)
          ((v₁, v₂), (kVal (X.C.P.Efun q₀) v₁, kVal (X.C.P.Efun q₀) v₂))).outProb (· = none)) *
        (1 - 2⁻¹ ^ X.C.P.Tel))
      ((X.boxDrawC prim (X.C.P.Efun q₀)
          ((v₁, v₂), (kVal (X.C.P.Efun q₀) v₁, kVal (X.C.P.Efun q₀) v₂))).outProb (· = none) +
        2⁻¹ ^ X.C.P.Tel) := by
  have hq0 : 0 < q₀ := hq.pos
  have hN : 1 < X.C.P.N := by have := hP.four_le_N; omega
  obtain ⟨cacc, hcacc⟩ := X.boxDrawC_some prim hT hq0 rfl hb
  rw [X.rootTrial_eq, if_neg (not_not.2 hne)]
  unfold rootTrialC
  dsimp only
  refine TrialLE.box hne (X.ok_boxDrawC prim _ _).1 (X.ok_boxDrawC prim _ _).2
    (u := cacc *
      ∑ k ∈ Finset.range X.C.P.Tbox, (X.boxPropAt prim (X.C.P.Efun q₀)
        ((v₁, v₂), (kVal (X.C.P.Efun q₀) v₁, kVal (X.C.P.Efun q₀) v₂))).outProb
          (· = some none) ^ k)
    (fun w => by rw [hcacc w]; split_ifs <;> simp) le_rfl rfl
    (fun o => Comp.Ok.meas (by rcases o with _ | w <;> dsimp only <;> ok_tac))
    (fun w => valid_rootF _ w) (fun w hw => ?_)
  dsimp only
  set s : ℤ := (X.C.P.sqrtHalf : ℤ) with hs
  unfold rootF
  -- `gcd(a₀, b₀) = 1`
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_gcdC _ _)) (prim.out_gcdC _ _) ?_
  try dsimp only
  by_cases h1 : Int.gcd w.1 w.2 = 1
  swap
  · rw [if_neg h1, if_pos h1]; exact TrialLE.pure_skip _ _ _
  rw [if_pos h1, if_neg (not_not.2 h1)]
  -- `g* = gcd(a₀g₁ − b₀g₀, N)` and its gate
  refine TrialLE.det_bind_v (Comp.Ok.meas (DetCost.ok_run _)) (DetCost.out_run _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (DetCost.ok_run _)) (DetCost.out_run _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_subC _ _)) (prim.out_subC _ _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_gcdC _ _)) (prim.out_gcdC _ _) ?_
  try dsimp only
  unfold Comp.gateC
  set g := Int.gcd (w.1 * (X.C.g₁ : ℤ) - w.2 * (X.C.g₀ : ℤ)) (X.C.P.N : ℤ) with hg'
  by_cases h2 : 1 < g ∧ g < X.C.P.N
  · rw [if_pos h2, if_pos h2]; exact TrialLE.pure_split _ _ _ _
  rw [if_neg h2, if_neg h2]
  by_cases h3 : g = X.C.P.N
  · rw [if_pos h3, if_pos h3]; exact TrialLE.pure_skip _ _ _
  rw [if_neg h3, if_neg h3]
  -- `n_rat = (a₀g₁ − b₀g₀)/q₀ ∈ ℤ`: the remainder is `0` on the lattice
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_divC _ _)) (prim.out_divC _ _) ?_
  try dsimp only
  rw [if_pos (Int.emod_eq_zero_of_dvd (dvd_rat_of_latBox hq hg hw))]
  set nr : ℤ := (w.1 * (X.C.g₁ : ℤ) - w.2 * (X.C.g₀ : ℤ)) / q₀ with hnr
  -- `n_alg`, `n′_alg` and the range checks
  refine TrialLE.det_bind_v (Comp.Ok.meas (X.ok_fC prim _ _)) (X.out_fC prim _ _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (X.ok_fC prim _ _)) (X.out_fC prim _ _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (ok_rangeC _ _)) (out_rangeC _ _) ?_
  try dsimp only
  by_cases h6 : 1 ≤ nr ∧ nr ≤ s
  swap
  · rw [decide_eq_false h6, if_neg Bool.false_ne_true, if_pos (fun h => h6 ⟨h.1, h.2.1⟩)]
    exact TrialLE.pure_skip _ _ _
  rw [decide_eq_true h6, if_pos rfl]
  refine TrialLE.det_bind_v (Comp.Ok.meas (ok_rangeC _ _)) (out_rangeC _ _) ?_
  try dsimp only
  by_cases h6' : 1 ≤ X.fs .one w ∧ X.fs .one w ≤ s
  swap
  · rw [decide_eq_false h6', if_neg Bool.false_ne_true,
      if_pos (fun h => h6' ⟨h.2.2.1, h.2.2.2.1⟩)]
    exact TrialLE.pure_skip _ _ _
  rw [decide_eq_true h6', if_pos rfl]
  refine TrialLE.det_bind_v (Comp.Ok.meas (ok_rangeC _ _)) (out_rangeC _ _) ?_
  try dsimp only
  by_cases h6'' : 1 ≤ X.fs .two w ∧ X.fs .two w ≤ s
  swap
  · rw [decide_eq_false h6'', if_neg Bool.false_ne_true,
      if_pos (fun h => h6'' ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩)]
    exact TrialLE.pure_skip _ _ _
  rw [decide_eq_true h6'', if_pos rfl,
    if_neg (not_not.2 ⟨h6.1, h6.2, h6'.1, h6'.2, h6''.1, h6''.2⟩)]
  -- `FactorPos(n_rat)`, `FactorPos(n_alg)` and the tuned parameters
  refine TrialLE.det_bind_v (Comp.Ok.meas (ok_factorPosC fac hfacOk _))
    (out_factorPosC hfac h6.1 (by linarith [h6.2])) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (ok_factorPosC fac hfacOk _))
    (out_factorPosC hfac h6'.1 (by linarith [h6'.2])) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (X.ok_tunedC prim _ _ _)) (v := X.C.P.tuned
      (nr : ℚ) X.C.P.J)
    (fun ω => by
      rw [X.out_tunedC prim hP hL _ _ _ one_pos (by exact_mod_cast hN.le)]
      simp) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_powC _ _)) (prim.out_powC _ _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (DetCost.ok_run _)) (DetCost.out_run _) ?_
  refine TrialLE.det_bind_v (Comp.Ok.meas (X.ok_tunedC prim _ _ _)) (v := X.C.tuned0 w)
    (fun ω => by
      rw [X.out_tunedC prim hP hL _ _ _ one_pos (by exact_mod_cast hN.le)]
      simp only [PolyCtx.tuned0]
      congr 3; push_cast; ring) ?_
  try dsimp only
  by_cases h7 : (2 : ℤ) ^ 100 ≤ ((X.C.P.tuned (nr : ℚ) X.C.P.J).2 : ℤ) ∧
      (2 : ℤ) ^ 100 ≤ ((X.C.tuned0 w).2 : ℤ)
  swap
  · rw [if_neg h7, if_pos (by
      by_contra hc; push Not at hc; exact h7 ⟨by exact_mod_cast hc.1, by exact_mod_cast hc.2⟩)]
    exact TrialLE.pure_skip _ _ _
  rw [if_pos h7, if_neg (by
    push Not; exact ⟨by exact_mod_cast h7.1, by exact_mod_cast h7.2⟩)]
  have hy1 : 2 ^ 100 ≤ (X.C.P.tuned (nr : ℚ) X.C.P.J).2 := by exact_mod_cast h7.1
  have hy2 : 2 ^ 100 ≤ (X.C.tuned0 w).2 := by exact_mod_cast h7.2
  -- `w̃_{y_r,u_r}(n_rat) > 0` and `v_p(n_rat) ≤ 1` on `P(y_r)`
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_wtC _ _ _))
    (prim.out_wtC_facList hy1 (X.C.P.ten_le_tuned_fst _ _) h6.1) ?_
  try dsimp only
  have hw0 := wt_nonneg (X.C.P.tuned (nr : ℚ) X.C.P.J).2 (X.C.P.tuned (nr : ℚ) X.C.P.J).1 nr
  by_cases h8 : 0 < wt (X.C.P.tuned (nr : ℚ) X.C.P.J).2 (X.C.P.tuned (nr : ℚ) X.C.P.J).1 nr
  swap
  · rw [if_neg (fun h => h8 ((rat_num_toNat_pos hw0).1 h)), if_pos (fun h => h8 h.1)]
    exact TrialLE.pure_skip _ _ _
  rw [if_pos ((rat_num_toNat_pos hw0).2 h8)]
  refine TrialLE.det_bind_v (Comp.Ok.meas (ok_sqfreeDyC _ _)) (fun ω => rfl) ?_
  try dsimp only
  have hsq := sqfreeDy_iff (X.C.P.tuned (nr : ℚ) X.C.P.J).2 nr.toNat
  by_cases h9 : ∀ p ∈ dyadicPrimes (X.C.P.tuned (nr : ℚ) X.C.P.J).2, nr.toNat.factorization p ≤ 1
  swap
  · rw [decide_eq_false (fun h => h9 (hsq.1 h)), if_neg Bool.false_ne_true,
      if_pos (fun h => h9 h.2)]
    exact TrialLE.pure_skip _ _ _
  rw [decide_eq_true (hsq.2 h9), if_pos rfl, if_neg (not_not.2 ⟨h8, h9⟩)]
  -- `p_acc = w̃_{y_a,u_a}(n_alg)` and the capped exact coin
  refine TrialLE.det_bind_v (Comp.Ok.meas (prim.ok_wtC _ _ _))
    (prim.out_wtC_facList hy2 (X.C.P.ten_le_tuned_fst _ _) h6'.1) ?_
  try dsimp only
  obtain ⟨hPQ, hQ, hr⟩ := rat_frac
    (wt_nonneg (X.C.tuned0 w).2 (X.C.tuned0 w).1 (X.fs .one w))
    (wt_le_one hy2 (X.C.P.ten_le_tuned_fst _ _) _)
  refine TrialLE.drawB (α := RootAccTuple) (proj := fun a => (a.1.1, a.1.2)) prim hPQ hQ hT
    ((w, nr), (X.fs .one w, X.fs .two w), facList nr.toNat, facList (X.fs .one w).toNat)
    ?_ ?_ ?_ hr.symm <;> rfl

end DescCtx

end IntegerFactorization
