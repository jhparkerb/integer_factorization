import IntegerFactorization.Sec6.DescentCostBound

/-!
# `DescentTree` over `Comp`: expected time and worst-case space (Lemma 4.6(1), PDF pp. 40, 49)

Lemma 4.6(1) (PDF p. 40): "Every execution of `DescentTree(q₀)` visits at most
`(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)` nodes in total, and every integer `m` passed to `Factor`
satisfies `2 ≤ m ≤ N^{1/10} ≤ ⌊½√N⌋`." Step 4 of the proof of Theorem 1.1 (PDF p. 49): "each
visiting at most `exp((ln ln N)²)` nodes (Lemma 4.6(1)), running at most `T_try ≤ L_N(1/3, 2.05)`
trials per node, and calling `Factor` on at most `r + 3 ≤ ln ln N` integers in `[2, N^{1/10}]` per
trial."

`DescHyp X` (almost surely) and `DescHypAll X` (every coin sequence; enough for the space bound
`descentTreeC_sb_of_descHypAll`), Sec6/DescentCostNumDef.lean: the hypotheses on the descent context
under
which the bounds hold (`X.C.Hyp` and `c̃⁽¹⁾, c̃⁽²⁾ ∈ B̃`, from Steps 1–2 of the outer phase).
`TreeOKAll X t` (every coin sequence) and `TreeOK X t` (almost surely; here it also holds on every
coin sequence): what a returned tree satisfies, used by Steps 2–5 of the phase.

The proof: the counted cost `cst_descentTreeC` (Sec6/DescentCostRoot.lean; the node recursion
`cst_algNodeC`, Sec6/DescentCostTree.lean; one trial, Sec6/DescentCostTrial.lean), with the unit
`V = Vu C (lg N)` and the operand bound `B = Bop C (lg N)` (`sz_desc`), the parameter facts
`num_eventually` and the numbers `desc_numeric`.
-/

namespace IntegerFactorization

open Real LapCost
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace DescCtx

/-- The pairs a tree carries: the root pair `a₀` and the pair `a` of every visited node. -/
def treePairs (t : TreeOut) : List (ℤ × ℤ) := t.a0 :: t.nodes.map (·.a)

/-- What a returned tree satisfies on every coin sequence: at most `exp((ln ln N)²)` visited
nodes (Lemma 4.6(1)), at most `L_N(1/3, 0.1)` bits, every pair `(a, b)` it carries primitive with
`1 ≤ a, b ≤ N` (the hypothesis of Lemma 5.2 on its pairs, PDF p. 43: the box test of the sampler
and the test `gcd(a, b) = 1` are checks of every trial), every node's sign `±1` and its two
factorizations those of integers in `[1, N]`, and the factorizations of `n_rat`, `n_alg`, `n′_alg`
those of integers in `[1, N]` (`n_rat ≥ 1`). -/
def TreeOKAll (X : DescCtx) (t : TreeOut) : Prop :=
  (t.nodes.length : ℝ) ≤ exp (log (log X.C.N) ^ 2) ∧ (Sized.bits t : ℝ) ≤ L13 X.C.N 0.1 ∧
    (∀ w ∈ treePairs t,
      1 ≤ w.1 ∧ w.1 ≤ X.C.N ∧ 1 ≤ w.2 ∧ w.2 ≤ X.C.N ∧ Int.gcd w.1 w.2 = 1) ∧
    (∀ nd ∈ t.nodes, (nd.σ = 1 ∨ nd.σ = -1) ∧
      (∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ nd.facS = facList m) ∧
      ∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ nd.facO = facList m) ∧
    (1 ≤ t.nrat ∧ t.nrat ≤ X.C.N ∧ t.facRat = facList t.nrat.toNat) ∧
    (∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ t.facAlg = facList m) ∧
    ∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ t.facAlg' = facList m

/-- What a returned tree satisfies almost surely: `TreeOKAll`, and every pair `(a, b)` it
carries is primitive with `1 ≤ a, b ≤ N` (the hypothesis of Lemma 5.2 on its pairs, PDF p. 43;
also part of `TreeOKAll`). -/
def TreeOK (X : DescCtx) (t : TreeOut) : Prop :=
  X.TreeOKAll t ∧ ∀ w ∈ treePairs t,
    1 ≤ w.1 ∧ w.1 ≤ X.C.N ∧ 1 ≤ w.2 ∧ w.2 ≤ X.C.N ∧ Int.gcd w.1 w.2 = 1

variable {X : DescCtx} {prim : Primitives}

/-- The unit and the operand bound of the count satisfy `Sz`. -/
theorem sz_desc : X.Sz prim (Bop prim.C (lg X.C.N)) (Vu prim.C (lg X.C.N)) := by
  set n := lg X.C.N with hn
  set C := prim.C
  have hn1 : 1 ≤ n := one_le_lg _
  set B := Bop C n with hB
  have hB1 : 48 ≤ B := by
    rw [hB]; unfold Bop
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn1
    nlinarith
  have hpow : 1 ≤ n ^ C := Nat.one_le_pow _ _ hn1
  have hV : Vu C n = (C + 7) * (B + 1) ^ 2 * n ^ C := rfl
  have hBB : B ≤ (B + 1) ^ 2 := by nlinarith
  have hV1 : (C + 7) * (B + 1) ^ 2 ≤ Vu C n := by
    rw [hV]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hn3 : n ^ 3 ≤ (B + 1) ^ 2 := by
    have h1 : n ^ 2 ≤ B := by rw [hB]; unfold Bop; nlinarith
    calc n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by norm_num)
      _ = n ^ 2 * n ^ 2 := by ring
      _ ≤ B * B := Nat.mul_le_mul h1 h1
      _ ≤ (B + 1) ^ 2 := by nlinarith
  refine ⟨⟨by omega, ?_, ?_⟩, le_rfl, ?_, ?_, ?_⟩
  · calc C * B ^ 2 ≤ (C + 7) * (B + 1) ^ 2 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ _ := hV1
  · calc 7 * (B + 1) + C * B ≤ (C + 7) * (B + 1) := by nlinarith
      _ ≤ (C + 7) * (B + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
      _ ≤ _ := hV1
  · rw [hV]
    calc C * n ^ C ≤ ((C + 7) * (B + 1) ^ 2) * n ^ C :=
          Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_mul_of_pos_right _
            (pow_pos (by omega) 2)))
      _ = _ := rfl
  · calc C * n ^ 3 ≤ (C + 7) * (B + 1) ^ 2 := Nat.mul_le_mul (by omega) hn3
      _ ≤ _ := hV1
  · have h3 : 3 * n ^ 2 ≤ (B + 1) ^ 2 := by
      have : 3 * n ^ 2 ≤ B := by rw [hB]; unfold Bop; nlinarith
      omega
    calc 3 * (C * n ^ 2) = C * (3 * n ^ 2) := by ring
      _ ≤ (C + 7) * (B + 1) ^ 2 := Nat.mul_le_mul (by omega) h3
      _ ≤ _ := hV1

/-- A tree as `cst_descentTreeC` returns it is `TreeOKAll`, given the numbers. -/
theorem treeOKAll_of_root (hX : X.Num) {t : TreeOut} (ht : X.RootTree t)
    (hnodes : ((Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2) : ℕ) : ℝ) ≤
      exp (log (log (X.C.N : ℝ)) ^ 2))
    (hbits : (((4 * (Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2)) + 10) *
      Vu prim.C (lg X.C.N) : ℕ) : ℝ) ≤ L13 X.C.N 0.1) : X.TreeOKAll t := by
  have hS := sz_desc (X := X) (prim := prim)
  obtain ⟨hlen, hnd, ⟨a1, a2, a3, a4⟩, hg, ⟨r1, r2⟩, hfr, ⟨m, m1, m2, hfa⟩, ⟨m', m1', m2', hfa'⟩⟩ :=
    ht
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  set LN := Nat.log 2 X.C.N * nodeCnt (Nat.log 2 X.C.N) ((X.C.P.J - 2) / 2)
  set V := Vu prim.C (lg X.C.N)
  have hsp := hS.unit.space
  refine ⟨le_trans (by exact_mod_cast hlen) hnodes, ?_, ?_, ?_, ⟨r1, by omega, hfr⟩,
    ⟨m, m1, m2, hfa⟩, ⟨m', m1', m2', hfa'⟩⟩
  · refine le_trans ?_ hbits
    have e1 := bits_int_le (hS.int_lt_of_le_N (show t.a0.1.natAbs ≤ X.C.N by omega))
    have e2 := bits_int_le (hS.int_lt_of_le_N (show t.a0.2.natAbs ≤ X.C.N by omega))
    have e3 := bits_int_le (hS.int_lt_of_le_N (show t.nrat.natAbs ≤ X.C.N by omega))
    have e4 := hS.bits_facList (m := t.nrat.toNat) (by omega) (by omega)
    rw [← hfr] at e4
    have e5 := hS.bits_facList m1 m2
    rw [← hfa] at e5
    have e6 := hS.bits_facList m1' m2'
    rw [← hfa'] at e6
    have e7 := bits_list_le (l := t.nodes) (b := 4 * V) fun x hx => hS.bits_node hX (hnd x hx)
    have e8 : t.nodes.length * (4 * V) ≤ 4 * LN * V := by
      calc t.nodes.length * (4 * V) ≤ LN * (4 * V) := Nat.mul_le_mul_right _ hlen
        _ = 4 * LN * V := by ring
    have : Sized.bits t ≤ (4 * LN + 10) * V := by
      show (Sized.bits t.a0.1 + Sized.bits t.a0.2) + Sized.bits t.nrat + Sized.bits t.facRat +
        Sized.bits t.facAlg + Sized.bits t.facAlg' + Sized.bits t.nodes ≤ _
      nlinarith
    exact_mod_cast this
  · intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨a1, by omega, a3, by omega, hg⟩
    · obtain ⟨nd, hnd', rfl⟩ := List.mem_map.1 hw
      obtain ⟨-, ⟨b1, b2, b3, b4⟩, hg', -, -⟩ := hnd nd hnd'
      exact ⟨b1, by omega, b3, by omega, hg'⟩
  · intro nd hnd'
    obtain ⟨hσ, -, -, hS', hO'⟩ := hnd nd hnd'
    exact ⟨hσ, hS', hO'⟩

/-- **Expected time of one `DescentTree(q₀)`** (PDF p. 49): at most `exp((ln ln N)²)` nodes,
`T_try ≤ L_N(1/3, 2.05)` trials per node, at most `r + 3 ≤ ln ln N` calls to `Factor` on
`[2, N^{1/10}]` per trial (each `≤ S₂`), the rest `(ln N)^{O(1)}` per trial:
`≤ L_N(1/3, 2.1) · (1 + S₂)`. -/
theorem descentTreeC_tb (prim : Primitives)
    [StatedStepCosts prim.C] : ∃ N₁ : ℕ, ∀ X : DescCtx, X.C.P.Spec →
    N₁ ≤ X.C.N → X.DescHyp → ∀ (fac : ℕ → Comp (List (ℕ × ℕ))) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞),
    FacB fac X.C.N S₁ S₂ T → ∀ q₀ : ℕ, q₀.Prime → X.C.P.Q0 / 2 < q₀ → q₀ ≤ X.C.P.Q0 →
    (X.descentTreeC prim fac q₀).TB (ENNReal.ofReal (L13 X.C.N 2.1) * (1 + S₂))
      (fun o => ∀ t, o = .ok t → X.TreeOK t) := by
  obtain ⟨N₀, hN₀⟩ := num_eventually
  obtain ⟨N₂, hN₂⟩ := desc_numeric prim.C
  refine ⟨max N₀ N₂, fun X hP hN hD fac S₁ S₂ T hfac q₀ hq₀ hq1 hq2 => ?_⟩
  obtain ⟨hX, hTen⟩ := hN₀ X hP (le_of_max_le_left hN)
  obtain ⟨hA, hK, -, hbits, hnodes⟩ := hN₂ X hP (le_of_max_le_right hN) hX
  have hB : X.C.P.B < q₀ := by have := hX.two_B_le; omega
  have hTm : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → ∀ κ : ℝ, (κ = 2 ∨ κ = 2.75) →
      X.C.P.Ttry q κ ≤ Tmax X.C.N := fun q h1 h2 κ hκ =>
    Nat.le_floor (hX.Ttry_le q h1 h2 κ hκ)
  have hc := cst_descentTreeC (sz_desc (X := X) (prim := prim)) hX (hD.all hX.G_le)
    (Or.inr (hTen hD)) hfac (Tmax X.C.N) hTm hB hq2
  have hL0 : 0 ≤ L13 X.C.N 2.1 := (L13_pos _ _).le
  refine (hc.tb.mono ?_ fun o ho t ht => ?_)
  · rw [mul_add, mul_one]
    have hA' : ((X.descA (Tmax X.C.N) * Vu prim.C (lg X.C.N) : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (L13 X.C.N 2.1) := by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hA
    have hK' : ((X.descK (Tmax X.C.N) : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (L13 X.C.N 2.1) := by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hK
    gcongr
  · have h1 := treeOKAll_of_root (prim := prim) hX (ho t ht) hnodes hbits
    exact ⟨h1, h1.2.2.1⟩

/-- **Worst-case space of one `DescentTree(q₀)`**, under the hypotheses that hold on every coin
sequence (PDF p. 47): "Each `DescentTree` call uses stack depth `≤ ⌈J/2⌉` with `O(ln N)` bits per
frame", plus the space `≤ T` of one `Factor` call on `[2, ⌊½√N⌋]` at a time:
`≤ L_N(1/3, 0.1) + T`. Space needs only sizes (`DescHypAll`), not the `N^{1/10}` estimates. -/
theorem descentTreeC_sb_of_descHypAll (prim : Primitives)
    [StatedStepCosts prim.C] : ∃ N₁ : ℕ, ∀ X : DescCtx, X.C.P.Spec →
    N₁ ≤ X.C.N → X.DescHypAll → ∀ (fac : ℕ → Comp (List (ℕ × ℕ))) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞),
    FacB fac X.C.N S₁ S₂ T → ∀ q₀ : ℕ, q₀.Prime → X.C.P.Q0 / 2 < q₀ → q₀ ≤ X.C.P.Q0 →
    (X.descentTreeC prim fac q₀).SB ((⌈L13 X.C.N 0.1⌉₊ : ℕ∞) + T)
      (fun o => ∀ t, o = .ok t → X.TreeOKAll t) := by
  obtain ⟨N₀, hN₀⟩ := num_eventually
  obtain ⟨N₂, hN₂⟩ := desc_numeric prim.C
  refine ⟨max N₀ N₂, fun X hP hN hD fac S₁ S₂ T hfac q₀ hq₀ hq1 hq2 => ?_⟩
  have hX := (hN₀ X hP (le_of_max_le_left hN)).1
  obtain ⟨-, -, hsp, hbits, hnodes⟩ := hN₂ X hP (le_of_max_le_right hN) hX
  have hB : X.C.P.B < q₀ := by have := hX.two_B_le; omega
  have hTm : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → ∀ κ : ℝ, (κ = 2 ∨ κ = 2.75) →
      X.C.P.Ttry q κ ≤ Tmax X.C.N := fun q h1 h2 κ hκ =>
    Nat.le_floor (hX.Ttry_le q h1 h2 κ hκ)
  -- space does not see the expected time: count with `S₂ = ⊤`
  have hfac' : FacB fac X.C.N S₁ ⊤ T :=
    ⟨hfac.ok, hfac.out, hfac.time₁, fun m _ _ => le_top, hfac.space⟩
  have hc := cst_descentTreeC (sz_desc (X := X) (prim := prim)) hX hD (Or.inl rfl) hfac'
    (Tmax X.C.N) hTm hB hq2
  refine hc.sb.mono ?_ fun o ho t ht => treeOKAll_of_root (prim := prim) hX (ho t ht) hnodes hbits
  gcongr
  exact_mod_cast hsp.trans (Nat.le_ceil _)

/-- **Worst-case space of one `DescentTree(q₀)`** (PDF p. 47): "Each `DescentTree` call uses
stack depth `≤ ⌈J/2⌉` with `O(ln N)` bits per frame", plus the space `≤ T` of one `Factor` call
on `[2, ⌊½√N⌋]` at a time: `≤ L_N(1/3, 0.1) + T` (from `descentTreeC_sb_of_descHypAll`). -/
theorem descentTreeC_sb (prim : Primitives)
    [StatedStepCosts prim.C] : ∃ N₁ : ℕ, ∀ X : DescCtx, X.C.P.Spec →
    N₁ ≤ X.C.N → X.DescHyp → ∀ (fac : ℕ → Comp (List (ℕ × ℕ))) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞),
    FacB fac X.C.N S₁ S₂ T → ∀ q₀ : ℕ, q₀.Prime → X.C.P.Q0 / 2 < q₀ → q₀ ≤ X.C.P.Q0 →
    (X.descentTreeC prim fac q₀).SB ((⌈L13 X.C.N 0.1⌉₊ : ℕ∞) + T)
      (fun o => ∀ t, o = .ok t → X.TreeOKAll t) := by
  obtain ⟨N₀, hN₀⟩ := num_eventually
  obtain ⟨N₁, hN₁⟩ := descentTreeC_sb_of_descHypAll prim
  exact ⟨max N₀ N₁, fun X hP hN hD => hN₁ X hP (le_of_max_le_right hN)
    (hD.all (hN₀ X hP (le_of_max_le_left hN)).1.G_le)⟩

end DescCtx

end IntegerFactorization
