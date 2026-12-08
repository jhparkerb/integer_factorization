module

public import IntegerFactorization.Sec4.Lemma441.Basic

@[expose] public section

/-!
# Lemma 4.4(1), part 2: evaluation data of a node, box average, shift vectors.
-/

namespace IntegerFactorization

open Real

/-! ### Evaluation data of a node (the input of Lemma 4.2(3) at a node)

The ancestors `a*_t` (`t < r`), followed by `e ≤ 2` extra points of `Λ_{q,r_q} ∩ B_q`
(`a₁, a₂`), form the evaluation points of an `EvalData`; the special prime `(q, r_q)` is the
optional condition on the `S` side. The facts below are the copy of the relevant part of
`NodeHyp.ancestorHyp` (which lives downstream, in `Sec6/TreeCancel.lean`); the auxiliary facts
and definitions carry the prefix `ev_` / `evAnc` to avoid clashes (the node-level results
`exists_evalData_of_nodeSetting`, `Z0_sl_pos_and_tails_le`, `abs_E0_lap_sub_P0_le`,
`abs_E2_lap_sub_P0_le` and the `sl_true`/`sl_false` helpers do not). -/

namespace PolyCtx

variable (C : PolyCtx)

theorem sl_true (D : NodeData) : C.sl D true = C.sliceS D := rfl

theorem sl_false (D : NodeData) : C.sl D false = C.sliceO D := rfl

theorem ev_jj_chain {D : NodeData} (hD : C.NodeHyp D) :
    ∀ t₁ t₂ : Fin D.r, t₁ < t₂ → D.jj t₁ + 2 ≤ D.jj t₂ := by
  have hstep := hD.2.2.2.2.2.2.2.2.1
  have key : ∀ k : ℕ, ∀ t₁ t₂ : Fin D.r, (t₂ : ℕ) = t₁ + k + 1 → D.jj t₁ + 2 ≤ D.jj t₂ := by
    intro k
    induction k with
    | zero => intro t₁ t₂ h; exact hstep t₁ t₂ (by omega)
    | succ k ih =>
      intro t₁ t₂ h
      have hlt : (t₁ : ℕ) + k + 1 < D.r := by have := t₂.2; omega
      have h1 := ih t₁ ⟨t₁ + k + 1, hlt⟩ rfl
      have h2 := hstep ⟨t₁ + k + 1, hlt⟩ t₂ (by simp; omega)
      omega
  intro t₁ t₂ h
  exact key (t₂ - t₁ - 1) t₁ t₂ (by have : (t₁ : ℕ) < t₂ := h; omega)

theorem ev_jj_lt_j {D : NodeData} (hD : C.NodeHyp D) : ∀ t : Fin D.r, D.jj t + 2 ≤ D.j := by
  have hlast := hD.2.2.2.2.2.2.2.2.2.1
  intro t
  have hr : 0 < D.r := by have := t.2; omega
  set l : Fin D.r := ⟨D.r - 1, by omega⟩
  have hl := hlast l (by simp [l]; omega)
  rcases eq_or_lt_of_le (show (t : ℕ) ≤ l by simp [l]; omega) with h | h
  · rw [show t = l from Fin.ext h]; exact hl
  · have := C.ev_jj_chain hD t l h; omega

/-- Integer form of membership in `B_q`. -/
theorem ev_box_ints {q : ℕ} {w : ℤ × ℤ} (hB : w ∈ C.P.Bq q) :
    3 * (C.P.Efun q : ℤ) ≤ 4 * w.1 ∧ w.1 ≤ C.P.Efun q ∧ (C.P.Efun q : ℤ) ≤ 8 * w.2 ∧
      4 * w.2 ≤ C.P.Efun q := by
  have hB' := hB
  simp only [Params.Bq, Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hB'
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hB'
  have q1 : 3 * (C.P.Efun q : ℚ) ≤ 4 * (w.1 : ℚ) := by linarith
  have q3 : (C.P.Efun q : ℚ) ≤ 8 * (w.2 : ℚ) := by linarith
  have q4 : 4 * (w.2 : ℚ) ≤ (C.P.Efun q : ℚ) := by linarith
  exact ⟨by exact_mod_cast q1, h2, by exact_mod_cast q3, by exact_mod_cast q4⟩

/-- `E_q ≥ 1` for `q ∈ (B, Q₀]`. -/
theorem ev_Efun_pos {q : ℕ} (hP : C.P.Spec) (hL : LargeN C.P.N) (hBq : C.P.B < q)
    (hqQ : q ≤ C.P.Q0) : 1 ≤ C.P.Efun q := by
  obtain ⟨h1, -⟩ := Params.E_two_sided hP hL hBq hqQ
  have hK := Params.K_ge hP hL
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hs : 1 ≤ sqrt (q : ℝ) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]; exact sqrt_le_sqrt hq1
  have : (1 : ℝ) ≤ C.P.Efun q := by nlinarith
  exact_mod_cast this

/-- The ladder facts along the ancestors of a node. -/
theorem ev_anc_facts {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N) (hD : C.NodeHyp D) :
    (∀ t, 8 * C.P.Efun D.q < C.P.Efun (D.p t)) ∧
    (∀ t t' : Fin D.r, t < t' → 8 * C.P.Efun (D.p t') < C.P.Efun (D.p t)) ∧
    (∀ t, 3 * (C.P.Efun (D.p t) : ℤ) ≤ 4 * (D.astar t).1 ∧ (D.astar t).1 ≤ C.P.Efun (D.p t) ∧
      (C.P.Efun (D.p t) : ℤ) ≤ 8 * (D.astar t).2 ∧ 4 * (D.astar t).2 ≤ C.P.Efun (D.p t)) := by
  have hch := C.ev_jj_chain hD
  have hjj := C.ev_jj_lt_j hD
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, -, -, -⟩ := hD
  refine ⟨fun t => Params.chain_step hP hL (hall t).1 hj (hjj t) (hall t).2.1 hqb,
    fun t t' h => Params.chain_step hP hL (hall t).1 (hall t').1 (hch t t' h) (hall t).2.1
      (hall t').2.1, fun t => C.ev_box_ints (hall t).2.2.1⟩

/-- `∏_t (2 a*_t) · ∏ (2 e_i) ≤ L_N(2/3, 0.75)` for the evaluation points of a node (Lemma 2.8(3):
`∑_t ln(2E_{p_t}) ≤ ⅞ ln Q₀ + 0.01Λ_{2/3}` and `ln(2E_q) ≤ ½ℓ̂_Q + 2Λ_{1/3} + 5`). -/
theorem ev_prod_bound {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hch : C.P.DescentChain) (hD : C.NodeHyp D)
    {e : ℕ} (he : e ≤ 2) (ext : Fin e → ℤ × ℤ)
    (hext : ∀ i, 1 ≤ (ext i).1 ∧ (ext i).1 ≤ C.P.Efun D.q) :
    (((∏ s : Fin (D.r + e), 2 * (Fin.append D.astar ext s).1 : ℤ)) : ℝ) ≤ L23 C.P.N 0.75 := by
  classical
  have hD' := hD
  obtain ⟨hj, hqp, hqb, -, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hD
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hEq8, hEt8, hbox⟩ := C.ev_anc_facts hP hL hD'
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  have hEpos : ∀ i : Fin D.r, (0 : ℝ) < C.P.Efun (D.p i) := fun i => by
    have := hEq8 i
    exact_mod_cast (by omega : 0 < C.P.Efun (D.p i))
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  push_cast
  -- the chain
  set p' : ℕ → ℕ := fun t => if h : t < D.r then D.p ⟨t, h⟩ else 0 with hp'
  set j' : ℕ → ℕ := fun t => if h : t < D.r then D.jj ⟨t, h⟩ else 0 with hj'
  have hb : ∀ t < D.r, j' t < C.P.J ∧ C.P.InBucket (j' t) (p' t) := by
    intro t ht
    simp only [hp', hj', dite_eq_left ht]
    exact ⟨(hall ⟨t, ht⟩).1, (hall ⟨t, ht⟩).2.1⟩
  have hs : ∀ t, t + 1 < D.r → j' t + 2 ≤ j' (t + 1) := by
    intro t ht
    have ht0 : t < D.r := by omega
    simp only [hj', dite_eq_left ht, dite_eq_left ht0]
    exact hstep ⟨t, ht0⟩ ⟨t + 1, ht⟩ rfl
  obtain ⟨-, -, -, hsum, hsum2⟩ := hch D.r p' j' hb hs  -- Lemma 2.8(3), chain clause
  have hA : (∏ i : Fin D.r, (2 * (((D.astar i).1 : ℤ) : ℝ))) ≤
      ∏ i : Fin D.r, (2 * (C.P.Efun (D.p i) : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
    · obtain ⟨b1, -, -, -⟩ := hbox i
      have : (0 : ℤ) ≤ (D.astar i).1 := by omega
      have : (0 : ℝ) ≤ (((D.astar i).1 : ℤ) : ℝ) := by exact_mod_cast this
      linarith
    · have h := (hbox i).2.1
      have : (((D.astar i).1 : ℤ) : ℝ) ≤ C.P.Efun (D.p i) := by exact_mod_cast h
      linarith
  have hB : (∏ i : Fin D.r, (2 * (C.P.Efun (D.p i) : ℝ))) =
      exp (∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ))) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [exp_log (by have := hEpos i; linarith)]
  have hS : ∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ)) =
      ∑ t ∈ Finset.range D.r, log (2 * (C.P.Efun (p' t) : ℝ)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun t => log (2 * (C.P.Efun (p' t) : ℝ))) D.r]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [hp']
  -- the extra points
  have hE1r : (1 : ℝ) ≤ 2 * (C.P.Efun D.q : ℝ) := by
    have : (1 : ℝ) ≤ C.P.Efun D.q := by exact_mod_cast hE1
    linarith
  have hq2 : (∏ i : Fin e, (2 * (((ext i).1 : ℤ) : ℝ))) ≤ (2 * (C.P.Efun D.q : ℝ)) ^ 2 := by
    calc (∏ i : Fin e, (2 * (((ext i).1 : ℤ) : ℝ))) ≤ ∏ _i : Fin e, (2 * (C.P.Efun D.q : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
          · have : (0 : ℝ) ≤ (((ext i).1 : ℤ) : ℝ) := by
              exact_mod_cast (by have := (hext i).1; omega : (0 : ℤ) ≤ (ext i).1)
            linarith
          · have : (((ext i).1 : ℤ) : ℝ) ≤ C.P.Efun D.q := by exact_mod_cast (hext i).2
            linarith
      _ = (2 * (C.P.Efun D.q : ℝ)) ^ e := by simp
      _ ≤ (2 * (C.P.Efun D.q : ℝ)) ^ 2 := pow_le_pow_right₀ hE1r he
  have hct := Params.chain_term hP hL (t := 0) (j := D.j) (p := D.q) hj (by omega) hqb
  simp only [pow_zero, mul_one] at hct
  have hlogq : log ((2 * (C.P.Efun D.q : ℝ)) ^ 2) = 2 * log (2 * (C.P.Efun D.q : ℝ)) := by
    rw [log_pow]; push_cast; ring
  have hEq2 : (2 * (C.P.Efun D.q : ℝ)) ^ 2 = exp (2 * log (2 * (C.P.Efun D.q : ℝ))) := by
    rw [← hlogq, exp_log (by positivity)]
  -- numerics
  obtain ⟨-, hQ1, hQ2⟩ := Params.Q0_facts hP hL
  obtain ⟨hQn1, hQn2⟩ := abs_le.1 (Params.ℓQ_near hP hL)
  obtain ⟨-, e2⟩ := hL.scales
  have hU := hL.U
  have hlam := hL.lam
  have hΛ : 10 ^ 6 * Lambda13 (C.P.N : ℝ) ≤ Lambda23 (C.P.N : ℝ) := by
    rw [e2]; nlinarith
  have htot : ∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ)) +
      2 * log (2 * (C.P.Efun D.q : ℝ)) ≤ 0.75 * Lambda23 (C.P.N : ℝ) := by
    rw [hS]
    linarith
  calc (∏ i : Fin D.r, (2 * (((D.astar i).1 : ℤ) : ℝ))) * ∏ i : Fin e, (2 * (((ext i).1 : ℤ) : ℝ))
      ≤ (∏ i : Fin D.r, (2 * (C.P.Efun (D.p i) : ℝ))) * (2 * (C.P.Efun D.q : ℝ)) ^ 2 := by
        refine mul_le_mul hA hq2 ?_ ?_
        · exact Finset.prod_nonneg fun i _ => by
            have : (0 : ℤ) ≤ ((ext i).1) := by have := (hext i).1; omega
            have : (0 : ℝ) ≤ (((ext i).1 : ℤ) : ℝ) := by exact_mod_cast this
            linarith
        · exact Finset.prod_nonneg fun i _ => by have := hEpos i; linarith
    _ = exp (∑ i : Fin D.r, log (2 * (C.P.Efun (D.p i) : ℝ)) +
          2 * log (2 * (C.P.Efun D.q : ℝ))) := by
        rw [hB, hEq2, exp_add]
    _ ≤ L23 C.P.N 0.75 := by
        unfold L23; exact exp_le_exp.2 htot

/-- The evaluation data of a node: the ancestors, followed by `e` extra points. -/
def evAnc (D : NodeData) (s : Bool) {e : ℕ} (ext : Fin e → ℤ × ℤ) : EvalData C where
  R := D.r + e
  v := Fin.append D.astar ext
  opt := if s then some (D.q, D.rq) else none

theorem evAnc_E_ext (D : NodeData) (s : Bool) {e : ℕ} (ext : Fin e → ℤ × ℤ) (c : C.Vec)
    (i : Fin e) : (C.evAnc D s ext).E c (Fin.natAdd D.r i) = C.f c (ext i).1 (ext i).2 := by
  simp [EvalData.E, evAnc, Fin.append_right]

theorem evAnc_E_anc (D : NodeData) (s : Bool) {e : ℕ} (ext : Fin e → ℤ × ℤ) (c : C.Vec)
    (i : Fin D.r) :
    (C.evAnc D s ext).E c (Fin.castAdd e i) = C.f c (D.astar i).1 (D.astar i).2 := by
  simp [EvalData.E, evAnc, Fin.append_left]

/-- **The evaluation data of a node satisfies `V.Hyp` and cuts out the slice `U_s`.** -/
theorem ev_data {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hch : C.P.DescentChain) (hNH : C.NodeHyp D)
    (s : Bool) {e : ℕ} (he : e ≤ 2) (ext : Fin e → ℤ × ℤ)
    (hext : ∀ i, ext i ∈ C.P.latBoxPrim D.q D.rq ∧
      Int.gcd ((ext i).1 * C.g₁ - (ext i).2 * C.g₀) C.N = 1)
    (hinj : Function.Injective ext) :
    ∃ w : Fin (C.evAnc D s ext).R → ℤ, (C.evAnc D s ext).Hyp ∧
      (C.evAnc D s ext).slice D.r w = C.sl D s := by
  classical
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, hstep, hlast, hnq⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hEq8, hEt8, hbox⟩ := C.ev_anc_facts hP hL hNH'
  have hE1 := C.ev_Efun_pos hP hL hBq hqQ
  have hextB : ∀ i, ext i ∈ C.P.Bq D.q := fun i =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (hext i).1).1).1
  have hextP : ∀ i, Int.gcd (ext i).1 (ext i).2 = 1 := fun i =>
    (Finset.mem_filter.1 (hext i).1).2
  have hextbox := fun i => C.ev_box_ints (hextB i)
  have hv_good : ∀ s' : Fin (D.r + e), 1 ≤ (Fin.append D.astar ext s').1 ∧
      1 ≤ (Fin.append D.astar ext s').2 ∧
      Int.gcd (Fin.append D.astar ext s').1 (Fin.append D.astar ext s').2 = 1 ∧
      3 * (Fin.append D.astar ext s').2 ≤ (Fin.append D.astar ext s').1 ∧
      Int.gcd ((Fin.append D.astar ext s').1 * C.g₁ - (Fin.append D.astar ext s').2 * C.g₀)
        C.N = 1 := by
    intro s'
    induction s' using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      obtain ⟨b1, b2, b3, b4⟩ := hbox i
      have h8 := hEq8 i
      exact ⟨by omega, by omega, (hall i).2.2.2.1, by omega, (hall i).2.2.2.2.1⟩
    | right i =>
      simp only [Fin.append_right]
      obtain ⟨b1, b2, b3, b4⟩ := hextbox i
      exact ⟨by omega, by omega, hextP i, by omega, (hext i).2⟩
  have hfirst : ∀ i j : Fin D.r, i < j → (D.astar j).1 < (D.astar i).1 := by
    intro i j hij
    obtain ⟨a1, a2, a3, a4⟩ := hbox i
    obtain ⟨b1, b2, b3, b4⟩ := hbox j
    have := hEt8 i j hij
    omega
  have hgt : ∀ i : Fin D.r, (C.P.Efun D.q : ℤ) < (D.astar i).1 := by
    intro i
    obtain ⟨a1, a2, a3, a4⟩ := hbox i
    have := hEq8 i
    omega
  have hvinj : Function.Injective (Fin.append D.astar ext) := by
    intro s1 s2 h
    induction s1 using Fin.addCases with
    | left i =>
      induction s2 using Fin.addCases with
      | left j =>
        simp only [Fin.append_left] at h
        by_contra hne
        have hij : i ≠ j := fun hh => hne (by rw [hh])
        rcases lt_or_gt_of_ne hij with hl | hl
        · have := hfirst i j hl; rw [h] at this; exact lt_irrefl _ this
        · have := hfirst j i hl; rw [h] at this; exact lt_irrefl _ this
      | right j =>
        simp only [Fin.append_left, Fin.append_right] at h
        have h1 := hgt i
        have h2 := (hextbox j).2.1
        rw [h] at h1
        omega
    | right i =>
      induction s2 using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right] at h
        have h1 := hgt j
        have h2 := (hextbox i).2.1
        rw [← h] at h1
        omega
      | right j =>
        simp only [Fin.append_right] at h
        rw [hinj h]
  have hcross : ∀ s1 s2 : Fin (D.r + e), s1 ≠ s2 →
      (Fin.append D.astar ext s1).1 * (Fin.append D.astar ext s2).2 ≠
        (Fin.append D.astar ext s1).2 * (Fin.append D.astar ext s2).1 := by
    intro s1 s2 hne heq
    apply hne
    apply hvinj
    obtain ⟨a1, b1, g1, -, -⟩ := hv_good s1
    obtain ⟨a2, b2, g2, -, -⟩ := hv_good s2
    exact Params.eq_of_cross_eq_zero (by omega) (by omega) (by omega) (by omega) g1 g2
      (by linarith)
  refine ⟨fun t => if h : (t : ℕ) < D.r then
      (if s then (D.yS ⟨t, h⟩ : ℤ) else (D.yO ⟨t, h⟩ : ℤ)) else 0, ?_, ?_⟩
  · unfold EvalData.Hyp
    dsimp only [evAnc]
    refine ⟨by omega, fun s1 s2 hne => hcross s1 s2 hne, fun s' => ?_, ?_,
      fun s' => (hv_good s').2.2.2.2, ?_⟩
    · obtain ⟨a1, b1, g1, h3, -⟩ := hv_good s'
      exact ⟨g1, h3, by omega⟩
    · have h := C.ev_prod_bound hP hL hch hNH' he ext (fun i => by
        obtain ⟨b1, b2, b3, b4⟩ := hextbox i
        exact ⟨by omega, b2⟩)
      have h0 : 0 ≤ Lambda23 (C.P.N : ℝ) := by
        rw [(hL.scales).2]
        exact mul_nonneg (by linarith [hL.U]) (by linarith [hL.lam])
      refine h.trans ?_
      unfold L23
      exact exp_le_exp.2 (mul_le_mul_of_nonneg_right (by norm_num) h0)
    · intro q rq hopt
      cases s
      · simp at hopt
      · simp only [ite_true, Option.some.injEq, Prod.mk.injEq] at hopt
        obtain ⟨rfl, rfl⟩ := hopt
        have hqN : ¬ D.q ∣ C.N := by
          intro h
          apply hqexc
          unfold Params.Qexc
          rw [Finset.mem_filter, Finset.mem_Ioc]
          exact ⟨⟨hBq, hqQ⟩, hqp, Or.inl h⟩
        have h3 : ¬ D.q ∣ 3 := by
          intro h
          have h1 := Nat.le_of_dvd (by norm_num) h
          have h2 := Params.B_ge hP hL
          have h4 : (4 : ℕ) ≤ 2 ^ 100 := by norm_num
          omega
        refine ⟨hqp, hBq, hqQ, fun hdiv => ?_, hrq⟩
        rcases (Nat.Prime.dvd_mul hqp).1 hdiv with h | h
        · exact h3 h
        · exact hqN h
  · -- the slice
    ext c
    cases s
    · rw [C.sl_false]
      constructor
      · intro hc
        rw [EvalData.slice, Finset.mem_filter] at hc
        obtain ⟨hcB, h1, hopt⟩ := hc
        simp only [PolyCtx.sliceO, Finset.mem_filter]
        refine ⟨hcB, fun t => ?_⟩
        have := h1 (Fin.castAdd e t) (by simp)
        rw [C.evAnc_E_anc] at this
        simpa using this
      · intro hc
        simp only [PolyCtx.sliceO, Finset.mem_filter] at hc
        obtain ⟨hcB, hy⟩ := hc
        rw [EvalData.slice, Finset.mem_filter]
        refine ⟨hcB, fun s' hs' => ?_, by simp [EvalData.OptCond, evAnc]⟩
        have hs'' : s' = Fin.castAdd e ⟨s', hs'⟩ := Fin.ext rfl
        rw [hs'', C.evAnc_E_anc]
        simp [hy, hs']
    · rw [C.sl_true]
      constructor
      · intro hc
        rw [EvalData.slice, Finset.mem_filter] at hc
        obtain ⟨hcB, h1, hopt⟩ := hc
        simp only [PolyCtx.sliceS, Finset.mem_filter]
        refine ⟨hcB, fun t => ?_, ?_⟩
        · have := h1 (Fin.castAdd e t) (by simp)
          rw [C.evAnc_E_anc] at this
          simpa using this
        · simpa [EvalData.OptCond, evAnc] using hopt
      · intro hc
        simp only [PolyCtx.sliceS, Finset.mem_filter] at hc
        obtain ⟨hcB, hy, hq⟩ := hc
        rw [EvalData.slice, Finset.mem_filter]
        refine ⟨hcB, fun s' hs' => ?_, by simpa [EvalData.OptCond, evAnc] using hq⟩
        have hs'' : s' = Fin.castAdd e ⟨s', hs'⟩ := Fin.ext rfl
        rw [hs'', C.evAnc_E_anc]
        simp [hy, hs']

end PolyCtx

/-- **L4.4(1) (depth 2, evaluation data)**: the data `V` of Lemma 4.2(3) for the node: evaluation
points `a*_t` (`t < r`), then `a₁, a₂` (a single point if `a₁ = a₂`), the special prime `(q, r_q)`
on the `S` side (none on the `O` side), the fiber values `y*_{t,s}`, such that `V.slice r w` is the
conditioning set `U_s`, it meets `B̃_core` (`NodeSetting`), and `V.Hyp` holds. The hypotheses
`V.Hyp` are: `R ≤ (J+1)/2 + 3`; pairwise non-proportionality (`R_anc ≠ 0` since `q ∤ R_anc`,
`Δ_t(a) > 0` from `A_alg` (i), `a₁ ≠ a₂` primitive); `gcd = 1`, `3b ≤ a`, `b ≥ 1` (`B_q`);
`∏ 2a ≤ L_N(2/3, 0.80)` (`∏_t(2a*_t)(2E_q)² ≤ L_N(2/3,0.75)`, Lemma 2.8(3)); coprimality to `N`
(`NodeHyp`, `A_alg`); `q` prime in `(B, Q₀]`, `q ∤ 3N`, `r_q < q`. Proved from `PolyCtx.ev_data`. -/
theorem exists_evalData_of_nodeSetting : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, ∀ s : Bool,
      ∃ (V : EvalData C) (r : ℕ) (w : Fin V.R → ℤ) (i j : Fin V.R), V.Hyp ∧ r ≤ V.R ∧
        V.slice r w = C.sl D s ∧ (V.slice r w ∩ C.Bcore).Nonempty ∧
        ∀ c, V.E c i = C.f c w₁.1 w₁.2 ∧ V.E c j = C.f c w₂.1 w₂.2 := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_descentChain]
    with N hL hch28 P hPN hP C hCP D A hS w₁ hw₁ w₂ hw₂ s
  subst hPN; subst hCP
  have hch : C.P.DescentChain := hch28 _ rfl hP
  obtain ⟨hHyp, -, hNH, hneS, hneO, hcl⟩ := hS
  have hmem : ∀ w ∈ A, w ∈ C.P.latBoxPrim D.q D.rq ∧
      Int.gcd (w.1 * C.g₁ - w.2 * C.g₀) C.N = 1 := by
    intro w hw
    have h1 := hcl.1 hw
    unfold Params.A0clean at h1
    have h2 := (Finset.mem_filter.1 h1).1
    unfold Params.Aalg at h2
    have h3 := Finset.mem_filter.1 h2
    exact ⟨h3.1, h3.2.1⟩
  have hne : (C.sl D s ∩ C.Bcore).Nonempty := by
    cases s
    · rw [PolyCtx.sl_false]; exact hneO
    · rw [PolyCtx.sl_true]; exact hneS
  by_cases h12 : w₁ = w₂
  · subst h12
    obtain ⟨w, hV, hsl⟩ := C.ev_data hP hL hch hNH s (e := 1) (by norm_num) (fun _ => w₁)
      (fun _ => hmem w₁ hw₁) (fun a b _ => Subsingleton.elim a b)
    refine ⟨C.evAnc D s (fun _ : Fin 1 => w₁), D.r, w, Fin.natAdd D.r (0 : Fin 1),
      Fin.natAdd D.r (0 : Fin 1), hV, ?_, hsl, ?_, ?_⟩
    · show D.r ≤ D.r + 1
      omega
    · rw [hsl]; exact hne
    · intro c
      exact ⟨C.evAnc_E_ext D s _ c 0, C.evAnc_E_ext D s _ c 0⟩
  · have hext : ∀ i : Fin 2, (![w₁, w₂] i) ∈ C.P.latBoxPrim D.q D.rq ∧
        Int.gcd ((![w₁, w₂] i).1 * C.g₁ - (![w₁, w₂] i).2 * C.g₀) C.N = 1 := by
      intro i
      fin_cases i
      · exact hmem w₁ hw₁
      · exact hmem w₂ hw₂
    have hinj : Function.Injective ![w₁, w₂] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    obtain ⟨w, hV, hsl⟩ := C.ev_data hP hL hch hNH s (e := 2) (by norm_num) ![w₁, w₂] hext hinj
    refine ⟨C.evAnc D s ![w₁, w₂], D.r, w, Fin.natAdd D.r (0 : Fin 2),
      Fin.natAdd D.r (1 : Fin 2), hV, ?_, hsl, ?_, ?_⟩
    · show D.r ≤ D.r + 2
      omega
    · rw [hsl]; exact hne
    · intro c
      exact ⟨C.evAnc_E_ext D s _ c 0, C.evAnc_E_ext D s _ c 1⟩

/-- **Fiber tail at a node** (Lemma 4.2(3)(a) for the evaluation data of the ancestors alone): the
mass of `U_s` outside `B̃_mid`, and with `8‖c̃‖_∞ > 5W`, is at most `L_N(1/3,−5) Z₀(U_s)`; and
`Z₀(U_s) > 0`. -/
theorem Z0_sl_pos_and_tails_le : EvParams fun P => ∀ C : PolyCtx, C.P = P → ∀ D A,
    C.NodeSetting D A → ∀ s : Bool, 0 < C.Z0 (C.sl D s) ∧
      C.Z0 (C.sl D s \ C.Bmid) ≤ L13 P.N (-5) * C.Z0 (C.sl D s) ∧
      C.Z0 ((C.sl D s).filter fun c => 8 * C.linf c > 5 * P.W) ≤
        L13 P.N (-5) * C.Z0 (C.sl D s) := by
  classical
  have hLN : EvParams fun P => LargeN P.N := EvParams.of_eventually (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ((lemma_4_2_3.and hLN).and lemma_2_8_3).mono ?_
  rintro P hP ⟨⟨h423, hL⟩, -, hch⟩ C hCP D A hS s
  subst hCP
  obtain ⟨hHyp, -, hNH, hneS, hneO, hcl⟩ := hS
  have hne : (C.sl D s ∩ C.Bcore).Nonempty := by
    cases s
    · rw [PolyCtx.sl_false]; exact hneO
    · rw [PolyCtx.sl_true]; exact hneS
  have hpos : 0 < C.Z0 (C.sl D s) := by
    obtain ⟨c0, hc0⟩ := hne
    have hc0S := (Finset.mem_inter.1 hc0).1
    have hc0B : c0 ∈ C.Bt := (Finset.mem_filter.1 (Finset.mem_inter.1 hc0).2).1
    have hg : 0 < C.GLap c0 := by
      unfold PolyCtx.GLap
      rw [ite_eq_left hc0B]
      exact exp_pos _
    calc 0 < C.GLap c0 := hg
      _ ≤ C.Z0 (C.sl D s) := by
        unfold PolyCtx.Z0
        exact Finset.single_le_sum (f := C.GLap) (fun c _ => C.GLap_nonneg c) hc0S
  obtain ⟨w, hV, hsl⟩ := C.ev_data hP hL hch hNH s (e := 0) (by norm_num)
    (fun i : Fin 0 => i.elim0) (fun i => i.elim0) (fun a _ _ => a.elim0)
  have hsl' : (C.evAnc D s (fun i : Fin 0 => i.elim0)).slice
      (C.evAnc D s (fun i : Fin 0 => i.elim0)).R w = C.sl D s := hsl
  obtain ⟨h1, h2⟩ := (h423 C rfl hHyp _ hV w).1 (by rw [hsl']; exact hne)
  rw [hsl'] at h1 h2
  exact ⟨hpos, h1, h2⟩

/-- **L4.4(1) (depth 2, one-sided transfer)** (PDF p. 38, Lemma 4.2(3)(c)): for any `[0,1]`-valued
function of `f_{c̃}(a₁), f_{c̃}(a₂)`, `a₁, a₂ ∈ A_clean` (`a₁ = a₂` allowed), on either side,
`|E_{P_Lap(·|U∩L̃_N)} − E_{P₀(·|U)}| ≤ 2εE_{P₀} + 5ε`, `ε = L_N(1/3,−5)`. This is Lemma 4.2(3)(c)
with evaluation points `a*_t`, `a₁`, `a₂` (`r ≤ (J+1)/2` plus two) and the special-prime condition;
its `V.Hyp` needs Lemma 2.8(3) (size of `∏ 2a*_t · (2E_q)²`), non-proportionality and
coprimality. -/
theorem abs_E0_lap_sub_P0_le : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, ∀ g : ℤ → ℤ → ℝ,
      (∀ m n, g m n ∈ Set.Icc (0 : ℝ) 1) →
      |C.E0 (C.US D true) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) -
          C.E0 (C.US D false) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2))| ≤
        2 * L13 P.N (-5) * C.E0 (C.US D false) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) +
          5 * L13 P.N (-5) ∧
      |C.E0 (C.UO D true) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) -
          C.E0 (C.UO D false) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2))| ≤
        2 * L13 P.N (-5) * C.E0 (C.UO D false) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) +
          5 * L13 P.N (-5) := by
  refine (exists_evalData_of_nodeSetting.and lemma_4_2_3).mono ?_
  rintro P hP ⟨hev, h423⟩ C hCP D A hset w₁ hw₁ w₂ hw₂ g hg
  have key : ∀ s : Bool,
      |C.E0 (C.sl D s ∩ C.LNBt) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) -
          C.E0 (C.sl D s) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2))| ≤
        2 * L13 P.N (-5) * C.E0 (C.sl D s) (fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)) +
          5 * L13 P.N (-5) := by
    intro s
    obtain ⟨V, r, w, i, j, hVH, hr, hsl, hne, hE⟩ := hev C hCP D A hset w₁ hw₁ w₂ hw₂ s
    have h := (h423 C hCP hset.1 V hVH w).2.2 r hr hne (fun x => g (x i) (x j))
      (fun x => hg _ _)
    have hφ : (fun x : Fin V.R → ℤ => g (x i) (x j)) ∘ V.E =
        fun c => g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2) := by
      funext c
      show g (V.E c i) (V.E c j) = g (C.f c w₁.1 w₁.2) (C.f c w₂.1 w₂.2)
      rw [(hE c).1, (hE c).2]
    rw [hφ, hsl] at h
    exact h
  exact ⟨by simpa [PolyCtx.US, PolyCtx.sl] using key true,
    by simpa [PolyCtx.UO, PolyCtx.sl] using key false⟩

/-- **L4.4(1) (depth 2, transfer `P₀ → P_Lap`)**: for any `[0,1]`-valued function of
`f_{c̃}(a₁), f_{c̃}(a₂)` on both sides, `|E_{Lap⊗Lap} − E_{P₀⊗P₀}| ≤ 6εE_{P₀⊗P₀} + 15ε`
(`(1 ± 2ε)² ≥ 1 ± 6ε`, `5ε(1+2ε) + 5ε ≤ 15ε`, `ε ≤ 1/2`), from `abs_E0_lap_sub_P0_le` applied to
one side at a time. -/
theorem abs_E2_lap_sub_P0_le : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    ∀ D A, C.NodeSetting D A → ∀ w₁ ∈ A, ∀ w₂ ∈ A, ∀ G : ℤ → ℤ → ℤ → ℤ → ℝ,
      (∀ m₁ m₂ n₁ n₂, G m₁ m₂ n₁ n₂ ∈ Set.Icc (0 : ℝ) 1) →
      |C.E2 (C.US D true) (C.UO D true) (C.evalFn w₁ w₂ G) -
          C.E2 (C.US D false) (C.UO D false) (C.evalFn w₁ w₂ G)| ≤
        6 * L13 P.N (-5) * C.E2 (C.US D false) (C.UO D false) (C.evalFn w₁ w₂ G) +
          15 * L13 P.N (-5) := by
  have H := abs_E0_lap_sub_P0_le.and
    (EvParams.of_eventually (Φ := fun P => L13 P.N (-5) ≤ 1 / 2) (by
      filter_upwards [eventually_const_le_L13 2 (δ := 5) (by norm_num)] with N h P hPN _
      subst hPN
      have h1 : L13 (P.N : ℝ) (-5) * L13 (P.N : ℝ) 5 = 1 := by
        rw [L13_mul]; unfold L13; norm_num
      have hp : 0 < L13 (P.N : ℝ) (-5) := exp_pos _
      nlinarith [mul_le_mul_of_nonneg_left h hp.le]))
  refine H.mono fun P _ ⟨h0, hε⟩ => ?_
  intro C hCP D A hset w₁ hw₁ w₂ hw₂ G hG
  subst hCP
  exact C.E2_transfer_gen (exp_pos _).le hε w₁ w₂ G hG
    (fun g hg => (h0 C rfl D A hset w₁ hw₁ w₂ hw₂ g hg).1)
    (fun g hg => (h0 C rfl D A hset w₁ hw₁ w₂ hw₂ g hg).2)

/-! ### The box average (redesign of the shift bridges)

The paper shifts `f_{c̃}` by `3 P_anc (b₂X − a₂Y) ∑ w_s X^s(−Y)^{n−s}` with `w` uniform in the box
`[−W₀, W₀]^{n+1}` (PDF p. 36). Proposition 2.4 turns the box sum into a mixture of window
sums (`prop_2_4`), and Lemma 4.2(4) (`lemma_4_2_4`, for a finitely supported measure on a subgroup
`L`) turns the box average of `Φ(c̃ + δ(w))` into `E_{P₀(·|U)}[Φ]`. The auxiliary
names of this section
(`boxAvg`, `bx_sum_neg`) carry the prefix `box` / `bx` (they do not clash with the `E0` calculus of
`Sec4/E0Calculus.lean`); the main result is `E0_boxAvg_bounds`. -/

namespace PolyCtx

variable (C : PolyCtx)

/-- The average of `Φ(c̃ + δ(x))` over the box. -/
noncomputable def boxAvg (n W₀ : ℕ) (δ : (Fin (n + 1) → ℤ) → C.Vec) (Φ : C.Vec → ℝ)
    (c : C.Vec) : ℝ :=
  (∑ x ∈ boxZ n W₀, Φ (c + δ x)) / ((2 * (W₀ : ℝ) + 1) ^ (n + 1))

end PolyCtx

open Classical in
/-- **Lemma 4.2(4) for a box average** (`lemma_4_2_4` with `μ` the push-forward of the uniform
measure on the box). -/
theorem E0_boxAvg_bounds : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    ∀ (cstar : C.Vec) (L : AddSubgroup C.Vec) (εtail : ℝ) (Δ n W₀ : ℕ)
      (δ : (Fin (n + 1) → ℤ) → C.Vec),
      0 ≤ εtail →
      C.Z0 ((C.Bt.filter fun c => c - cstar ∈ L).filter fun c => 8 * C.linf c > 5 * P.W) ≤
        εtail * C.Z0 (C.Bt.filter fun c => c - cstar ∈ L) →
      (∀ x ∈ boxZ n W₀, δ x ∈ L ∧ C.linf (δ x) ≤ Δ) → 1 ≤ Δ → 8 * Δ ≤ P.W →
      ((P.d : ℝ) + 1) * P.Λ0 * Δ / P.W ≤ 1 / 2 →
      ∀ Φ : C.Vec → ℝ, (∀ x, Φ x ∈ Set.Icc (0 : ℝ) 1) →
        exp (-(((P.d : ℝ) + 1) * P.Λ0 * Δ / P.W)) *
            C.E0 (C.Bt.filter fun c => c - cstar ∈ L) Φ - εtail ≤
          C.E0 (C.Bt.filter fun c => c - cstar ∈ L) (C.boxAvg n W₀ δ Φ) ∧
        C.E0 (C.Bt.filter fun c => c - cstar ∈ L) (C.boxAvg n W₀ δ Φ) ≤
          exp (((P.d : ℝ) + 1) * P.Λ0 * Δ / P.W) *
            C.E0 (C.Bt.filter fun c => c - cstar ∈ L) Φ + εtail := by
  classical
  refine lemma_4_2_4.mono fun P _ h4 => ?_
  intro C hCP hHyp cstar L εtail Δ n W₀ δ hε0 htail hsupp hΔ1 hΔW hlip Φ hΦ
  subst hCP
  set U := C.Bt.filter fun c => c - cstar ∈ L with hUdef
  have hcard : ((boxZ n W₀).card : ℝ) = (2 * (W₀ : ℝ) + 1) ^ (n + 1) :=
    card_boxZ_real n W₀
  have hcpos : (0 : ℝ) < ((boxZ n W₀).card : ℝ) := by
    rw [hcard]; positivity
  set μ : C.Vec →₀ ℝ :=
    ∑ x ∈ boxZ n W₀, Finsupp.single (δ x) (1 / ((boxZ n W₀).card : ℝ))
    with hμ
  have hsumf : ∀ f : C.Vec → ℝ → ℝ, (∀ a, f a 0 = 0) →
      (∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂) →
      μ.sum f = ∑ x ∈ boxZ n W₀, f (δ x) (1 / ((boxZ n W₀).card : ℝ)) := by
    intro f h0 hadd
    rw [hμ, ← Finsupp.sum_finsetSum_index h0 hadd]
    exact Finset.sum_congr rfl fun x _ => Finsupp.sum_single_index (h0 _)
  have hmass : μ.sum (fun _ m => m) = 1 := by
    rw [hsumf _ (fun _ => rfl) (fun _ _ _ => rfl), Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel hcpos.ne'
  have hnn : ∀ δ', 0 ≤ μ δ' := by
    intro δ'
    rw [hμ, Finsupp.finsetSum_apply]
    exact Finset.sum_nonneg fun x _ => by
      rw [Finsupp.single_apply]; split_ifs <;> positivity
  have hsuppμ : ∀ δ' ∈ μ.support, δ' ∈ L ∧ C.linf δ' ≤ Δ := by
    intro δ' hδ'
    have := Finsupp.support_finsetSum hδ'
    rw [Finset.mem_biUnion] at this
    obtain ⟨x, hx, hδx⟩ := this
    have := Finsupp.support_single_subset hδx
    rw [Finset.mem_singleton] at this
    subst this
    exact hsupp x hx
  have key := h4 C rfl hHyp cstar L εtail Δ μ
  dsimp only at key
  obtain ⟨hlow, hup⟩ := key hε0 htail hsuppμ hnn hmass hΔ1 hΔW hlip Φ hΦ
  have hboxc : ∀ c, C.boxAvg n W₀ δ Φ c =
      1 / ((boxZ n W₀).card : ℝ) * ∑ x ∈ boxZ n W₀, Φ (c + δ x) := by
    intro c
    unfold PolyCtx.boxAvg
    rw [hcard, one_div, inv_mul_eq_div]
  have hEA : μ.sum (fun δ' m => m * C.E0 U (fun c => Φ (c + δ'))) =
      C.E0 U (C.boxAvg n W₀ δ Φ) := by
    rw [hsumf _ (fun _ => by simp) (fun _ _ _ => by ring)]
    rw [← Finset.mul_sum, ← C.E0_sum (boxZ n W₀) U (fun x c => Φ (c + δ x)),
      ← C.E0_const_mul]
    congr 1
    funext c
    exact (hboxc c).symm
  rw [hEA] at hlow hup
  exact ⟨hlow, hup⟩

/-- Reindexing a symmetric window by `z ↦ −z`. -/
theorem bx_sum_neg (R : ℕ) (g : ℤ → ℝ) :
    ∑ z ∈ Finset.Icc (-(R : ℤ)) R, g (-z) = ∑ z ∈ Finset.Icc (-(R : ℤ)) R, g z := by
  refine Finset.sum_nbij' (fun z => -z) (fun z => -z) ?_ ?_ ?_ ?_ ?_
  · intro z hz; simp only [Finset.mem_Icc] at hz ⊢; omega
  · intro z hz; simp only [Finset.mem_Icc] at hz ⊢; omega
  · intro z _; simp
  · intro z _; simp
  · intro z _; rfl

/-! ### The shift vectors `δ(x) = 3 P_anc(X,Y)(b₂X − a₂Y) ∑_s x_s X^s(−Y)^{n−s}` (as coefficient
vectors) -/

namespace NodeData

/-- `G(X) = ∏_{t<r}(b*_t X − a*_t) · (b₂ X − a₂)`, the dehomogenization of
`P_anc(X,Y)(b₂X − a₂Y)`. -/
noncomputable def Ghat (D : NodeData) (w₂ : ℤ × ℤ) : Polynomial ℤ :=
  (∏ t : Fin D.r, (Polynomial.C (D.astar t).2 * Polynomial.X - Polynomial.C (D.astar t).1)) *
    (Polynomial.C w₂.2 * Polynomial.X - Polynomial.C w₂.1)

/-- `H_x(X) = ∑_k x_k (−1)^{n−k} X^k`, the dehomogenization of `∑ x_k X^k (−Y)^{n−k}`. -/
noncomputable def Hhat (n : ℕ) (x : Fin (n + 1) → ℤ) : Polynomial ℤ :=
  ∑ k : Fin (n + 1), Polynomial.C (x k * (-1) ^ (n - (k : ℕ))) * Polynomial.X ^ (k : ℕ)

/-- `1 + ‖G‖₁` (the sum is over the coefficients up to degree `d`). -/
noncomputable def GL1 (D : NodeData) (w₂ : ℤ × ℤ) (d : ℕ) : ℕ :=
  1 + ∑ k ∈ Finset.range (d + 1), ((D.Ghat w₂).coeff k).natAbs

theorem Ghat_natDegree (D : NodeData) (w₂ : ℤ × ℤ) : (D.Ghat w₂).natDegree ≤ D.r + 1 := by
  unfold NodeData.Ghat
  have hlin : ∀ b a : ℤ, (Polynomial.C b * Polynomial.X - Polynomial.C a).natDegree ≤ 1 := by
    intro b a
    rw [sub_eq_add_neg, ← map_neg]
    exact Polynomial.natDegree_linear_le
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (∏ t : Fin D.r, (Polynomial.C (D.astar t).2 * Polynomial.X -
      Polynomial.C (D.astar t).1)).natDegree ≤ D.r := by
    refine (Polynomial.natDegree_prod_le (s := Finset.univ) (f := fun t : Fin D.r =>
      Polynomial.C (D.astar t).2 * Polynomial.X - Polynomial.C (D.astar t).1)).trans ?_
    have hs : ∑ t : Fin D.r, (Polynomial.C (D.astar t).2 * Polynomial.X -
          Polynomial.C (D.astar t).1).natDegree ≤ ∑ _t : Fin D.r, 1 :=
      Finset.sum_le_sum fun (t : Fin D.r) _ => hlin (D.astar t).2 (D.astar t).1
    exact hs.trans (by simp)
  have h2 := hlin w₂.2 w₂.1
  omega

theorem Hhat_natDegree (n : ℕ) (x : Fin (n + 1) → ℤ) : (Hhat n x).natDegree ≤ n := by
  unfold Hhat
  refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun k _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 k.2)

end NodeData

/-- Evaluating `∑_{i ≤ k} P_i aⁱ b^{k−i}` as `b^k P(a/b)`. -/
theorem bx_hom_eval (P : Polynomial ℤ) {k : ℕ} (hk : P.natDegree ≤ k) (a b : ℤ) (hb : b ≠ 0) :
    (((∑ i ∈ Finset.range (k + 1), P.coeff i * a ^ i * b ^ (k - i) : ℤ)) : ℚ) =
      (b : ℚ) ^ k * Polynomial.eval ((a : ℚ) / b) (P.map (Int.castRingHom ℚ)) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  rw [← Polynomial.eval₂_eq_eval_map,
    Polynomial.eval₂_eq_sum_range' (Int.castRingHom ℚ) (Nat.lt_succ_of_le hk)]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h : (b : ℚ) ^ k = (b : ℚ) ^ (k - i) * (b : ℚ) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi']
  rw [h, div_pow]
  simp only [eq_intCast]
  first | (field_simp; ring) | field_simp

theorem bx_Ghat_eval (D : NodeData) (w₂ : ℤ × ℤ) (a b : ℤ) (hb : b ≠ 0) :
    (b : ℚ) ^ (D.r + 1) * Polynomial.eval ((a : ℚ) / b) ((D.Ghat w₂).map (Int.castRingHom ℚ)) =
      (((∏ t : Fin D.r, ((D.astar t).2 * a - (D.astar t).1 * b)) * (w₂.2 * a - w₂.1 * b) : ℤ) :
        ℚ) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  simp only [NodeData.Ghat, Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_sub,
    Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  simp only [eq_intCast]
  have hprod : (b : ℚ) ^ D.r * ∏ t : Fin D.r, (((D.astar t).2 : ℚ) * ((a : ℚ) / b) -
      ((D.astar t).1 : ℚ)) = ∏ t : Fin D.r,
          ((((D.astar t).2 * a - (D.astar t).1 * b : ℤ)) : ℚ) := by
    calc (b : ℚ) ^ D.r * ∏ t : Fin D.r, (((D.astar t).2 : ℚ) * ((a : ℚ) / b) -
          ((D.astar t).1 : ℚ))
        = (∏ _t : Fin D.r, (b : ℚ)) * ∏ t : Fin D.r, (((D.astar t).2 : ℚ) * ((a : ℚ) / b) -
          ((D.astar t).1 : ℚ)) := by simp
      _ = ∏ t : Fin D.r, ((b : ℚ) * (((D.astar t).2 : ℚ) * ((a : ℚ) / b) -
          ((D.astar t).1 : ℚ))) := (Finset.prod_mul_distrib).symm
      _ = _ := Finset.prod_congr rfl fun t _ => by
        push_cast
        first | (field_simp; ring) | field_simp
  have hQ : (b : ℚ) * ((w₂.2 : ℚ) * ((a : ℚ) / b) - (w₂.1 : ℚ)) =
      (((w₂.2 * a - w₂.1 * b : ℤ)) : ℚ) := by
    push_cast
    first | (field_simp; ring) | field_simp
  calc (b : ℚ) ^ (D.r + 1) * ((∏ t : Fin D.r, (((D.astar t).2 : ℚ) * ((a : ℚ) / b) -
        ((D.astar t).1 : ℚ))) * ((w₂.2 : ℚ) * ((a : ℚ) / b) - (w₂.1 : ℚ)))
      = ((b : ℚ) ^ D.r * ∏ t : Fin D.r, (((D.astar t).2 : ℚ) * ((a : ℚ) / b) -
        ((D.astar t).1 : ℚ))) * ((b : ℚ) * ((w₂.2 : ℚ) * ((a : ℚ) / b) - (w₂.1 : ℚ))) := by ring
    _ = _ := by
      rw [hprod, hQ]
      first | (push_cast; ring) | push_cast

theorem bx_Hhat_eval (n : ℕ) (x : Fin (n + 1) → ℤ) (a b : ℤ) (hb : b ≠ 0) :
    (b : ℚ) ^ n * Polynomial.eval ((a : ℚ) / b) ((NodeData.Hhat n x).map (Int.castRingHom ℚ)) =
      (((∑ k : Fin (n + 1), x k * (a ^ (k : ℕ) * (-b) ^ (n - (k : ℕ))) : ℤ)) : ℚ) := by
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  simp only [NodeData.Hhat, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  simp only [eq_intCast]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) ≤ n := Nat.lt_succ_iff.1 k.2
  have h : (b : ℚ) ^ n = (b : ℚ) ^ (n - (k : ℕ)) * (b : ℚ) ^ (k : ℕ) := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [h, div_pow, neg_pow]
  first | (field_simp; ring) | field_simp

/-- The homogeneous evaluation of the shift: `F_{δ(x)}(a,b) = P_anc(a,b)(b₂a − a₂b) S_n(x)`. -/
theorem bx_GH_hom (D : NodeData) (w₂ : ℤ × ℤ) (d n : ℕ) (hn : d = D.r + 1 + n)
    (x : Fin (n + 1) → ℤ) (a b : ℤ) (hb : b ≠ 0) :
    ∑ i : Fin (d + 1), (D.Ghat w₂ * NodeData.Hhat n x).coeff (i : ℕ) * a ^ (i : ℕ) *
        b ^ (d - (i : ℕ)) =
      (∏ t : Fin D.r, ((D.astar t).2 * a - (D.astar t).1 * b)) * (w₂.2 * a - w₂.1 * b) *
        ∑ k : Fin (n + 1), x k * (a ^ (k : ℕ) * (-b) ^ (n - (k : ℕ))) := by
  have hdeg : (D.Ghat w₂ * NodeData.Hhat n x).natDegree ≤ d := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have h1 := D.Ghat_natDegree w₂
    have h2 := NodeData.Hhat_natDegree n x
    omega
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (D.Ghat w₂ * NodeData.Hhat n x).coeff i * a ^ i * b ^ (d - i)) (d + 1)]
  apply Int.cast_injective (α := ℚ)
  rw [bx_hom_eval _ hdeg a b hb, Polynomial.map_mul, Polynomial.eval_mul]
  have e1 := bx_Ghat_eval D w₂ a b hb
  have e2 := bx_Hhat_eval n x a b hb
  calc (b : ℚ) ^ d * (Polynomial.eval ((a : ℚ) / b) ((D.Ghat w₂).map (Int.castRingHom ℚ)) *
        Polynomial.eval ((a : ℚ) / b) ((NodeData.Hhat n x).map (Int.castRingHom ℚ)))
      = ((b : ℚ) ^ (D.r + 1) *
          Polynomial.eval ((a : ℚ) / b) ((D.Ghat w₂).map (Int.castRingHom ℚ))) *
        ((b : ℚ) ^ n * Polynomial.eval ((a : ℚ) / b)
          ((NodeData.Hhat n x).map (Int.castRingHom ℚ))) := by
        rw [hn]; ring
    _ = _ := by
        rw [e1, e2]
        exact (Int.cast_mul _ _).symm

/-- Coefficients of `G · H_x`. -/
theorem bx_GH_coeff (D : NodeData) (w₂ : ℤ × ℤ) (n : ℕ) (x : Fin (n + 1) → ℤ) (i : ℕ) :
    (D.Ghat w₂ * NodeData.Hhat n x).coeff i =
      ∑ k : Fin (n + 1), if (k : ℕ) ≤ i then
        (D.Ghat w₂).coeff (i - (k : ℕ)) * (x k * (-1) ^ (n - (k : ℕ))) else 0 := by
  unfold NodeData.Hhat
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, Polynomial.coeff_mul_X_pow']
  by_cases h : (k : ℕ) ≤ i
  · simp only [h, ite_true]; exact Polynomial.coeff_mul_C _ _ _
  · simp only [h, ite_false]

theorem bx_GH_abs_le (D : NodeData) (w₂ : ℤ × ℤ) (n W₀ d : ℕ) (x : Fin (n + 1) → ℤ)
    (hx : ∀ k, |x k| ≤ W₀) (i : ℕ) (hi : i ≤ d) :
    |(D.Ghat w₂ * NodeData.Hhat n x).coeff i| ≤ (W₀ : ℤ) * ((D.GL1 w₂ d : ℕ) : ℤ) := by
  rw [bx_GH_coeff]
  set g : ℕ → ℤ := fun j => |(D.Ghat w₂).coeff j| with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => abs_nonneg _
  have hsum : ∑ k : Fin (n + 1), (if (k : ℕ) ≤ i then g (i - (k : ℕ)) else 0) ≤
      ∑ j ∈ Finset.range (d + 1), g j := by
    rw [Fin.sum_univ_eq_sum_range (fun k => if k ≤ i then g (i - k) else 0) (n + 1)]
    calc ∑ k ∈ Finset.range (n + 1), (if k ≤ i then g (i - k) else 0)
        = ∑ k ∈ (Finset.range (n + 1)).filter (· ≤ i), g (i - k) :=
          (Finset.sum_filter _ _).symm
      _ ≤ ∑ k ∈ Finset.range (i + 1), g (i - k) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg0 _
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
          omega
      _ = ∑ j ∈ Finset.range (i + 1), g j := by
          simpa using Finset.sum_range_reflect g (i + 1)
      _ ≤ ∑ j ∈ Finset.range (d + 1), g j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => hg0 _
          intro k hk
          simp only [Finset.mem_range] at hk ⊢
          omega
  have hGL : ∑ j ∈ Finset.range (d + 1), g j ≤ ((D.GL1 w₂ d : ℕ) : ℤ) := by
    unfold NodeData.GL1
    push_cast
    have : ∑ j ∈ Finset.range (d + 1), g j =
        ∑ j ∈ Finset.range (d + 1), (((D.Ghat w₂).coeff j).natAbs : ℤ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hg, Int.abs_eq_natAbs]
    rw [this]
    linarith
  calc |∑ k : Fin (n + 1), if (k : ℕ) ≤ i then
        (D.Ghat w₂).coeff (i - (k : ℕ)) * (x k * (-1) ^ (n - (k : ℕ))) else 0|
      ≤ ∑ k : Fin (n + 1), |if (k : ℕ) ≤ i then
        (D.Ghat w₂).coeff (i - (k : ℕ)) * (x k * (-1) ^ (n - (k : ℕ))) else 0| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin (n + 1), (W₀ : ℤ) * (if (k : ℕ) ≤ i then g (i - (k : ℕ)) else 0) := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases h : (k : ℕ) ≤ i
        · simp only [h, ite_true]
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
          calc |(D.Ghat w₂).coeff (i - (k : ℕ))| * |x k|
              ≤ |(D.Ghat w₂).coeff (i - (k : ℕ))| * W₀ :=
                mul_le_mul_of_nonneg_left (hx k) (abs_nonneg _)
            _ = (W₀ : ℤ) * g (i - (k : ℕ)) := by
                change |(D.Ghat w₂).coeff (i - (k : ℕ))| * (W₀ : ℤ) =
                  (W₀ : ℤ) * |(D.Ghat w₂).coeff (i - (k : ℕ))|
                ring
        · simp [h]
    _ = (W₀ : ℤ) * ∑ k : Fin (n + 1), (if (k : ℕ) ≤ i then g (i - (k : ℕ)) else 0) := by
        rw [Finset.mul_sum]
    _ ≤ (W₀ : ℤ) * ((D.GL1 w₂ d : ℕ) : ℤ) :=
        mul_le_mul_of_nonneg_left (hsum.trans hGL) (by positivity)


end IntegerFactorization
