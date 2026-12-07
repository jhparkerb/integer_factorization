module

public import IntegerFactorization.Sec3.Lemma364.ConditionIIc

@[expose] public section

/-!
# Lemma 3.6(4), part 5: assembly.
-/

namespace IntegerFactorization

open Real

/-! ### Assembly -/

open Classical in
/-- **L3.6(4) pruning to `A⁰_clean`** (PDF pp. 26–27): summing the five deletions,
`|A₀ \ A⁰_clean| ≤ e^{−35(ln ln N)²}|A₀|`. -/
theorem card_A0clean_ge (hC : ClassicalInputs) : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
      L13 P.N 3.99 ≤ (P.latBoxPrim D.q D.rq).card ∧
      (1 - exp (-35 * P.llN ^ 2)) * (P.latBoxPrim D.q D.rq).card ≤ (P.A0clean g₀ g₁ D).card := by
  have H := ((L13_le_card_latBoxPrim.and card_not_CondN_le).and
    (card_not_CondI_le.and card_not_CondIII_le)).and
    ((card_not_CondII_le.and (card_Aalg_sdiff_A0clean_le hC)).and cleanSet_numeric)
  refine H.mono fun P _ ⟨⟨⟨hA0, hN⟩, hi, hiii⟩, ⟨hii, hcl⟩, _, n2, n3, _⟩ => ?_
  intro g₀ g₁ D hD
  set A0 := P.latBoxPrim D.q D.rq with hA0def
  set C := P.A0clean g₀ g₁ D with hC
  have hx := hA0 g₀ g₁ D hD
  refine ⟨hx, ?_⟩
  set FN := A0.filter fun w => ¬ P.CondN g₀ g₁ w
  set FI := A0.filter fun w => ∃ t, ¬ P.CondI D t w
  set FIII := A0.filter fun w => ∃ t, ¬ P.CondIII D t w
  set FII := A0.filter fun w => (∀ t, P.CondIII D t w) ∧ ∃ t, ¬ P.CondII D t w
  have hsub : A0 \ C ⊆ ((FN ∪ FI) ∪ FIII) ∪ (FII ∪ (P.Aalg g₀ g₁ D \ C)) := by
    intro w hw
    obtain ⟨hwA, hwC⟩ := Finset.mem_sdiff.1 hw
    simp only [FN, FI, FIII, FII, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    by_cases hal : w ∈ P.Aalg g₀ g₁ D
    · exact Or.inr (Or.inr ⟨hal, hwC⟩)
    rw [Params.mem_Aalg] at hal
    by_cases hn : P.CondN g₀ g₁ w
    swap; · exact Or.inl (Or.inl (Or.inl ⟨hwA, hn⟩))
    by_cases hI : ∃ t, ¬ P.CondI D t w
    · exact Or.inl (Or.inl (Or.inr ⟨hwA, hI⟩))
    by_cases hIII : ∃ t, ¬ P.CondIII D t w
    · exact Or.inl (Or.inr ⟨hwA, hIII⟩)
    push Not at hI hIII
    refine Or.inr (Or.inl ⟨hwA, hIII, ?_⟩)
    by_contra hII
    push Not at hII
    exact hal ⟨hwA, hn, fun t => ⟨hI t, hII t, hIII t⟩⟩
  have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)) (Finset.card_union_le _ _)))
  have hsd := Finset.card_sdiff_add_card_eq_card (Params.A0clean_subset (P := P) g₀ g₁ D)
  have hcardR : (A0.card : ℝ) - C.card ≤ FN.card + FI.card + FIII.card +
      (FII.card + (P.Aalg g₀ g₁ D \ C).card) := by
    have : (A0 \ C).card + C.card = A0.card := hsd
    have h' : ((A0 \ C).card : ℝ) + C.card = A0.card := by exact_mod_cast this
    have h'' : ((A0 \ C).card : ℝ) ≤ FN.card + FI.card + FIII.card +
        (FII.card + (P.Aalg g₀ g₁ D \ C).card) := by exact_mod_cast hcard
    linarith
  have h1 := hN g₀ g₁ D hD
  have h2 := hi g₀ g₁ D hD
  have h3 := hiii g₀ g₁ D hD
  have h4 := hii g₀ g₁ D hD
  have h5 := hcl g₀ g₁ D hD
  have hx0 : (0 : ℝ) ≤ A0.card := Nat.cast_nonneg _
  have h6 : exp (-36 * P.llN ^ 2) * L13 P.N 3.99 ≤ exp (-36 * P.llN ^ 2) * A0.card :=
    mul_le_mul_of_nonneg_left hx (exp_pos _).le
  have h7 := mul_le_mul_of_nonneg_right n3 hx0
  linarith

/-- Pure real core of the wedge count. -/
theorem wedge_real {T L15 L' A C L399 : ℝ} (hL15 : 0 < L15) (_hT0 : 0 ≤ T)
    (hTL : T * L15 ≤ 110 * A) (hA : L399 ≤ A) (h1 : 8 ≤ L' * L399) (h2 : 3200 ≤ L' * L15)
    (hL' : 0 < L') (hC : A / 2 ≤ C) (hA0 : 0 ≤ A) : 1 + 32 / 9 * T ≤ 1 / 2 * L' * C := by
  have hone : 1 ≤ L' * A / 8 := by
    have := mul_le_mul_of_nonneg_left hA hL'.le
    linarith
  have hTT : 32 / 9 * T ≤ L' * A / 8 := by
    refine le_of_mul_le_mul_right ?_ hL15
    nlinarith [mul_le_mul_of_nonneg_left h2 hA0]
  nlinarith [mul_le_mul_of_nonneg_left hC hL'.le]

theorem Params.stepW_num : EvParams fun P => exp (-35 * P.llN ^ 2) ≤ 1 / 2 ∧
    8 ≤ L13 P.N (-0.14) * L13 P.N 3.99 ∧ 3200 ≤ L13 P.N (-0.14) * L13 P.N (3 / 20) := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 35) (η := 1 / 2) (by norm_num) (by norm_num),
    eventually_const_le_L13 8 (δ := -0.14 + 3.99) (by norm_num),
    eventually_const_le_L13 3200 (δ := -0.14 + 3 / 20) (by norm_num)]
    with N h1 h2 h3 P hPN hP
  subst hPN
  refine ⟨?_, ?_, ?_⟩
  · unfold Params.llN; exact h1
  · rw [L13_mul]; exact h2
  · rw [L13_mul]; exact h3

open Classical in
/-- **L3.6(4) step (wedge)** (PDF p. 27): `|b₂a₁ − a₂b₁| < E_q²/M_pair` confines
`(a₁, b₁) ∈ B_q` to a strip `|a₁ − (a₂/b₂)b₁| < 8E_q/M_pair`, hitting at most
`9E_q²/(qM_pair) ≤ ½L_N(1/3,−0.14)|A⁰_clean|` points. -/
theorem card_A0clean_wedge_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      ((((P.A0clean g₀ g₁ D).erase w₂).filter fun w₁ =>
          ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N).card :
          ℝ) ≤ 1 / 2 * L13 P.N (-0.14) * (P.A0clean g₀ g₁ D).card := by
  have H := (card_A0clean_ge hC).and (Params.latBoxPrim_card_ge_E.and Params.stepW_num)
  refine H.mono fun P hP ⟨hA, hE, hn1, hn2, hn3⟩ => ?_
  intro g₀ g₁ D hD w₂ hw₂
  obtain ⟨hA0, hcl⟩ := hA g₀ g₁ D hD
  obtain ⟨hbase, hqp, hBq, hqQ, hqexc, hrq, hns, hrJ, -, hast, -⟩ := hD
  have hAE := hE D.q D.rq hqp hBq hqQ hrq hns
  have hq : 0 < D.q := hqp.pos
  have hq' : (0 : ℝ) < D.q := by exact_mod_cast hq
  have hCsub : P.A0clean g₀ g₁ D ⊆ P.latBoxPrim D.q D.rq := Params.A0clean_subset g₀ g₁ D
  have hCcard : ((P.latBoxPrim D.q D.rq).card : ℝ) / 2 ≤ (P.A0clean g₀ g₁ D).card := by
    have : 0 ≤ (1 / 2 - exp (-35 * P.llN ^ 2)) * ((P.latBoxPrim D.q D.rq).card : ℝ) :=
      mul_nonneg (by linarith) (Nat.cast_nonneg _)
    linarith
  have hMp : L13 P.N (3 / 20) ≤ (Mpair P.N : ℝ) := Nat.le_ceil _
  have hL15 : 0 < L13 P.N (3 / 20) := exp_pos _
  have hMpos : 0 < (Mpair P.N : ℝ) := lt_of_lt_of_le hL15 hMp
  have hL' : 0 < L13 P.N (-0.14) := exp_pos _
  have hcount := Params.wedge_count (rq := D.rq) hq
    (((P.A0clean g₀ g₁ D).erase w₂).filter fun w₁ =>
      ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N)
    (fun w hw => hCsub (Finset.mem_erase.1 (Finset.mem_filter.1 hw).1).2)
    (hCsub hw₂) ((P.Efun D.q : ℝ) ^ 2 / Mpair P.N) (by positivity) (fun w hw => by
      have h := (Finset.mem_filter.1 hw).2
      rw [Nat.cast_natAbs, Int.cast_abs] at h
      push_cast at h
      exact h)
  refine hcount.trans ?_
  have e : 32 * ((P.Efun D.q : ℝ) ^ 2 / Mpair P.N) / (9 * D.q) =
      32 / 9 * ((P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N)) := by ring
  rw [e]
  have hT0 : 0 ≤ (P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N) := by positivity
  have hEq : (P.Efun D.q : ℝ) ^ 2 / D.q ≤ 110 * ((P.latBoxPrim D.q D.rq).card : ℝ) := by
    rw [div_le_iff₀ hq']
    rw [div_le_iff₀ (mul_pos (by norm_num) hq')] at hAE
    nlinarith
  have hTL : (P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N) * L13 P.N (3 / 20) ≤
      110 * ((P.latBoxPrim D.q D.rq).card : ℝ) := by
    have hMne : (Mpair P.N : ℝ) ≠ 0 := hMpos.ne'
    have hqne : (D.q : ℝ) ≠ 0 := hq'.ne'
    have e2 : (P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N) * Mpair P.N =
        (P.Efun D.q : ℝ) ^ 2 / D.q := by field_simp
    calc (P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N) * L13 P.N (3 / 20)
        ≤ (P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N) * Mpair P.N :=
          mul_le_mul_of_nonneg_left hMp hT0
      _ = (P.Efun D.q : ℝ) ^ 2 / D.q := e2
      _ ≤ _ := hEq
  have hfin := wedge_real hL15 hT0 hTL hA0 hn2 hn3 hL' hCcard (Nat.cast_nonneg _)
  have : 1 + 32 / 9 * ((P.Efun D.q : ℝ) ^ 2 / (D.q * Mpair P.N)) ≤
      1 / 2 * L13 P.N (-0.14) * (P.A0clean g₀ g₁ D).card := hfin
  exact this

open Classical in
/-- **L3.6(4) `f♭ ≤ H₀` is impossible on `A⁰_clean`** (PDF pp. 27–28). -/
theorem H0_lt_fflat_of_dvd_mAP : EvParams fun P => ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D →
    ∀ w₁ ∈ P.A0clean g₀ g₁ D, ∀ w₂ ∈ P.A0clean g₀ g₁ D, w₁ ≠ w₂ →
      ∀ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂ → P.H0 < Params.fflat (D.r + 1) f := by
  have H := (L13_le_fpp.and fpp_le_fflat_mul).and
    cleanSet_numeric
  refine H.mono fun P _ ⟨⟨hlo, hup⟩, n1, _⟩ => ?_
  intro g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd
  by_contra hle
  push Not at hle
  have hr : D.r ≤ (P.J + 1) / 2 := hD.2.2.2.2.2.2.2.1
  have h1 := hup g₀ g₁ D hD w₁ hw₁ w₂ hw₂ hne f hf hdvd
  have h2 := hlo f hf
  have h3 := n1 D.r hr
  have hle' : (Params.fflat (D.r + 1) f : ℝ) ≤ P.H0 := by exact_mod_cast hle
  have h4 : (Params.fflat (D.r + 1) f : ℝ) * (P.K0 : ℝ) ^ D.r * (P.Egcd : ℝ) ^ D.r *
      L13 P.N 4.01 ≤ (P.H0 : ℝ) * (P.K0 : ℝ) ^ D.r * (P.Egcd : ℝ) ^ D.r * L13 P.N 4.01 := by
    have : 0 ≤ L13 P.N 4.01 := (exp_pos _).le
    gcongr
  linarith

open Classical in
/-- **L3.6(4)(a) on `A⁰_clean`**: for `a₂ ∈ A⁰_clean`, at most `L_N(1/3,1.50)` points
`a₁ ∈ A⁰_clean \ {a₂}` have `m_AP(a₁, a₂)` divisible by some `f ∈ S_bad`. -/
theorem card_A0clean_Sbad_dvd_mAP_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ g₀ g₁ D, P.AncestorHyp g₀ g₁ D → ∀ w₂ ∈ P.A0clean g₀ g₁ D,
      ((((P.A0clean g₀ g₁ D).erase w₂).filter fun w₁ =>
          ∃ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂).card : ℝ) ≤ L13 P.N 1.50 := by
  have H := (card_A0clean_flat_large_le hC).and H0_lt_fflat_of_dvd_mAP
  refine H.mono fun P _ ⟨hl, hs⟩ => ?_
  intro g₀ g₁ D hD w₂ hw₂
  refine le_trans ?_ (hl g₀ g₁ D hD w₂ hw₂)
  exact_mod_cast Finset.card_le_card fun w₁ hw => by
    obtain ⟨hw1, f, hf, hd⟩ := Finset.mem_filter.1 hw
    obtain ⟨hne, hw1C⟩ := Finset.mem_erase.1 hw1
    exact Finset.mem_filter.2 ⟨hw1, f, hf, hd, hs g₀ g₁ D hD w₁ hw1C w₂ hw₂ hne f hf hd⟩

-- The final assembly (Markov by double counting, partner count) is one long proof.
open Classical in
/-- **L3.6(4)** composite bad-conductor avoidance on `Λ_{q,r_q} ∩ B_q`. -/
theorem cleanSet_AcleanSet (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (g₀ g₁ : ℕ) (D : AncestorData), P.AncestorHyp g₀ g₁ D →
      P.CleanSet g₀ g₁ D (P.AcleanSet g₀ g₁ D) := by
  have H := ((card_A0clean_ge hC).and (card_Aalg_sdiff_A0clean_le hC)).and
    (((card_A0clean_wedge_le hC).and (card_A0clean_Sbad_dvd_mAP_le hC)).and cleanSet_numeric)
  refine H.mono fun P _ ⟨⟨hA, hcl⟩, ⟨hwed, hpairs⟩, _, _, _, n4, n5, n6, n7⟩ => ?_
  intro g₀ g₁ D hD
  obtain ⟨hx, hc⟩ := hA g₀ g₁ D hD
  have hcl := hcl g₀ g₁ D hD
  set A0 := P.latBoxPrim D.q D.rq with hA0
  set C := P.A0clean g₀ g₁ D with hCdef
  set A := P.AcleanSet g₀ g₁ D with hAdef
  set L := L13 P.N 1.50 with hL
  set L' := L13 P.N (-0.14) with hL'
  set Q : ℤ × ℤ → ℤ × ℤ → Prop := fun w₁ w₂ => ∃ f ∈ P.Sbad, f ∣ Params.mAP D w₁ w₂ with hQ
  have hLpos : 0 < L := exp_pos _
  have hL'pos : 0 < L' := exp_pos _
  have hx0 : (0 : ℝ) ≤ A0.card := Nat.cast_nonneg _
  have he35 : 0 < exp (-35 * P.llN ^ 2) := exp_pos _
  -- `|C| ≥ |A₀|/2 ≥ L_N(1/3,3.99)/2`
  have hcx : (A0.card : ℝ) / 2 ≤ C.card := by
    have : 0 ≤ (1 / 2 - exp (-35 * P.llN ^ 2)) * (A0.card : ℝ) :=
      mul_nonneg (by linarith) hx0
    linarith
  have hcpos : (0 : ℝ) < C.card := by
    have : (0 : ℝ) < L13 P.N 3.99 := exp_pos _
    linarith
  -- Markov by double counting
  set S := C.filter fun w => ¬ 4 * P.badCount g₀ g₁ D w ≤ C.card with hS
  have hdc : ∑ w₁ ∈ C, P.badCount g₀ g₁ D w₁ =
      ∑ w₂ ∈ C, ((C.erase w₂).filter fun w₁ => Q w₁ w₂).card := by
    have e1 : ∀ w₁, P.badCount g₀ g₁ D w₁ =
        ∑ w₂ ∈ C, if w₂ ≠ w₁ ∧ Q w₁ w₂ then 1 else 0 := fun w₁ => by
      unfold Params.badCount; rw [Finset.card_filter]
    have e2 : ∀ w₂, ((C.erase w₂).filter fun w₁ => Q w₁ w₂).card =
        ∑ w₁ ∈ C, if w₁ ≠ w₂ ∧ Q w₁ w₂ then 1 else 0 := fun w₂ => by
      have : (C.erase w₂).filter (fun w₁ => Q w₁ w₂) = C.filter fun w₁ => w₁ ≠ w₂ ∧ Q w₁ w₂ := by
        ext w; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [this, Finset.card_filter]
    simp only [e1, e2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun w₁ _ =>
      if_congr (by rw [ne_comm]) rfl rfl
  have hsumR : ∑ w₁ ∈ C, (P.badCount g₀ g₁ D w₁ : ℝ) ≤ C.card * L := by
    have : (∑ w₁ ∈ C, (P.badCount g₀ g₁ D w₁ : ℝ)) =
        ∑ w₂ ∈ C, (((C.erase w₂).filter fun w₁ => Q w₁ w₂).card : ℝ) := by
      exact_mod_cast hdc
    rw [this]
    calc _ ≤ ∑ _w₂ ∈ C, L := Finset.sum_le_sum fun w₂ hw₂ => hpairs g₀ g₁ D hD w₂ hw₂
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hSle : (S.card : ℝ) ≤ 4 * L := by
    have hm := markov_count C (fun w => ¬ 4 * P.badCount g₀ g₁ D w ≤ C.card)
      (fun w => (P.badCount g₀ g₁ D w : ℝ)) (fun _ _ => Nat.cast_nonneg _) ((C.card : ℝ) / 4)
      (fun w _ hw => by
        have : C.card < 4 * P.badCount g₀ g₁ D w := not_le.1 hw
        have : (C.card : ℝ) < 4 * P.badCount g₀ g₁ D w := by exact_mod_cast this
        linarith)
    have h' := hm.trans hsumR
    have : (C.card : ℝ) * ((S.card : ℝ) - 4 * L) ≤ 0 := by linarith
    nlinarith only [this, hcpos]
  have hsplit := Finset.card_filter_add_card_filter_not (s := C)
    (fun w => 4 * P.badCount g₀ g₁ D w ≤ C.card)
  have hAC : (A.card : ℝ) + S.card = C.card := by exact_mod_cast hsplit
  have hc2a : (C.card : ℝ) ≤ 2 * A.card := by linarith
  refine ⟨Params.AcleanSet_subset g₀ g₁ D, ?_, ?_, ?_, ?_⟩
  · -- `|A_clean| ≥ (1 − e^{−34(ln ln N)²})|A₀|`
    have hee : exp (-35 * P.llN ^ 2) ≤ exp (-34 * P.llN ^ 2) :=
      exp_le_exp.2 (by linarith only [sq_nonneg P.llN])
    have := mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hee)
    nlinarith
  · -- `|A_alg \ A_clean| ≤ 5L_N(1/3,1.50)`
    have hsub : P.Aalg g₀ g₁ D \ A ⊆ (P.Aalg g₀ g₁ D \ C) ∪ S := by
      intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
      by_cases hwC : w ∈ C
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hwC, fun h => hw2 ?_⟩)
        exact Finset.mem_filter.2 ⟨hwC, h⟩
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hw1, hwC⟩)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have : ((P.Aalg g₀ g₁ D \ A).card : ℝ) ≤ (P.Aalg g₀ g₁ D \ C).card + S.card := by
      exact_mod_cast this
    linarith
  · -- AP-admissible partners
    intro w₁ hw₁
    by_contra hno
    push Not at hno
    have hsub : A ⊆ ({w₁} ∪ ((C.erase w₁).filter fun w₂ =>
        ((w₁.2 * w₂.1 - w₂.2 * w₁.1).natAbs : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N)) ∪
        C.filter (fun w₂ => w₂ ≠ w₁ ∧ Q w₁ w₂) := by
      intro w₂ hw₂
      have hw₂C := Params.AcleanSet_subset g₀ g₁ D hw₂
      have hn := hno w₂ hw₂
      unfold Params.APAdmissible at hn
      by_cases he : w₂ = w₁
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton.2 he))
      by_cases hsm : ((w₂.2 * w₁.1 - w₁.2 * w₂.1).natAbs : ℝ) <
          (P.Efun D.q : ℝ) ^ 2 / Mpair P.N
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.2
          ⟨Finset.mem_erase.2 ⟨he, hw₂C⟩, ?_⟩))
        rwa [Params.natAbs_wedge_comm] at hsm
      · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hw₂C, he, ?_⟩)
        by_contra hq
        exact hn ⟨Ne.symm he, not_lt.1 hsm, fun f hf hd => hq ⟨f, hf, hd⟩⟩
    have hcard := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    rw [Finset.card_singleton] at hcard
    have hw := hwed g₀ g₁ D hD w₁ (Params.AcleanSet_subset g₀ g₁ D hw₁)
    have hb : 4 * P.badCount g₀ g₁ D w₁ ≤ C.card := (Finset.mem_filter.1 hw₁).2
    have hb' : 4 * (P.badCount g₀ g₁ D w₁ : ℝ) ≤ C.card := by exact_mod_cast hb
    have hcardR : (A.card : ℝ) ≤ 1 + (((C.erase w₁).filter fun w₂ =>
        ((w₁.2 * w₂.1 - w₂.2 * w₁.1).natAbs : ℝ) < (P.Efun D.q : ℝ) ^ 2 / Mpair P.N).card : ℝ) +
        P.badCount g₀ g₁ D w₁ := by
      unfold Params.badCount; exact_mod_cast hcard
    have hL'c : 1 / 2 * L' * (C.card : ℝ) ≤ 1 / 4 * C.card := by
      have := mul_le_mul_of_nonneg_right n6 hcpos.le; linarith
    have : (0 : ℝ) < L13 P.N 3.99 := exp_pos _
    linarith
  · intro w₂ hw₂
    have hw₂C := Params.AcleanSet_subset g₀ g₁ D hw₂
    have hsubE : A.erase w₂ ⊆ C.erase w₂ :=
      Finset.erase_subset_erase _ (Params.AcleanSet_subset g₀ g₁ D)
    refine ⟨?_, ?_⟩
    · refine le_trans ?_ (hpairs g₀ g₁ D hD w₂ hw₂C)
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsubE)
    · refine le_trans (le_trans ?_ (hwed g₀ g₁ D hD w₂ hw₂C)) ?_
      · exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsubE)
      · have := mul_le_mul_of_nonneg_left hc2a hL'pos.le
        have h' : 1 / 2 * L' * (C.card : ℝ) ≤ L' * A.card := by linarith
        convert h' using 2

/-- **Lemma 3.6(4)** (composite bad-conductor avoidance on `Λ_{q,r_q} ∩ B_q`; PDF pp. 24–25,
`paper.txt:1991-2034`): from some threshold on, for `(g₀, g₁)`, the special prime `q` and the
ancestors satisfying the lemma's hypotheses (`AncestorHyp`), there exists a subset
`A_clean ⊆ A⁰_clean ⊆ A_alg` with the lemma's size bounds, AP-admissible partners and (a), (b)
(`CleanSet`). Proved with the explicit set `AcleanSet` (`cleanSet_AcleanSet`). -/
theorem lemma_3_6_4 (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (g₀ g₁ : ℕ) (D : AncestorData), P.AncestorHyp g₀ g₁ D →
      ∃ Aclean, P.CleanSet g₀ g₁ D Aclean :=
  (cleanSet_AcleanSet hC).mono fun _ _ h g₀ g₁ D hD => ⟨_, h g₀ g₁ D hD⟩

open Classical in
/-- The set `A_clean` of Lemma 3.6(4): a clean set when one exists (`lemma_3_6_4`), else `∅`. -/
noncomputable def Params.acleanOf (P : Params) (g₀ g₁ : ℕ) (D : AncestorData) :
    Finset (ℤ × ℤ) :=
  if h : ∃ A, P.CleanSet g₀ g₁ D A then h.choose else ∅

theorem Params.acleanOf_subset {P : Params} (g₀ g₁ : ℕ) (D : AncestorData) :
    P.acleanOf g₀ g₁ D ⊆ P.A0clean g₀ g₁ D := by
  unfold Params.acleanOf
  split_ifs with h
  · exact h.choose_spec.1
  · exact Finset.empty_subset _

/-- `A_clean` of Lemma 3.6(4) is a clean set under the lemma's hypotheses. -/
theorem cleanSet_acleanOf (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (g₀ g₁ : ℕ) (D : AncestorData), P.AncestorHyp g₀ g₁ D →
      P.CleanSet g₀ g₁ D (P.acleanOf g₀ g₁ D) :=
  (lemma_3_6_4 hC).mono fun P _ h g₀ g₁ D hD => by
    have hex := h g₀ g₁ D hD
    unfold Params.acleanOf
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec

end IntegerFactorization
