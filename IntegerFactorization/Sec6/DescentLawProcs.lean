import IntegerFactorization.Sec6.DescentLawDet2

/-!
# The helper procedures `gcd`, `modInv`, `childPrimes` (program-semantics work, Sec. 6)

Deterministic laws of the procedures of the table, stated for any table `procs` containing them.
-/

namespace IntegerFactorization.Model

open scoped ENNReal
open IntegerFactorization

theorem evalE_neE (f : Frame) (a b : Expr) :
    evalE f (FP.neE a b) ≠ 0 ↔ evalE f a ≠ evalE f b := by
  simp only [FP.neE, FP.notE, evalE]
  by_cases h : evalE f a = evalE f b <;> simp [h]

namespace DetE

variable {procs : List Stmt}

/-- `x := |e|`. -/
theorem assignAbs (x : ℕ) (e : Expr) (f : Frame) :
    ∃ f', DetE procs (FP.assignAbs x e) f f' ∧ f'.getSc x = |evalE f e| ∧
      (∀ y, y ≠ x → f'.getSc y = f.getSc y) ∧ ∀ a, f'.getAr a = f.getAr a := by
  unfold FP.assignAbs
  by_cases hneg : evalE f e < 0
  · have hc : evalE (f.setSc x (evalE f e)) (.lt (.var x) (.const 0)) ≠ 0 := by
      simp [evalE, hneg]
    refine ⟨_, (assign x e f).seq (when_pos hc (assign _ _ _)), ?_, ?_, ?_⟩
    · simp [evalE, abs_of_neg hneg]
    · intro y hy; simp [hy]
    · intro a; simp
  · have hc : evalE (f.setSc x (evalE f e)) (.lt (.var x) (.const 0)) = 0 := by
      simp [evalE, hneg]
    refine ⟨_, (assign x e f).seq (when_neg hc), ?_, ?_, ?_⟩
    · simp [abs_of_nonneg (not_lt.1 hneg)]
    · intro y hy; simp [hy]
    · intro a; simp

end DetE

/-! ### gcd -/

theorem gcdS_det {procs : List Stmt} (a b : ℤ) :
    ∃ f', DetE procs FP.gcdS ⟨[a, b], []⟩ f' ∧ f'.getAr 0 = [((Int.gcd a b : ℕ) : ℤ)] := by
  set f0 : Frame := ⟨[a, b], []⟩ with hf0
  obtain ⟨f1, h1, hv1, ho1, ha1⟩ := DetE.assignAbs (procs := procs) 0 (.var 0) f0
  obtain ⟨f2, h2, hv2, ho2, ha2⟩ := DetE.assignAbs (procs := procs) 1 (.var 1) f1
  have e10 : f1.getSc 0 = |a| := by simpa [evalE, hf0, Frame.getSc] using hv1
  have e11 : f1.getSc 1 = b := by rw [ho1 1 (by decide)]; simp [hf0, Frame.getSc]
  have e20 : f2.getSc 0 = |a| := by rw [ho2 0 (by decide), e10]
  have e21 : f2.getSc 1 = |b| := by simpa [evalE, e11] using hv2
  let J : Frame → Prop := fun f => 0 ≤ f.getSc 0 ∧ 0 ≤ f.getSc 1 ∧
    Int.gcd (f.getSc 0) (f.getSc 1) = Int.gcd a b
  have hJ2 : J f2 := by
    refine ⟨by rw [e20]; exact abs_nonneg _, by rw [e21]; exact abs_nonneg _, ?_⟩
    rw [e20, e21]
    simp [Int.gcd, Int.natAbs_abs]
  have hbody : ∀ f, J f → evalE f (FP.neE (.var 1) (.const 0)) ≠ 0 →
      ∃ f₁, DetE procs (FP.seqs [.assign 2 (.mod (.var 0) (.var 1)), .assign 0 (.var 1),
        .assign 1 (.var 2)]) f f₁ ∧ J f₁ ∧ (f₁.getSc 1).toNat < (f.getSc 1).toNat := by
    rintro f ⟨h0, h1, hg⟩ hc
    rw [evalE_neE] at hc
    simp only [evalE] at hc
    have hpos : 0 < f.getSc 1 := lt_of_le_of_ne h1 (Ne.symm hc)
    refine ⟨_, DetE.assigns [(2, .mod (.var 0) (.var 1)), (0, .var 1), (1, .var 2)] f
      (by simp), ?_⟩
    simp only [List.foldl_cons, List.foldl_nil, DetE.stepA, evalE, Frame.getSc_setSc]
    simp only [J, Frame.getSc_setSc]
    have hm0 := Int.emod_nonneg (f.getSc 0) hc
    have hm1 := Int.emod_lt_of_pos (f.getSc 0) hpos
    refine ⟨⟨by simpa using h1, by simpa using hm0, ?_⟩, by simp; omega⟩
    have hh : Int.gcd (f.getSc 1) (f.getSc 0 % f.getSc 1) = Int.gcd a b := by
      rw [Int.gcd_comm, Int.gcd_emod]; exact hg
    simpa using hh
  obtain ⟨f3, h3, hJ3, hc3⟩ := DetE.while_ (procs := procs) (c := FP.neE (.var 1) (.const 0))
    (body := FP.seqs [.assign 2 (.mod (.var 0) (.var 1)), .assign 0 (.var 1),
        .assign 1 (.var 2)]) (J := J) (fun f => (f.getSc 1).toNat) hbody f2 hJ2
  rw [FP.neE, FP.notE] at hc3
  have hz : f3.getSc 1 = 0 := by
    by_contra hne
    simp [evalE, hne] at hc3
  obtain ⟨f4, h4, ho4⟩ := DetE.setOut (procs := procs) [FP.V 0] (by
    intro e he f l
    simp at he; subst he; simp [evalE]) f3
  refine ⟨f4, ?_, ?_⟩
  · exact DetE.seqs_cons (by simp) h1 (DetE.seqs_cons (by simp) h2
      (DetE.seqs_cons (by simp) h3 h4))
  · rw [ho4]
    obtain ⟨hJa, hJb, hJg⟩ := hJ3
    rw [hz] at hJg
    simp [evalE]
    have : (f3.getSc 0).natAbs = Int.gcd a b := by simpa [Int.gcd] using hJg
    omega

/-! ### modInv -/

theorem modInvS_det {procs : List Stmt} (a m : ℤ) (hm : 1 ≤ m) (hg : Int.gcd a m = 1) :
    ∃ f', DetE procs FP.modInvS ⟨[a, m], []⟩ f' ∧
      f'.getAr 0 = [((((a : ZMod m.toNat)⁻¹).val : ℕ) : ℤ)] := by
  set f0 : Frame := ⟨[a, m], []⟩ with hf0
  let J : Frame → Prop := fun f => f.getSc 1 = m ∧ f.getSc 0 = a ∧ 0 ≤ f.getSc 2 ∧
    0 ≤ f.getSc 3 ∧ Int.gcd (f.getSc 2) (f.getSc 3) = 1 ∧
    f.getSc 2 ≡ f.getSc 4 * a [ZMOD m] ∧ f.getSc 3 ≡ f.getSc 5 * a [ZMOD m]
  let pre : List (ℕ × Expr) := [(2, .mod (.var 0) (.var 1)), (3, .var 1), (4, .const 1),
    (5, .const 0)]
  have hrun := DetE.detRun_assigns (procs := procs) pre f0
  set f1 := pre.foldl DetE.stepA f0 with hf1
  have hm0 : m ≠ 0 := by omega
  have hf00 : f0.getSc 0 = a := rfl
  have hf01 : f0.getSc 1 = m := rfl
  have hJ1 : J f1 := by
    have g0 : f1.getSc 0 = a := by simp [hf1, pre, DetE.stepA, evalE, hf00]
    have g1 : f1.getSc 1 = m := by simp [hf1, pre, DetE.stepA, evalE, hf01]
    have g2 : f1.getSc 2 = a % m := by simp [hf1, pre, DetE.stepA, evalE, hf00, hf01]
    have g3 : f1.getSc 3 = m := by simp [hf1, pre, DetE.stepA, evalE, hf01]
    have g4 : f1.getSc 4 = 1 := by simp [hf1, pre, DetE.stepA, evalE]
    have g5 : f1.getSc 5 = 0 := by simp [hf1, pre, DetE.stepA, evalE]
    refine ⟨g1, g0, ?_, ?_, ?_, ?_, ?_⟩
    · rw [g2]; exact Int.emod_nonneg a hm0
    · rw [g3]; omega
    · rw [g2, g3, Int.gcd_emod]; exact hg
    · rw [g2, g4]; simpa using Int.mod_modEq a m
    · rw [g3, g5]; simpa using (Int.modEq_zero_iff_dvd.2 (dvd_refl m))
  let body : Stmt := FP.seqs [.assign 6 (.div (.var 2) (.var 3)),
      .assign 7 (.sub (.var 2) (.mul (.var 6) (.var 3))), .assign 2 (.var 3), .assign 3 (.var 7),
      .assign 7 (.sub (.var 4) (.mul (.var 6) (.var 5))), .assign 4 (.var 5), .assign 5 (.var 7)]
  have hbody : ∀ f, J f → evalE f (FP.neE (.var 3) (.const 0)) ≠ 0 →
      ∃ f₁, DetE procs body f f₁ ∧ J f₁ ∧ (f₁.getSc 3).toNat < (f.getSc 3).toNat := by
    rintro f ⟨e1, e0, h2, h3, hgc, c2, c3⟩ hc
    rw [evalE_neE] at hc
    simp only [evalE] at hc
    have hpos : 0 < f.getSc 3 := lt_of_le_of_ne h3 (Ne.symm hc)
    refine ⟨_, DetE.assigns [(6, .div (.var 2) (.var 3)),
      (7, .sub (.var 2) (.mul (.var 6) (.var 3))), (2, .var 3), (3, .var 7),
      (7, .sub (.var 4) (.mul (.var 6) (.var 5))), (4, .var 5), (5, .var 7)] f (by simp), ?_⟩
    set f₁ := [(6, .div (.var 2) (.var 3)),
      (7, .sub (.var 2) (.mul (.var 6) (.var 3))), (2, .var 3), (3, .var 7),
      (7, .sub (.var 4) (.mul (.var 6) (.var 5))), (4, .var 5), (5, .var 7)].foldl DetE.stepA f
      with hf₁
    have hr : f.getSc 2 - f.getSc 2 / f.getSc 3 * f.getSc 3 = f.getSc 2 % f.getSc 3 := by
      rw [Int.emod_def]; ring
    have g0 : f₁.getSc 0 = f.getSc 0 := by simp [hf₁, DetE.stepA, evalE]
    have g1 : f₁.getSc 1 = f.getSc 1 := by simp [hf₁, DetE.stepA, evalE]
    have g2 : f₁.getSc 2 = f.getSc 3 := by simp [hf₁, DetE.stepA, evalE]
    have g3 : f₁.getSc 3 = f.getSc 2 % f.getSc 3 := by simp [hf₁, DetE.stepA, evalE, hr]
    have g4 : f₁.getSc 4 = f.getSc 5 := by simp [hf₁, DetE.stepA, evalE]
    have g5 : f₁.getSc 5 = f.getSc 4 - f.getSc 2 / f.getSc 3 * f.getSc 5 := by
      simp [hf₁, DetE.stepA, evalE]
    have hn := Int.emod_nonneg (f.getSc 2) hc
    have hl := Int.emod_lt_of_pos (f.getSc 2) hpos
    refine ⟨⟨by rw [g1, e1], by rw [g0, e0], by rw [g2]; exact h3, by rw [g3]; exact hn,
      ?_, ?_, ?_⟩, by rw [g3]; omega⟩
    · rw [g2, g3, Int.gcd_comm, Int.gcd_emod]; exact hgc
    · rw [g2, g4]; exact c3
    · rw [g3, g5]
      have := c2.sub (c3.mul_left (f.getSc 2 / f.getSc 3))
      convert this using 1
      · rw [hr]
      · ring
  obtain ⟨f2, h2, hJ2, hc2⟩ := DetE.while_ (procs := procs) (c := FP.neE (.var 3) (.const 0))
    (body := body) (J := J) (fun f => (f.getSc 3).toNat) hbody f1 hJ1
  rw [FP.neE, FP.notE] at hc2
  have hz : f2.getSc 3 = 0 := by
    by_contra hne
    simp [evalE, hne] at hc2
  obtain ⟨f3, h3, ho3⟩ := DetE.setOut (procs := procs) [.mod (.var 4) (.var 1)] (by
    intro e he f l
    simp at he; subst he; simp [evalE]) f2
  refine ⟨f3, ?_, ?_⟩
  · have := DetE.seqs_run (procs := procs) (tl := [Stmt.while (FP.neE (.var 3) (.const 0)) body,
      FP.setOut [.mod (.var 4) (.var 1)]]) (by simp) _ hrun
      (DetE.seqs_cons (by simp) h2 h3)
    exact this
  · rw [ho3]
    obtain ⟨e1, e0, h2', h3', hgc, c2, c3⟩ := hJ2
    rw [hz] at hgc c3
    have hr1 : f2.getSc 2 = 1 := by
      have : (f2.getSc 2).natAbs = 1 := by simpa [Int.gcd] using hgc
      omega
    rw [hr1] at c2
    set n := m.toNat with hn
    have hnm : (n : ℤ) = m := Int.toNat_of_nonneg (by omega)
    have : NeZero n := ⟨by omega⟩
    have hmul : ((f2.getSc 4 : ℤ) : ZMod n) * (a : ZMod n) = 1 := by
      have := (ZMod.intCast_eq_intCast_iff (1 : ℤ) (f2.getSc 4 * a) n).2 (by rw [hnm]; exact c2)
      simpa using this.symm
    have hu : IsUnit (a : ZMod n) :=
      isUnit_iff_exists_inv.2 ⟨((f2.getSc 4 : ℤ) : ZMod n), by rw [mul_comm]; exact hmul⟩
    have hinv : (a : ZMod n)⁻¹ = ((f2.getSc 4 : ℤ) : ZMod n) := by
      have h1 := ZMod.mul_inv_of_unit _ hu
      calc (a : ZMod n)⁻¹ = (a : ZMod n)⁻¹ * (((f2.getSc 4 : ℤ) : ZMod n) * a) := by
            rw [hmul, mul_one]
        _ = ((a : ZMod n) * (a : ZMod n)⁻¹) * ((f2.getSc 4 : ℤ) : ZMod n) := by ring
        _ = _ := by rw [h1, one_mul]
    have hv : ((((f2.getSc 4 : ℤ) : ZMod n)).val : ℤ) = f2.getSc 4 % m := by
      rw [ZMod.val_intCast, hnm]
    simp only [List.map_cons, List.map_nil, evalE, e1]
    rw [hinv, hv]

theorem gcdCall_law {procs : List Stmt} (hp : procs.getD FP.Idx.gcd .skip = FP.gcdS) (fr : Frame)
    (x y o : ℕ) :
    LawEx procs (FP.callA FP.Idx.gcd [x, y] o) fr (fun o' => o'.fr)
      (Dist.pure (fr.setAr o [((Int.gcd (fr.getSc x) (fr.getSc y) : ℕ) : ℤ)])) := by
  obtain ⟨f', h, ho⟩ := gcdS_det (procs := procs) (fr.getSc x) (fr.getSc y)
  have hc : calleeFrame fr [x, y] [] = ⟨[fr.getSc x, fr.getSc y], []⟩ := by
    simp [calleeFrame]
  have := DetE.call_out (p := FP.Idx.gcd) (args := [x, y]) (arrArgs := []) (o := o) (fr := fr)
    (f' := f') (by rw [hp, hc]; exact h)
  rw [ho] at this
  exact this

theorem modInvCall_law {procs : List Stmt} (hp : procs.getD FP.Idx.modInv .skip = FP.modInvS)
    (fr : Frame) (x y o : ℕ) (hm : 1 ≤ fr.getSc y) (hg : Int.gcd (fr.getSc x) (fr.getSc y) = 1) :
    LawEx procs (FP.callA FP.Idx.modInv [x, y] o) fr (fun o' => o'.fr)
      (Dist.pure (fr.setAr o
        [((((fr.getSc x : ℤ) : ZMod (fr.getSc y).toNat)⁻¹).val : ℤ)])) := by
  obtain ⟨f', h, ho⟩ := modInvS_det (procs := procs) (fr.getSc x) (fr.getSc y) hm hg
  have hc : calleeFrame fr [x, y] [] = ⟨[fr.getSc x, fr.getSc y], []⟩ := by
    simp [calleeFrame]
  have := DetE.call_out (p := FP.Idx.modInv) (args := [x, y]) (arrArgs := []) (o := o) (fr := fr)
    (f' := f') (by rw [hp, hc]; exact h)
  rw [ho] at this
  exact this

/-! ### childPrimes -/

theorem flat_getD (L : List ℕ) (u v : ℕ → ℤ) : ∀ i (hi : i < L.length),
    (L.flatMap fun p => [u p, v p]).getD (2 * i) 0 = u L[i] ∧
    (L.flatMap fun p => [u p, v p]).getD (2 * i + 1) 0 = v L[i] := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons p L ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using hi)
      have e1 : 2 * (i + 1) = 2 * i + 2 := by ring
      simp only [List.flatMap_cons, e1, List.getElem_cons_succ]
      constructor
      · simpa using this.1
      · simpa using this.2

open Classical in
/-- The predicate of `childPrimes`, in the form read off the program. -/
noncomputable def cpGood (n : ℕ) (lo hi c : ℤ) (p : ℕ) : Prop :=
  lo < p ∧ (p : ℤ) ≤ hi ∧ ¬ (p : ℤ) ∣ c ∧ Odd (n.factorization p)

theorem cp_guard (f : Frame) :
    evalE f (FP.andE (FP.andE (.lt (.var 0) (.var 4)) (FP.le (.var 4) (.var 1)))
      (FP.andE (FP.neE (.mod (.var 2) (.var 4)) (.const 0))
        (.eq (.mod (.var 5) (.const 2)) (.const 1)))) ≠ 0 ↔
    (f.getSc 0 < f.getSc 4 ∧ f.getSc 4 ≤ f.getSc 1) ∧
      (f.getSc 2 % f.getSc 4 ≠ 0 ∧ f.getSc 5 % 2 = 1) := by
  simp only [FP.andE, FP.le, FP.neE, FP.notE, evalE]
  by_cases h1 : f.getSc 0 < f.getSc 4 <;> by_cases h2 : f.getSc 1 < f.getSc 4 <;>
    by_cases h3 : f.getSc 2 % f.getSc 4 = 0 <;> by_cases h4 : f.getSc 5 % 2 = 1 <;>
    simp [h1, h2, h3, h4] <;> omega

theorem flat_len (L : List ℕ) (u v : ℕ → ℤ) :
    (L.flatMap fun p => [u p, v p]).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons p L ih => simp [ih]; ring

open Classical in
theorem cp_list_eq (n : ℕ) (hn : 1 ≤ n) (lo hi c : ℤ) :
    ((n.primeFactors.sort (· ≤ ·)).filter (fun p => decide (cpGood n lo hi c p))) =
      DescCtx.childPrimes (n : ℤ) lo.toNat hi.toNat c := by
  unfold DescCtx.childPrimes
  refine List.Perm.eq_of_pairwise' ((Finset.pairwise_sort _ _).filter _)
    (Finset.pairwise_sort _ _) ?_
  refine (List.perm_ext_iff_of_nodup ((Finset.sort_nodup _ _).filter _)
    (Finset.sort_nodup _ _)).2 fun p => ?_
  simp only [List.mem_filter, Finset.mem_sort, decide_eq_true_eq, Finset.mem_filter,
    Finset.mem_Ioc, Nat.mem_primeFactors, Int.natAbs_natCast]
  simp only [cpGood]
  constructor
  · rintro ⟨⟨hp, hd, -⟩, h1, h2, h3, h4⟩
    have := hp.two_le
    refine ⟨⟨by omega, by omega⟩, hp, by exact_mod_cast hd, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, hp, hd, h3, h4⟩
    have := hp.two_le
    exact ⟨⟨hp, by exact_mod_cast hd, by omega⟩, by omega, by omega, h3, h4⟩

theorem cp_good_iff (n : ℕ) (lo hi c : ℤ) (p : ℕ) :
    cpGood n lo hi c p ↔ (lo < p ∧ (p : ℤ) ≤ hi) ∧
      (c % p ≠ 0 ∧ ((n.factorization p : ℕ) : ℤ) % 2 = 1) := by
  unfold cpGood
  rw [Int.dvd_iff_emod_eq_zero, Nat.odd_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2⟩, h3, by omega⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨h1, h2, h3, by omega⟩

open Classical in
theorem childPrimesS_det_gen {procs : List Stmt} (X0 : List ℤ) (lo hi c : ℤ) (n : ℕ) :
    ∃ f', DetE procs FP.childPrimesS ⟨[lo, hi, c], [X0, FP.facWord n]⟩ f' ∧
      f'.getAr 0 = ((n.primeFactors.sort (· ≤ ·)).filter
        (fun p => decide (cpGood n lo hi c p))).map fun p : ℕ => (p : ℤ) := by
  set f0 : Frame := ⟨[lo, hi, c], [X0, FP.facWord n]⟩ with hf0
  set ps := n.primeFactors.sort (· ≤ ·) with hps
  have hfw : FP.facWord n = ps.flatMap fun p : ℕ => [(p : ℤ), (n.factorization p : ℤ)] := rfl
  have hlen : (FP.facWord n).length = 2 * ps.length := by
    rw [hfw]
    exact flat_len ps _ _
  let I : ℕ → Frame → Prop := fun i f =>
    f.getAr 0 = ((ps.take i).filter (fun p => decide (cpGood n lo hi c p))).map
      (fun p : ℕ => (p : ℤ)) ∧
    f.getAr 1 = FP.facWord n ∧ f.getSc 0 = lo ∧ f.getSc 1 = hi ∧ f.getSc 2 = c ∧
    f.getSc 3 = i
  have hf1 := DetE.clear (procs := procs) 0 f0
  have hI0 : I 0 ((f0.setAr 0 []).setSc 3 ((0 : ℕ) : ℤ)) := by
    have h0 : f0.getSc 0 = lo := rfl
    have h1 : f0.getSc 1 = hi := rfl
    have h2 : f0.getSc 2 = c := rfl
    have h3 : f0.getAr 1 = FP.facWord n := rfl
    refine ⟨by simp, by simp [h3], by simp [h0], by simp [h1], by simp [h2], by simp⟩
  have hv : ∀ (i : ℕ) (f : Frame), I i f → f.getSc 3 = i ∧
      evalE f (.div (.len 1) (.const 2)) = (ps.length : ℤ) := by
    rintro i f ⟨-, h1, -, -, -, h3⟩
    refine ⟨h3, ?_⟩
    simp only [evalE, h1, hlen]
    omega
  let body : Stmt := FP.seqs [.assign 4 (FP.ix 1 (.mul (FP.C 2) (FP.V 3))),
      .assign 5 (FP.ix 1 (.add (.mul (FP.C 2) (FP.V 3)) (FP.C 1))),
      FP.when (FP.andE (FP.andE (.lt (FP.V 0) (FP.V 4)) (FP.le (FP.V 4) (FP.V 1)))
          (FP.andE (FP.neE (.mod (FP.V 2) (FP.V 4)) (FP.C 0))
            (.eq (.mod (FP.V 5) (FP.C 2)) (FP.C 1))))
        (.push 0 (FP.V 4))]
  have hbody : ∀ (i : ℕ) (f : Frame), 0 ≤ i → i < ps.length → I i f →
      ∃ f₁, DetE procs body f f₁ ∧ f₁.getSc 3 = i ∧
        evalE f₁ (.div (.len 1) (.const 2)) = (ps.length : ℤ) ∧
        I (i + 1) (f₁.setSc 3 ((i + 1 : ℕ) : ℤ)) := by
    intro i f _ hlt hIf
    obtain ⟨hA0, hA1, hs0, hs1, hs2, hs3⟩ := hIf
    obtain ⟨hu, hw⟩ := flat_getD ps (fun p : ℕ => (p : ℤ))
      (fun p : ℕ => (n.factorization p : ℤ)) i hlt
    set p := ps[i] with hp
    have e4 : evalE f (FP.ix 1 (.mul (FP.C 2) (FP.V 3))) = (p : ℤ) := by
      have h2 : (2 * (i : ℤ)).toNat = 2 * i := by omega
      simp only [evalE, hA1, hs3, h2]
      rw [hfw]; exact hu
    set f₂a := f.setSc 4 (p : ℤ) with hf₂a
    have e5 : evalE f₂a (FP.ix 1 (.add (.mul (FP.C 2) (FP.V 3)) (FP.C 1))) =
        ((n.factorization p : ℕ) : ℤ) := by
      have h2 : (2 * (i : ℤ) + 1).toNat = 2 * i + 1 := by omega
      simp [evalE, hf₂a, hA1, hs3]
      rw [h2, ← List.getD_eq_getElem?_getD, hfw]; exact hw
    set f₂ := f₂a.setSc 5 ((n.factorization p : ℕ) : ℤ) with hf₂
    have s0 : f₂.getSc 0 = lo := by simp [hf₂, hf₂a, hs0]
    have s1 : f₂.getSc 1 = hi := by simp [hf₂, hf₂a, hs1]
    have s2 : f₂.getSc 2 = c := by simp [hf₂, hf₂a, hs2]
    have s4 : f₂.getSc 4 = (p : ℤ) := by simp [hf₂, hf₂a]
    have s5 : f₂.getSc 5 = ((n.factorization p : ℕ) : ℤ) := by simp [hf₂]
    have hgd := cp_guard f₂
    rw [s0, s1, s2, s4, s5] at hgd
    have hgi := cp_good_iff n lo hi c p
    have h4 := DetE.assign (procs := procs) 4 (FP.ix 1 (.mul (FP.C 2) (FP.V 3))) f
    rw [e4] at h4
    have h5 := DetE.assign (procs := procs) 5
      (FP.ix 1 (.add (.mul (FP.C 2) (FP.V 3)) (FP.C 1))) f₂a
    rw [e5] at h5
    obtain ⟨f₁, hd, hf1ar0, hf1ar1, hf1sc⟩ : ∃ f₁, DetE procs body f f₁ ∧
        f₁.getAr 0 = f.getAr 0 ++ (if cpGood n lo hi c p then [(p : ℤ)] else []) ∧
        f₁.getAr 1 = f.getAr 1 ∧ (∀ y, y ≠ 4 → y ≠ 5 → f₁.getSc y = f.getSc y) := by
      by_cases hg : cpGood n lo hi c p
      · have hc : evalE f₂ (FP.andE (FP.andE (.lt (FP.V 0) (FP.V 4)) (FP.le (FP.V 4) (FP.V 1)))
          (FP.andE (FP.neE (.mod (FP.V 2) (FP.V 4)) (FP.C 0))
            (.eq (.mod (FP.V 5) (FP.C 2)) (FP.C 1)))) ≠ 0 := hgd.2 (hgi.1 hg)
        refine ⟨_, DetE.seqs_cons (by simp) h4 (DetE.seqs_cons (by simp) h5
          (DetE.when_pos hc (DetE.push 0 (FP.V 4) f₂))), ?_, ?_, ?_⟩
        · simp [hf₂, hf₂a, hg, evalE, s4]
        · simp [hf₂, hf₂a]
        · intro y h4' h5'; simp [hf₂, hf₂a, h4', h5']
      · have hc : evalE f₂ (FP.andE (FP.andE (.lt (FP.V 0) (FP.V 4)) (FP.le (FP.V 4) (FP.V 1)))
          (FP.andE (FP.neE (.mod (FP.V 2) (FP.V 4)) (FP.C 0))
            (.eq (.mod (FP.V 5) (FP.C 2)) (FP.C 1)))) = 0 := by
          by_contra hne
          exact hg (hgi.2 (hgd.1 hne))
        refine ⟨_, DetE.seqs_cons (by simp) h4 (DetE.seqs_cons (by simp) h5
          (DetE.when_neg hc)), ?_, ?_, ?_⟩
        · simp [hg, hf₂, hf₂a]
        · simp [hf₂, hf₂a]
        · intro y h4' h5'; simp [hf₂, hf₂a, h4', h5']
    refine ⟨f₁, hd, ?_, ?_, ?_⟩
    · rw [hf1sc 3 (by decide) (by decide), hs3]
    · simp only [evalE, hf1ar1, hA1, hlen]; omega
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Frame.getAr_setSc, hf1ar0, hA0, List.take_succ_eq_append_getElem hlt]
        rw [← hp]
        by_cases hg : cpGood n lo hi c p <;> simp [hg, List.filter_append]
      · rw [Frame.getAr_setSc, hf1ar1, hA1]
      · rw [Frame.getSc_setSc, if_neg (by decide), hf1sc 0 (by decide) (by decide), hs0]
      · rw [Frame.getSc_setSc, if_neg (by decide), hf1sc 1 (by decide) (by decide), hs1]
      · rw [Frame.getSc_setSc, if_neg (by decide), hf1sc 2 (by decide) (by decide), hs2]
      · simp
  obtain ⟨f', hd, hI⟩ := DetE.for_ (procs := procs) (v := 3) (lo := .const 0)
    (hi := .div (.len 1) (.const 2)) (body := body) I 0 ps.length (Nat.zero_le _)
    (f0.setAr 0 []) (by simp [evalE]) hI0 hv hbody
  refine ⟨f', DetE.seqs_cons (by simp) hf1 hd, ?_⟩
  have := hI.1
  simpa using this

open Classical in
theorem childPrimesS_det {procs : List Stmt} (lo hi c : ℤ) (n : ℕ) :
    ∃ f', DetE procs FP.childPrimesS ⟨[lo, hi, c], [[], FP.facWord n]⟩ f' ∧
      f'.getAr 0 = ((n.primeFactors.sort (· ≤ ·)).filter
        (fun p => decide (cpGood n lo hi c p))).map fun p : ℕ => (p : ℤ) :=
  childPrimesS_det_gen [] lo hi c n

theorem childPrimesCall_law {procs : List Stmt}
    (hp : procs.getD FP.Idx.childPrimes .skip = FP.childPrimesS)
    (fr : Frame) (lo hi c arr o : ℕ) (n : ℕ) (hn : 1 ≤ n) (hfac : fr.getAr arr = FP.facWord n)
    (hnil : fr.getAr FP.RN.nil = []) :
    LawEx procs (.call FP.Idx.childPrimes [lo, hi, c] [FP.RN.nil, arr] [] [o]) fr
      (fun o' => o'.fr)
      (Dist.pure (fr.setAr o
        ((DescCtx.childPrimes (n : ℤ) (fr.getSc lo).toNat (fr.getSc hi).toNat (fr.getSc c)).map
          fun p : ℕ => (p : ℤ)))) := by
  classical
  obtain ⟨f', h, ho⟩ := childPrimesS_det (procs := procs) (fr.getSc lo) (fr.getSc hi)
    (fr.getSc c) n
  have hc : calleeFrame fr [lo, hi, c] [FP.RN.nil, arr] =
      ⟨[fr.getSc lo, fr.getSc hi, fr.getSc c], [[], FP.facWord n]⟩ := by
    simp [calleeFrame, hfac, hnil]
  have := DetE.call_out (p := FP.Idx.childPrimes) (args := [lo, hi, c])
    (arrArgs := [FP.RN.nil, arr]) (o := o) (fr := fr) (f' := f') (by rw [hp, hc]; exact h)
  rw [ho, cp_list_eq n hn] at this
  exact this

/-- `childPrimes` called with an arbitrary array `0` argument (the procedure clears it). -/
theorem childPrimesCall_law' {procs : List Stmt}
    (hp : procs.getD FP.Idx.childPrimes .skip = FP.childPrimesS)
    (fr : Frame) (lo hi c arr o : ℕ) (n : ℕ) (hn : 1 ≤ n) (hfac : fr.getAr arr = FP.facWord n) :
    LawEx procs (.call FP.Idx.childPrimes [lo, hi, c] [FP.RN.nil, arr] [] [o]) fr
      (fun o' => o'.fr)
      (Dist.pure (fr.setAr o
        ((DescCtx.childPrimes (n : ℤ) (fr.getSc lo).toNat (fr.getSc hi).toNat (fr.getSc c)).map
          fun p : ℕ => (p : ℤ)))) := by
  classical
  obtain ⟨f', h, ho⟩ := childPrimesS_det_gen (procs := procs) (fr.getAr FP.RN.nil) (fr.getSc lo)
    (fr.getSc hi) (fr.getSc c) n
  have hc : calleeFrame fr [lo, hi, c] [FP.RN.nil, arr] =
      ⟨[fr.getSc lo, fr.getSc hi, fr.getSc c], [fr.getAr FP.RN.nil, FP.facWord n]⟩ := by
    simp [calleeFrame, hfac]
  have := DetE.call_out (p := FP.Idx.childPrimes) (args := [lo, hi, c])
    (arrArgs := [FP.RN.nil, arr]) (o := o) (fr := fr) (f' := f') (by rw [hp, hc]; exact h)
  rw [ho, cp_list_eq n hn] at this
  exact this

end IntegerFactorization.Model
