import IntegerFactorization.Sec6.ProgLawPost
import IntegerFactorization.Sec6.ProgLawFinal
import IntegerFactorization.Sec6.ProgLawSingle
import IntegerFactorization.Sec6.DescentLawLeafCall
import IntegerFactorization.Sec6.ProgLawFactorDd

/-!
# The worklist loop of `Factor(N)`, `N > N_alg` (program-semantics work, Sec. 6)

Loop-head invariant `WlInv`: the arrays `W` (1) and `O` (2) hold natural numbers, `W` odd `≥ 2`,
`O` primes, `∏ W · ∏ O = N`, scalar `0` is `N`. The variant is `Σ_{w ∈ W} 3^{Ω(w)}`. The body
(`factorStepS`) is analysed with the `LawP` calculus (Sec6/ProgLawPost.lean): the `SingleSplit`
call is the only random step, and its output is verified (with trial-division fallback), so only
the existence of its law with finite space is used.
-/

namespace IntegerFactorization

open Model IntegerFactorization.Phase
open scoped ENNReal

attribute [local simp] FP.RF.N FP.RF.n1 FP.RF.n2 FP.RF.k2 FP.RF.isP FP.RF.dd FP.RF.B FP.RF.hi
  FP.RF.i FP.RF.lo FP.RF.step FP.RF.q2 FP.RF.W FP.RF.O FP.RF.tmp FP.RF.prm

/-- The variant `Σ 3^{Ω(w)}` of a worklist. -/
def wvar (Wn : List ℕ) : ℕ := (Wn.map fun w => 3 ^ w.primeFactorsList.length).sum

/-- The variant of a frame. -/
def wlVar (fr : Frame) : ℕ :=
  ((fr.getAr 1).map fun z => 3 ^ z.toNat.primeFactorsList.length).sum

/-- Loop-head invariant of the worklist loop. -/
def WlInv (N : ℕ) (fr : Frame) : Prop :=
  ∃ Wn On : List ℕ, fr.getSc 0 = (N : ℤ) ∧ fr.getAr 1 = Wn.map (Nat.cast : ℕ → ℤ) ∧
    fr.getAr 2 = On.map (Nat.cast : ℕ → ℤ) ∧ (∀ w ∈ Wn, 2 ≤ w ∧ Odd w) ∧
    (∀ p ∈ On, p.Prime) ∧ Wn.prod * On.prod = N

theorem wlVar_eq {fr : Frame} {Wn : List ℕ} (h : fr.getAr 1 = Wn.map (Nat.cast : ℕ → ℤ)) :
    wlVar fr = wvar Wn := by
  unfold wlVar wvar
  rw [h]
  simp [List.map_map, Function.comp_def]

theorem wvar_append (a b : List ℕ) : wvar (a ++ b) = wvar a + wvar b := by
  simp [wvar, List.map_append, List.sum_append]

theorem wvar_replicate (k d : ℕ) :
    wvar (List.replicate k d) = k * 3 ^ d.primeFactorsList.length := by
  simp [wvar, List.map_replicate, List.sum_replicate]

/-- The loop guard. -/
abbrev wlCond : Expr := .lt (.const 0) (.len 1)

/-- At loop exit (`W` empty) the invariant gives the prime factorization. -/
theorem wl_exit {N : ℕ} {fr : Frame} (hN : 0 < N) (h : WlInv N fr)
    (hc : evalE fr wlCond = 0) : fr.getSc 0 = N ∧ (fr.getAr 2).Perm (pfZ N) := by
  obtain ⟨Wn, On, h0, h1, h2, -, hp, hprod⟩ := h
  refine ⟨h0, ?_⟩
  have hlen : (fr.getAr 1).length = 0 := by
    by_contra hne
    have : 0 < (fr.getAr 1).length := Nat.pos_of_ne_zero hne
    simp [wlCond, evalE, this] at hc
  have hW : Wn = [] := by
    rw [h1] at hlen
    simpa using hlen
  subst hW
  have hO : On.prod = N := by simpa using hprod
  rw [h2]
  exact (Nat.primeFactorsList_unique hO hp).map (Nat.cast : ℕ → ℤ)

/-- State after popping `w = m^k` from the worklist and testing `m`. -/
def WlMid (N V0 : ℕ) (f : Frame) : Prop :=
  ∃ (Wr On : List ℕ) (m k : ℕ), f.getSc 0 = (N : ℤ) ∧ f.getAr 1 = Wr.map (Nat.cast : ℕ → ℤ) ∧
    f.getAr 2 = On.map (Nat.cast : ℕ → ℤ) ∧ (∀ x ∈ Wr, 2 ≤ x ∧ Odd x) ∧
    (∀ p ∈ On, p.Prime) ∧ Odd m ∧ 2 ≤ m ∧ 1 ≤ k ∧ Wr.prod * m ^ k * On.prod = N ∧
    V0 = wvar Wr + 3 ^ (m ^ k).primeFactorsList.length ∧
    f.getSc 2 = (m : ℤ) ∧ f.getSc 3 = (k : ℤ) ∧ f.getSc 4 = (if m.Prime then 1 else 0)

/-- `pushK`: push `k` copies of the value of scalar `x` (`k ≥ 0`). -/
theorem lawP_pushK (procs : List Stmt) (arr x k i : ℕ) (fr : Frame) (hxi : x ≠ i) (hki : k ≠ i)
    (hk0 : 0 ≤ fr.getSc k) :
    LawP procs (FP.pushK arr (FP.V x) (FP.V k) i) fr (fun f =>
      f.getAr arr = fr.getAr arr ++ List.replicate (fr.getSc k).toNat (fr.getSc x) ∧
      (∀ b, b ≠ arr → f.getAr b = fr.getAr b) ∧ ∀ y, y ≠ i → f.getSc y = fr.getSc y) := by
  have hn : ((fr.getSc k).toNat : ℤ) = fr.getSc k := Int.toNat_of_nonneg hk0
  obtain ⟨B, hB⟩ : ∃ B : Frame → Frame,
      B = fun f => f.setAr arr (f.getAr arr ++ [f.getSc x]) := ⟨_, rfl⟩
  have hBv : ∀ f, (B f).getSc i = f.getSc i := fun f => by rw [hB]; rfl
  obtain ⟨F, hF⟩ : ∃ F : Frame → Frame, F = fun f => (B f).setSc i ((B f).getSc i + 1) :=
    ⟨_, rfl⟩
  have hinv : ∀ j : ℕ, ((F^[j]) (fr.setSc i 0)).getAr arr =
      fr.getAr arr ++ List.replicate j (fr.getSc x) ∧
      (∀ b, b ≠ arr → ((F^[j]) (fr.setSc i 0)).getAr b = fr.getAr b) ∧
      ∀ y, y ≠ i → ((F^[j]) (fr.setSc i 0)).getSc y = fr.getSc y := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simp, fun b _ => by simp, fun y hy => ?_⟩
      simp [hy]
    | succ j ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      rw [Function.iterate_succ_apply']
      generalize (F^[j]) (fr.setSc i 0) = f at i1 i2 i3 ⊢
      refine ⟨?_, fun b hb => ?_, fun y hy => ?_⟩
      · rw [hF, hB]
        simp [i1, i3 x hxi, List.replicate_succ']
      · rw [hF, hB]
        simp [hb, i2 b hb]
      · rw [hF, hB]
        simp [hy, i3 y hy]
  have key := lawEx_forS_iter (procs := procs) i (FP.V k) (.push arr (FP.V x)) fr B
    (fr.getSc k).toNat hBv ?_ ?_
  · refine lawP_of_pure (by rw [← hF] at key; exact key) ?_
    obtain ⟨i1, i2, i3⟩ := hinv (fr.getSc k).toNat
    exact ⟨i1, i2, i3⟩
  · intro j _
    rw [← hF]
    show ((F^[j]) (fr.setSc i 0)).getSc k = _
    rw [(hinv j).2.2 k hki, hn]
  · intro j _
    rw [← hF]
    have := lawEx_push procs arr (FP.V x) ((F^[j]) (fr.setSc i 0))
    rw [hB]
    exact this

section step
variable (pp : ParamProgs)

/-- Pop, `perfPow`, `primeTest` (the first six statements of `factorStepS`). -/
theorem wl_mid (N : ℕ) (hN : 0 < N) (fr : Frame) (hI : WlInv N fr)
    (hc : evalE fr wlCond ≠ 0) (rest : Stmt) {Q : Frame → Prop}
    (hrest : ∀ f, WlMid N (wlVar fr) f → LawP (factorProgram pp).prog.procs rest f Q) :
    LawP (factorProgram pp).prog.procs
      (.seq (.assign FP.RF.n1 (FP.ix FP.RF.W (.sub (.len FP.RF.W) (FP.C 1))))
        (.seq (.pop FP.RF.W)
          (.seq (FP.callA (FP.entries pp (FP.stdLib pp)).perfPow [FP.RF.n1] FP.RF.tmp)
            (.seq (.assign FP.RF.n2 (FP.ix FP.RF.tmp (FP.C 0)))
              (.seq (.assign FP.RF.k2 (FP.ix FP.RF.tmp (FP.C 1)))
                (.seq (.primeTest FP.RF.isP (FP.V FP.RF.n2)) rest)))))) fr Q := by
  obtain ⟨Wn, On, h0, h1, h2, hW, hO, hprod⟩ := hI
  have hlen : 0 < Wn.length := by
    by_contra hne
    have : (fr.getAr 1).length = 0 := by rw [h1]; simpa using hne
    simp [wlCond, evalE, this] at hc
  obtain ⟨Wr, w, rfl⟩ : ∃ Wr w, Wn = Wr ++ [w] := by
    rcases List.eq_nil_or_concat Wn with h | ⟨L, b, h⟩
    · subst h; simp at hlen
    · exact ⟨L, b, by rw [h, List.concat_eq_append]⟩
  have hw : 2 ≤ w ∧ Odd w := hW w (by simp)
  have hWr : ∀ x ∈ Wr, 2 ≤ x ∧ Odd x := fun x hx => hW x (by simp [hx])
  obtain ⟨hh, K, hspec⟩ := Classical.choose_spec perfPow_spec
  obtain ⟨m, k, hmk, -, hdet⟩ := hspec w hw.1
  obtain ⟨hm2, hk1⟩ := perfPow_arith hmk hw.1
  have hv : evalE fr (FP.ix FP.RF.W (.sub (.len FP.RF.W) (FP.C 1))) = (w : ℤ) := by
    simp [evalE, FP.RF.W, h1]
  refine lawP_assign_seq ?_
  rw [hv]
  refine lawP_pop_seq_aux ?_
  have hcf : calleeFrame ((fr.setSc FP.RF.n1 (w : ℤ)).setAr FP.RF.W
      ((fr.setSc FP.RF.n1 (w : ℤ)).getAr FP.RF.W).dropLast) [FP.RF.n1] [] =
      ⟨[(w : ℤ)], []⟩ := by
    simp [calleeFrame, FP.RF.n1]
  refine lawP_seq (lawP_of_pure (P := fun a => a = _)
    (lawEx_leafDet pp 3 (by simp [FP.FactorLib.progs]) (args := [FP.RF.n1]) (arrArgs := [])
      (o := FP.RF.tmp) (out := [(m : ℤ), (k : ℤ)]) (by rw [hcf]; exact hdet)) rfl) ?_
  rintro _ rfl
  refine lawP_assign_seq (lawP_assign_seq ?_)
  refine lawP_seq (lawP_of_pure (P := fun a => a = _) (lawEx_primeTest _ _ _ _) rfl) ?_
  rintro _ rfl
  refine hrest _ ⟨Wr, On, m, k, ?_, ?_, ?_, hWr, hO, ?_, hm2, hk1, ?_, ?_, ?_, ?_, ?_⟩
  · simp [h0, FP.RF.n1, FP.RF.W, FP.RF.tmp, FP.RF.n2, FP.RF.k2, FP.RF.isP]
  · simp [h1, FP.RF.n1, FP.RF.W, FP.RF.tmp, FP.RF.n2, FP.RF.k2, FP.RF.isP]
  · simp [h2, FP.RF.n1, FP.RF.W, FP.RF.tmp, FP.RF.n2, FP.RF.k2, FP.RF.isP, FP.RF.O]
  · exact (Nat.odd_pow_iff (by omega)).1 (hmk ▸ hw.2)
  · have := hprod
    simp only [List.prod_append, List.prod_singleton] at this
    rw [← hmk] at this
    exact this
  · rw [wlVar_eq h1]
    simp [wvar, hmk]
  · simp [FP.RF.n1, FP.RF.W, FP.RF.tmp, FP.RF.n2, FP.RF.k2, FP.RF.isP, evalE]
  · simp [FP.RF.n1, FP.RF.W, FP.RF.tmp, FP.RF.n2, FP.RF.k2, FP.RF.isP, evalE]
  · simp [FP.RF.n1, FP.RF.W, FP.RF.tmp, FP.RF.n2, FP.RF.k2, FP.RF.isP, evalE]

/-- The prime branch: `m` is moved to `O`, `k` times. -/
theorem wl_prime (N V0 : ℕ) (hN : 0 < N) (f : Frame) (hM : WlMid N V0 f) (hp : f.getSc 4 ≠ 0) :
    LawP (factorProgram pp).prog.procs
      (FP.pushK FP.RF.O (FP.V FP.RF.n2) (FP.V FP.RF.k2) FP.RF.i) f
      (fun b => WlInv N b ∧ wlVar b < V0) := by
  obtain ⟨Wr, On, m, k, h0, h1, h2, hW, hO, hmo, hm2, hk1, hprod, hV, e2, e3, e4⟩ := hM
  have hmp : m.Prime := by
    by_contra hnp
    simp [hnp] at e4
    exact hp e4
  have hk0 : 0 ≤ f.getSc FP.RF.k2 := by
    show 0 ≤ f.getSc 3
    rw [e3]; positivity
  refine (lawP_pushK (factorProgram pp).prog.procs FP.RF.O FP.RF.n2 FP.RF.k2 FP.RF.i f
    (by decide) (by decide) hk0).mono ?_
  rintro b ⟨b1, b2, b3⟩
  have hb0 : b.getSc 0 = (N : ℤ) := by rw [b3 0 (by decide)]; exact h0
  have hb1 : b.getAr 1 = Wr.map (Nat.cast : ℕ → ℤ) := by rw [b2 1 (by decide)]; exact h1
  have hb2 : b.getAr 2 = (On ++ List.replicate k m).map (Nat.cast : ℕ → ℤ) := by
    rw [b1]
    have e2' : f.getSc FP.RF.n2 = (m : ℤ) := e2
    have e3' : f.getSc FP.RF.k2 = (k : ℤ) := e3
    rw [e2', e3', show f.getAr FP.RF.O = f.getAr 2 from rfl, h2]
    simp
  refine ⟨⟨Wr, On ++ List.replicate k m, hb0, hb1, hb2, hW, ?_, ?_⟩, ?_⟩
  · intro p hp'
    rcases List.mem_append.1 hp' with hp' | hp'
    · exact hO p hp'
    · rw [(List.mem_replicate.1 hp').2]; exact hmp
  · rw [List.prod_append, List.prod_replicate]
    rw [← hprod]; ring
  · rw [wlVar_eq hb1, hV]
    have : 0 < 3 ^ (m ^ k).primeFactorsList.length := by positivity
    omega

/-- The composite branch: find a proper divisor `d*` of `m` and push `k` copies of `d*` and of
`m / d*` onto `W`. -/
theorem wl_comp (K : ℝ) (hpp : pp.Good K) (N V0 : ℕ) (hN : Nalg < N)
    (hSS : ∀ n, Nalg < n → n ≤ N → Odd n → ¬ n.Prime → SingleSplitAt pp n)
    (f : Frame) (hM : WlMid N V0 f) (hp : f.getSc 4 = 0) :
    LawP (factorProgram pp).prog.procs
      (FP.seqs [
        .assign FP.RF.dd (FP.C 0), .assign FP.RF.lo (FP.C 3), .assign FP.RF.step (FP.C 2),
        .ite (FP.le (FP.V FP.RF.n2) (FP.C (Nalg : ℤ)))
          (FP.seqs [.assign FP.RF.hi (FP.V FP.RF.n2),
            FP.callA FP.Idx.trialDiv [FP.RF.n2, FP.RF.lo, FP.RF.hi, FP.RF.step] FP.RF.tmp,
            FP.when (.lt (FP.C 0) (.len FP.RF.tmp))
              (.assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0)))])
          (FP.seqs [FP.callA (FP.entries pp (FP.stdLib pp)).params [FP.RF.n2] FP.RF.prm,
            .assign FP.RF.B (FP.ix FP.RF.prm (FP.C FP.PW.B)),
            .assign FP.RF.hi (.sub (FP.V FP.RF.n2) (FP.C 2)),
            FP.when (.lt (FP.V FP.RF.B) (FP.V FP.RF.hi)) (.assign FP.RF.hi (FP.V FP.RF.B)),
            FP.callA FP.Idx.trialDiv [FP.RF.n2, FP.RF.lo, FP.RF.hi, FP.RF.step] FP.RF.tmp,
            FP.when (.lt (FP.C 0) (.len FP.RF.tmp))
              (.assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0))),
            FP.when (.eq (FP.V FP.RF.dd) (FP.C 0)) (FP.seqs [
              FP.callA FP.Idx.singleSplit [FP.RF.n2] FP.RF.tmp,
              FP.when (.lt (FP.C 0) (.len FP.RF.tmp))
                (.assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0))),
              FP.when (FP.notE (FP.andE (FP.btw (FP.C 1) (FP.V FP.RF.dd) (FP.V FP.RF.n2))
                  (.eq (.mod (FP.V FP.RF.n2) (FP.V FP.RF.dd)) (FP.C 0))))
                (FP.seqs [.assign FP.RF.hi (FP.V FP.RF.n2),
                  FP.callA FP.Idx.trialDiv [FP.RF.n2, FP.RF.lo, FP.RF.hi, FP.RF.step]
                    FP.RF.tmp,
                  .assign FP.RF.dd (FP.ix FP.RF.tmp (FP.C 0))])])]),
        .assign FP.RF.q2 (.div (FP.V FP.RF.n2) (FP.V FP.RF.dd)),
        FP.pushK FP.RF.W (FP.V FP.RF.dd) (FP.V FP.RF.k2) FP.RF.i,
        FP.pushK FP.RF.W (FP.V FP.RF.q2) (FP.V FP.RF.k2) FP.RF.i]) f
      (fun b => WlInv N b ∧ wlVar b < V0) := by
  obtain ⟨Wr, On, m, k, h0, h1, h2, hW, hO, hmo, hm2, hk1, hprod, hV, e2, e3, e4⟩ := hM
  have hnp : ¬ m.Prime := by
    intro hp'
    simp [hp'] at e4
    rw [hp] at e4
    exact absurd e4 (by norm_num)
  have hN0 : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hN
  have hmN : m ∣ N := by
    rw [← hprod]
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (dvd_pow_self m (by omega)) _) _
  have hmle : m ≤ N := Nat.le_of_dvd hN0 hmN
  refine lawP_assign_seq (lawP_assign_seq (lawP_assign_seq ?_))
  refine lawP_seq (P1 := DdPost N m k Wr On)
    (dd_search pp K hpp N m k Wr On hmo hnp hm2
      (fun hm => hSS m hm hmle hmo hnp) _ ?_ (by simp [evalE])) ?_
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [evalE, h0, h1, h2, e2, e3]
  · rintro F ⟨p0, p1, p2, pn2, pk2, d, pd, hP⟩
    obtain ⟨hd1, hdm, hdd⟩ := hP
    obtain ⟨q, hq⟩ := hdd
    have hq2 : 2 ≤ q := by
      by_contra hlt
      have : q = 0 ∨ q = 1 := by omega
      rcases this with rfl | rfl <;> omega
    have hdo : Odd d := Odd.of_dvd_nat hmo ⟨q, hq⟩
    have hqo : Odd q := Odd.of_dvd_nat hmo ⟨d, by rw [hq]; ring⟩
    have hmZ : (m : ℤ) = (d : ℤ) * q := by exact_mod_cast hq
    refine lawP_assign_seq ?_
    have hqv : evalE F (.div (FP.V FP.RF.n2) (FP.V FP.RF.dd)) = (q : ℤ) := by
      simp only [evalE, FP.V, FP.RF.n2, FP.RF.dd]
      rw [pn2, pd, hmZ]
      exact Int.mul_ediv_cancel_left _ (by omega)
    rw [hqv]
    refine lawP_seq (lawP_pushK (factorProgram pp).prog.procs 1 5 3 8 (F.setSc 16 (q : ℤ))
      (by decide) (by decide) (by simp [pk2])) ?_
    rintro B1 ⟨b1, b2, b3⟩
    have hB13 : B1.getSc 3 = (k : ℤ) := by rw [b3 3 (by decide)]; simpa using pk2
    have hB116 : B1.getSc 16 = (q : ℤ) := by rw [b3 16 (by decide)]; simp
    refine (lawP_pushK (factorProgram pp).prog.procs 1 16 3 8 B1 (by decide) (by decide)
      (by rw [hB13]; positivity)).mono ?_
    rintro B2 ⟨c1, c2, c3⟩
    have hB1a : B1.getAr 1 = (Wr ++ List.replicate k d).map (Nat.cast : ℕ → ℤ) := by
      rw [b1]
      simp [p1, pk2, pd]
    have hB1b : B1.getAr 2 = On.map (Nat.cast : ℕ → ℤ) := by
      rw [b2 2 (by decide)]; simpa using p2
    have hB10 : B1.getSc 0 = (N : ℤ) := by rw [b3 0 (by decide)]; simpa using p0
    have hB2a : B2.getAr 1 = (Wr ++ List.replicate k d ++ List.replicate k q).map
        (Nat.cast : ℕ → ℤ) := by
      rw [c1, hB1a, hB13, hB116]
      simp
    refine ⟨⟨Wr ++ List.replicate k d ++ List.replicate k q, On, ?_, hB2a, ?_, ?_, hO, ?_⟩, ?_⟩
    · rw [c3 0 (by decide)]; exact hB10
    · rw [c2 2 (by decide)]; exact hB1b
    · intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · rcases List.mem_append.1 hw with hw | hw
        · exact hW w hw
        · rw [(List.mem_replicate.1 hw).2]; exact ⟨hd1, hdo⟩
      · rw [(List.mem_replicate.1 hw).2]; exact ⟨hq2, hqo⟩
    · simp only [List.prod_append, List.prod_replicate]
      rw [← hprod, hq, mul_pow]
      ring
    · rw [wlVar_eq hB2a, hV, wvar_append, wvar_append, wvar_replicate, wvar_replicate, hq]
      have := variant_lt (d := d) (q := q) (k := k) hd1 hq2 hk1
      omega

/-- One iteration of the worklist loop. -/
theorem wl_step (K : ℝ) (hpp : pp.Good K) (N : ℕ) (hN : Nalg < N)
    (hSS : ∀ n, Nalg < n → n ≤ N → Odd n → ¬ n.Prime → SingleSplitAt pp n)
    (fr : Frame) (hI : WlInv N fr) (hc : evalE fr wlCond ≠ 0) :
    LawP (factorProgram pp).prog.procs (FP.factorStepS (FP.entries pp (FP.stdLib pp))) fr
      (fun b => WlInv N b ∧ wlVar b < wlVar fr) := by
  have hN0 : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) hN
  unfold FP.factorStepS
  refine wl_mid pp N hN0 fr hI hc _ fun f hM => ?_
  refine lawP_ite ?_
  by_cases hp : evalE f (FP.V FP.RF.isP) ≠ 0
  · rw [ite_eq_left hp]
    exact wl_prime pp N _ hN0 f hM hp
  · rw [ite_eq_right hp]
    exact wl_comp pp K hpp N _ hN hSS f hM (not_not.1 hp)

/-- The loop prefix of `Factor(N)`: strip `2^{v₂(N)}` into `O`, push the odd part onto `W`. -/
theorem wl_prefix (N : ℕ) (hN : 2 ≤ N) (rest : Stmt) {Q : Frame → Prop}
    (hrest : ∀ f, WlInv N f → LawP (factorProgram pp).prog.procs rest f Q) :
    LawP (factorProgram pp).prog.procs
      (.seq (.assign FP.RF.n1 (FP.V FP.RF.N))
        (.seq (.while (.eq (.mod (FP.V FP.RF.n1) (FP.C 2)) (FP.C 0))
            (.seq (.assign FP.RF.n1 (.div (FP.V FP.RF.n1) (FP.C 2))) (.push FP.RF.O (FP.C 2))))
          (.seq (FP.when (.lt (FP.C 1) (FP.V FP.RF.n1)) (.push FP.RF.W (FP.V FP.RF.n1)))
            rest)))
      (⟨[(N : ℤ)], [[], [], []]⟩ : Frame) Q := by
  obtain ⟨k, u, hu, hNk⟩ := Nat.exists_eq_two_pow_mul_odd (n := N) (by omega)
  have hdiv : ∀ j ≤ k, N / 2 ^ j = 2 ^ (k - j) * u := by
    intro j hj
    rw [hNk, show 2 ^ k * u = 2 ^ j * (2 ^ (k - j) * u) by
      rw [← mul_assoc, ← pow_add]; congr 2; omega]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have hdivZ : ∀ j ≤ k, (N : ℤ) / 2 ^ j = ((2 ^ (k - j) * u : ℕ) : ℤ) := by
    intro j hj
    rw [← hdiv j hj]
    norm_cast
  obtain ⟨G, hG⟩ : ∃ G : Frame → Frame, G = fun f =>
      (f.setSc FP.RF.n1 (f.getSc FP.RF.n1 / 2)).setAr FP.RF.O (f.getAr FP.RF.O ++ [2]) :=
    ⟨_, rfl⟩
  refine lawP_assign_seq ?_
  have e1 : evalE (⟨[(N : ℤ)], [[], [], []]⟩ : Frame) (FP.V FP.RF.N) = N := rfl
  rw [e1]
  obtain ⟨f1, hf1⟩ : ∃ f1 : Frame,
      f1 = (⟨[(N : ℤ)], [[], [], []]⟩ : Frame).setSc FP.RF.n1 (N : ℤ) := ⟨_, rfl⟩
  rw [← hf1]
  have f1_0 : f1.getSc 0 = N := by rw [hf1]; rfl
  have f1_1 : f1.getSc 1 = N := by rw [hf1]; rfl
  have f1_a1 : f1.getAr 1 = [] := by rw [hf1]; rfl
  have f1_a2 : f1.getAr 2 = [] := by rw [hf1]; rfl
  have hGap : ∀ f, G f = (f.setSc FP.RF.n1 (f.getSc FP.RF.n1 / 2)).setAr FP.RF.O
      (f.getAr FP.RF.O ++ [2]) := fun f => by rw [hG]
  have hit : ∀ j ≤ k, (G^[j] f1).getSc 0 = N ∧ (G^[j] f1).getSc 1 = (N : ℤ) / 2 ^ j ∧
      (G^[j] f1).getAr 1 = [] ∧ (G^[j] f1).getAr 2 = List.replicate j 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨f1_0, by simp [f1_1], f1_a1, f1_a2⟩
    | succ j ih =>
      intro hj
      obtain ⟨i0, i1, i2, i3⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', hGap]
      generalize G^[j] f1 = f at i0 i1 i2 i3 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [i0, FP.RF.n1, FP.RF.O]
      · simp [i1, FP.RF.n1, FP.RF.O]
        exact Int.ediv_ediv_of_nonneg (by positivity)
      · simp [i2, FP.RF.n1, FP.RF.O]
      · simp [i3, FP.RF.n1, FP.RF.O, List.replicate_succ']
  have hloop := lawEx_while_iter (procs := (factorProgram pp).prog.procs)
    (c := .eq (.mod (FP.V FP.RF.n1) (FP.C 2)) (FP.C 0))
    (body := .seq (.assign FP.RF.n1 (.div (FP.V FP.RF.n1) (FP.C 2))) (.push FP.RF.O (FP.C 2)))
    G f1 k ?_ ?_ ?_
  · refine lawP_seq (lawP_of_pure (P := fun a => a = G^[k] f1) hloop rfl) ?_
    rintro _ rfl
    obtain ⟨i0, i1, i2, i3⟩ := hit k le_rfl
    rw [hdivZ k le_rfl] at i1
    simp only [Nat.sub_self, pow_zero, one_mul] at i1
    generalize G^[k] f1 = f2 at i0 i1 i2 i3 ⊢
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h | h
      · rw [h] at hNk; omega
      · exact h
    have hrep : (List.replicate k (2 : ℤ)) = (List.replicate k 2).map (Nat.cast : ℕ → ℤ) := by
      simp
    refine lawP_seq (P1 := WlInv N) ?_ fun b hb => hrest b hb
    by_cases hgt : 1 < u
    · refine lawP_when_pos (by simp [evalE, i1, FP.RF.n1, hgt]) (lawP_push ?_)
      refine ⟨[u], List.replicate k 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using i0
      · simp [evalE, i2, i1, FP.RF.n1, FP.RF.W]
      · simpa [FP.RF.O, i3] using hrep
      · intro w hw
        rw [List.mem_singleton] at hw
        subst hw
        exact ⟨hgt, hu⟩
      · intro p hp
        rw [(List.mem_replicate.1 hp).2]
        exact Nat.prime_two
      · simp only [List.prod_singleton, List.prod_replicate]
        rw [hNk]; ring
    · have hu1' : u = 1 := by omega
      subst hu1'
      refine lawP_when_neg (by simp [evalE, i1, FP.RF.n1]) ?_
      refine ⟨[], List.replicate k 2, i0, ?_, ?_, ?_, ?_, ?_⟩
      · simpa using i2
      · simpa [FP.RF.O, i3] using hrep
      · simp
      · intro p hp
        rw [(List.mem_replicate.1 hp).2]
        exact Nat.prime_two
      · simp only [List.prod_nil, List.prod_replicate]
        rw [hNk]; ring
  · intro j hj
    refine lawEx_seq_dl frameProj_fr (lawEx_assign _ _ _ _) ?_
    have := lawEx_push (factorProgram pp).prog.procs FP.RF.O (FP.C 2)
      ((G^[j] f1).setSc FP.RF.n1 (evalE (G^[j] f1) (.div (FP.V FP.RF.n1) (FP.C 2))))
    rw [hGap]
    simpa [evalE] using this
  · intro j hj
    obtain ⟨i0, i1, i2, i3⟩ := hit j hj.le
    have h2 : (2 ^ (k - j) * u) % 2 = 0 := by
      obtain ⟨d, hd⟩ : ∃ d, k - j = d + 1 := ⟨k - j - 1, by omega⟩
      rw [hd, pow_succ, show 2 ^ d * 2 * u = 2 * (2 ^ d * u) by ring]
      exact Nat.mul_mod_right _ _
    rw [hdivZ j hj.le] at i1
    generalize 2 ^ (k - j) * u = x at i1 h2
    simp [evalE, i1, FP.RF.n1]
    omega
  · obtain ⟨i0, i1, i2, i3⟩ := hit k le_rfl
    rw [hdivZ k le_rfl] at i1
    simp only [Nat.sub_self, pow_zero, one_mul] at i1
    have := Nat.odd_iff.1 hu
    simp [evalE, i1, FP.RF.n1]
    omega

theorem wl_stop {N : ℕ} {a : Frame} (h : WlInv N a) (hv : wlVar a = 0) :
    evalE a wlCond = 0 := by
  obtain ⟨Wn, On, h0, h1, h2, -, hp, hprod⟩ := h
  rw [wlVar_eq h1] at hv
  have hW : Wn = [] := by
    cases Wn with
    | nil => rfl
    | cons w t =>
      exfalso
      have : 0 < 3 ^ w.primeFactorsList.length := by positivity
      simp only [wvar, List.map_cons, List.sum_cons] at hv
      omega
  subst hW
  simp [wlCond, evalE, h1]

/-- The whole worklist loop. -/
theorem wl_loop (K : ℝ) (hpp : pp.Good K) (N : ℕ) (hN : Nalg < N)
    (hSS : ∀ n, Nalg < n → n ≤ N → Odd n → ¬ n.Prime → SingleSplitAt pp n)
    (f0 : Frame) (h0 : WlInv N f0) :
    LawP (factorProgram pp).prog.procs
      (.while wlCond (FP.factorStepS (FP.entries pp (FP.stdLib pp)))) f0
      (fun b => WlInv N b ∧ evalE b wlCond = 0) :=
  lawP_while (WlInv N) wlVar (fun a h hv => wl_stop h hv)
    (fun a h hc => wl_step pp K hpp N hN hSS a h hc) f0 h0

end step

end IntegerFactorization
