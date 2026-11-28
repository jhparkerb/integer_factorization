import IntegerFactorization.Sec6.DescentLawTrialBase

/-!
# Helpers for the tiers `pT3 … pT8` of the trial body (program-semantics work, Sec. 6)

The shared hypotheses `TCtx`, the invariant transport `TB.pres`, and the deterministic procedure
calls (`factorPos`, `aalg` modes 0 and 1, the `aalg` input builder, the `Δ′_t` loop).
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section T3H

variable (pp : ParamProgs)

/-- The hypotheses shared by the tiers `pT3 … pT8` (those of `stage_T3` that the tiers use,
with `P = n.C.P`). -/
structure TCtx (n : NC) (w : ℤ × ℤ) : Prop where
  hE : NodeEnv pp n.C.P
  hF : ∀ m, 2 ≤ m → m < n.C.P.N → FactorLawAt pp m
  hpp : n.C.P = pp.toParams n.C.P.N
  hQ : QOK n.C.P n.q n.rq
  hw : w ∈ n.C.P.latBox n.q n.rq
  hg1 : Int.gcd w.1 w.2 = 1

variable {pp}

/-- A trial frame stays a trial frame under a `Pres` that avoids the pinned registers. -/
theorem TB.pres {n : NC} {cp : Caps} {k0 : ℤ} {w : ℤ × ℤ} {f f' : Frame} {ss as : List ℕ}
    (hf : TB n cp k0 w f) (hp : Pres ss as f f')
    (hss : ∀ y ∈ keySc ++ [FP.RN.a, FP.RN.b, FP.RN.g], y ∉ ss) (has : ∀ x ∈ arrs, x ∉ as) :
    TB n cp k0 w f' := by
  obtain ⟨⟨hJ, hk⟩, hres, ha, hb⟩ := hf
  obtain ⟨hJ', hr', hk'⟩ := LoopInv.of_pres hJ hres hp
    (fun y hy => hss y (List.mem_append_left _ hy)) has
    (by rw [hp.1 _ (hss FP.RN.g (by simp))]; exact hJ.2.2.2.2.2.2.1)
  exact ⟨⟨hJ', by rw [hk', hk]⟩, hr',
    by rw [hp.1 _ (hss _ (by simp))]; exact ha, by rw [hp.1 _ (hss _ (by simp))]; exact hb⟩

theorem evalE_inRange (f : Frame) (x : ℕ) :
    evalE f (FP.inRange x) ≠ 0 ↔ 1 ≤ f.getSc x ∧ f.getSc x ≤ f.getSc FP.RN.sh := by
  simp only [FP.inRange, FP.andE, FP.le, evalE]
  split_ifs <;> simp_all <;> omega

theorem evalE_andE (f : Frame) (A B : Expr) :
    evalE f (FP.andE A B) ≠ 0 ↔ evalE f A ≠ 0 ∧ evalE f B ≠ 0 := by
  simp [FP.andE, evalE]

/-- The view of the model law after a frame that is `skip`. -/
theorem stage_skip {n : NC} {cp : Caps} {k0 : ℤ} {w : ℤ × ℤ} {f : Frame} {s : Stmt}
    (procs : List Stmt) (h : LawEx procs s f (fun o => o.fr) (Dist.pure f))
    (hf : TB n cp k0 w f) : Stage procs s f (TJ n cp k0) tview (Dist.pure TrialStep.skip) := by
  have := Stage.det (procs := procs) (J := TJ n cp k0) tview h hf.1
  have ht : tview f = .skip := by simp [tview, hf.2.1]
  rwa [ht] at this

theorem facWord_if_one (c : ℤ) (hc : 1 ≤ c) :
    (if 2 ≤ c then FP.facWord c.toNat else []) = FP.facWord c.toNat := by
  by_cases h2 : 2 ≤ c
  · rw [if_pos h2]
  · have : c = 1 := by omega
    subst this
    simp [FP.facWord]

/-- **`factorPos` is deterministic** (from `FactorLawAt`). -/
theorem det_factorPos (fr : Frame) (m o : ℕ)
    (hF : 2 ≤ fr.getSc m → FactorLawAt pp (fr.getSc m).toNat) :
    DetE (PR pp) (FP.callA FP.Idx.factorPos [m] o) fr
      (fr.setAr o (if 2 ≤ fr.getSc m then FP.facWord (fr.getSc m).toNat else [])) := by
  obtain ⟨T, S, hS, hL⟩ := lawSpec_factorPosS pp (fr.getSc m) hF
  have hcf : calleeFrame fr [m] [] = ⟨[fr.getSc m], []⟩ := by simp [calleeFrame]
  obtain ⟨k, hk⟩ := finite_of_lt_top hS
  have hcall : LawEx (PR pp) ((PR pp).getD FP.Idx.factorPos .skip)
      (calleeFrame fr [m] []) (fun o => o.fr.getAr 0)
      (Dist.pure (if 2 ≤ fr.getSc m then FP.facWord (fr.getSc m).toNat else [])) := by
    rw [hcf, procs_factorPos]
    exact ⟨T, k, hL.mono le_rfl hk⟩
  have := lawEx_call_out (procs := PR pp) (p := FP.Idx.factorPos) (args := [m]) (arrArgs := [])
    (rets := []) (arrRets := [o]) (fr := fr) (g := fun f => f.getAr 0)
    (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o) (proj := fun f => f) hcall
  simp only [Dist.map_pure] at this
  exact this

/-- **`bern` as a `LawEx`** (`bernP_lawSpec` with finite space). -/
theorem lawEx_bernCall (fr : Frame) (a b c o : ℕ) (hden : 1 ≤ fr.getSc b)
    (hcap : 0 ≤ fr.getSc c) :
    LawEx (PR pp) (.call FP.Idx.bern [a, b, c] [] [] [o]) fr (fun o' => o'.fr)
      ((bernOut (fr.getSc a) (fr.getSc b) (fr.getSc c).toNat).map fun l => fr.setAr o l) := by
  have hcf : calleeFrame fr [a, b, c] [] = ⟨[fr.getSc a, fr.getSc b, fr.getSc c], []⟩ := by
    simp [calleeFrame]
  exact lawEx_call_out (procs := PR pp) (p := FP.Idx.bern)
    (args := [a, b, c]) (arrArgs := []) (rets := []) (arrRets := [o]) (fr := fr)
    (g := fun f => f.getAr 0) (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o)
    (proj := fun f => f) (dg := bernOut (fr.getSc a) (fr.getSc b) (fr.getSc c).toNat)
    (by rw [procs_bern, hcf]; exact lawEx_bernS _ (procs_unif pp) _ _ _ hden hcap)

theorem detRun_append {procs : List Stmt} :
    ∀ (l1 l2 : List Stmt) {f f1 f2 : Frame}, DetRun procs l1 f f1 → DetRun procs l2 f1 f2 →
      DetRun procs (l1 ++ l2) f f2 := by
  intro l1
  induction l1 with
  | nil => intro l2 f f1 f2 h h2; subst h; simpa using h2
  | cons s ss ih =>
    intro l2 f f1 f2 h h2
    obtain ⟨g, hs, hr⟩ := h
    exact ⟨g, hs, ih l2 hr h2⟩

/-- A (nonempty) list of pushes of constants and registers. -/
theorem detRun_pushes {procs : List Stmt} (a : ℕ) :
    ∀ (xs : List Expr), xs ≠ [] → (∀ e ∈ xs, (∃ z, e = .const z) ∨ ∃ x, e = .var x) →
      ∀ f : Frame,
      DetRun procs (xs.map (.push a)) f (f.setAr a (f.getAr a ++ xs.map (evalE f))) := by
  intro xs
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons e rest ih =>
    intro _ hx f
    refine ⟨f.setAr a (f.getAr a ++ [evalE f e]), DetE.push a e f, ?_⟩
    by_cases hr : rest = []
    · subst hr
      simp [DetRun]
    · have := ih hr (fun e' he' => hx e' (by simp [he'])) (f.setAr a (f.getAr a ++ [evalE f e]))
      have hmap : rest.map (evalE (f.setAr a (f.getAr a ++ [evalE f e]))) =
          rest.map (evalE f) :=
        List.map_congr_left fun e' he' => evalE_setAr_cv f a _ e' (hx e' (by simp [he']))
      rw [hmap, Frame.setAr_setAr_same] at this
      simpa using this

/-- The input of the `aalg` leaf is built by `clear aIn`, nine pushes and `appendA aIn H`. -/
theorem det_aIn {n : NC} {w : ℤ × ℤ} (mode : ℤ) (f : Frame) (hL : n.Load f)
    (ha : f.getSc FP.RN.a = w.1) (hb : f.getSc FP.RN.b = w.2)
    (hr : f.getSc FP.RN.r = n.H.length) :
    ∃ f1, DetRun (PR pp) [.clear FP.RN.aIn, .push FP.RN.aIn (FP.C mode),
      .push FP.RN.aIn (FP.V FP.RN.N), .push FP.RN.aIn (FP.V FP.RN.g0),
      .push FP.RN.aIn (FP.V FP.RN.g1), .push FP.RN.aIn (FP.V FP.RN.q),
      .push FP.RN.aIn (FP.V FP.RN.rq), .push FP.RN.aIn (FP.V FP.RN.a),
      .push FP.RN.aIn (FP.V FP.RN.b), .push FP.RN.aIn (FP.V FP.RN.r),
      FP.appendA FP.RN.aIn FP.RN.H FP.RN.i] f f1 ∧
      f1.getAr FP.RN.aIn = FP.aalgIn mode n.C.P.N n.C.g₀ n.C.g₁ n.q n.rq w n.H ∧
      Pres [FP.RN.i] [FP.RN.aIn] f f1 := by
  obtain ⟨-, hq, hrq, -, -, hN, hg0, hg1, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hL
  set f0 := f.setAr FP.RN.aIn [] with hf0
  set xs : List Expr := [FP.C mode, FP.V FP.RN.N, FP.V FP.RN.g0, FP.V FP.RN.g1, FP.V FP.RN.q,
    FP.V FP.RN.rq, FP.V FP.RN.a, FP.V FP.RN.b, FP.V FP.RN.r] with hxs
  have hx : ∀ e ∈ xs, (∃ z, e = .const z) ∨ ∃ x, e = .var x := by
    intro e he
    simp only [hxs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [FP.C, FP.V]
  have hpush := detRun_pushes (procs := PR pp) FP.RN.aIn xs (by simp [hxs]) hx f0
  set f1 := f0.setAr FP.RN.aIn (f0.getAr FP.RN.aIn ++ xs.map (evalE f0)) with hf1
  have hev : xs.map (evalE f0) = [mode, (n.C.P.N : ℤ), (n.C.g₀ : ℤ), (n.C.g₁ : ℤ), (n.q : ℤ),
      (n.rq : ℤ), w.1, w.2, (n.H.length : ℤ)] := by
    simp [hxs, evalE, FP.C, FP.V, hf0, hN, hg0, hg1, hq, hrq, ha, hb, hr]
  have hH1 : f1.getAr FP.RN.H = FP.histWord n.H := by
    simp [hf1, hf0, hH]
  obtain ⟨f2, hd2, e2, p2⟩ := appendRange_det (procs := PR pp) FP.RN.aIn FP.RN.H FP.RN.i
    (FP.C 0) (.len FP.RN.H) f1 0 (FP.histWord n.H).length (Nat.zero_le _) (by decide)
    (by simp [FP.C, evalE]) (by rw [hH1])
    (fun f' _ h2 => by simp [evalE, h2 FP.RN.H (by decide), hH1])
  refine ⟨f2, ?_, ?_, ?_⟩
  · have h1 : DetRun (PR pp) [.clear FP.RN.aIn] f f0 := ⟨f0, DetE.clear _ f, rfl⟩
    have h3 : DetRun (PR pp) [FP.appendA FP.RN.aIn FP.RN.H FP.RN.i] f1 f2 := ⟨f2, hd2, rfl⟩
    exact detRun_append _ _ (detRun_append _ _ h1 hpush) h3
  · have hA1 : f1.getAr FP.RN.aIn = [mode, (n.C.P.N : ℤ), (n.C.g₀ : ℤ), (n.C.g₁ : ℤ), (n.q : ℤ),
        (n.rq : ℤ), w.1, w.2, (n.H.length : ℤ)] := by
      rw [hf1, Frame.getAr_setAr, if_pos rfl, hev]; simp [hf0]
    rw [e2, hA1, hH1]
    simp [FP.aalgIn]
  · have hp0 : Pres [] [FP.RN.aIn] f f0 := Pres.setAr _ _ _
    have hp1 : Pres [] [FP.RN.aIn] f0 f1 := Pres.setAr _ _ _
    have := (hp0.trans hp1).trans p2
    exact this.mono (by simp) (by simp)

/-- **Leaf `aalg`, mode 0.** -/
theorem det_aalg0 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) (f : Frame)
    (hin : f.getAr FP.RN.aIn = FP.aalgIn 0 n.C.P.N n.C.g₀ n.C.g₁ n.q n.rq w n.H) :
    DetE (PR pp) (FP.callB (LIx pp).aalg FP.RN.aIn FP.RN.tmp) f
      (f.setAr FP.RN.tmp [if ∀ t : Fin (DescCtx.ancData n.q n.rq n.H).r,
          1 ≤ (DescCtx.ancData n.q n.rq n.H).Δ t w ∧
          (DescCtx.ancData n.q n.rq n.H).Δ t w ≤ n.C.P.sqrtHalf ∧
          ((DescCtx.ancData n.q n.rq n.H).astar t).1 * n.C.P.Efun n.q ≤
            n.C.P.Mwed * (DescCtx.ancData n.q n.rq n.H).Δ t w then 1 else 0]) := by
  obtain ⟨⟨T0, S0, hd⟩, -⟩ := hc.hE.aalg n.C.g₀ n.C.g₁ n.q n.rq w n.H hc.hQ hc.hw
  have hcf : calleeFrame f [] [FP.RN.aIn] =
      ⟨[], [FP.aalgIn 0 n.C.P.N n.C.g₀ n.C.g₁ n.q n.rq w n.H]⟩ := by
    simp [calleeFrame, hin]
  have hi : 16 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
  exact lawEx_leafDet pp 16 hi (args := []) (arrArgs := [FP.RN.aIn]) (o := FP.RN.tmp)
    (fr := f) (T0 := T0) (S0 := S0) (by rw [hcf]; exact hd)
/-- **Leaf `aalg`, mode 1.** -/
theorem det_aalg1 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) (f : Frame)
    (hin : f.getAr FP.RN.aIn = FP.aalgIn 1 n.C.P.N n.C.g₀ n.C.g₁ n.q n.rq w n.H ++
      FP.facsWord (DescCtx.ancData n.q n.rq n.H) w) :
    DetE (PR pp) (FP.callB (LIx pp).aalg FP.RN.aIn FP.RN.tmp) f
      (f.setAr FP.RN.tmp [if (∀ t : Fin (DescCtx.ancData n.q n.rq n.H).r,
          1 ≤ (DescCtx.ancData n.q n.rq n.H).Δ t w ∧
          (DescCtx.ancData n.q n.rq n.H).Δ t w ≤ n.C.P.sqrtHalf) ∧
          w ∈ n.C.P.Aalg n.C.g₀ n.C.g₁ (DescCtx.ancData n.q n.rq n.H) then 1 else 0]) := by
  obtain ⟨-, ⟨T0, S0, hd⟩⟩ := hc.hE.aalg n.C.g₀ n.C.g₁ n.q n.rq w n.H hc.hQ hc.hw
  have hcf : calleeFrame f [] [FP.RN.aIn] =
      ⟨[], [FP.aalgIn 1 n.C.P.N n.C.g₀ n.C.g₁ n.q n.rq w n.H ++
        FP.facsWord (DescCtx.ancData n.q n.rq n.H) w]⟩ := by
    simp [calleeFrame, hin]
  have hi : 16 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
  exact lawEx_leafDet pp 16 hi (args := []) (arrArgs := [FP.RN.aIn]) (o := FP.RN.tmp)
    (fr := f) (T0 := T0) (S0 := S0) (by rw [hcf]; exact hd)

theorem factorization_div_pow (Δ q : ℕ) (hq : q.Prime) (hΔ : 1 ≤ Δ) (j : ℕ) (hj : q ^ j ∣ Δ)
    (hnd : ¬ q ∣ Δ / q ^ j) : Δ.factorization q = j := by
  obtain ⟨m, hm⟩ := hj
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm; omega
  have hdiv : Δ / q ^ j = m := by
    rw [hm]; exact Nat.mul_div_cancel_left _ (pow_pos hq.pos _)
  rw [hdiv] at hnd
  rw [hm, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hm0, Finsupp.add_apply,
    hq.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hnd,
    Nat.add_zero]

/-- The `while` of `pT4` divides `q` out of `dp`. -/
theorem det_dpLoop (f : Frame) (q Δ : ℕ) (hq : q.Prime) (hΔ : 1 ≤ Δ)
    (hqr : f.getSc FP.RN.q = q) (hdp : f.getSc FP.RN.dp = Δ) :
    ∃ f', DetE (PR pp) (.while (.eq (.mod (FP.V FP.RN.dp) (FP.V FP.RN.q)) (FP.C 0))
      (.assign FP.RN.dp (.div (FP.V FP.RN.dp) (FP.V FP.RN.q)))) f f' ∧
      f'.getSc FP.RN.dp = ((Δ / q ^ (Δ.factorization q) : ℕ) : ℤ) ∧
      Pres [FP.RN.dp] [] f f' := by
  have hq2 := hq.two_le
  set J : Frame → Prop := fun g => ∃ j : ℕ, g.getSc FP.RN.dp = ((Δ / q ^ j : ℕ) : ℤ) ∧
    q ^ j ∣ Δ ∧ (∀ x, x ≠ FP.RN.dp → g.getSc x = f.getSc x) ∧
    (∀ a, g.getAr a = f.getAr a) with hJ
  have hbody : ∀ g : Frame, J g →
      evalE g (.eq (.mod (FP.V FP.RN.dp) (FP.V FP.RN.q)) (FP.C 0)) ≠ 0 →
      ∃ f₁, DetE (PR pp) (.assign FP.RN.dp (.div (FP.V FP.RN.dp) (FP.V FP.RN.q))) g f₁ ∧ J f₁ ∧
        (fun g : Frame => (g.getSc FP.RN.dp).toNat) f₁ <
          (fun g : Frame => (g.getSc FP.RN.dp).toNat) g := by
    rintro g ⟨j, h1, h2, h3, h4⟩ hcg
    set m := Δ / q ^ j with hm
    have hgq : g.getSc FP.RN.q = q := by rw [h3 _ (by decide), hqr]
    have hmz : (m : ℤ) % (q : ℤ) = 0 := by
      by_contra hne
      apply hcg
      simp [evalE, FP.V, FP.C, h1, hgq, hne]
    obtain ⟨k, hk⟩ : q ∣ m := by exact_mod_cast Int.dvd_of_emod_eq_zero hmz
    have hΔm : Δ = q ^ j * m := (Nat.mul_div_cancel' h2).symm
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hΔm; omega
      · exact h
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; omega
      · exact h
    have hnew : ((m : ℤ) / (q : ℤ)) = ((Δ / q ^ (j + 1) : ℕ) : ℤ) := by
      rw [pow_succ, ← Nat.div_div_eq_div_mul]
      exact (Int.natCast_div _ _).symm
    have hkq : m / q = k := by rw [hk]; exact Nat.mul_div_cancel_left _ hq.pos
    refine ⟨g.setSc FP.RN.dp (evalE g (.div (FP.V FP.RN.dp) (FP.V FP.RN.q))),
      DetE.assign _ _ _, ⟨j + 1, ?_, ⟨k, ?_⟩, ?_, fun a => by simpa using h4 a⟩, ?_⟩
    · simp [evalE, FP.V, Frame.getSc_setSc, h1, hgq, hnew]
    · rw [hΔm, hk, pow_succ]; ring
    · intro x hx
      simp [Frame.getSc_setSc, hx, h3 x hx]
    · have e1 : (g.setSc FP.RN.dp (evalE g (.div (FP.V FP.RN.dp) (FP.V FP.RN.q)))).getSc
          FP.RN.dp = (k : ℤ) := by
        have : ((m : ℤ) / (q : ℤ)) = (k : ℤ) := by
          rw [← Int.natCast_div]; exact_mod_cast hkq
        simp [evalE, FP.V, Frame.getSc_setSc, h1, hgq, this]
      dsimp only
      rw [e1, h1]
      simp only [Int.toNat_natCast]
      rw [hk]
      have := hq.two_le
      nlinarith


  obtain ⟨f', hd, ⟨j, hj1, hj2, hj3, hj4⟩, hc⟩ := DetE.while_ (procs := PR pp)
    (c := .eq (.mod (FP.V FP.RN.dp) (FP.V FP.RN.q)) (FP.C 0))
    (body := .assign FP.RN.dp (.div (FP.V FP.RN.dp) (FP.V FP.RN.q)))
    (J := J) (fun g => (g.getSc FP.RN.dp).toNat) hbody f ⟨0, by simpa using hdp, by simp,
      fun _ _ => rfl, fun _ => rfl⟩
  · refine ⟨f', hd, ?_, ?_⟩
    · have hnd : ¬ q ∣ Δ / q ^ j := by
        intro hdv
        have hz : (((Δ / q ^ j : ℕ) : ℤ) % (q : ℤ)) = 0 := by
          exact_mod_cast Nat.mod_eq_zero_of_dvd hdv
        have : evalE f' (.eq (.mod (FP.V FP.RN.dp) (FP.V FP.RN.q)) (FP.C 0)) ≠ 0 := by
          simp only [evalE, FP.V, FP.C, hj1, hj3 FP.RN.q (by decide), hqr, hz]
          simp
        exact this hc
      rw [hj1, factorization_div_pow Δ q hq hΔ j hj2 hnd]
    · exact ⟨fun x hx => hj3 x (fun h => hx (by simp [h])), fun a _ => hj4 a⟩

theorem histWord_getD (H : List HEntry) (n : ℕ) (hn : n < H.length) :
    (FP.histWord H).getD (4 * n) 0 = (H[n]).1.1 ∧
      (FP.histWord H).getD (4 * n + 1) 0 = (H[n]).1.2 := by
  induction H generalizing n with
  | nil => simp at hn
  | cons e H ih =>
    cases n with
    | zero => simp [FP.histWord]
    | succ n =>
      have h := ih n (by simpa using hn)
      have e1 : 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 := by ring
      have e2 : 4 * (n + 1) + 1 = 4 * n + 1 + 1 + 1 + 1 + 1 := by ring
      simp only [FP.histWord, List.flatMap_cons, List.cons_append, List.nil_append, e1, e2,
        List.getD_cons_succ, List.getElem_cons_succ]
      exact h

/-- `x := |e|`. -/
theorem det_assignAbs (x : ℕ) (e : Expr) (f : Frame) :
    ∃ f1, DetE (PR pp) (FP.assignAbs x e) f f1 ∧ f1.getSc x = ((evalE f e).natAbs : ℤ) ∧
      Pres [x] [] f f1 := by
  set f0 := f.setSc x (evalE f e) with hf0
  have hx0 : f0.getSc x = evalE f e := by simp [hf0]
  by_cases hneg : evalE f e < 0
  · have hc : evalE f0 (.lt (FP.V x) (FP.C 0)) ≠ 0 := by simp [evalE, FP.V, FP.C, hx0, hneg]
    refine ⟨f0.setSc x (evalE f0 (.sub (FP.C 0) (FP.V x))), (DetE.assign _ _ _).seq
      (DetE.when_pos hc (DetE.assign _ _ _)), ?_, ?_⟩
    · simp [evalE, FP.V, FP.C, hx0, abs_of_neg hneg]
    · exact (Pres.setSc x _ f).trans (Pres.setSc x _ f0) |>.mono (by simp) (by simp)
  · have hc : evalE f0 (.lt (FP.V x) (FP.C 0)) = 0 := by simp [evalE, FP.V, FP.C, hx0, hneg]
    refine ⟨f0, (DetE.assign _ _ _).seq (DetE.when_neg hc), ?_, ?_⟩
    · rw [hx0]; omega
    · exact Pres.setSc x _ f

/-- The body of the loop of `pT4`: one `Δ′_t`. -/
def facsBodyS : Stmt :=
  let h (o : Expr) : Expr := FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t)) o)
  FP.seqs [
      FP.assignAbs FP.RN.dl (.sub (.mul (h (FP.C 1)) (FP.V FP.RN.a))
        (.mul (h (FP.C 0)) (FP.V FP.RN.b))),
      .assign FP.RN.dp (FP.V FP.RN.dl),
      FP.when (FP.andE (FP.neE (FP.V FP.RN.dp) (FP.C 0)) (.lt (FP.C 1) (FP.V FP.RN.q)))
        (.while (.eq (.mod (FP.V FP.RN.dp) (FP.V FP.RN.q)) (FP.C 0))
          (.assign FP.RN.dp (.div (FP.V FP.RN.dp) (FP.V FP.RN.q)))),
      FP.callA FP.Idx.factorPos [FP.RN.dp] FP.RN.tmp, .push FP.RN.facs (.len FP.RN.tmp),
      FP.appendA FP.RN.facs FP.RN.tmp FP.RN.i]

/-- The loop of `pT4`: the `Δ′_t` and their factorizations. -/
def facsLoopS : Stmt := forS FP.RN.t (FP.C 0) (FP.V FP.RN.r) facsBodyS

/-- One iteration of the `Δ′_t` loop. -/
theorem det_facsBody {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) (f : Frame)
    (hq : f.getSc FP.RN.q = n.q) (hH : f.getAr FP.RN.H = FP.histWord n.H)
    (ha : f.getSc FP.RN.a = w.1) (hb : f.getSc FP.RN.b = w.2)
    (t : Fin (DescCtx.ancData n.q n.rq n.H).r) (ht : f.getSc FP.RN.t = (t : ℕ))
    (hR : 1 ≤ (DescCtx.ancData n.q n.rq n.H).Δ t w ∧
        (DescCtx.ancData n.q n.rq n.H).Δ t w ≤ n.C.P.sqrtHalf) :
    ∃ f1, DetE (PR pp) facsBodyS f f1 ∧
      f1.getAr FP.RN.facs = f.getAr FP.RN.facs ++
        (((FP.facWord ((DescCtx.ancData n.q n.rq n.H).Δ' t w)).length : ℤ) ::
          FP.facWord ((DescCtx.ancData n.q n.rq n.H).Δ' t w)) ∧
      Pres [FP.RN.dl, FP.RN.dp, FP.RN.i] [FP.RN.facs, FP.RN.tmp] f f1 := by
  have hprime := hc.hQ.1
  have hqN : n.q ≤ n.C.P.N := hc.hQ.2.2.1.trans Params.Q0_le_N
  have hlt : n.C.P.sqrtHalf < n.C.P.N := by
    have h1 : Nat.sqrt n.C.P.N ≤ n.C.P.N := Nat.sqrt_le_self _
    have := hprime.two_le
    unfold Params.sqrtHalf; omega
  set Δ := (DescCtx.ancData n.q n.rq n.H).Δ t w with hΔ
  -- the hist entries
  have htn : (t : ℕ) < n.H.length := t.2
  obtain ⟨hh0, hh1⟩ := histWord_getD n.H t htn
  have hidx0 : (4 * ((t : ℕ) : ℤ)).toNat = 4 * (t : ℕ) := by omega
  have hidx1 : (4 * ((t : ℕ) : ℤ) + 1).toNat = 4 * (t : ℕ) + 1 := by omega
  -- step 1: `dl := |b*_t a - a*_t b|`
  obtain ⟨f1, d1, e1, p1⟩ := det_assignAbs (pp := pp) FP.RN.dl
    (.sub (.mul (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t)) (FP.C 1))) (FP.V FP.RN.a))
      (.mul (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t)) (FP.C 0))) (FP.V FP.RN.b))) f
  have hev : evalE f (.sub (.mul (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t)) (FP.C 1)))
      (FP.V FP.RN.a)) (.mul (FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t)) (FP.C 0)))
        (FP.V FP.RN.b))) = ((DescCtx.ancData n.q n.rq n.H).astar t).2 * w.1 -
        ((DescCtx.ancData n.q n.rq n.H).astar t).1 * w.2 := by
    simp only [evalE, FP.ix, FP.C, FP.V, ht, ha, hb, hH, add_zero]
    rw [hidx0, hidx1, hh0, hh1]
    rfl
  have hΔ1 : 1 ≤ Δ := hR.1
  have hdl1 : f1.getSc FP.RN.dl = (Δ : ℤ) := by rw [e1, hev]; rfl
  have d2 := DetE.assign (procs := PR pp) FP.RN.dp (FP.V FP.RN.dl) f1
  set f2 := f1.setSc FP.RN.dp (evalE f1 (FP.V FP.RN.dl)) with hf2
  have hdp2 : f2.getSc FP.RN.dp = (Δ : ℤ) := by simp [hf2, evalE, FP.V, hdl1]
  have hq1 : f1.getSc FP.RN.q = n.q := by rw [p1.1 _ (by simp)]; exact hq
  have hq2 : f2.getSc FP.RN.q = n.q := by
    rw [hf2, Frame.getSc_setSc, ite_eq_right (by decide)]; exact hq1
  have hg : evalE f2 (FP.andE (FP.neE (FP.V FP.RN.dp) (FP.C 0))
      (.lt (FP.C 1) (FP.V FP.RN.q))) ≠ 0 := by
    have h2 := hprime.two_le
    rw [evalE_andE]
    have h0 : (Δ : ℤ) ≠ 0 := by omega
    constructor
    · simp [FP.neE, FP.notE, evalE, FP.V, FP.C, hdp2]; omega
    · simp [evalE, FP.V, FP.C, hq2]; omega
  obtain ⟨f3, d3w, hdp3, p3⟩ := det_dpLoop (pp := pp) f2 n.q Δ hprime hΔ1 hq2 hdp2
  have d3 := DetE.when_pos hg d3w
  set Δ' : ℕ := Δ / n.q ^ Δ.factorization n.q with hΔ'
  have hΔ'1 : 1 ≤ Δ' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd Δ n.q))
    (pow_pos hprime.pos _)
  have hΔ'le : Δ' ≤ Δ := Nat.div_le_self _ _
  have hF3 : 2 ≤ f3.getSc FP.RN.dp → FactorLawAt pp (f3.getSc FP.RN.dp).toNat := fun h => by
    rw [hdp3] at h ⊢
    simp only [Int.toNat_natCast]
    exact hc.hF Δ' (by exact_mod_cast h) (by have := hR.2; omega)
  have d4 := det_factorPos (pp := pp) f3 FP.RN.dp FP.RN.tmp hF3
  rw [hdp3, facWord_if_one _ (by exact_mod_cast hΔ'1)] at d4
  simp only [Int.toNat_natCast] at d4
  set f4 := f3.setAr FP.RN.tmp (FP.facWord Δ') with hf4
  have d5 := DetE.push (procs := PR pp) FP.RN.facs (.len FP.RN.tmp) f4
  set f5 := f4.setAr FP.RN.facs (f4.getAr FP.RN.facs ++ [evalE f4 (.len FP.RN.tmp)]) with hf5
  have htmp5 : f5.getAr FP.RN.tmp = FP.facWord Δ' := by simp [hf5, hf4]
  obtain ⟨f6, d6, e6, p6⟩ := appendRange_det (procs := PR pp) FP.RN.facs FP.RN.tmp FP.RN.i
    (FP.C 0) (.len FP.RN.tmp) f5 0 (FP.facWord Δ').length (Nat.zero_le _) (by decide)
    (by simp [FP.C, evalE]) (by rw [htmp5])
    (fun f' _ h2 => by simp [evalE, h2 FP.RN.tmp (by decide), htmp5])
  have e1' : ∀ a, a ≠ FP.RN.facs → a ≠ FP.RN.tmp → f4.getAr a = f.getAr a := by
    intro a h1 h2
    rw [hf4, Frame.getAr_setAr, ite_eq_right h2, p3.2 a (by simp)]
    simp [hf2, Frame.getAr_setSc]
    exact p1.2 a (by simp)
  refine ⟨f6, DetE.seqs_cons (by simp) d1 (DetE.seqs_cons (by simp) d2
    (DetE.seqs_cons (by simp) d3 (DetE.seqs_cons (by simp) d4
      (DetE.seqs_cons (by simp) d5 d6)))), ?_, ?_⟩
  · have ea : ∀ a, f3.getAr a = f.getAr a := fun a => by
      rw [p3.2 a (by simp)]
      simp only [hf2, Frame.getAr_setSc]
      exact p1.2 a (by simp)
    have ef4 : f4.getAr FP.RN.facs = f.getAr FP.RN.facs := by
      rw [hf4, Frame.getAr_setAr, ite_eq_right (by decide), ea]
    have e5 : f5.getAr FP.RN.facs = f.getAr FP.RN.facs ++ [((FP.facWord Δ').length : ℤ)] := by
      simp [hf5, evalE, hf4, ea]
    rw [e6, e5, htmp5]
    simp
    exact ⟨rfl, rfl⟩
  · have := (((p1.trans (Pres.setSc FP.RN.dp _ f1)).trans p3).trans
      (Pres.setAr FP.RN.tmp _ f3)).trans ((Pres.setAr FP.RN.facs _ f4).trans p6)
    exact this.mono (by simp) (by simp)

/-- **The `Δ′_t` loop.** With `1 ≤ Δ_t ≤ ⌊½√N⌋` (so `Δ′_t < N`) it builds `facsWord`. -/
theorem det_facsLoop {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) (f : Frame) (hL : n.Load f)
    (ha : f.getSc FP.RN.a = w.1) (hb : f.getSc FP.RN.b = w.2)
    (hr : f.getSc FP.RN.r = n.H.length) (hfacs : f.getAr FP.RN.facs = [])
    (hR : ∀ t : Fin (DescCtx.ancData n.q n.rq n.H).r,
      1 ≤ (DescCtx.ancData n.q n.rq n.H).Δ t w ∧
        (DescCtx.ancData n.q n.rq n.H).Δ t w ≤ n.C.P.sqrtHalf) :
    ∃ f1, DetE (PR pp) facsLoopS f f1 ∧
      f1.getAr FP.RN.facs = FP.facsWord (DescCtx.ancData n.q n.rq n.H) w ∧
      Pres [FP.RN.t, FP.RN.dl, FP.RN.dp, FP.RN.i] [FP.RN.facs, FP.RN.tmp] f f1 := by
  obtain ⟨-, hq, -, -, -, hN, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hL
  let g : Fin (DescCtx.ancData n.q n.rq n.H).r → List ℤ := fun t =>
    ((FP.facWord ((DescCtx.ancData n.q n.rq n.H).Δ' t w)).length : ℤ) ::
      FP.facWord ((DescCtx.ancData n.q n.rq n.H).Δ' t w)
  let I : ℕ → Frame → Prop := fun k f' =>
    (∀ x, x ∉ [FP.RN.t, FP.RN.dl, FP.RN.dp, FP.RN.i] → f'.getSc x = f.getSc x) ∧
    (∀ a, a ∉ [FP.RN.facs, FP.RN.tmp] → f'.getAr a = f.getAr a) ∧
    f'.getAr FP.RN.facs = ((List.ofFn g).take k).flatten ∧ f'.getSc FP.RN.t = k
  obtain ⟨f1, hd, hI⟩ := DetE.for_ (procs := PR pp) (v := FP.RN.t) (lo := FP.C 0)
    (hi := FP.V FP.RN.r) (body := facsBodyS) I 0 (DescCtx.ancData n.q n.rq n.H).r
    (Nat.zero_le _) f (by simp [FP.C, evalE])
    ⟨fun x hx => by rw [Frame.getSc_setSc, ite_eq_right (fun h => hx (by simp [h]))],
      fun a _ => by simp, by simp [hfacs], by simp⟩
    (fun k f' hI => ⟨hI.2.2.2, by
      simp only [evalE, FP.V]
      rw [hI.1 _ (by decide), hr]; rfl⟩)
    (fun k f' _ hk hI => by
      have hq' : f'.getSc FP.RN.q = n.q := by rw [hI.1 _ (by decide), hq]
      have hH' : f'.getAr FP.RN.H = FP.histWord n.H := by rw [hI.2.1 _ (by decide), hH]
      have ha' : f'.getSc FP.RN.a = w.1 := by rw [hI.1 _ (by decide), ha]
      have hb' : f'.getSc FP.RN.b = w.2 := by rw [hI.1 _ (by decide), hb]
      obtain ⟨f₁, d, e, p⟩ := det_facsBody hc f' hq' hH' ha' hb' ⟨k, hk⟩ (by simpa using hI.2.2.2)
        (hR ⟨k, hk⟩)
      refine ⟨f₁, d, ?_, ?_, ?_⟩
      · rw [p.1 _ (by simp)]; exact hI.2.2.2
      · simp only [evalE, FP.V]
        rw [p.1 _ (by simp), hI.1 _ (by decide), hr]; rfl
      · refine ⟨fun x hx => ?_, fun a ha => ?_, ?_, by simp⟩
        · rw [Frame.getSc_setSc, ite_eq_right (fun h => hx (by simp [h])),
            p.1 x (by simp at hx ⊢; tauto), hI.1 x hx]
        · rw [Frame.getAr_setSc, p.2 a ha, hI.2.1 a ha]
        · rw [Frame.getAr_setSc, e, hI.2.2.1, List.take_succ]
          simp [g, List.getElem?_ofFn, hk])
  refine ⟨f1, hd, ?_, ?_⟩
  · rw [hI.2.2.1, List.take_of_length_le (by simp)]
    rfl
  · exact ⟨fun x hx => hI.1 x hx, fun a ha => hI.2.1 a ha⟩

end T3H

end IntegerFactorization
