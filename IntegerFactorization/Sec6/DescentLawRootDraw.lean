import IntegerFactorization.Sec6.DescentLawRootInv

/-!
# The capped draw of the root trial (program-semantics work, Sec. 6)

`drawS` at the root: the root analogue of `draw_body` / `stage_draw`
(Sec6/DescentLawTrial.lean), with `n.q ↦ r.q₀`, `n.rq ↦ r.rq`, `TJ n ↦ TJr r`; the draw laws
`drawStep`, `timeout_iter_eq` are those of Sec6/DescentLawTrial.lean.
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-- The cap on proposals of the root draw (the value of register `pcap`). -/
noncomputable def drawPcapR (r : RC) : ℕ := ⌈10 ^ 4 * ((r.C.P.L1h : ℝ) + 1) ^ 3⌉₊

/-- The invariant of the root draw loop: the trial invariant, `res = 0`, a drawn pair lies in
the box, and `0 ≤ att ≤ pcap`. -/
def DrawInvR (r : RC) (cp : Caps) (k0 : ℤ) (f : Frame) : Prop :=
  TJr r cp k0 f ∧ f.getSc FP.RN.res = 0 ∧
    (f.getSc FP.RN.got ≠ 0 → (f.getSc FP.RN.a, f.getSc FP.RN.b) ∈ r.C.P.latBox r.q₀ r.rq) ∧
    0 ≤ f.getSc FP.RN.att ∧ f.getSc FP.RN.att ≤ (drawPcapR r : ℤ)

/-- The view of the root draw loop: the pair drawn so far and the number of proposals left. -/
noncomputable def drawViewR (r : RC) (f : Frame) : Option (ℤ × ℤ) × ℕ :=
  ((if f.getSc FP.RN.got = 0 then none else some (f.getSc FP.RN.a, f.getSc FP.RN.b)),
    drawPcapR r - (f.getSc FP.RN.att).toNat)

section DrawBody

variable (pp : ParamProgs)

/-- **One iteration of the draw loop**: the leaf `boxProp` proposes (`NodeEnv.box`: the law of one
proposal is `timeout (1 - s)` of the uniform law, `s` the acceptance probability), `(a, b)` and
`got` are set on success, `att` is incremented. -/
theorem rdraw_body {P : Params} (hE : NodeEnv pp P) (hpp : P = pp.toParams P.N)
    (n : RC) (hP : n.C.P = P) (hQ : QOK P n.q₀ n.rq) (hns : P.NonSkewed n.q₀ n.rq) (k0 : ℤ)
    (f : Frame) (hf : DrawInvR n (Caps.prog pp P.N) k0 f)
    (hc : evalE f (FP.andE (.eq (FP.V FP.RN.got) (FP.C 0))
      (.lt (FP.V FP.RN.att) (FP.V FP.RN.pcap))) ≠ 0) :
    Stage (PR pp) (FP.seqs [FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp,
      FP.when (.lt (FP.C 0) (.len FP.RN.tmp))
        (FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
          .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]),
      .assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1))]) f
      (fun f' => DrawInvR n (Caps.prog pp P.N) k0 f' ∧
        drawPcapR n - (f'.getSc FP.RN.att).toNat < drawPcapR n - (f.getSc FP.RN.att).toNat)
      (drawViewR n)
      (drawStep (1 - ((FP.stdLib pp).boxProp.probFr
          ⟨[(n.q₀ : ℤ), (n.rq : ℤ), (P.Efun n.q₀ : ℤ)], []⟩ {o | o ≠ []}).toReal)
        (Dist.uniform (P.latBox n.q₀ n.rq)) (drawViewR n f)) := by
  classical
  subst hP
  obtain ⟨hne, hh, ⟨Tq, Sq, hSq, hT, hS⟩, hprob⟩ := hE.box n.q₀ n.rq hQ hns
  set s : ℝ := ((FP.stdLib pp).boxProp.probFr
    ⟨[(n.q₀ : ℤ), (n.rq : ℤ), (n.C.P.Efun n.q₀ : ℤ)], []⟩ {o | o ≠ []}).toReal with hs
  have hle : (FP.stdLib pp).boxProp.probFr
      ⟨[(n.q₀ : ℤ), (n.rq : ℤ), (n.C.P.Efun n.q₀ : ℤ)], []⟩ {o | o ≠ []} ≤ 1 := by
    have : MeasureTheory.IsProbabilityMeasure coinMeasure := by
      unfold coinMeasure; infer_instance
    exact MeasureTheory.prob_le_one
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hs1 : s ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
  set U := Dist.uniform (n.C.P.latBox n.q₀ n.rq) with hU
  have hUv : U.Valid := Dist.valid_uniform hne
  set mk : Option (ℤ × ℤ) → List ℤ := fun o => o.elim [] fun w => [w.1, w.2] with hmk
  set d1 : Dist (List ℤ) := (Dist.timeout (1 - s) U).map mk with hd1
  have hT1 : (Dist.timeout (1 - s) U).Valid :=
    Dist.valid_timeout (by linarith) (by linarith) hUv
  have hd1v : d1.Valid := Dist.valid_map _ hT1
  -- facts about the guard
  have hp : f.getSc FP.RN.pcap = drawPcapR n := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hp, -⟩ := hf.1.1.1
    exact hp
  have hguard : f.getSc FP.RN.got = 0 ∧ f.getSc FP.RN.att < (drawPcapR n : ℤ) := by
    simp only [FP.andE, evalE, hp] at hc
    by_cases h1 : f.getSc FP.RN.got = 0
    · by_cases h2 : f.getSc FP.RN.att < (drawPcapR n : ℤ)
      · exact ⟨h1, h2⟩
      · simp [h1, h2] at hc
    · simp [h1] at hc
  obtain ⟨hguard1, hguard2⟩ := hguard
  have hatt0 : 0 ≤ f.getSc FP.RN.att := hf.2.2.2.1
  -- the call
  have hlq : f.getSc FP.RN.q = n.q₀ := hf.1.1.1.1
  have hlrq : f.getSc FP.RN.rq = n.rq := hf.1.1.1.2.1
  have hlE : f.getSc FP.RN.E = n.C.P.Efun n.q₀ := hf.1.1.2.2.1
  have hcf : calleeFrame f [FP.RN.q, FP.RN.rq, FP.RN.E] [] =
      ⟨[(n.q₀ : ℤ), (n.rq : ℤ), (n.C.P.Efun n.q₀ : ℤ)], []⟩ := by
    simp [calleeFrame, hlq, hlrq, hlE]
  have hcall : LawEx (PR pp)
      (FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp) f (fun o => o.fr)
      (d1.map fun l => f.setAr FP.RN.tmp l) := by
    have hi : 12 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    exact lawEx_leafProb pp 12 hi (args := [FP.RN.q, FP.RN.rq, FP.RN.E]) (arrArgs := [])
      (o := FP.RN.tmp) (fr := f) (d := d1) (Tq := Tq) (Sq := Sq) hSq hd1v
      (by rw [hcf]; exact hh) (by rw [hcf]; exact hprob) (by rw [hcf]; exact hT)
      (by rw [hcf]; exact hS)
  -- the support of one proposal
  have hsupp : ∀ l, d1.Supp l → l = [] ∨ ∃ w ∈ n.C.P.latBox n.q₀ n.rq, l = [w.1, w.2] := by
    rintro l ⟨c, hcl⟩
    simp only [hd1, hU, Dist.map, Dist.timeout, Dist.uniform, List.map_cons, List.map_map,
      List.mem_cons, List.mem_map, Function.comp_def, Prod.mk.injEq] at hcl
    rcases hcl with ⟨-, rfl⟩ | ⟨a, ha, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, Finset.mem_toList.1 ha, rfl⟩
  -- the frame bookkeeping
  have hstep : ∀ f'', Pres [FP.RN.got, FP.RN.att, FP.RN.a, FP.RN.b] [FP.RN.tmp] f f'' →
      f''.getSc FP.RN.att = f.getSc FP.RN.att + 1 →
      (f''.getSc FP.RN.got ≠ 0 → (f''.getSc FP.RN.a, f''.getSc FP.RN.b) ∈ n.C.P.latBox n.q₀ n.rq) →
      DrawInvR n (Caps.prog pp n.C.P.N) k0 f'' ∧
        drawPcapR n - (f''.getSc FP.RN.att).toNat < drawPcapR n - (f.getSc FP.RN.att).toNat := by
    intro f'' hp'' hatt hbx
    obtain ⟨hJ3, hr3, hk3⟩ := RC.LoopInv.of_pres hf.1.1 hf.2.1 hp'' (by simp [keyScR, RC.loadScs])
      (by simp [RC.loadArs]) (by rw [hp''.1 _ (by simp)]; exact hf.1.1.2.2.2.2.1)
    refine ⟨⟨⟨hJ3, by rw [hk3]; exact hf.1.2⟩, hr3, hbx, by rw [hatt]; omega,
      by rw [hatt]; omega⟩, ?_⟩
    rw [hatt]; omega
  set m : ℕ := (drawViewR n f).2 with hm
  have hm' : m = drawPcapR n - (f.getSc FP.RN.att).toNat := rfl
  let g : List ℤ → Option (ℤ × ℤ) × ℕ := fun l =>
    ((if l = [] then none else some (l.getD 0 0, l.getD 1 0)), m - 1)
  have hcs : Stage (PR pp)
      (FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp) f
      (fun f' => ∃ l, (l = [] ∨ ∃ w ∈ n.C.P.latBox n.q₀ n.rq, l = [w.1, w.2]) ∧
        f' = f.setAr FP.RN.tmp l) (fun f' => f'.getAr FP.RN.tmp) d1 := by
    refine ⟨d1.map (fun l => f.setAr FP.RN.tmp l), hcall, ?_, hd1v, ?_⟩
    · intro z hz
      simp only [Dist.map, List.mem_map] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨x.2, hsupp x.2 ⟨x.1, hx⟩, rfl⟩
    · intro φ
      rw [Dist.expect_map, Dist.expect_map]
      simp [Function.comp_def]
  have hseq : FP.seqs [FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp,
      FP.when (.lt (FP.C 0) (.len FP.RN.tmp))
        (FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
          .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]),
      .assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1))] =
      .seq (FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp)
        (.seq (FP.when (.lt (FP.C 0) (.len FP.RN.tmp))
        (FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
          .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]))
      (.assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1)))) := rfl
  rw [hseq]
  refine Stage.congr (Stage.seq (procs := PR pp) (K := fun l => Dist.pure (g l))
    (view₂ := drawViewR n) (J₂ := fun f' => DrawInvR n (Caps.prog pp n.C.P.N) k0 f' ∧
        drawPcapR n - (f'.getSc FP.RN.att).toNat < drawPcapR n - (f.getSc FP.RN.att).toNat)
    (fun _ => Dist.valid_pure _) hcs ?_) (Dist.valid_map _ hT1) ?_
  · rintro f' ⟨l, hl, rfl⟩
    simp only [Frame.getAr_setAr, ite_true]
    set fa := f.setAr FP.RN.tmp l with hfa
    have hattA : fa.getSc FP.RN.att = f.getSc FP.RN.att := by simp [hfa]
    have hgotA : fa.getSc FP.RN.got = 0 := by simp [hfa, hguard1]
    rcases hl with rfl | ⟨w, hw, rfl⟩
    · have hc0 : evalE fa (.lt (FP.C 0) (.len FP.RN.tmp)) = 0 := by simp [evalE, hfa]
      have hd := (DetE.when_neg (procs := PR pp)
        (s := FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
          .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]) hc0).seq
        (DetE.assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1)) fa)
      set f'' := fa.setSc FP.RN.att (evalE fa (.add (FP.V FP.RN.att) (FP.C 1))) with hf''
      have hattB : f''.getSc FP.RN.att = f.getSc FP.RN.att + 1 := by
        simp [hf'', evalE, hattA]
      have hgotB : f''.getSc FP.RN.got = 0 := by simp [hf'', hgotA]
      have hp1 : Pres [FP.RN.got, FP.RN.att, FP.RN.a, FP.RN.b] [FP.RN.tmp] f f'' := by
        have h1 : Pres [] [FP.RN.tmp] f fa := Pres.setAr _ _ _
        have h2 : Pres [FP.RN.att] [] fa f'' := Pres.setSc _ _ _
        exact (h1.trans h2).mono (by decide) (by decide)
      have hJ := hstep f'' hp1 hattB (fun h => absurd hgotB h)
      have hv : drawViewR n f'' = g [] := by
        simp only [drawViewR, hgotB, ite_true, hattB, g]
        refine Prod.ext rfl ?_
        simp only [hm']
        omega
      have := Stage.det (procs := PR pp) (J := fun f' => DrawInvR n (Caps.prog pp n.C.P.N) k0 f' ∧
        drawPcapR n - (f'.getSc FP.RN.att).toNat < drawPcapR n - (f.getSc FP.RN.att).toNat)
        (drawViewR n) hd hJ
      rw [hv] at this
      exact this
    · have hc1 : evalE fa (.lt (FP.C 0) (.len FP.RN.tmp)) ≠ 0 := by simp [evalE, hfa]
      have hd1' := DetE.assign (procs := PR pp) FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)) fa
      set f1 := fa.setSc FP.RN.a (evalE fa (FP.ix FP.RN.tmp (FP.C 0))) with hf1
      have hd2' := DetE.assign (procs := PR pp) FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)) f1
      set f2 := f1.setSc FP.RN.b (evalE f1 (FP.ix FP.RN.tmp (FP.C 1))) with hf2
      have hd3' := DetE.assign (procs := PR pp) FP.RN.got (FP.C 1) f2
      set f3 := f2.setSc FP.RN.got (evalE f2 (FP.C 1)) with hf3
      have hbody : DetE (PR pp) (FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
          .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]) fa f3 :=
        DetE.seqs_cons (by simp) hd1' (DetE.seqs_cons (by simp) hd2' hd3')
      have hd := (DetE.when_pos (procs := PR pp) hc1 hbody).seq
        (DetE.assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1)) f3)
      set f'' := f3.setSc FP.RN.att (evalE f3 (.add (FP.V FP.RN.att) (FP.C 1))) with hf''
      have hgotB : f''.getSc FP.RN.got = 1 := by simp [hf'', hf3, evalE]
      have haB : f''.getSc FP.RN.a = w.1 := by
        simp [hf'', hf3, hf2, hf1, evalE, hfa, FP.ix]
      have hbB : f''.getSc FP.RN.b = w.2 := by
        simp [hf'', hf3, hf2, hf1, evalE, hfa, FP.ix]
      have hattB : f''.getSc FP.RN.att = f.getSc FP.RN.att + 1 := by
        simp [hf'', hf3, hf2, hf1, evalE, hfa]
      have hp1 : Pres [FP.RN.got, FP.RN.att, FP.RN.a, FP.RN.b] [FP.RN.tmp] f f'' := by
        have h1 : Pres [] [FP.RN.tmp] f fa := Pres.setAr _ _ _
        have h2 : Pres [FP.RN.a] [] fa f1 := Pres.setSc _ _ _
        have h3 : Pres [FP.RN.b] [] f1 f2 := Pres.setSc _ _ _
        have h4 : Pres [FP.RN.got] [] f2 f3 := Pres.setSc _ _ _
        have h5 : Pres [FP.RN.att] [] f3 f'' := Pres.setSc _ _ _
        exact ((((h1.trans h2).trans h3).trans h4).trans h5).mono (by decide) (by decide)
      have hJ := hstep f'' hp1 hattB (fun _ => by rw [haB, hbB]; exact hw)
      have hv : drawViewR n f'' = g [w.1, w.2] := by
        simp only [drawViewR, hgotB, haB, hbB, hattB, g]
        refine Prod.ext ?_ ?_
        · simp
        · simp only [hm']
          omega
      have := Stage.det (procs := PR pp) (J := fun f' => DrawInvR n (Caps.prog pp n.C.P.N) k0 f' ∧
        drawPcapR n - (f'.getSc FP.RN.att).toNat < drawPcapR n - (f.getSc FP.RN.att).toNat)
        (drawViewR n) hd hJ
      rw [hv] at this
      exact this
  · intro φ
    rw [Dist.expect_bind]
    show _ = ((Dist.timeout (1 - s) U).map _).expect φ
    simp only [hd1, Dist.expect_map, Dist.expect_pure, Function.comp_def]
    refine Dist.expect_congr fun o _ => ?_
    cases o <;> simp [g, hmk, hm]


end DrawBody

variable (pp : ParamProgs) in
/-- **The draw** (`drawS`): the capped uniform draw on the box, `Dist.timeout` of the uniform
law with the timeout `cp.box q rq` of `Caps.prog` (leaf `boxProp`, `NodeEnv.box`: one proposal
succeeds with probability `s`, the loop makes `pcap` proposals, so it times out with probability
`(1 - s)^pcap`). Only `got, att, a, b, tmp` change. (`hpp : P = pp.toParams P.N` is needed to
identify the registers `E`, `pcap` (from `P`) with the arguments of `Caps.prog` (from
`pp.toParams P.N`); `stage_core` has it.) -/
theorem stage_rdraw {P : Params} (hE : NodeEnv pp P) (hpp : P = pp.toParams P.N)
    (n : RC) (hP : n.C.P = P)
    (hQ : QOK P n.q₀ n.rq) (hns : P.NonSkewed n.q₀ n.rq) (k0 : ℤ) (f : Frame)
    (hf : TJr n (Caps.prog pp P.N) k0 f) (hres : f.getSc FP.RN.res = 0) :
    Stage (PR pp) (FP.drawS (LIx pp)) f
      (fun f' => TJr n (Caps.prog pp P.N) k0 f' ∧ f'.getSc FP.RN.res = 0 ∧
        (f'.getSc FP.RN.got ≠ 0 → (f'.getSc FP.RN.a, f'.getSc FP.RN.b) ∈ P.latBox n.q₀ n.rq))
      (fun f' => if f'.getSc FP.RN.got = 0 then none
        else some (f'.getSc FP.RN.a, f'.getSc FP.RN.b))
      (Dist.timeout ((Caps.prog pp P.N).box n.q₀ n.rq) (Dist.uniform (P.latBox n.q₀ n.rq))) := by
  classical
  subst hP
  obtain ⟨hne, -⟩ := hE.box n.q₀ n.rq hQ hns
  set s : ℝ := ((FP.stdLib pp).boxProp.probFr
    ⟨[(n.q₀ : ℤ), (n.rq : ℤ), (n.C.P.Efun n.q₀ : ℤ)], []⟩ {o | o ≠ []}).toReal with hs
  have hle : (FP.stdLib pp).boxProp.probFr
      ⟨[(n.q₀ : ℤ), (n.rq : ℤ), (n.C.P.Efun n.q₀ : ℤ)], []⟩ {o | o ≠ []} ≤ 1 := by
    have : MeasureTheory.IsProbabilityMeasure coinMeasure := by
      unfold coinMeasure; infer_instance
    exact MeasureTheory.prob_le_one
  have hs0 : 0 ≤ s := ENNReal.toReal_nonneg
  have hs1 : s ≤ 1 := (ENNReal.toReal_mono ENNReal.one_ne_top hle).trans_eq ENNReal.toReal_one
  have hbox : (Caps.prog pp n.C.P.N).box n.q₀ n.rq = (1 - s) ^ drawPcapR n := by
    simp only [Caps.prog, drawPcapR, hs]
    rw [← hpp]
  set U := Dist.uniform (n.C.P.latBox n.q₀ n.rq) with hU
  have hUv : U.Valid := Dist.valid_uniform hne
  let cont : Option (ℤ × ℤ) × ℕ → Prop := fun v => v.1 = none ∧ 0 < v.2
  -- the initial frame
  have hseq : FP.drawS (LIx pp) = .seq (.assign FP.RN.got (FP.C 0)) (.seq
      (.assign FP.RN.att (FP.C 0)) (.while (FP.andE (.eq (FP.V FP.RN.got) (FP.C 0))
        (.lt (FP.V FP.RN.att) (FP.V FP.RN.pcap))) (FP.seqs [
        FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp,
        FP.when (.lt (FP.C 0) (.len FP.RN.tmp))
          (FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
            .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]),
        .assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1))]))) := rfl
  rw [hseq]
  refine Stage.seq_det (lawEx_assign (PR pp) FP.RN.got _ f) ?_
  set f1 := f.setSc FP.RN.got (evalE f (FP.C 0)) with hf1
  refine Stage.seq_det (lawEx_assign (PR pp) FP.RN.att _ f1) ?_
  set f2 := f1.setSc FP.RN.att (evalE f1 (FP.C 0)) with hf2
  have hpres : Pres [FP.RN.got, FP.RN.att] [] f f2 := by
    have h1 : Pres [FP.RN.got] [] f f1 := Pres.setSc _ _ _
    have h2 : Pres [FP.RN.att] [] f1 f2 := Pres.setSc _ _ _
    simpa using h1.trans h2
  obtain ⟨hJ3, hr3, hk3⟩ := RC.LoopInv.of_pres hf.1 hres hpres (by simp [keyScR, RC.loadScs])
    (by simp [RC.loadArs]) (by rw [hpres.1 _ (by simp)]; exact hf.1.2.2.2.2.1)
  have hgot2 : f2.getSc FP.RN.got = 0 := by simp [hf2, hf1, Frame.getSc_setSc, evalE]
  have hatt2 : f2.getSc FP.RN.att = 0 := by simp [hf2, Frame.getSc_setSc, evalE]
  have hJ2 : DrawInvR n (Caps.prog pp n.C.P.N) k0 f2 :=
    ⟨⟨hJ3, by rw [hk3]; exact hf.2⟩, hr3, fun h => absurd hgot2 h, by rw [hatt2],
      by rw [hatt2]; positivity⟩
  have hv2 : drawViewR n f2 = (none, drawPcapR n) := by simp [drawViewR, hgot2, hatt2]
  have hpc : ∀ f', DrawInvR n (Caps.prog pp n.C.P.N) k0 f' → f'.getSc FP.RN.pcap = drawPcapR n :=
    fun f' h => by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hp, -⟩ := h.1.1.1
      exact hp
  have hguard : ∀ f', DrawInvR n (Caps.prog pp n.C.P.N) k0 f' →
      (evalE f' (FP.andE (.eq (FP.V FP.RN.got) (FP.C 0))
        (.lt (FP.V FP.RN.att) (FP.V FP.RN.pcap))) ≠ 0 ↔ cont (drawViewR n f')) := by
    intro f' hJ'
    have hp := hpc f' hJ'
    have hatt0 := hJ'.2.2.2.1
    have hattle := hJ'.2.2.2.2
    simp only [FP.andE, evalE, hp]
    show _ ↔ (_ = none) ∧ 0 < drawPcapR n - (f'.getSc FP.RN.att).toNat
    by_cases h1 : f'.getSc FP.RN.got = 0 <;>
      by_cases h2 : f'.getSc FP.RN.att < (drawPcapR n : ℤ) <;>
      simp [drawViewR, h1, h2] <;> omega
  have hμ0 : ∀ f', DrawInvR n (Caps.prog pp n.C.P.N) k0 f' →
      drawPcapR n - (f'.getSc FP.RN.att).toNat = 0 →
      evalE f' (FP.andE (.eq (FP.V FP.RN.got) (FP.C 0))
        (.lt (FP.V FP.RN.att) (FP.V FP.RN.pcap))) = 0 := by
    intro f' hJ' h0
    by_contra hne'
    have hp := hpc f' hJ'
    have hatt0 := hJ'.2.2.2.1
    simp only [FP.andE, evalE, hp] at hne'
    by_cases h1 : f'.getSc FP.RN.got = 0 <;>
      by_cases h2 : f'.getSc FP.RN.att < (drawPcapR n : ℤ) <;>
      simp [h1, h2] at hne' <;> omega
  have hmain := Stage.while_ind (procs := PR pp)
    (c := FP.andE (.eq (FP.V FP.RN.got) (FP.C 0)) (.lt (FP.V FP.RN.att) (FP.V FP.RN.pcap)))
    (body := FP.seqs [
        FP.callA (LIx pp).boxProp [FP.RN.q, FP.RN.rq, FP.RN.E] FP.RN.tmp,
        FP.when (.lt (FP.C 0) (.len FP.RN.tmp))
          (FP.seqs [.assign FP.RN.a (FP.ix FP.RN.tmp (FP.C 0)),
            .assign FP.RN.b (FP.ix FP.RN.tmp (FP.C 1)), .assign FP.RN.got (FP.C 1)]),
        .assign FP.RN.att (.add (FP.V FP.RN.att) (FP.C 1))])
    (J := DrawInvR n (Caps.prog pp n.C.P.N) k0) (view := drawViewR n)
    (fun f' => drawPcapR n - (f'.getSc FP.RN.att).toNat) (drawStep (1 - s) U) cont
    (fun v _ => Dist.valid_map _ (Dist.valid_timeout (by linarith) (by linarith) hUv))
    hguard hμ0
    (fun f' hJ' hc => rdraw_body pp hE hpp n rfl hQ hns k0 f' hJ' hc)
    (drawPcapR n) f2 hJ2 (by rw [hatt2]; simp)
  rw [hv2] at hmain
  refine Stage.congr (Stage.mono (Stage.map_view hmain Prod.fst) ?_) ?_ ?_
  · exact fun f' h => ⟨h.1, h.2.1, h.2.2.1⟩
  · rw [hbox]
    exact Dist.valid_timeout (pow_nonneg (by linarith) _) (pow_le_one₀ (by linarith)
      (by linarith)) hUv
  · rw [hbox]
    exact timeout_iter_eq (1 - s) U (drawPcapR n)

end IntegerFactorization
