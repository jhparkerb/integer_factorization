import IntegerFactorization.Sec6.DescentLawRootBase
import IntegerFactorization.Sec6.DescentLawNode

/-!
# The accepting branch of `DescentTree` (program-semantics work, Sec. 6)

`rootAcceptS` (Sec6/FactorProgramProcs.lean) realizes `DescCtx.rootAcceptG` with the recursive
calls (`AlgNode(1, p₁, a₀ b₀⁻¹ mod p₁; [(a₀, n_alg, n′_alg)])`, sign `+1`, fuel `J`) by the
induction hypothesis. Layout:

```
rootAcceptS = factorPos(n′_alg) -> facC2;  ycp := Y₂;  cdS := c_{1,d};         -- rootPre
              kids := childPrimes(B, ycp, cdS; facC)                            -- (n_alg factored)
              H := [a, b, n_alg, n′_alg]; rels := []; tag := 0; s2 := 0; sig2 := 1; fuel2 := J
              for t < |kids|: if tag = 0 then (p := kids[t]; childCallS H)      -- rootLoop
              output by (tag, g, rels)                                          -- rootEnd
```
The root analogue of `Sec6/DescentLawAccept.lean` (`accept_stage`): the loop is over `kids`
(primes only: the side is the constant `s2 = 0`, the sign `sig2 = 1`), the history register is
`H` (not `H2`), the registers `side`, `sig` are not set.
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-- The law after the root trial loop, as a function of the loop's outcome. -/
noncomputable def finKR (r : RC) (cp : Caps) : DOut ((ℤ × ℤ) × ℤ) → Dist (List ℤ)
  | .fail => Dist.pure [0]
  | .split g => Dist.pure [1, (g : ℤ)]
  | .ok x => ((r.X.rootAcceptG (r.X.algNodeCap cp r.C.P.J) x).map encodeDOut)


/-! ### The children loop of the root -/

/-- The registers of the children loop that the loop never changes (`side`, `sig` are not set
at the root; `s2 = 0` and `sig2 = 1` are the constants of the root's children: side `1`, sign
`+1`). `kp` is the list of children, `kids = kp` as integers. -/
def KCR (X : DescCtx) (q₀ : ℕ) (w : ℤ × ℤ) (nr : ℤ) (H' : List HEntry) (fuel : ℕ)
    (kp : List ℕ) (f : Frame) : Prop :=
  f.getAr FP.RN.kids = kp.map (fun p : ℕ => (p : ℤ)) ∧ f.getSc FP.RN.N = X.C.P.N ∧
  f.getSc FP.RN.a = w.1 ∧ f.getSc FP.RN.b = w.2 ∧ f.getSc FP.RN.fuel2 = fuel ∧
  f.getAr FP.RN.H = FP.histWord H' ∧
  f.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂ ∧
  f.getAr FP.RN.prm = FP.paramWord X.C.P ∧
  f.getSc FP.RN.s2 = 0 ∧ f.getSc FP.RN.sig2 = 1 ∧ f.getSc FP.RN.nrat = nr

def kcrSc : List ℕ :=
  [FP.RN.N, FP.RN.a, FP.RN.b, FP.RN.fuel2, FP.RN.s2, FP.RN.sig2, FP.RN.nrat]
def kcrAr : List ℕ := [FP.RN.kids, FP.RN.H, FP.RN.ctx, FP.RN.prm]

theorem KCR.pres {X : DescCtx} {q₀ : ℕ} {w : ℤ × ℤ} {nr : ℤ} {H' : List HEntry}
    {fuel : ℕ} {kp : List ℕ} {f f' : Frame} {ss as : List ℕ}
    (h : KCR X q₀ w nr H' fuel kp f) (hp : Pres ss as f f')
    (hs : ∀ x ∈ kcrSc, x ∉ ss) (ha : ∀ a ∈ kcrAr, a ∉ as) : KCR X q₀ w nr H' fuel kp f' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp.2 _ (ha _ (by simp [kcrAr]))]; exact h1
  · rw [hp.1 _ (hs _ (by simp [kcrSc]))]; exact h2
  · rw [hp.1 _ (hs _ (by simp [kcrSc]))]; exact h3
  · rw [hp.1 _ (hs _ (by simp [kcrSc]))]; exact h4
  · rw [hp.1 _ (hs _ (by simp [kcrSc]))]; exact h5
  · rw [hp.2 _ (ha _ (by simp [kcrAr]))]; exact h6
  · rw [hp.2 _ (ha _ (by simp [kcrAr]))]; exact h7
  · rw [hp.2 _ (ha _ (by simp [kcrAr]))]; exact h8
  · rw [hp.1 _ (hs _ (by simp [kcrSc]))]; exact h9
  · rw [hp.1 _ (hs _ (by simp [kcrSc]))]; exact h10
  · rw [hp.1 _ (hs _ (by simp [kcrSc]))]; exact h11

/-- `KCR` and the loop counter unchanged. -/
abbrev KCtR (X : DescCtx) (q₀ : ℕ) (w : ℤ × ℤ) (nr : ℤ) (H' : List HEntry) (fuel : ℕ)
    (kp : List ℕ) (f f' : Frame) : Prop :=
  KCR X q₀ w nr H' fuel kp f' ∧ f'.getSc FP.RN.t = f.getSc FP.RN.t

section Accept

variable (pp : ParamProgs)

theorem stage_childCallR (pp : ParamProgs) (X : DescCtx) (q₀ : ℕ) (ι : Side) (σ : ℤ) (fuel : ℕ)
    (w : ℤ × ℤ) (nr : ℤ) (cp : Caps) (H' : List HEntry) (kp : List ℕ)
    (hpg : (PR pp).getD FP.Idx.gcd .skip = FP.gcdS)
    (hpm : (PR pp).getD FP.Idx.modInv .skip = FP.modInvS)
    (hrecV : ∀ ι' q' rq' H' σ', (X.algNodeCap cp fuel ι' q' rq' H' σ').Valid)
    (IH : ∀ ι' q' rq' H'' σ', QOK X.C.P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame X.C q₀ X.c₁ X.c₂ ι' q' rq' H'' σ' fuel).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0) ((X.algNodeCap cp fuel ι' q' rq' H'' σ').map encodeAlgOut))
    (k : Side × ℕ) (hk : QOK X.C.P k.2 (DescCtx.childRes k.2 w)) (f : Frame)
    (hKC : KCR X q₀ w nr H' fuel kp f) (ht : f.getSc FP.RN.tag = 0)
    (hp : f.getSc FP.RN.p = k.2) (hs2 : f.getSc FP.RN.s2 = encodeSide k.1)
    (hsig : f.getSc FP.RN.sig2 = if k.1 = ι then -σ else σ) :
    Stage (PR pp) (FP.childCallS FP.RN.H) f (KCtR X q₀ w nr H' fuel kp f) rsView
      (stepL (kidLaw X cp fuel ι σ w H') k (rsView f)) := by
  classical
  have hF : (kidLaw X cp fuel ι σ w H' k).Valid := X.valid_childGate _ _ (hrecV _ _ _ _ _)
  have hrs : rsView f = .ok (f.getAr FP.RN.rels) := by simp [rsView, ht]
  have hKCN := hKC.2.1
  have hvalid : (stepL (kidLaw X cp fuel ι σ w H') k (rsView f)).Valid := by
    rw [hrs]; exact Dist.valid_map _ hF
  -- gcd(p, N)
  have d1 := gcdCall_law (procs := PR pp) hpg f FP.RN.p FP.RN.N FP.RN.tmp
  set f1 := f.setAr FP.RN.tmp [((Int.gcd (f.getSc FP.RN.p) (f.getSc FP.RN.N) : ℕ) : ℤ)] with hf1
  have d2 := DetE.assign (procs := PR pp) FP.RN.g (FP.ix FP.RN.tmp (FP.C 0)) f1
  set f2 := f1.setSc FP.RN.g (evalE f1 (FP.ix FP.RN.tmp (FP.C 0))) with hf2
  have hgcd : Int.gcd (f.getSc FP.RN.p) (f.getSc FP.RN.N) = Nat.gcd k.2 X.C.P.N := by
    rw [hp, hKCN]; exact Int.gcd_natCast_natCast _ _
  have hg2 : f2.getSc FP.RN.g = ((Nat.gcd k.2 X.C.P.N : ℕ) : ℤ) := by
    simp [hf2, hf1, evalE, FP.ix, FP.C, hgcd]
  have P2 : Pres [FP.RN.g] [FP.RN.tmp] f f2 :=
    ((Pres.setAr FP.RN.tmp _ f).trans (Pres.setSc FP.RN.g _ f1)).mono (by simp) (by simp)
  have hN2 : f2.getSc FP.RN.N = X.C.P.N := by rw [P2.1 _ (by decide)]; exact hKCN
  have hp2 : f2.getSc FP.RN.p = k.2 := by rw [P2.1 _ (by decide)]; exact hp
  have ht2 : f2.getSc FP.RN.tag = 0 := by rw [P2.1 _ (by decide)]; exact ht
  have KC2 : KCR X q₀ w nr H' fuel kp f2 :=
    hKC.pres P2 (by decide) (by decide)
  have hrs2 : rsView f2 = .ok (f2.getAr FP.RN.rels) := by simp [rsView, ht2]
  have hrels2 : f2.getAr FP.RN.rels = f.getAr FP.RN.rels := P2.2 _ (by decide)
  unfold FP.childCallS
  refine Stage.seqs_det (procs := PR pp) [_] (by simp)
    [FP.callA FP.Idx.gcd [FP.RN.p, FP.RN.N] FP.RN.tmp,
     .assign FP.RN.g (FP.ix FP.RN.tmp (FP.C 0))] (f' := f2) ⟨f1, d1, f2, d2, rfl⟩ ?_
  refine Stage.ite ?_
  have hb2 : f2.getSc FP.RN.b = w.2 := by rw [P2.1 _ (by decide)]; exact hKC.2.2.2.1
  have hKCt : ∀ (c : ℤ), KCR X q₀ w nr H' fuel kp
      (f2.setSc FP.RN.tag (evalE f2 (FP.C c))) ∧
      (f2.setSc FP.RN.tag (evalE f2 (FP.C c))).getSc FP.RN.t = f.getSc FP.RN.t := fun c =>
    ⟨KC2.pres (Pres.setSc FP.RN.tag _ f2) (by decide) (by decide),
      by rw [Frame.getSc_setSc, if_neg (by decide), P2.1 _ (by decide)]⟩
  by_cases hA : 1 < Nat.gcd k.2 X.C.P.N ∧ Nat.gcd k.2 X.C.P.N < X.C.P.N
  · have hc : evalE f2 (FP.btw (.const 1) (.var FP.RN.g) (.var FP.RN.N)) ≠ 0 := by
      rw [evalE_btwA, hg2, hN2]; exact ⟨by exact_mod_cast hA.1, by exact_mod_cast hA.2⟩
    rw [ite_eq_left hc]
    have hlaw : stepL (kidLaw X cp fuel ι σ w H') k (rsView f) =
        Dist.pure (RS.split ((Nat.gcd k.2 X.C.P.N : ℕ) : ℤ)) := by
      rw [hrs]; simp [stepL, kidLaw, DescCtx.childGate, hA, encR, stepRS]
    rw [hlaw]
    have hdet := Stage.det (procs := PR pp) (J := KCtR X q₀ w nr H' fuel kp f) rsView
      (DetE.assign (procs := PR pp) FP.RN.tag (FP.C 3) f2) (hKCt 3)
    have e : rsView (f2.setSc FP.RN.tag (evalE f2 (FP.C 3))) =
        RS.split ((Nat.gcd k.2 X.C.P.N : ℕ) : ℤ) := by
      simp [rsView, evalE, FP.C, hg2]
    rw [e] at hdet; exact hdet
  have hc : ¬ evalE f2 (FP.btw (.const 1) (.var FP.RN.g) (.var FP.RN.N)) ≠ 0 := by
    rw [evalE_btwA, hg2, hN2]
    rintro ⟨h1, h2⟩
    exact hA ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  rw [ite_eq_right hc]
  refine Stage.ite ?_
  by_cases hB : Nat.gcd k.2 X.C.P.N = X.C.P.N
  · have hc : evalE f2 (.eq (.var FP.RN.g) (.var FP.RN.N)) ≠ 0 := by
      rw [evalE_eqvA, hg2, hN2]; exact_mod_cast hB
    rw [ite_eq_left hc]
    have hlaw : stepL (kidLaw X cp fuel ι σ w H') k (rsView f) = Dist.pure RS.fail := by
      rw [hrs]; simp [stepL, kidLaw, DescCtx.childGate, hA, hB, encR, stepRS]
    rw [hlaw]
    have hdet := Stage.det (procs := PR pp) (J := KCtR X q₀ w nr H' fuel kp f) rsView
      (DetE.assign (procs := PR pp) FP.RN.tag (FP.C 1) f2) (hKCt 1)
    have e : rsView (f2.setSc FP.RN.tag (evalE f2 (FP.C 1))) = RS.fail := by
      simp [rsView, evalE, FP.C]
    rw [e] at hdet; exact hdet
  have hc : ¬ evalE f2 (.eq (.var FP.RN.g) (.var FP.RN.N)) ≠ 0 := by
    rw [evalE_eqvA, hg2, hN2]; intro h; exact hB (by exact_mod_cast h)
  rw [ite_eq_right hc]
  refine Stage.ite ?_
  by_cases hC : (k.2 : ℤ) ∣ w.2
  · have hc : evalE f2 (.eq (.mod (FP.V FP.RN.b) (FP.V FP.RN.p)) (FP.C 0)) ≠ 0 := by
      simp [evalE, FP.V, FP.C, hb2, hp2, Int.emod_emod_of_dvd, Int.dvd_iff_emod_eq_zero.1 hC]
    rw [ite_eq_left hc]
    have hlaw : stepL (kidLaw X cp fuel ι σ w H') k (rsView f) = Dist.pure RS.fail := by
      rw [hrs]; simp [stepL, kidLaw, DescCtx.childGate, hA, hB, hC, encR, stepRS]
    rw [hlaw]
    have hdet := Stage.det (procs := PR pp) (J := KCtR X q₀ w nr H' fuel kp f) rsView
      (DetE.assign (procs := PR pp) FP.RN.tag (FP.C 1) f2) (hKCt 1)
    have e : rsView (f2.setSc FP.RN.tag (evalE f2 (FP.C 1))) = RS.fail := by
      simp [rsView, evalE, FP.C]
    rw [e] at hdet; exact hdet
  have hc : ¬ evalE f2 (.eq (.mod (FP.V FP.RN.b) (FP.V FP.RN.p)) (FP.C 0)) ≠ 0 := by
    simp only [evalE, FP.V, FP.C, hb2, hp2]
    intro h
    exact hC (Int.dvd_iff_emod_eq_zero.2 (by simpa using h))
  rw [ite_eq_right hc]
  have hpr : k.2.Prime := hk.1
  have hCn : ¬ (k.2 : ℤ) ∣ w.2 := hC
  have hp1 : 1 ≤ f2.getSc FP.RN.p := by rw [hp2]; exact_mod_cast hpr.one_lt.le
  have hg : Int.gcd (f2.getSc FP.RN.b) (f2.getSc FP.RN.p) = 1 := by
    rw [hb2, hp2]; exact gcd_one_of_not_dvd _ _ hpr hCn
  have d3 := modInvCall_law (procs := PR pp) hpm f2 FP.RN.b FP.RN.p FP.RN.tmp hp1 hg
  set f3 := f2.setAr FP.RN.tmp
    [((((f2.getSc FP.RN.b : ℤ) : ZMod (f2.getSc FP.RN.p).toNat)⁻¹).val : ℤ)] with hf3
  have d4 := DetE.assign (procs := PR pp) FP.RN.cr
    (.mod (.mul (.mod (FP.V FP.RN.a) (FP.V FP.RN.p)) (FP.ix FP.RN.tmp (FP.C 0))) (FP.V FP.RN.p)) f3
  have ha2 : f2.getSc FP.RN.a = w.1 := by rw [P2.1 _ (by decide)]; exact hKC.2.2.1
  have hcr : evalE f3 (.mod (.mul (.mod (FP.V FP.RN.a) (FP.V FP.RN.p))
      (FP.ix FP.RN.tmp (FP.C 0))) (FP.V FP.RN.p)) = (DescCtx.childRes k.2 w : ℕ) := by
    have e1 : f3.getSc FP.RN.a = w.1 := by simp [hf3, ha2]
    have e2 : f3.getSc FP.RN.p = k.2 := by simp [hf3, hp2]
    simp only [evalE, FP.V, FP.C, FP.ix, e1, e2]
    simp only [hf3, Frame.getAr_setAr, ite_true, List.getD_cons_zero, Int.toNat_zero]
    have := crval w.1 w.2 (k.2 : ℤ) k.2 rfl hpr
    rw [hb2, hp2]
    exact this
  rw [hcr] at d4
  set f4 := f3.setSc FP.RN.cr ((DescCtx.childRes k.2 w : ℕ) : ℤ) with hf4
  have P4 : Pres [FP.RN.g, FP.RN.cr] [FP.RN.tmp] f f4 :=
    ((P2.trans (Pres.setAr FP.RN.tmp _ f2)).trans (Pres.setSc FP.RN.cr _ f3)).mono
      (by simp) (by simp)
  have KC4 : KCR X q₀ w nr H' fuel kp f4 := hKC.pres P4 (by decide) (by decide)
  have ht4 : f4.getSc FP.RN.tag = 0 := by rw [P4.1 _ (by decide)]; exact ht
  have hrels4 : f4.getAr FP.RN.rels = f.getAr FP.RN.rels := P4.2 _ (by decide)
  have s2' : f4.getSc FP.RN.s2 = encodeSide k.1 := by rw [P4.1 _ (by decide)]; exact hs2
  have p' : f4.getSc FP.RN.p = k.2 := by rw [P4.1 _ (by decide)]; exact hp
  have cr' : f4.getSc FP.RN.cr = (DescCtx.childRes k.2 w : ℕ) := by simp [hf4]
  have sig2' : f4.getSc FP.RN.sig2 = if k.1 = ι then -σ else σ := by
    rw [P4.1 _ (by decide)]; exact hsig
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ := KC4
  have hcf : calleeFrame f4 [FP.RN.s2, FP.RN.p, FP.RN.cr, FP.RN.sig2, FP.RN.fuel2]
      [FP.RN.nil, FP.RN.ctx, FP.RN.H, FP.RN.prm] =
      (algFrame X.C q₀ X.c₁ X.c₂ k.1 k.2 (DescCtx.childRes k.2 w) H'
        (if k.1 = ι then -σ else σ) fuel).setAr 0 (f4.getAr FP.RN.nil) := by
    simp only [calleeFrame, algFrame, Frame.setAr, List.map_cons, List.map_nil, setPad]
    simp [s2', p', cr', sig2', c5, c7, c6, c8]
  have hIH := IH k.1 k.2 (DescCtx.childRes k.2 w) H' (if k.1 = ι then -σ else σ) hk
    (f4.getAr FP.RN.nil)
  have hcall := Stage.call_out (procs := PR pp) (p := FP.Idx.algNode)
    (args := [FP.RN.s2, FP.RN.p, FP.RN.cr, FP.RN.sig2, FP.RN.fuel2])
    (arrArgs := [FP.RN.nil, FP.RN.ctx, FP.RN.H, FP.RN.prm]) (o := FP.RN.cres) (fr := f4)
    (by rw [hcf]; exact hIH)
  have hFk : kidLaw X cp fuel ι σ w H' k = (X.algNodeCap cp fuel k.1 k.2
      (DescCtx.childRes k.2 w) H' (if k.1 = ι then -σ else σ)) := by
    simp [kidLaw, DescCtx.childGate, hA, hB, hC]
  have hmain : Stage (PR pp) (FP.seqs [
      .call FP.Idx.algNode [FP.RN.s2, FP.RN.p, FP.RN.cr, FP.RN.sig2, FP.RN.fuel2]
        [FP.RN.nil, FP.RN.ctx, FP.RN.H, FP.RN.prm] [] [FP.RN.cres],
      .ite (.eq (FP.ix FP.RN.cres (FP.C 0)) (FP.C 0)) (.assign FP.RN.tag (FP.C 1))
        (.ite (.eq (FP.ix FP.RN.cres (FP.C 0)) (FP.C 1))
          (.seq (.assign FP.RN.g (FP.ix FP.RN.cres (FP.C 1))) (.assign FP.RN.tag (FP.C 3)))
          (FP.appendRange FP.RN.rels FP.RN.cres FP.RN.i (FP.C 1) (.len FP.RN.cres)))])
      f4 (KCtR X q₀ w nr H' fuel kp f) rsView
      (((X.algNodeCap cp fuel k.1 k.2 (DescCtx.childRes k.2 w) H'
        (if k.1 = ι then -σ else σ)).map encodeAlgOut).bind
        fun v => Dist.pure (psi (f.getAr FP.RN.rels) v)) := by
    refine Stage.seq (K := fun v => Dist.pure (psi (f.getAr FP.RN.rels) v))
      (fun _ => Dist.valid_pure _) hcall ?_
    rintro f' ⟨l, rfl⟩
    have ht' : (f4.setAr FP.RN.cres l).getSc FP.RN.tag = 0 := by simp [ht4]
    obtain ⟨f'', hd, hv, hp⟩ := det_childEnd (procs := PR pp) (f4.setAr FP.RN.cres l) l
      (by simp) ht'
    have hPf : Pres ([] ++ [FP.RN.tag, FP.RN.g, FP.RN.i]) ([FP.RN.cres] ++ [FP.RN.rels])
        f4 f'' := (Pres.setAr FP.RN.cres l f4).trans hp
    have hKC' : KCR X q₀ w nr H' fuel kp f'' ∧ f''.getSc FP.RN.t = f.getSc FP.RN.t := by
      refine ⟨KCR.pres ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11⟩ hPf (by decide)
        (by decide), ?_⟩
      rw [hPf.1 _ (by decide), P4.1 _ (by decide)]
    have hr' : (f4.setAr FP.RN.cres l).getAr FP.RN.rels = f.getAr FP.RN.rels := by
      rw [Frame.getAr_setAr, if_neg (by decide), hrels4]
    have hdet := Stage.det (procs := PR pp) (J := KCtR X q₀ w nr H' fuel kp f) rsView
      hd hKC'
    rw [hv, hr'] at hdet
    show Stage _ _ _ _ _ (Dist.pure (psi (f.getAr FP.RN.rels)
      ((f4.setAr FP.RN.cres l).getAr FP.RN.cres)))
    rw [Frame.getAr_setAr, if_pos rfl]
    exact hdet
  refine Stage.seqs_det (procs := PR pp) _ (by simp)
    [FP.callA FP.Idx.modInv [FP.RN.b, FP.RN.p] FP.RN.tmp, .assign FP.RN.cr _]
    (f' := f4) ⟨f3, d3, f4, d4, rfl⟩ ?_
  refine (hmain.congr hvalid ?_)
  intro φ
  rw [hrs]
  simp only [stepL, hFk, Dist.expect_bind, Dist.expect_map, Dist.expect_pure, Function.comp_def]
  refine Dist.expect_congr fun o _ => ?_
  rw [psi_enc]


/-! ### The program text of `rootAcceptS`, split -/

open FP FP.RN in
/-- The statements of `rootAcceptS` before the children loop. -/
def rootAcceptPre : List Stmt := [
    callA Idx.factorPos [nalg2] facC2,
    yAtS ycp (C 2), .assign cdS (cdE (C 0)),
    .call Idx.childPrimes [B, ycp, cdS] [nil, facC] [] [kids],
    .clear H, .push H (V a), .push H (V b), .push H (V nalg), .push H (V nalg2),
    .clear rels, .assign tag (C 0),
    .assign s2 (C 0), .assign sig2 (C 1), .assign fuel2 (V J)]

open FP FP.RN in
/-- The body of the children loop. -/
def rootAcceptBody : Stmt :=
  when (.eq (V tag) (C 0)) (.seq (.assign p (ix kids (V t))) (childCallS H))

open FP FP.RN in
/-- The children loop. -/
def rootAcceptLoop : Stmt := forS t (C 0) (.len kids) rootAcceptBody

open FP FP.RN in
/-- The output after the children loop. -/
def rootAcceptEnd : Stmt :=
  .ite (.eq (V tag) (C 0)) (.seq (setOut [C 2, V a, V b, V nrat]) (appendA 0 rels i))
    (.ite (.eq (V tag) (C 3)) (setOut [C 1, V g]) (setOut [C 0]))

theorem rootAcceptS_eq :
    FP.rootAcceptS = FP.seqs (rootAcceptPre ++ [rootAcceptLoop, rootAcceptEnd]) := rfl

/-! ### The model of the root's children loop -/

/-- The children of the root. -/
noncomputable def kidsR (r : RC) (x : (ℤ × ℤ) × ℤ) : List ℕ :=
  DescCtx.childPrimes (r.X.fs .one x.1) r.C.P.B (r.C.P.Y 2) (r.X.cds .one)

/-- The history of the root's children. -/
def histR (r : RC) (x : (ℤ × ℤ) × ℤ) : List HEntry := [(x.1, r.X.fs .one x.1, r.X.fs .two x.1)]

/-- The output word after the loop, from the loop state. -/
def postWR (x : (ℤ × ℤ) × ℤ) : RS → List ℤ
  | .fail => [0]
  | .split g => [1, g]
  | .ok ws => [2, x.1.1, x.1.2, x.2] ++ ws

/-- The output word from the state `.ok ws` and the outcome `o` of the remaining children. -/
def gWR (x : (ℤ × ℤ) × ℤ) (ws : List ℤ) : DOut (List NodeRec) → List ℤ
  | .fail => [0]
  | .split g => [1, (g : ℤ)]
  | .ok rs => [2, x.1.1, x.1.2, x.2] ++ ws ++ rs.flatMap encodeNodeRec

theorem LLR_expect (F : Side × ℕ → Dist (DOut (List NodeRec))) (x : (ℤ × ℤ) × ℤ)
    (l : List (Side × ℕ)) :
    ∀ (ws : List ℤ) (φ : List ℤ → ℝ),
      (LL F (.ok ws) l).expect (fun s => φ (postWR x s)) =
        (DOut.seqList l F).expect (fun o => φ (gWR x ws o)) := by
  induction l with
  | nil => intro ws φ; simp [LL, DOut.seqList, gWR, postWR]
  | cons k l ih =>
    intro ws φ
    rw [LL, Dist.expect_bind]
    simp only [DOut.seqList, DOut.bindD]
    conv_rhs => rw [Dist.expect_bind]
    simp only [stepL, Dist.expect_map, Function.comp_def]
    refine Dist.expect_congr fun o _ => ?_
    cases o with
    | fail =>
      simp only [encR, stepRS]
      rw [expect_LL_stuck F .fail (by simp) l]
      simp [postWR, gWR]
    | split g =>
      simp only [encR, stepRS]
      rw [expect_LL_stuck F (.split g) (by simp) l]
      simp [postWR, gWR]
    | ok r' =>
      simp only [encR, stepRS]
      rw [ih]
      simp only [Dist.expect_bind]
      refine Dist.expect_congr fun o' _ => ?_
      cases o' <;> simp [gWR, List.flatMap_append, List.append_assoc]

theorem seqList_map {γ δ : Type} (g : γ → δ) (F : δ → Dist (DOut (List NodeRec))) :
    ∀ l : List γ, DOut.seqList (l.map g) F = DOut.seqList l (fun a => F (g a)) := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => simp [DOut.seqList, ih]

/-- **The model of the loop matches `rootAcceptG`.** -/
theorem LLR_final (r : RC) (cp : Caps) (x : (ℤ × ℤ) × ℤ) :
    Dist.EqE ((LL (kidLaw r.X cp r.C.P.J .two 1 x.1 (histR r x)) (.ok [])
        ((kidsR r x).map fun p => (Side.one, p))).bind fun s => Dist.pure (postWR x s))
      (finKR r cp (.ok x)) := by
  intro φ
  rw [Dist.expect_bind]
  simp only [Dist.expect_pure]
  rw [LLR_expect, seqList_map]
  unfold finKR DescCtx.rootAcceptG
  simp only [Dist.expect_map, DOut.bindD, Dist.expect_bind, Function.comp_def]
  refine Dist.expect_congr fun o _ => ?_
  cases o <;> simp [gWR, encodeDOut, encodeDescRel, kidLaw, histR, kidsR, DescCtx.childGate]

/-! ### The loop -/

theorem flatMap_singleton_getD (kp : List ℕ) (t₀ : ℕ) (ht₀ : t₀ < kp.length) :
    (kp.map (fun p : ℕ => (p : ℤ))).getD t₀ 0 = (kp[t₀] : ℤ) := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem ht₀]

/-- **One iteration of the root's children loop** (`rootAcceptBody; t := t + 1`) at the child
`kp[t₀]` (`s2 = 0`: side `1`; the sign is `sig2 = 1`, that is `ι = 2`, `σ = 1`). -/
theorem stage_iterR (X : DescCtx) (q₀ : ℕ) (w : ℤ × ℤ) (nr : ℤ) (fuel : ℕ) (cp : Caps)
    (H' : List HEntry) (kp : List ℕ)
    (hpg : (PR pp).getD FP.Idx.gcd .skip = FP.gcdS)
    (hpm : (PR pp).getD FP.Idx.modInv .skip = FP.modInvS)
    (hQ : ∀ p ∈ kp, QOK X.C.P p (DescCtx.childRes p w))
    (hrecV : ∀ ι' q' rq' H' σ', (X.algNodeCap cp fuel ι' q' rq' H' σ').Valid)
    (IH : ∀ ι' q' rq' H'' σ', QOK X.C.P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame X.C q₀ X.c₁ X.c₂ ι' q' rq' H'' σ' fuel).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0) ((X.algNodeCap cp fuel ι' q' rq' H'' σ').map encodeAlgOut))
    (t₀ : ℕ) (ht₀ : t₀ < kp.length) (f : Frame) (hKC : KCR X q₀ w nr H' fuel kp f)
    (ht : f.getSc FP.RN.t = t₀) :
    Stage (PR pp) (.seq rootAcceptBody (.assign FP.RN.t (.add (.var FP.RN.t) (.const 1)))) f
      (fun f' => KCR X q₀ w nr H' fuel kp f' ∧ f'.getSc FP.RN.t = t₀ + 1) rsView
      (stepL (kidLaw X cp fuel .two 1 w H') (Side.one, kp[t₀]) (rsView f)) := by
  classical
  set p := kp[t₀] with hpdef
  have hkQ : QOK X.C.P p (DescCtx.childRes p w) := hQ p (List.getElem_mem ht₀)
  set k : Side × ℕ := (Side.one, p) with hk
  have hF : (kidLaw X cp fuel .two 1 w H' k).Valid := X.valid_childGate _ _ (hrecV _ _ _ _ _)
  have hvalid : (stepL (kidLaw X cp fuel .two 1 w H') k (rsView f)).Valid := by
    unfold stepL
    cases rsView f with
    | fail => exact Dist.valid_pure _
    | split g => exact Dist.valid_pure _
    | ok ws => exact Dist.valid_map _ hF
  have hbody : Stage (PR pp) rootAcceptBody f
      (fun f' => KCR X q₀ w nr H' fuel kp f' ∧ f'.getSc FP.RN.t = t₀) rsView
      (stepL (kidLaw X cp fuel .two 1 w H') k (rsView f)) := by
    unfold rootAcceptBody FP.when
    refine Stage.ite ?_
    by_cases ht0 : f.getSc FP.RN.tag = 0
    · have hc : evalE f (.eq (FP.V FP.RN.tag) (FP.C 0)) ≠ 0 := by
        simp [evalE, FP.V, FP.C, ht0]
      rw [ite_eq_left hc]
      have e1 : evalE f (FP.ix FP.RN.kids (FP.V FP.RN.t)) = (p : ℤ) := by
        simp only [evalE, FP.ix, FP.V, hKC.1, ht]
        have : ((t₀ : ℤ)).toNat = t₀ := Int.toNat_natCast t₀
        rw [this]
        exact flatMap_singleton_getD kp t₀ ht₀
      have d1 := DetE.assign (procs := PR pp) FP.RN.p (FP.ix FP.RN.kids (FP.V FP.RN.t)) f
      rw [e1] at d1
      set f1 := f.setSc FP.RN.p (p : ℤ) with hf1
      have P1 : Pres [FP.RN.p] [] f f1 := Pres.setSc _ _ _
      have KC1 : KCR X q₀ w nr H' fuel kp f1 := hKC.pres P1 (by decide) (by decide)
      have ht1 : f1.getSc FP.RN.tag = 0 := by rw [P1.1 _ (by decide)]; exact ht0
      have hp1 : f1.getSc FP.RN.p = k.2 := by simp [hf1, hk]
      have hs2 : f1.getSc FP.RN.s2 = encodeSide k.1 := by
        rw [P1.1 _ (by decide)]; exact hKC.2.2.2.2.2.2.2.2.1
      have hsg : f1.getSc FP.RN.sig2 = if k.1 = Side.two then -1 else 1 := by
        rw [P1.1 _ (by decide), hKC.2.2.2.2.2.2.2.2.2.1, hk]
        simp
      have hrs1 : rsView f1 = rsView f := by
        simp only [rsView]
        rw [P1.1 FP.RN.tag (by decide), P1.1 FP.RN.g (by decide), P1.2 FP.RN.rels (by decide)]
      have hcc := stage_childCallR pp X q₀ .two 1 fuel w nr cp H' kp hpg hpm hrecV IH k hkQ f1
        KC1 ht1 hp1 hs2 hsg
      rw [hrs1] at hcc
      refine Stage.seq_det d1 ?_
      exact hcc.mono (fun f' hf' => ⟨hf'.1, by rw [hf'.2, P1.1 _ (by decide)]; exact ht⟩)
    · have hc : ¬ evalE f (.eq (FP.V FP.RN.tag) (FP.C 0)) ≠ 0 := by
        simp [evalE, FP.V, FP.C, ht0]
      rw [ite_eq_right hc]
      have hnot : ∀ ws, rsView f ≠ RS.ok ws := by
        intro ws h
        by_cases h3 : f.getSc FP.RN.tag = 3 <;> simp [rsView, ht0, h3] at h
      rw [stepL_notok _ _ _ hnot]
      exact Stage.det (procs := PR pp) rsView (lawEx_skip (PR pp) f) ⟨hKC, ht⟩
  have hfull := Stage.seq (K := fun s => Dist.pure s) (fun _ => Dist.valid_pure _) hbody
    (fun f' hf' => by
      have hd := Stage.det (procs := PR pp)
        (J := fun f'' => KCR X q₀ w nr H' fuel kp f'' ∧ f''.getSc FP.RN.t = t₀ + 1) rsView
        (DetE.assign (procs := PR pp) FP.RN.t (.add (.var FP.RN.t) (.const 1)) f')
        ⟨hf'.1.pres (Pres.setSc FP.RN.t _ f') (by decide) (by decide), by
          simp [evalE, hf'.2]⟩
      have e : rsView (f'.setSc FP.RN.t (evalE f' (.add (.var FP.RN.t) (.const 1)))) =
          rsView f' := by
        simp (config := {decide := true}) [rsView]
      rw [e] at hd
      exact hd)
  exact hfull.congr hvalid (eqE_bind_pure _)

/-- **The root's children loop** (`rootAcceptLoop`) from the running state. -/
theorem stage_loopR (X : DescCtx) (q₀ : ℕ) (w : ℤ × ℤ) (nr : ℤ) (fuel : ℕ) (cp : Caps)
    (H' : List HEntry) (kp : List ℕ)
    (hpg : (PR pp).getD FP.Idx.gcd .skip = FP.gcdS)
    (hpm : (PR pp).getD FP.Idx.modInv .skip = FP.modInvS)
    (hQ : ∀ p ∈ kp, QOK X.C.P p (DescCtx.childRes p w))
    (hrecV : ∀ ι' q' rq' H' σ', (X.algNodeCap cp fuel ι' q' rq' H' σ').Valid)
    (IH : ∀ ι' q' rq' H'' σ', QOK X.C.P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame X.C q₀ X.c₁ X.c₂ ι' q' rq' H'' σ' fuel).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0) ((X.algNodeCap cp fuel ι' q' rq' H'' σ').map encodeAlgOut))
    (f : Frame) (hKC : KCR X q₀ w nr H' fuel kp f) :
    Stage (PR pp) rootAcceptLoop f (fun f' => KCR X q₀ w nr H' fuel kp f') rsView
      (LL (kidLaw X cp fuel .two 1 w H') (rsView f) (kp.map fun p => (Side.one, p))) := by
  have hF : ∀ k, (kidLaw X cp fuel .two 1 w H' k).Valid := fun k =>
    X.valid_childGate _ _ (hrecV _ _ _ _ _)
  have hlen : ∀ f', KCR X q₀ w nr H' fuel kp f' →
      evalE f' (.len FP.RN.kids) = (kp.length : ℤ) := by
    intro f' h
    simp [evalE, h.1]
  have key : ∀ (n : ℕ) (t₀ : ℕ) (f' : Frame), kp.length - t₀ = n → t₀ ≤ kp.length →
      KCR X q₀ w nr H' fuel kp f' → f'.getSc FP.RN.t = t₀ →
      Stage (PR pp) (.while (.lt (.var FP.RN.t) (.len FP.RN.kids))
        (.seq rootAcceptBody (.assign FP.RN.t (.add (.var FP.RN.t) (.const 1))))) f'
        (fun f'' => KCR X q₀ w nr H' fuel kp f'') rsView
        (LL (kidLaw X cp fuel .two 1 w H') (rsView f')
          ((kp.drop t₀).map fun p => (Side.one, p))) := by
    intro n
    induction n with
    | zero =>
      intro t₀ f' hn ht hKC' hT
      have h0 : t₀ = kp.length := by omega
      have hc : evalE f' (.lt (.var FP.RN.t) (.len FP.RN.kids)) = 0 := by
        have h2 := hlen f' hKC'
        simp only [evalE] at h2
        simp [evalE, hT, h0, h2]
      have := Stage.while_exit (procs := PR pp)
        (body := .seq rootAcceptBody (.assign FP.RN.t (.add (.var FP.RN.t) (.const 1))))
        (J := fun f'' => KCR X q₀ w nr H' fuel kp f'') rsView hc hKC'
      rw [h0, List.drop_length]
      simpa [LL] using this
    | succ n ih =>
      intro t₀ f' hn ht hKC' hT
      have hlt : t₀ < kp.length := by omega
      have hc : evalE f' (.lt (.var FP.RN.t) (.len FP.RN.kids)) ≠ 0 := by
        have h2 := hlen f' hKC'
        simp only [evalE] at h2
        simp [evalE, hT, h2, hlt]
      refine Stage.while_step hc ?_
      have hit := stage_iterR pp X q₀ w nr fuel cp H' kp hpg hpm hQ hrecV IH t₀ hlt f' hKC' hT
      have hdrop : kp.drop t₀ = kp[t₀] :: kp.drop (t₀ + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop, List.map_cons]
      exact Stage.seq (K := fun s => LL (kidLaw X cp fuel .two 1 w H') s
          ((kp.drop (t₀ + 1)).map fun p => (Side.one, p)))
        (fun s => valid_LL X _ hF _ s) hit
        (fun f'' hf'' => ih (t₀ + 1) f'' (by omega) (by omega) hf''.1 hf''.2)
  have hassign := DetE.assign (procs := PR pp) FP.RN.t (FP.C 0) f
  refine Stage.seq_det (J := fun f' => KCR X q₀ w nr H' fuel kp f') hassign ?_
  have hKC0 : KCR X q₀ w nr H' fuel kp (f.setSc FP.RN.t (evalE f (FP.C 0))) :=
    hKC.pres (Pres.setSc _ _ f) (by decide) (by decide)
  have := key kp.length 0 (f.setSc FP.RN.t (evalE f (FP.C 0))) (by simp) (Nat.zero_le _) hKC0
    (by simp [evalE, FP.C])
  have e : rsView (f.setSc FP.RN.t (evalE f (FP.C 0))) = rsView f := by
    simp (config := {decide := true}) [rsView]
  rw [e] at this
  simpa using this

/-- **The output after the loop** (`rootAcceptEnd`). -/
theorem stage_endR (X : DescCtx) (q₀ : ℕ) (x : (ℤ × ℤ) × ℤ) (fuel : ℕ)
    (H' : List HEntry) (kp : List ℕ) (f : Frame) (hKC : KCR X q₀ x.1 x.2 H' fuel kp f) :
    Stage (PR pp) rootAcceptEnd f (fun _ => True) (fun f => f.getAr 0)
      (Dist.pure (postWR x (rsView f))) := by
  obtain ⟨-, -, ha, hb, -, -, -, -, -, -, hn⟩ := hKC
  unfold rootAcceptEnd
  refine Stage.ite ?_
  by_cases h0 : f.getSc FP.RN.tag = 0
  · have hc : evalE f (.eq (FP.V FP.RN.tag) (FP.C 0)) ≠ 0 := by simp [evalE, FP.V, FP.C, h0]
    rw [ite_eq_left hc]
    obtain ⟨f1, d1, g1, p1⟩ := setOutP (procs := PR pp)
      [FP.C 2, FP.V FP.RN.a, FP.V FP.RN.b, FP.V FP.RN.nrat]
      (hx_cv _ (by simp [FP.C, FP.V])) f
    obtain ⟨f2, d2, g2, p2⟩ := appendA_det (procs := PR pp) 0 FP.RN.rels FP.RN.i f1 (by decide)
    have hrs : rsView f = .ok (f.getAr FP.RN.rels) := by simp [rsView, h0]
    have heq : f2.getAr 0 = postWR x (rsView f) := by
      rw [g2, g1, p1.2 FP.RN.rels (by decide), hrs]
      simp [postWR, evalE, FP.C, FP.V, ha, hb, hn]
    have := Stage.det (procs := PR pp) (J := fun _ => True) (fun f => f.getAr 0)
      (show LawEx (PR pp) _ f (fun o => o.fr) (Dist.pure f2) from d1.seq d2) trivial
    rw [← heq]; exact this
  · have hc : ¬ evalE f (.eq (FP.V FP.RN.tag) (FP.C 0)) ≠ 0 := by simp [evalE, FP.V, FP.C, h0]
    rw [ite_eq_right hc]
    refine Stage.ite ?_
    by_cases h3 : f.getSc FP.RN.tag = 3
    · have hc3 : evalE f (.eq (FP.V FP.RN.tag) (FP.C 3)) ≠ 0 := by simp [evalE, FP.V, FP.C, h3]
      rw [ite_eq_left hc3]
      obtain ⟨f1, d1, g1, p1⟩ := setOutP (procs := PR pp) [FP.C 1, FP.V FP.RN.g]
        (hx_cv _ (by simp [FP.C, FP.V])) f
      have hrs : rsView f = .split (f.getSc FP.RN.g) := by simp [rsView, h0, h3]
      have heq : f1.getAr 0 = postWR x (rsView f) := by
        rw [g1, hrs]; simp [postWR, evalE, FP.C, FP.V]
      have := Stage.det (procs := PR pp) (J := fun _ => True) (fun f => f.getAr 0)
        (show LawEx (PR pp) _ f (fun o => o.fr) (Dist.pure f1) from d1) trivial
      rw [← heq]; exact this
    · have hc3 : ¬ evalE f (.eq (FP.V FP.RN.tag) (FP.C 3)) ≠ 0 := by
        simp [evalE, FP.V, FP.C, h3]
      rw [ite_eq_right hc3]
      obtain ⟨f1, d1, g1, p1⟩ := setOutP (procs := PR pp) [FP.C 0]
        (hx_cv _ (by simp [FP.C, FP.V])) f
      have hrs : rsView f = .fail := by simp [rsView, h0, h3]
      have heq : f1.getAr 0 = postWR x (rsView f) := by
        rw [g1, hrs]; simp [postWR, evalE, FP.C]
      have := Stage.det (procs := PR pp) (J := fun _ => True) (fun f => f.getAr 0)
        (show LawEx (PR pp) _ f (fun o => o.fr) (Dist.pure f1) from d1) trivial
      rw [← heq]; exact this

/-! ### The prefix: `FactorPos`, `y₂`, `c_{1,d}`, `childPrimes`, the history -/

theorem lawEx_factorPosCall (fr : Frame) (m o : ℕ)
    (hF : 2 ≤ fr.getSc m → FactorLawAt pp (fr.getSc m).toNat) :
    LawEx (PR pp) (FP.callA FP.Idx.factorPos [m] o) fr (fun o' => o'.fr)
      (Dist.pure (fr.setAr o
        (if 2 ≤ fr.getSc m then FP.facWord (fr.getSc m).toNat else []))) := by
  obtain ⟨T, S, hS, hL⟩ := lawSpec_factorPosS pp (fr.getSc m) hF
  have hcf : calleeFrame fr [m] [] = ⟨[fr.getSc m], []⟩ := by simp [calleeFrame]
  obtain ⟨Fo, hFo⟩ := finite_of_lt_top hS
  have h := lawSpec_call_out (procs := (factorProgram pp).prog.procs) (p := FP.Idx.factorPos)
    (args := [m]) (arrArgs := []) (rets := []) (arrRets := [o]) (fr := fr)
    (g := fun f => f.getAr 0) (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o)
    (proj := fun f => f) (dg := Dist.pure (if 2 ≤ fr.getSc m then
      FP.facWord (fr.getSc m).toNat else [])) (Fo := Fo)
    (Fr := (fr.setAr o (if 2 ≤ fr.getSc m then FP.facWord (fr.getSc m).toNat else [])).size)
    (by rw [hcf, procs_factorPos]; exact hL) hFo (Dist.all_pure le_rfl)
  have hlt : max ((fr.size : ℝ≥0∞) + S) (((fr.setAr o (if 2 ≤ fr.getSc m then
      FP.facWord (fr.getSc m).toNat else [])).size : ℕ) : ℝ≥0∞) < ⊤ :=
    max_lt (ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top _, hS⟩) (ENNReal.natCast_lt_top _)
  obtain ⟨n, hn⟩ := finite_of_lt_top hlt
  refine ⟨(fr.size : ℝ≥0∞) + 1 + ((calleeFrame fr [m] []).size : ℝ≥0∞) + Fo + T, n, ?_⟩
  have h' := h.mono le_rfl hn
  rw [Dist.map_pure] at h'
  exact h'

/-- The prefix of `rootAcceptS`, deterministically. -/
theorem det_rootPre (r : RC)
    (hF : ∀ m, 2 ≤ m → m < r.C.P.N → FactorLawAt pp m)
    (hcp : (PR pp).getD FP.Idx.childPrimes .skip = FP.childPrimesS)
    (x : (ℤ × ℤ) × ℤ) (f : Frame) (hf : r.Acc x f) :
    ∃ f₃, DetRun (PR pp) rootAcceptPre f f₃ ∧
      KCR r.X r.q₀ x.1 x.2 (histR r x) r.C.P.J (kidsR r x) f₃ ∧
      f₃.getSc FP.RN.tag = 0 ∧ f₃.getAr FP.RN.rels = [] := by
  classical
  obtain ⟨hl, ha, hb, hnr, hna, hna2, h1a, h1b, hsh, hfc⟩ := hf
  have hl' := hl
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18⟩ := hl'
  -- FactorPos(n'_alg)
  have hFF : 2 ≤ f.getSc FP.RN.nalg2 → FactorLawAt pp (f.getSc FP.RN.nalg2).toNat := by
    intro h2
    rw [hna2] at h2 ⊢
    have hsq := DescCtx.sqrtHalf_mul_le r.C.P
    have hle : (r.X.fs .two x.1).toNat ≤ r.C.P.sqrtHalf := by omega
    refine hF _ (by omega) ?_
    have h2' : 2 ≤ (r.X.fs .two x.1).toNat := by omega
    nlinarith [Nat.mul_le_mul hle hle]
  have d1 := lawEx_factorPosCall pp f FP.RN.nalg2 FP.RN.facC2 hFF
  set f1 := f.setAr FP.RN.facC2
    (if 2 ≤ f.getSc FP.RN.nalg2 then FP.facWord (f.getSc FP.RN.nalg2).toNat else []) with hf1
  -- y₂
  have d2 := yAt_det (procs := PR pp) r.C.P FP.RN.ycp (FP.C 2) f1 (by simpa [hf1] using l18)
    (by simpa [hf1] using l7) 2 (by simp [evalE, FP.C])
  set f2 := f1.setSc FP.RN.ycp (r.C.P.Y 2) with hf2
  -- c_{1,d}
  have e3 : evalE f2 (FP.cdE (FP.C 0)) = r.X.cds .one := by
    refine evalE_cdE r.X r.q₀ f2 .one _ ?_ ?_ ?_ ?_ ?_
    · simp [evalE, FP.C, encodeSide]
    · simp (config := {decide := true}) [hf2, hf1, RC.X, l8]
    · simp (config := {decide := true}) [hf2, hf1, RC.X, l9]
    · simp (config := {decide := true}) [hf2, hf1, RC.X, l6]
    · simp [hf2, hf1, RC.X, l17]
  have d3 := DetE.assign (procs := PR pp) FP.RN.cdS (FP.cdE (FP.C 0)) f2
  rw [e3] at d3
  set f3 := f2.setSc FP.RN.cdS (r.X.cds .one) with hf3
  -- childPrimes
  have hfc3 : f3.getAr FP.RN.facC = FP.facWord (r.X.fs .one x.1).toNat := by
    simpa [hf3, hf2, hf1, Frame.getAr_setAr] using hfc
  have hB3 : f3.getSc FP.RN.B = r.C.P.B := by simp (config := {decide := true}) [hf3, hf2, hf1, l10]
  have hy3 : f3.getSc FP.RN.ycp = (r.C.P.Y 2 : ℤ) := by
    simp (config := {decide := true}) [hf3, hf2]
  have hc3 : f3.getSc FP.RN.cdS = r.X.cds .one := by simp [hf3]
  have d4 : LawEx (PR pp) (.call FP.Idx.childPrimes [FP.RN.B, FP.RN.ycp, FP.RN.cdS]
      [FP.RN.nil, FP.RN.facC] [] [FP.RN.kids]) f3 (fun o' => o'.fr)
      (Dist.pure (f3.setAr FP.RN.kids ((kidsR r x).map fun p : ℕ => (p : ℤ)))) := by
    have := childPrimesCall_law' (procs := PR pp) hcp f3 FP.RN.B FP.RN.ycp FP.RN.cdS FP.RN.facC
      FP.RN.kids (r.X.fs .one x.1).toNat (by omega) hfc3
    rw [hB3, hy3, hc3, Int.toNat_of_nonneg (by omega : 0 ≤ r.X.fs .one x.1)] at this
    simpa [kidsR] using this
  set f4 := f3.setAr FP.RN.kids ((kidsR r x).map fun p : ℕ => (p : ℤ)) with hf4
  -- the history
  have d5 := DetE.clear (procs := PR pp) FP.RN.H f4
  set f5 := f4.setAr FP.RN.H [] with hf5
  have d6 := DetE.push (procs := PR pp) FP.RN.H (FP.V FP.RN.a) f5
  set f6 := f5.setAr FP.RN.H (f5.getAr FP.RN.H ++ [evalE f5 (FP.V FP.RN.a)]) with hf6
  have d7 := DetE.push (procs := PR pp) FP.RN.H (FP.V FP.RN.b) f6
  set f7 := f6.setAr FP.RN.H (f6.getAr FP.RN.H ++ [evalE f6 (FP.V FP.RN.b)]) with hf7
  have d8 := DetE.push (procs := PR pp) FP.RN.H (FP.V FP.RN.nalg) f7
  set f8 := f7.setAr FP.RN.H (f7.getAr FP.RN.H ++ [evalE f7 (FP.V FP.RN.nalg)]) with hf8
  have d9 := DetE.push (procs := PR pp) FP.RN.H (FP.V FP.RN.nalg2) f8
  set f9 := f8.setAr FP.RN.H (f8.getAr FP.RN.H ++ [evalE f8 (FP.V FP.RN.nalg2)]) with hf9
  have d10 := DetE.clear (procs := PR pp) FP.RN.rels f9
  set f10 := f9.setAr FP.RN.rels [] with hf10
  have d11 := DetE.assign (procs := PR pp) FP.RN.tag (FP.C 0) f10
  set f11 := f10.setSc FP.RN.tag (evalE f10 (FP.C 0)) with hf11
  have d12 := DetE.assign (procs := PR pp) FP.RN.s2 (FP.C 0) f11
  set f12 := f11.setSc FP.RN.s2 (evalE f11 (FP.C 0)) with hf12
  have d13 := DetE.assign (procs := PR pp) FP.RN.sig2 (FP.C 1) f12
  set f13 := f12.setSc FP.RN.sig2 (evalE f12 (FP.C 1)) with hf13
  have d14 := DetE.assign (procs := PR pp) FP.RN.fuel2 (FP.V FP.RN.J) f13
  set f14 := f13.setSc FP.RN.fuel2 (evalE f13 (FP.V FP.RN.J)) with hf14
  refine ⟨f14, ⟨f1, d1, f2, d2, f3, d3, f4, d4, f5, d5, f6, d6, f7, d7, f8, d8, f9, d9, f10, d10,
    f11, d11, f12, d12, f13, d13, f14, d14, rfl⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, Frame.getAr_setAr]
    · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, l3, RC.X]
    · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, ha]
    · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, hb]
    · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, evalE, l7]
    · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, histR, FP.histWord, Frame.getAr_setAr, evalE, ha,
        hb, hna, hna2]
    · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, Frame.getAr_setAr, l17, RC.X]
    · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, Frame.getAr_setAr, l18, RC.X]
    · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, evalE, FP.C]
    · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, evalE, FP.C]
    · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, hnr]
  · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, evalE, FP.C]
  · simp (config := {decide := true}) [hf14, hf13, hf12, hf11, hf10, hf9, hf8,
      hf7, hf6, hf5, hf4, hf3, hf2, hf1, Frame.getAr_setAr]

/-- **The accepting branch** (`rootAcceptS`) of `DescentTree`, in terms of the data of the call. -/
theorem stage_rootAcceptC (r : RC) (cp : Caps)
    (hF : ∀ m, 2 ≤ m → m < r.C.P.N → FactorLawAt pp m) (hy : r.C.P.Y 2 ≤ r.C.P.Q0)
    (hcp : (PR pp).getD FP.Idx.childPrimes .skip = FP.childPrimesS)
    (hpg : (PR pp).getD FP.Idx.gcd .skip = FP.gcdS)
    (hpm : (PR pp).getD FP.Idx.modInv .skip = FP.modInvS)
    (hrecV : ∀ ι' q' rq' H' σ', (r.X.algNodeCap cp r.C.P.J ι' q' rq' H' σ').Valid)
    (IH : ∀ ι' q' rq' H'' σ', QOK r.C.P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame r.C r.q₀ r.c₁ r.c₂ ι' q' rq' H'' σ' r.C.P.J).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0) ((r.X.algNodeCap cp r.C.P.J ι' q' rq' H'' σ').map encodeAlgOut))
    (x : (ℤ × ℤ) × ℤ) (f : Frame) (hf : r.Acc x f) :
    Stage (PR pp) FP.rootAcceptS f (fun _ => True) (fun f => f.getAr 0)
      (finKR r cp (.ok x)) := by
  classical
  have hv : (finKR r cp (.ok x)).Valid := Dist.valid_map _ (r.X.valid_rootAcceptG hrecV x)
  obtain ⟨f₃, hrun, hKC, ht3, hr3⟩ := det_rootPre pp r hF hcp x f hf
  have hQ : ∀ p ∈ kidsR r x, QOK r.C.P p (DescCtx.childRes p x.1) :=
    fun p hp => DescCtx.qok_child hy hp x.1
  have hloop := stage_loopR pp r.X r.q₀ x.1 x.2 r.C.P.J cp (histR r x) (kidsR r x) hpg hpm hQ
    hrecV IH f₃ hKC
  have hrs : rsView f₃ = .ok [] := by simp [rsView, ht3, hr3]
  rw [hrs] at hloop
  have hseq : Stage (PR pp) (.seq rootAcceptLoop rootAcceptEnd) f₃ (fun _ => True)
      (fun f => f.getAr 0)
      ((LL (kidLaw r.X cp r.C.P.J .two 1 x.1 (histR r x)) (.ok [])
        ((kidsR r x).map fun p => (Side.one, p))).bind fun s => Dist.pure (postWR x s)) :=
    Stage.seq (K := fun s => Dist.pure (postWR x s)) (fun _ => Dist.valid_pure _) hloop
      (fun f' hf' => stage_endR pp r.X r.q₀ x r.C.P.J (histR r x) (kidsR r x) f' hf')
  have hfull := Stage.seqs_det (procs := PR pp) [rootAcceptLoop, rootAcceptEnd] (by simp)
    rootAcceptPre hrun hseq
  rw [rootAcceptS_eq]
  exact hfull.congr hv (LLR_final r cp x)

end Accept

/-- **The accepting branch** (`rootAcceptS`) of `DescentTree`: after the accepted root trial `x`,
`FactorPos(n′_alg)` (by `hF`, `n′_alg ≤ ⌊½√N⌋ < N`), `childPrimesS`, the history `H`, the
children loop (`childCallS H`: `gcd`, `modInv`, the recursive call by `IH`), and the output. -/
theorem stage_rootAccept (pp : ParamProgs) {P : Params} (hE : NodeEnv pp P) (hRE : RootEnv pp P)
    (hF : ∀ m, 2 ≤ m → m < P.N → FactorLawAt pp m)
    (r : RC) (hP : r.C.P = P)
    (IH : ∀ ι' q' rq' H'' σ', QOK P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame r.C r.q₀ r.c₁ r.c₂ ι' q' rq' H'' σ' r.C.P.J).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0)
        ((r.X.algNodeCap (Caps.prog pp P.N) r.C.P.J ι' q' rq' H'' σ').map encodeAlgOut))
    (x : (ℤ × ℤ) × ℤ) (f : Frame) (hf : r.Acc x f) :
    Stage (PR pp) FP.rootAcceptS f (fun _ => True) (fun f => f.getAr 0)
      (finKR r (Caps.prog pp P.N) (.ok x)) := by
  subst hP
  exact stage_rootAcceptC pp r _ hF hRE.Y2 (procs_childPrimes pp) (procs_gcd pp) (procs_modInv pp)
    (r.X.valid_algNodeCap _ hE.capsRange.1 hE.capsRange.2 _) IH x f hf

end IntegerFactorization
