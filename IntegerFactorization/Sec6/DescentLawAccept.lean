import IntegerFactorization.Sec6.DescentLawSetup
import IntegerFactorization.Sec6.DescentLawStage
import IntegerFactorization.Sec6.DescentLawProcs

/-!
# The accepting branch of `AlgNode` (program-semantics work, Sec. 6)

`nodeAcceptS` (Sec6/FactorProgramProcs.lean) realizes `DescCtx.algAcceptG` (Sec6/DescentLawCap.lean)
with the recursive calls by the induction hypothesis. Layout:

```
nodeAcceptS = if j + 3 ≤ J then  acceptPre            -- H2 := H ++ [(a,b,f₁,f₂)], ycp, cdS, cdO,
                                                       -- kids := (side,p).. ++ (other,p)..,
                                                       -- rels := [], tag := 0, fuel2 := fuel - 1
                                 acceptLoop            -- for t < |kids|/2: if tag = 0, childCallS
                                 acceptEnd             -- setOut by the loop state (tag, g, rels)
              else setOut [2, side, a, b, sig]
```

The state of the children loop is the triple (`tag`, `g`, `rels`), viewed as `RS = DOut (List ℤ)`
(`rsView`): `tag = 0` running with `rels`, `tag = 3` split at `g`, otherwise fail.
The abstract law of the loop is `LL` (`stepL`: one child, gate included); `LL_final` matches it
to `algAcceptG`.

The procedures table is `(factorProgram pp).prog.procs`; the helper-procedure facts and the
formula-evaluation leaf are parameters.
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-- The procedures of `factorProgram pp`. -/
noncomputable abbrev PR (pp : ParamProgs) : List Stmt := (factorProgram pp).prog.procs

/-- The leaf entries of `factorProgram pp`. -/
noncomputable abbrev LIx (pp : ParamProgs) : FP.LibIx := FP.entries pp (FP.stdLib pp)

theorem algFrame_setAr_nil (C : PolyCtx) (q₀ : ℕ) (c₁ c₂ : C.Vec) (ι : Side) (q rq : ℕ)
    (H : List HEntry) (σ : ℤ) (fuel : ℕ) :
    (algFrame C q₀ c₁ c₂ ι q rq H σ fuel).setAr 0 [] = algFrame C q₀ c₁ c₂ ι q rq H σ fuel := rfl

/-! ### The program text, split -/

open FP FP.RN in
/-- The statements of `nodeAcceptS` (case `j + 3 ≤ J`) before the children loop. -/
def acceptPre (L : LibIx) : List Stmt := [
      copyA H2 H i, .push H2 (V a), .push H2 (V b),
      formEvalS L (C 0) fi, .push H2 (V fi), formEvalS L (C 1) fi, .push H2 (V fi),
      yAtS ycp (V kk), .assign cdS (cdE (V side)), .assign cdO (cdE (V other)),
      .clear kids,
      .call Idx.childPrimes [B, ycp, cdS] [nil, facC] [] [kt],
      forS t (C 0) (.len kt) (.seq (.push kids (V side)) (.push kids (ix kt (V t)))),
      .call Idx.childPrimes [B, ycp, cdO] [nil, facC2] [] [kt],
      forS t (C 0) (.len kt) (.seq (.push kids (V other)) (.push kids (ix kt (V t)))),
      .clear rels, .assign tag (C 0), .assign fuel2 (.sub (V fuel) (C 1))]

open FP FP.RN in
/-- The body of the children loop. -/
def acceptBody : Stmt :=
  when (.eq (V tag) (C 0)) (seqs [
        .assign s2 (ix kids (.mul (C 2) (V t))),
        .assign p (ix kids (.add (.mul (C 2) (V t)) (C 1))),
        .ite (.eq (V s2) (V side)) (.assign sig2 (.sub (C 0) (V sig))) (.assign sig2 (V sig)),
        childCallS H2])

open FP FP.RN in
/-- The children loop. -/
def acceptLoop : Stmt := forS t (C 0) (.div (.len kids) (C 2)) acceptBody

open FP FP.RN in
/-- The output after the children loop. -/
def acceptEnd : Stmt :=
  .ite (.eq (V tag) (C 0))
    (.seq (setOut [C 2, V side, V a, V b, V sig]) (appendA 0 rels i))
    (.ite (.eq (V tag) (C 3)) (setOut [C 1, V g]) (setOut [C 0]))

open FP FP.RN in
/-- The output when there are no children (`J < j + 3`). -/
def acceptShort : Stmt := setOut [C 2, V side, V a, V b, V sig]

open FP FP.RN in
theorem nodeAcceptS_eq (L : LibIx) : nodeAcceptS L =
    .ite (le (.add (V j) (C 3)) (V J)) (seqs (acceptPre L ++ [acceptLoop, acceptEnd]))
      acceptShort := rfl

/-! ### Frame bookkeeping -/

/-- `f'` agrees with `f` outside the listed scalar and array registers. -/
def Pres (ss as : List ℕ) (f f' : Frame) : Prop :=
  (∀ x, x ∉ ss → f'.getSc x = f.getSc x) ∧ ∀ a, a ∉ as → f'.getAr a = f.getAr a

theorem Pres.refl (ss as : List ℕ) (f : Frame) : Pres ss as f f := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem Pres.trans {ss as ss' as' : List ℕ} {f f₁ f₂ : Frame} (h : Pres ss as f f₁)
    (h' : Pres ss' as' f₁ f₂) : Pres (ss ++ ss') (as ++ as') f f₂ :=
  ⟨fun x hx => by
      rw [h'.1 x (fun hh => hx (List.mem_append_right _ hh)),
        h.1 x (fun hh => hx (List.mem_append_left _ hh))],
    fun a ha => by
      rw [h'.2 a (fun hh => ha (List.mem_append_right _ hh)),
        h.2 a (fun hh => ha (List.mem_append_left _ hh))]⟩

theorem Pres.mono {ss as ss' as' : List ℕ} {f f' : Frame} (h : Pres ss as f f')
    (hs : ∀ x, x ∈ ss → x ∈ ss') (ha : ∀ a, a ∈ as → a ∈ as') : Pres ss' as' f f' :=
  ⟨fun x hx => h.1 x (fun hh => hx (hs x hh)), fun a hx => h.2 a (fun hh => hx (ha a hh))⟩

theorem Pres.setSc (x : ℕ) (v : ℤ) (f : Frame) : Pres [x] [] f (f.setSc x v) :=
  ⟨fun y hy => by simp [Frame.getSc_setSc, show y ≠ x by simpa using hy], fun a _ => by simp⟩

theorem Pres.setAr (a : ℕ) (l : List ℤ) (f : Frame) : Pres [] [a] f (f.setAr a l) :=
  ⟨fun y _ => by simp, fun b hb => by simp [Frame.getAr_setAr, show b ≠ a by simpa using hb]⟩

theorem DetRun.append {procs : List Stmt} {l₁ l₂ : List Stmt} {f f₁ f₂ : Frame}
    (h₁ : DetRun procs l₁ f f₁) (h₂ : DetRun procs l₂ f₁ f₂) : DetRun procs (l₁ ++ l₂) f f₂ := by
  induction l₁ generalizing f with
  | nil => rw [show f₁ = f from h₁.symm] at h₂; simpa using h₂
  | cons s ss ih =>
    obtain ⟨f', hs, hrest⟩ := h₁
    exact ⟨f', hs, ih hrest⟩

/-! ### The model of the children loop -/

/-- The state of the children loop: running with `rels`, split at `g`, fail. -/
inductive RS : Type
  | fail
  | split (g : ℤ)
  | ok (ws : List ℤ)

/-- The encoding of a child's outcome. -/
def encR : DOut (List NodeRec) → RS
  | .fail => .fail
  | .split g => .split g
  | .ok rs => .ok (rs.flatMap encodeNodeRec)

/-- The loop state after a child with outcome `o`, from the running state `ws`. -/
def stepRS (ws : List ℤ) : RS → RS
  | .fail => .fail
  | .split g => .split g
  | .ok r => .ok (ws ++ r)

/-- The state read off the frame (`tag`, `g`, `rels`). -/
def rsView (f : Frame) : RS :=
  if f.getSc FP.RN.tag = 0 then .ok (f.getAr FP.RN.rels)
  else if f.getSc FP.RN.tag = 3 then .split (f.getSc FP.RN.g) else .fail

/-- The output word after the loop. -/
def postW (ι : Side) (σ : ℤ) (w : ℤ × ℤ) : RS → List ℤ
  | .fail => [0]
  | .split g => [1, g]
  | .ok ws => [2, encodeSide ι, w.1, w.2, σ] ++ ws

/-- The law of one child (gate and recursive call). -/
noncomputable def kidLaw (X : DescCtx) (cp : Caps) (fuel : ℕ) (ι : Side) (σ : ℤ) (w : ℤ × ℤ)
    (H' : List HEntry) (k : Side × ℕ) : Dist (DOut (List NodeRec)) :=
  X.childGate k.2 w (X.algNodeCap cp fuel k.1 k.2 (DescCtx.childRes k.2 w) H'
    (if k.1 = ι then -σ else σ))

/-- One iteration of the loop, as a law on the loop state. -/
noncomputable def stepL (F : Side × ℕ → Dist (DOut (List NodeRec))) (k : Side × ℕ) :
    RS → Dist RS
  | .ok ws => (F k).map fun o => stepRS ws (encR o)
  | s => Dist.pure s

/-- The law of the loop over the remaining children `l`. -/
noncomputable def LL (F : Side × ℕ → Dist (DOut (List NodeRec))) : RS → List (Side × ℕ) →
    Dist RS
  | s, [] => Dist.pure s
  | s, k :: l => (stepL F k s).bind fun s' => LL F s' l

/-! ### The invariants -/

/-- The data of the accepting frame (`NC.Acc`), spelled out; `fuel` is the fuel of the children
(the parent's is `fuel + 1`). -/
def AccD (X : DescCtx) (q₀ : ℕ) (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ) (fuel : ℕ)
    (w : ℤ × ℤ) (f : Frame) : Prop :=
  LoadD X.C q₀ X.c₁ X.c₂ ι q rq H σ (fuel + 1) f ∧ f.getSc FP.RN.a = w.1 ∧
  f.getSc FP.RN.b = w.2 ∧ f.getSc FP.RN.j = X.C.P.bucket q ∧
  f.getSc FP.RN.kk = min (X.C.P.bucket q + 2) X.C.P.J ∧
  1 ≤ X.fs ι w / q ∧ 1 ≤ X.fs ι.other w ∧
  f.getAr FP.RN.facC = FP.facWord (X.fs ι w / q).toNat ∧
  f.getAr FP.RN.facC2 = FP.facWord (X.fs ι.other w).toNat

/-- The registers the children loop never changes. -/
def KC (X : DescCtx) (q₀ : ℕ) (ι : Side) (σ : ℤ) (w : ℤ × ℤ) (H' : List HEntry) (fuel : ℕ)
    (kl : List (Side × ℕ)) (f : Frame) : Prop :=
  f.getAr FP.RN.kids = kl.flatMap (fun k => [encodeSide k.1, (k.2 : ℤ)]) ∧
  f.getSc FP.RN.side = encodeSide ι ∧ f.getSc FP.RN.sig = σ ∧ f.getSc FP.RN.N = X.C.P.N ∧
  f.getSc FP.RN.a = w.1 ∧ f.getSc FP.RN.b = w.2 ∧ f.getSc FP.RN.fuel2 = fuel ∧
  f.getAr FP.RN.H2 = FP.histWord H' ∧
  f.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂ ∧
  f.getAr FP.RN.prm = FP.paramWord X.C.P

/-- The child history. -/
def histOf (X : DescCtx) (H : List HEntry) (w : ℤ × ℤ) : List HEntry :=
  H ++ [(w, X.fs .one w, X.fs .two w)]

theorem expect_LL_stuck (F : Side × ℕ → Dist (DOut (List NodeRec))) (s : RS)
    (hs : ∀ ws, s ≠ .ok ws) (l : List (Side × ℕ)) (ψ : RS → ℝ) :
    (LL F s l).expect ψ = ψ s := by
  induction l with
  | nil => simp [LL]
  | cons k l ih =>
    cases s with
    | fail => simp [LL, stepL, Dist.expect_bind, ih]
    | split g => simp [LL, stepL, Dist.expect_bind, ih]
    | ok ws => exact absurd rfl (hs ws)

/-- the output word of the accepting branch from the state `.ok ws` and the outcome `o` -/
def gW (ι : Side) (σ : ℤ) (w : ℤ × ℤ) (ws : List ℤ) : DOut (List NodeRec) → List ℤ
  | .fail => [0]
  | .split x => [1, (x : ℤ)]
  | .ok rs => [2, encodeSide ι, w.1, w.2, σ] ++ ws ++ rs.flatMap encodeNodeRec

theorem LL_expect (F : Side × ℕ → Dist (DOut (List NodeRec))) (ι : Side) (σ : ℤ) (w : ℤ × ℤ)
    (l : List (Side × ℕ)) :
    ∀ (ws : List ℤ) (φ : List ℤ → ℝ),
      (LL F (.ok ws) l).expect (fun s => φ (postW ι σ w s)) =
        (DOut.seqList l F).expect (fun o => φ (gW ι σ w ws o)) := by
  induction l with
  | nil => intro ws φ; simp [LL, DOut.seqList, gW, postW]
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
      simp [postW, gW]
    | split x =>
      simp only [encR, stepRS]
      rw [expect_LL_stuck F (.split x) (by simp) l]
      simp [postW, gW]
    | ok r =>
      simp only [encR, stepRS]
      rw [ih]
      simp only [Dist.expect_bind]
      refine Dist.expect_congr fun o' _ => ?_
      cases o' <;> simp [gW, List.flatMap_append, List.append_assoc]

theorem getD_range_map (l : List ℤ) (L k : ℕ) (h : L + k ≤ l.length) :
    (List.range k).map (fun m => l.getD (L + m) 0) = (l.drop L).take k := by
  apply List.ext_getElem
  · simp; omega
  · intro n h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show L + n < l.length by omega)]

theorem appendRange_det {procs : List Stmt} (dst src i : ℕ) (lo hi : Expr) (f : Frame) (L H : ℕ)
    (hLH : L ≤ H) (hds : dst ≠ src) (hlo : evalE f lo = L)
    (hH : H ≤ (f.getAr src).length)
    (hhi : ∀ f' : Frame, (∀ x, x ≠ i → f'.getSc x = f.getSc x) →
      (∀ a, a ≠ dst → f'.getAr a = f.getAr a) → evalE f' hi = H) :
    ∃ f', DetE procs (FP.appendRange dst src i lo hi) f f' ∧
      f'.getAr dst = f.getAr dst ++ ((f.getAr src).drop L).take (H - L) ∧
      Pres [i] [dst] f f' := by
  let I : ℕ → Frame → Prop := fun n f' =>
    (∀ x, x ≠ i → f'.getSc x = f.getSc x) ∧ (∀ a, a ≠ dst → f'.getAr a = f.getAr a) ∧
    f'.getAr dst = f.getAr dst ++ (List.range (n - L)).map (fun m => (f.getAr src).getD (L + m) 0) ∧
    f'.getSc i = n
  obtain ⟨f', hd, hI⟩ := DetE.for_ (procs := procs) (v := i) (lo := lo) (hi := hi)
    (body := .push dst (FP.ix src (FP.V i))) I L H hLH f hlo
    ⟨fun x hx => by simp [Frame.getSc_setSc, hx], fun a _ => by simp, by simp, by simp⟩
    (fun n f' hI => ⟨hI.2.2.2, hhi f' hI.1 hI.2.1⟩)
    (by
      intro n f' hLn hnH hI
      obtain ⟨h1, h2, h3, h4⟩ := hI
      have hsrc : f'.getAr src = f.getAr src := h2 src hds.symm
      have hval : evalE f' (FP.ix src (FP.V i)) = (f.getAr src).getD n 0 := by
        simp [evalE, hsrc, h4]
      refine ⟨_, DetE.push dst _ f', ?_, ?_, ?_⟩
      · simpa using h4
      · refine hhi _ (fun x hx => by simp [Frame.getSc_setAr, h1 x hx])
          (fun a ha => by simp [Frame.getAr_setAr, ha, h2 a ha])
      · refine ⟨fun x hx => by simp [Frame.getSc_setSc, hx, h1 x hx],
          fun a ha => by simp [Frame.getAr_setSc, Frame.getAr_setAr, ha, h2 a ha], ?_, by simp⟩
        simp only [Frame.getAr_setSc, Frame.getAr_setAr, ite_true, h3, hval]
        have e : n + 1 - L = (n - L) + 1 := by omega
        rw [e, List.range_succ, List.map_append, ← List.append_assoc]
        have e2 : L + (n - L) = n := by omega
        simp [e2])
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨f', hd, ?_, ⟨fun x hx => h1 x (by simpa using hx), fun a ha => h2 a (by simpa using ha)⟩⟩
  rw [h3, getD_range_map _ _ _ (by omega)]

theorem appendA_det {procs : List Stmt} (dst src i : ℕ) (f : Frame) (hds : dst ≠ src) :
    ∃ f', DetE procs (FP.appendA dst src i) f f' ∧
      f'.getAr dst = f.getAr dst ++ f.getAr src ∧ Pres [i] [dst] f f' := by
  obtain ⟨f', hd, h1, h2⟩ := appendRange_det (procs := procs) dst src i (FP.C 0) (.len src) f 0
    (f.getAr src).length (Nat.zero_le _) hds (by simp [FP.C, evalE]) le_rfl
    (fun f' _ ha => by simp [evalE, ha src hds.symm])
  exact ⟨f', hd, by simpa using h1, h2⟩

theorem pushesP {procs : List Stmt} (xs : List Expr)
    (hx : ∀ e ∈ xs, ∀ (f : Frame) (l : List ℤ), evalE (f.setAr 0 l) e = evalE f e) (hne : xs ≠ []) :
    ∀ f : Frame, ∃ f', DetE procs (FP.seqs (xs.map (.push 0))) f f' ∧
      f'.getAr 0 = f.getAr 0 ++ xs.map (evalE f) ∧ Pres [] [0] f f' := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    intro f
    by_cases hr : rest = []
    · subst hr
      exact ⟨_, DetE.push 0 e f, by simp, ⟨fun _ _ => by simp, fun a ha => by
        simp [Frame.getAr_setAr, show a ≠ 0 by simpa using ha]⟩⟩
    · obtain ⟨f', hf', hg, hp⟩ := ih (fun e' he' => hx e' (by simp [he'])) hr
        (f.setAr 0 (f.getAr 0 ++ [evalE f e]))
      refine ⟨f', DetE.seqs_cons (by simpa using hr) (DetE.push 0 e f) hf', ?_, ?_⟩
      · rw [hg]
        have hmap : rest.map (evalE (f.setAr 0 (f.getAr 0 ++ [evalE f e]))) = rest.map (evalE f) :=
          List.map_congr_left fun e' he' => hx e' (by simp [he']) _ _
        simp [hmap]
      · refine ⟨fun x hx' => by simpa using hp.1 x hx', fun a ha => ?_⟩
        rw [hp.2 a ha]; simp [Frame.getAr_setAr, show a ≠ 0 by simpa using ha]

theorem setOutP {procs : List Stmt} (xs : List Expr)
    (hx : ∀ e ∈ xs, ∀ (f : Frame) (l : List ℤ), evalE (f.setAr 0 l) e = evalE f e) (f : Frame) :
    ∃ f', DetE procs (FP.setOut xs) f f' ∧ f'.getAr 0 = xs.map (evalE f) ∧ Pres [] [0] f f' := by
  by_cases h : xs = []
  · subst h
    exact ⟨_, (DetE.clear 0 f).seq (DetE.seqs_nil _), by simp, ⟨fun _ _ => by simp, fun a ha => by
      simp [Frame.getAr_setAr, show a ≠ 0 by simpa using ha]⟩⟩
  · obtain ⟨f', hf', hg, hp⟩ := pushesP (procs := procs) xs hx h (f.setAr 0 [])
    refine ⟨f', (DetE.clear 0 f).seq hf', ?_, ?_⟩
    · rw [hg]
      have hmap : xs.map (evalE (f.setAr 0 [])) = xs.map (evalE f) :=
        List.map_congr_left fun e' he' => hx e' he' _ _
      simp [hmap]
    · refine ⟨fun x hx' => by simpa using hp.1 x hx', fun a ha => ?_⟩
      rw [hp.2 a ha]; simp [Frame.getAr_setAr, show a ≠ 0 by simpa using ha]


theorem hx_cv (xs : List Expr) (h : ∀ e ∈ xs, (∃ z, e = .const z) ∨ ∃ x, e = .var x) :
    ∀ e ∈ xs, ∀ (f : Frame) (l : List ℤ), evalE (f.setAr 0 l) e = evalE f e := by
  intro e he f l
  rcases h e he with ⟨z, rfl⟩ | ⟨x, rfl⟩ <;> simp [evalE]

theorem input_length (C : PolyCtx) : C.input.length = C.P.d + 3 := by
  simp [PolyCtx.input]

theorem encVec_getD (C : PolyCtx) (c : C.Vec) :
    (C.encVec c).getD C.P.d 0 = c (Fin.last _) := by
  rw [PolyCtx.encVec, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [Fin.last]

theorem cds_eq (X : DescCtx) (s : Side) :
    X.cds s = (X.C.P.M : ℤ) + 3 * X.C.P.W + 1 + 3 * (X.C.encVec (X.vec s)).getD X.C.P.d 0 := by
  rw [encVec_getD]
  simp [DescCtx.cds, PolyCtx.cd, PolyCtx.coeff, PolyCtx.cbar]

theorem encVec_length (C : PolyCtx) (c : C.Vec) : (C.encVec c).length = C.P.d + 1 := by
  simp [PolyCtx.encVec]

theorem descentInput_vec (X : DescCtx) (q₀ : ℕ) (s : Side) :
    (FactorProgram.descentInput X.C q₀ X.c₁ X.c₂).getD
      (X.C.P.d + 4 + (encodeSide s).toNat * (X.C.P.d + 1) + X.C.P.d) 0 =
      (X.C.encVec (X.vec s)).getD X.C.P.d 0 := by
  have h1 := input_length X.C
  have h2 := encVec_length X.C X.c₁
  have h3 := encVec_length X.C X.c₂
  simp only [FactorProgram.descentInput, List.append_assoc]
  rw [List.getD_append_right _ _ _ _ (by cases s <;> simp [encodeSide, h1] <;> omega)]
  rw [h1]
  rw [List.singleton_append]
  cases s
  · have e : X.C.P.d + 4 + (encodeSide .one).toNat * (X.C.P.d + 1) + X.C.P.d - (X.C.P.d + 3)
        = X.C.P.d + 1 := by simp [encodeSide]; omega
    rw [e, List.getD_cons_succ, List.getD_append _ _ _ _ (by omega)]
    rfl
  · have e : X.C.P.d + 4 + (encodeSide .two).toNat * (X.C.P.d + 1) + X.C.P.d - (X.C.P.d + 3)
        = (X.C.P.d + 1 + X.C.P.d) + 1 := by simp [encodeSide]; omega
    rw [e, List.getD_cons_succ, List.getD_append_right _ _ _ _ (by omega), h2]
    have e2 : X.C.P.d + 1 + X.C.P.d - (X.C.P.d + 1) = X.C.P.d := by omega
    rw [e2]
    rfl

theorem evalE_cdE (X : DescCtx) (q₀ : ℕ) (f : Frame) (s : Side) (sideE : Expr)
    (hs : evalE f sideE = encodeSide s) (hM : f.getSc FP.RN.M = X.C.P.M)
    (hW : f.getSc FP.RN.W = X.C.P.W) (hd : f.getSc FP.RN.d = X.C.P.d)
    (hctx : f.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂) :
    evalE f (FP.cdE sideE) = X.cds s := by
  have key := descentInput_vec X q₀ s
  rw [cds_eq]
  have hidx : (((X.C.P.d : ℤ) + 4 + encodeSide s * ((X.C.P.d : ℤ) + 1)) + X.C.P.d).toNat =
      X.C.P.d + 4 + (encodeSide s).toNat * (X.C.P.d + 1) + X.C.P.d := by
    cases s <;> simp [encodeSide] <;> omega
  simp only [FP.cdE, FP.coffE, FP.V, FP.C, FP.ix, evalE, hs, hM, hW, hd, hctx, hidx, key]

theorem encodeSide_other (s : Side) : encodeSide s.other = 1 - encodeSide s := by
  cases s <;> simp [encodeSide, Side.other]

theorem descentInput_length (X : DescCtx) (q₀ : ℕ) :
    (FactorProgram.descentInput X.C q₀ X.c₁ X.c₂).length = 3 * X.C.P.d + 6 := by
  simp only [FactorProgram.descentInput, List.length_append, input_length, encVec_length,
    List.length_singleton]
  omega

theorem descentInput_take (X : DescCtx) (q₀ : ℕ) :
    (FactorProgram.descentInput X.C q₀ X.c₁ X.c₂).take (X.C.P.d + 3) = X.C.input := by
  simp only [FactorProgram.descentInput, List.append_assoc]
  exact List.take_left' (input_length X.C)

theorem descentInput_slice (X : DescCtx) (q₀ : ℕ) (s : Side) :
    ((FactorProgram.descentInput X.C q₀ X.c₁ X.c₂).drop
      (X.C.P.d + 4 + (encodeSide s).toNat * (X.C.P.d + 1))).take (X.C.P.d + 1) =
      X.C.encVec (X.vec s) := by
  have h1 := input_length X.C
  have h2 := encVec_length X.C X.c₁
  have h3 := encVec_length X.C X.c₂
  cases s
  · have e : X.C.P.d + 4 + (encodeSide .one).toNat * (X.C.P.d + 1) =
        (X.C.input ++ [(q₀ : ℤ)]).length := by simp [encodeSide, h1]
    simp only [FactorProgram.descentInput, List.append_assoc, e]
    rw [← List.append_assoc (X.C.input), List.drop_left]
    rw [List.take_left' h2]; rfl
  · have e : X.C.P.d + 4 + (encodeSide .two).toNat * (X.C.P.d + 1) =
        (X.C.input ++ [(q₀ : ℤ)] ++ X.C.encVec X.c₁).length := by simp [encodeSide, h1, h2]; omega
    simp only [FactorProgram.descentInput, List.append_assoc]
    rw [show (X.C.input ++ ([(q₀ : ℤ)] ++ (X.C.encVec X.c₁ ++ X.C.encVec X.c₂))) =
      (X.C.input ++ [(q₀ : ℤ)] ++ X.C.encVec X.c₁) ++ X.C.encVec X.c₂ by simp, e,
      List.drop_left, List.take_of_length_le (by omega)]; rfl

theorem det_formEval' (pp : ParamProgs) (X : DescCtx) (q₀ : ℕ) (w : ℤ × ℤ)
    (hform : ∀ (c : X.C.Vec) (a b : ℤ), ∃ T0 S0 : ℝ, (FP.stdLib pp).formEval.DetFr
      ⟨[], [X.C.input ++ X.C.encVec c ++ [a, b]]⟩ [X.C.f c a b] T0 S0)
    (s : Side) (sideE : Expr) (dst : ℕ) (f : Frame)
    (hsE : ∀ g : Frame, (∀ x, x ≠ FP.RN.i → g.getSc x = f.getSc x) →
      evalE g sideE = encodeSide s) (hd : f.getSc FP.RN.d = X.C.P.d) (ha : f.getSc FP.RN.a = w.1)
    (hb : f.getSc FP.RN.b = w.2)
    (hctx : f.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂) :
    ∃ f', DetE (PR pp) (FP.formEvalS (LIx pp) sideE dst) f f' ∧
      f'.getSc dst = X.fs s w ∧ Pres [FP.RN.i, dst] [FP.RN.fin, FP.RN.tmp] f f' := by
  obtain ⟨T0, S0, hdet⟩ := hform (X.vec s) w.1 w.2
  have hlen := descentInput_length X q₀
  -- step 1: clear fin
  have s1 := DetE.clear (procs := PR pp) FP.RN.fin f
  set g1 := f.setAr FP.RN.fin [] with hg1
  have P1 : Pres [] [FP.RN.fin] f g1 := Pres.setAr _ _ _
  -- step 2: the input prefix
  obtain ⟨g2, s2, e2, p2⟩ := appendRange_det (procs := PR pp) FP.RN.fin FP.RN.ctx FP.RN.i
    (FP.C 0) (.add (FP.V FP.RN.d) (FP.C 3)) g1 0 (X.C.P.d + 3) (Nat.zero_le _) (by decide)
    (by simp [FP.C, evalE]) (by simp [hg1, hctx, hlen]; omega)
    (fun f' h1 _ => by simp [evalE, FP.V, FP.C, h1 FP.RN.d (by decide), hg1, hd])
  have fin2 : g2.getAr FP.RN.fin = X.C.input := by
    rw [e2]; simp [hg1, hctx, descentInput_take]
  have P2 : Pres [FP.RN.i] [FP.RN.fin] f g2 := (P1.trans p2).mono (by simp) (by simp)
  have d2 : g2.getSc FP.RN.d = X.C.P.d := by rw [P2.1 _ (by decide), hd]
  have ctx2 : g2.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂ := by
    rw [P2.2 _ (by decide), hctx]
  -- step 3: the vector
  have es2 : evalE g2 sideE = encodeSide s := hsE g2 (fun x hx => P2.1 x (by simpa using hx))
  have hL : evalE g2 (FP.coffE sideE) =
      ((X.C.P.d + 4 + (encodeSide s).toNat * (X.C.P.d + 1) : ℕ) : ℤ) := by
    cases s <;> simp [FP.coffE, FP.C, FP.V, evalE, encodeSide, d2, es2]
  obtain ⟨g3, s3, e3, p3⟩ := appendRange_det (procs := PR pp) FP.RN.fin FP.RN.ctx FP.RN.i
    (FP.coffE sideE)
    (.add (FP.coffE sideE) (.add (FP.V FP.RN.d) (FP.C 1))) g2
    (X.C.P.d + 4 + (encodeSide s).toNat * (X.C.P.d + 1)) (X.C.P.d + 4 +
      (encodeSide s).toNat * (X.C.P.d + 1) + (X.C.P.d + 1)) (by omega) (by decide)
    hL (by rw [ctx2, hlen]; cases s <;> simp [encodeSide] <;> omega)
    (fun f' h1 _ => by
      have hd' : f'.getSc FP.RN.d = X.C.P.d := by rw [h1 _ (by decide), d2]
      have es' : evalE f' sideE = encodeSide s :=
        hsE f' (fun x hx => (h1 x hx).trans (P2.1 x (by simpa using hx)))
      cases s <;> simp [FP.coffE, FP.C, FP.V, evalE, encodeSide, hd', es'])
  have fin3 : g3.getAr FP.RN.fin = X.C.input ++ X.C.encVec (X.vec s) := by
    rw [e3, fin2, ctx2, Nat.add_sub_cancel_left, descentInput_slice]
  have P3 : Pres [FP.RN.i] [FP.RN.fin] f g3 := (P2.trans p3).mono (by simp) (by simp)
  -- steps 4, 5: the pair
  have s4 := DetE.push (procs := PR pp) FP.RN.fin (FP.V FP.RN.a) g3
  set g4 := g3.setAr FP.RN.fin (g3.getAr FP.RN.fin ++ [evalE g3 (FP.V FP.RN.a)]) with hg4
  have ea : evalE g3 (FP.V FP.RN.a) = w.1 := by
    simp [evalE, FP.V, P3.1 FP.RN.a (by decide), ha]
  have s5 := DetE.push (procs := PR pp) FP.RN.fin (FP.V FP.RN.b) g4
  set g5 := g4.setAr FP.RN.fin (g4.getAr FP.RN.fin ++ [evalE g4 (FP.V FP.RN.b)]) with hg5
  have eb : evalE g4 (FP.V FP.RN.b) = w.2 := by
    simp [evalE, FP.V, hg4, P3.1 FP.RN.b (by decide), hb]
  have fin4 : g4.getAr FP.RN.fin = X.C.input ++ X.C.encVec (X.vec s) ++ [w.1] := by
    rw [hg4]; simp only [Frame.getAr_setAr, ite_true, fin3, ea]
  have fin5 : g5.getAr FP.RN.fin = X.C.input ++ X.C.encVec (X.vec s) ++ [w.1, w.2] := by
    rw [hg5]; simp only [Frame.getAr_setAr, ite_true, fin4, eb]; simp
  -- step 6: the leaf call
  have hcf : calleeFrame g5 [] [FP.RN.fin] =
      ⟨[], [X.C.input ++ X.C.encVec (X.vec s) ++ [w.1, w.2]]⟩ := by
    simp [calleeFrame, fin5]
  have s6 : DetE (PR pp) (FP.callB (LIx pp).formEval FP.RN.fin FP.RN.tmp) g5
      (g5.setAr FP.RN.tmp [X.C.f (X.vec s) w.1 w.2]) := by
    have hi : 13 < ((FP.stdLib pp).progs pp).length := by simp [FP.FactorLib.progs]
    exact lawEx_leafDet pp 13 hi (args := []) (arrArgs := [FP.RN.fin]) (o := FP.RN.tmp)
      (fr := g5) (out := [X.C.f (X.vec s) w.1 w.2]) (T0 := T0) (S0 := S0)
      (by rw [hcf]; exact hdet)
  set g6 := g5.setAr FP.RN.tmp [X.C.f (X.vec s) w.1 w.2] with hg6
  have s7 := DetE.assign (procs := PR pp) dst (FP.ix FP.RN.tmp (FP.C 0)) g6
  have e7 : evalE g6 (FP.ix FP.RN.tmp (FP.C 0)) = X.fs s w := by
    simp [evalE, FP.ix, FP.C, hg6, DescCtx.fs]
  rw [e7] at s7
  refine ⟨g6.setSc dst (X.fs s w), ?_, ?_, ?_⟩
  · exact DetE.seqs_cons (by simp) s1 (DetE.seqs_cons (by simp) s2 (DetE.seqs_cons (by simp) s3
      (DetE.seqs_cons (by simp) s4 (DetE.seqs_cons (by simp) s5
        (DetE.seqs_cons (by simp) s6 s7)))))
  · simp
  · have := ((((P3.trans (Pres.setAr FP.RN.fin _ g3)).trans (Pres.setAr FP.RN.fin _ g4)).trans
      (Pres.setAr FP.RN.tmp _ g5)).trans (Pres.setSc dst (X.fs s w) g6))
    exact this.mono (by simp) (by simp)

theorem det_formEval (pp : ParamProgs) (X : DescCtx) (q₀ : ℕ) (w : ℤ × ℤ)
    (hform : ∀ (c : X.C.Vec) (a b : ℤ), ∃ T0 S0 : ℝ, (FP.stdLib pp).formEval.DetFr
      ⟨[], [X.C.input ++ X.C.encVec c ++ [a, b]]⟩ [X.C.f c a b] T0 S0)
    (s : Side) (f : Frame) (hd : f.getSc FP.RN.d = X.C.P.d) (ha : f.getSc FP.RN.a = w.1)
    (hb : f.getSc FP.RN.b = w.2)
    (hctx : f.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂) :
    ∃ f', DetE (PR pp) (FP.formEvalS (LIx pp) (FP.C (encodeSide s)) FP.RN.fi) f f' ∧
      f'.getSc FP.RN.fi = X.fs s w ∧ Pres [FP.RN.i, FP.RN.fi] [FP.RN.fin, FP.RN.tmp] f f' :=
  det_formEval' pp X q₀ w hform s (FP.C (encodeSide s)) FP.RN.fi f
    (fun g _ => by simp [evalE, FP.C]) hd ha
    hb hctx

theorem det_pushPairs {procs : List Stmt} (sreg : ℕ) (f : Frame) (sv : ℤ) (ps : List ℤ)
    (K0 : List ℤ) (hs : f.getSc sreg = sv) (hkt : f.getAr FP.RN.kt = ps)
    (hK : f.getAr FP.RN.kids = K0) (hsreg : sreg ≠ FP.RN.t) :
    ∃ f', DetE procs (forS FP.RN.t (FP.C 0) (.len FP.RN.kt)
        (.seq (.push FP.RN.kids (FP.V sreg)) (.push FP.RN.kids (FP.ix FP.RN.kt (FP.V FP.RN.t)))))
        f f' ∧
      f'.getAr FP.RN.kids = K0 ++ ps.flatMap (fun p => [sv, p]) ∧
      Pres [FP.RN.t] [FP.RN.kids] f f' := by
  let I : ℕ → Frame → Prop := fun n f' =>
    (∀ x, x ≠ FP.RN.t → f'.getSc x = f.getSc x) ∧
    (∀ a, a ≠ FP.RN.kids → f'.getAr a = f.getAr a) ∧
    f'.getAr FP.RN.kids = K0 ++ (ps.take n).flatMap (fun p => [sv, p]) ∧ f'.getSc FP.RN.t = n
  obtain ⟨f', hd, hI⟩ := DetE.for_ (procs := procs) (v := FP.RN.t) (lo := FP.C 0)
    (hi := .len FP.RN.kt)
    (body := .seq (.push FP.RN.kids (FP.V sreg)) (.push FP.RN.kids (FP.ix FP.RN.kt (FP.V FP.RN.t))))
    I 0 ps.length (Nat.zero_le _) f (by simp [FP.C, evalE])
    ⟨fun x hx => by simp [Frame.getSc_setSc, hx], fun a _ => by simp, by simp [hK], by simp⟩
    (fun n f' hI => ⟨hI.2.2.2, by
      simp [evalE, hI.2.1 FP.RN.kt (by decide), hkt]⟩)
    (by
      intro n f' _ hnH hI
      obtain ⟨h1, h2, h3, h4⟩ := hI
      have hkt' : f'.getAr FP.RN.kt = ps := by rw [h2 _ (by decide), hkt]
      have hsv : f'.getSc sreg = sv := by rw [h1 _ hsreg, hs]
      set u := f'.setAr FP.RN.kids (f'.getAr FP.RN.kids ++ [evalE f' (FP.V sreg)]) with hu
      have hu1 : u.getSc FP.RN.t = n := by simp [hu, h4]
      have hu2 : u.getAr FP.RN.kt = ps := by
        simp (config := {decide := true}) [hu, hkt']
      have hu3 : u.getAr FP.RN.kids = f'.getAr FP.RN.kids ++ [sv] := by
        simp [hu, evalE, FP.V, hsv]
      have e2 : evalE u (FP.ix FP.RN.kt (FP.V FP.RN.t)) = ps.getD n 0 := by
        simp [evalE, FP.ix, FP.V, hu1, hu2]
      have hget : ps.getD n 0 = ps[n] := by simp [List.getD_eq_getElem?_getD, hnH]
      refine ⟨_, (DetE.push FP.RN.kids _ f').seq (DetE.push FP.RN.kids _ u), ?_, ?_, ?_⟩
      · simpa [hu, Frame.getSc_setAr] using h4
      · simp (config := {decide := true}) [evalE, hkt', hkt, hu, Frame.getAr_setAr]
      · refine ⟨fun x hx => by simp [Frame.getSc_setSc, Frame.getSc_setAr, hu, hx, h1 x hx],
          fun a ha => by simp [Frame.getAr_setSc, Frame.getAr_setAr, ha, h2 a ha, hu], ?_, by simp⟩
        simp only [Frame.getAr_setSc, Frame.getAr_setAr, ite_true]
        have htake : ps.take (n + 1) = ps.take n ++ [ps[n]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hnH]; rfl
        rw [e2, hu3, h3, hget, htake]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_assoc,
          List.cons_append, List.nil_append, List.append_nil])
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨f', hd, ?_, ⟨fun x hx => h1 x (by simpa using hx), fun a ha => h2 a (by simpa using ha)⟩⟩
  rw [h3, List.take_of_length_le le_rfl]

theorem Side.other_ne (ι : Side) : ι.other ≠ ι := by cases ι <;> simp [Side.other]

theorem kidsOf_flat (X : DescCtx) (ι : Side) (q j : ℕ) (w : ℤ × ℤ) :
    (X.kidsOf ι q j w).flatMap (fun k => [encodeSide k.1, (k.2 : ℤ)]) =
      ((DescCtx.childPrimes (X.fs ι w / q) X.C.P.B (X.C.P.ycap j) (X.cds ι)).map
        (fun p : ℕ => (p : ℤ))).flatMap (fun p => [encodeSide ι, p]) ++
      ((DescCtx.childPrimes (X.fs ι.other w) X.C.P.B (X.C.P.ycap j) (X.cds ι.other)).map
        (fun p : ℕ => (p : ℤ))).flatMap (fun p => [encodeSide ι.other, p]) := by
  simp [DescCtx.kidsOf, DescCtx.Cside, Side.other_ne ι, List.flatMap_append, List.flatMap_map,
    Function.comp_def]

theorem kidsFlat_length (kl : List (Side × ℕ)) :
    (kl.flatMap (fun k => [encodeSide k.1, (k.2 : ℤ)])).length = 2 * kl.length := by
  induction kl with
  | nil => simp
  | cons k l ih => simp [List.flatMap_cons, ih]; omega

theorem valid_LL (X : DescCtx) (F : Side × ℕ → Dist (DOut (List NodeRec)))
    (hF : ∀ k, (F k).Valid) : ∀ (l : List (Side × ℕ)) (s : RS), (LL F s l).Valid := by
  intro l
  induction l with
  | nil => intro s; exact Dist.valid_pure _
  | cons k l ih =>
    intro s
    refine Dist.valid_bind_all ?_ ih
    cases s with
    | fail => exact Dist.valid_pure _
    | split g => exact Dist.valid_pure _
    | ok ws => exact Dist.valid_map _ (hF k)

theorem Stage.call_out {procs : List Stmt} {p : ℕ} {args arrArgs : List ℕ} {o : ℕ} {fr : Frame}
    {J' : Frame → Prop} {L : Dist (List ℤ)}
    (h : Stage procs (procs.getD p .skip) (calleeFrame fr args arrArgs) J'
      (fun f => f.getAr 0) L) :
    Stage procs (.call p args arrArgs [] [o]) fr (fun f' => ∃ l, f' = fr.setAr o l)
      (fun f' => f'.getAr o) L := by
  obtain ⟨d, hd, -, hv, he⟩ := h
  have h1 := lawEx_call_out (procs := procs) (p := p) (args := args) (arrArgs := arrArgs)
    (rets := []) (arrRets := [o]) (fr := fr) (g := fun f => f.getAr 0)
    (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o) (proj := fun f => f)
    (dg := d.map (fun f => f.getAr 0)) (hd.map (fun f => f.getAr 0))
  refine ⟨(d.map (fun f => f.getAr 0)).map (fun l => fr.setAr o l), h1, ?_, hv, ?_⟩
  · intro x hx
    simp only [Dist.map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact ⟨_, rfl⟩
  · intro φ
    rw [Dist.expect_map, Dist.expect_map, Dist.expect_map]
    have := he φ
    rw [Dist.expect_map] at this
    simpa [Function.comp_def] using this

/-- The output word of a child call, read by the program: fail, split, or the node words. -/
def psi (ws : List ℤ) (v : List ℤ) : RS :=
  if v.getD 0 0 = 0 then .fail else if v.getD 0 0 = 1 then .split (v.getD 1 0)
  else .ok (ws ++ v.drop 1)

theorem psi_enc (ws : List ℤ) (o : DOut (List NodeRec)) :
    psi ws (encodeAlgOut o) = stepRS ws (encR o) := by
  cases o <;> simp [psi, encodeAlgOut, stepRS, encR]

open FP FP.RN in
theorem det_childEnd {procs : List Stmt} (fr : Frame) (l : List ℤ)
    (hl : fr.getAr cres = l) (ht : fr.getSc tag = 0) :
    ∃ f', DetE procs
      (.ite (.eq (ix cres (FP.C 0)) (FP.C 0)) (.assign tag (FP.C 1))
        (.ite (.eq (ix cres (FP.C 0)) (FP.C 1))
          (.seq (.assign g (ix cres (FP.C 1))) (.assign tag (FP.C 3)))
          (appendRange rels cres i (FP.C 1) (.len cres)))) fr f' ∧
      rsView f' = psi (fr.getAr rels) l ∧ Pres [tag, g, i] [rels] fr f' := by
  have e0 : evalE fr (ix cres (FP.C 0)) = l.getD 0 0 := by simp [evalE, ix, FP.C, hl]
  have eq0 : evalE fr (.eq (ix cres (FP.C 0)) (FP.C 0)) =
      if l.getD 0 0 = 0 then 1 else 0 := by
    show (if evalE fr (ix cres (FP.C 0)) = evalE fr (FP.C 0) then (1 : ℤ) else 0) = _
    rw [e0]; rfl
  have eq1 : evalE fr (.eq (ix cres (FP.C 0)) (FP.C 1)) =
      if l.getD 0 0 = 1 then 1 else 0 := by
    show (if evalE fr (ix cres (FP.C 0)) = evalE fr (FP.C 1) then (1 : ℤ) else 0) = _
    rw [e0]; rfl
  by_cases h0 : l.getD 0 0 = 0
  · have hc : evalE fr (.eq (ix cres (FP.C 0)) (FP.C 0)) ≠ 0 := by rw [eq0, if_pos h0]; simp
    refine ⟨_, DetE.ite_pos hc (DetE.assign tag (FP.C 1) fr), ?_, ?_⟩
    · rw [psi, if_pos h0]; simp [rsView, evalE, FP.C]
    · exact (Pres.setSc _ _ fr).mono (by simp) (by simp)
  by_cases h1 : l.getD 0 0 = 1
  · have hc0 : evalE fr (.eq (ix cres (FP.C 0)) (FP.C 0)) = 0 := by rw [eq0, if_neg h0]
    have hc1 : evalE fr (.eq (ix cres (FP.C 0)) (FP.C 1)) ≠ 0 := by rw [eq1, if_pos h1]; simp
    refine ⟨_, DetE.ite_neg hc0 (DetE.ite_pos hc1 ((DetE.assign g (ix cres (FP.C 1)) fr).seq
      (DetE.assign tag (FP.C 3) _))), ?_, ?_⟩
    · rw [psi, if_neg h0, if_pos h1]; simp [rsView, evalE, FP.C, ix, hl]
    · exact ((Pres.setSc g _ fr).trans (Pres.setSc tag _ _)).mono (by simp) (by simp)
  · have hc0 : evalE fr (.eq (ix cres (FP.C 0)) (FP.C 0)) = 0 := by rw [eq0, if_neg h0]
    have hc1 : evalE fr (.eq (ix cres (FP.C 0)) (FP.C 1)) = 0 := by rw [eq1, if_neg h1]
    have hlen : 1 ≤ l.length := by
      by_contra hh
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [this] at h0
    obtain ⟨f', hd, hr, hp⟩ := appendRange_det (procs := procs) rels cres i (FP.C 1)
      (.len cres) fr 1 l.length hlen (by decide) (by simp [evalE, FP.C]) (by simp [hl])
      (fun f' _ ha => by simp [evalE, ha cres (by decide), hl])
    refine ⟨f', DetE.ite_neg hc0 (DetE.ite_neg hc1 hd), ?_, hp.mono (by simp) (by simp)⟩
    have ht' : f'.getSc tag = 0 := by rw [hp.1 _ (by decide), ht]
    simp only [rsView, ht', ite_true]
    rw [hr, psi, if_neg h0, if_neg h1, hl, List.take_of_length_le (by simp [hl])]

def kcSc : List ℕ := [FP.RN.side, FP.RN.sig, FP.RN.N, FP.RN.a, FP.RN.b, FP.RN.fuel2]
def kcAr : List ℕ := [FP.RN.kids, FP.RN.H2, FP.RN.ctx, FP.RN.prm]

theorem KC.pres {X : DescCtx} {q₀ : ℕ} {ι : Side} {σ : ℤ} {w : ℤ × ℤ} {H' : List HEntry}
    {fuel : ℕ} {kl : List (Side × ℕ)} {f f' : Frame} {ss as : List ℕ}
    (h : KC X q₀ ι σ w H' fuel kl f) (hp : Pres ss as f f')
    (hs : ∀ x ∈ kcSc, x ∉ ss) (ha : ∀ a ∈ kcAr, a ∉ as) : KC X q₀ ι σ w H' fuel kl f' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp.2 _ (ha _ (by simp [kcAr]))]; exact h1
  · rw [hp.1 _ (hs _ (by simp [kcSc]))]; exact h2
  · rw [hp.1 _ (hs _ (by simp [kcSc]))]; exact h3
  · rw [hp.1 _ (hs _ (by simp [kcSc]))]; exact h4
  · rw [hp.1 _ (hs _ (by simp [kcSc]))]; exact h5
  · rw [hp.1 _ (hs _ (by simp [kcSc]))]; exact h6
  · rw [hp.1 _ (hs _ (by simp [kcSc]))]; exact h7
  · rw [hp.2 _ (ha _ (by simp [kcAr]))]; exact h8
  · rw [hp.2 _ (ha _ (by simp [kcAr]))]; exact h9
  · rw [hp.2 _ (ha _ (by simp [kcAr]))]; exact h10

theorem evalE_btwA (f : Frame) (x y : ℕ) :
    evalE f (FP.btw (.const 1) (.var x) (.var y)) ≠ 0 ↔ 1 < f.getSc x ∧ f.getSc x < f.getSc y := by
  simp only [FP.btw, FP.andE, evalE]
  by_cases h1 : 1 < f.getSc x <;> by_cases h2 : f.getSc x < f.getSc y <;> simp [h1, h2]

theorem evalE_eqvA (f : Frame) (x y : ℕ) :
    evalE f (.eq (.var x) (.var y)) ≠ 0 ↔ f.getSc x = f.getSc y := by
  simp only [evalE]
  by_cases h : f.getSc x = f.getSc y <;> simp [h]

theorem cr_eq (a b : ℤ) (p : ℕ) (hp : p.Prime) :
    ((a % (p : ℤ)) * ((((b : ZMod p)⁻¹).val : ℕ) : ℤ)) % (p : ℤ) =
      ((((a : ZMod p) * (b : ZMod p)⁻¹).val : ℕ) : ℤ) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  rw [ZMod.val_mul, Int.natCast_mod, Nat.cast_mul, ZMod.val_intCast]

theorem eqE_bind_pure {α : Type} (L : Dist α) : Dist.EqE (L.bind Dist.pure) L := by
  intro φ
  rw [Dist.expect_bind]
  simp


theorem crval (a b pz : ℤ) (p : ℕ) (hpz : pz = p) (hp : p.Prime) :
    ((a % pz) * ((((b : ZMod pz.toNat)⁻¹).val : ℕ) : ℤ)) % pz =
      ((((a : ZMod p) * (b : ZMod p)⁻¹).val : ℕ) : ℤ) := by
  subst hpz
  exact cr_eq a b p hp

theorem gcd_one_of_not_dvd (b : ℤ) (p : ℕ) (hp : p.Prime) (h : ¬ (p : ℤ) ∣ b) :
    Int.gcd b p = 1 := by
  have hcop : Nat.Coprime p b.natAbs :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (fun hh => h (Int.natCast_dvd.2 hh))
  simpa [Int.gcd, Nat.Coprime, Nat.gcd_comm] using hcop

/-- `KC` and the loop counter unchanged. -/
abbrev KCt (X : DescCtx) (q₀ : ℕ) (ι : Side) (σ : ℤ) (w : ℤ × ℤ) (H' : List HEntry) (fuel : ℕ)
    (kl : List (Side × ℕ)) (f f' : Frame) : Prop :=
  KC X q₀ ι σ w H' fuel kl f' ∧ f'.getSc FP.RN.t = f.getSc FP.RN.t

theorem stage_childCall (pp : ParamProgs) (X : DescCtx) (q₀ : ℕ) (ι : Side) (σ : ℤ) (fuel : ℕ)
    (w : ℤ × ℤ) (cp : Caps) (H' : List HEntry) (kl : List (Side × ℕ))
    (hpg : (PR pp).getD FP.Idx.gcd .skip = FP.gcdS)
    (hpm : (PR pp).getD FP.Idx.modInv .skip = FP.modInvS)
    (hrecV : ∀ ι' q' rq' H' σ', (X.algNodeCap cp fuel ι' q' rq' H' σ').Valid)
    (IH : ∀ ι' q' rq' H'' σ', QOK X.C.P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame X.C q₀ X.c₁ X.c₂ ι' q' rq' H'' σ' fuel).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0) ((X.algNodeCap cp fuel ι' q' rq' H'' σ').map encodeAlgOut))
    (k : Side × ℕ) (hk : QOK X.C.P k.2 (DescCtx.childRes k.2 w)) (f : Frame)
    (hKC : KC X q₀ ι σ w H' fuel kl f) (ht : f.getSc FP.RN.tag = 0)
    (hp : f.getSc FP.RN.p = k.2) (hs2 : f.getSc FP.RN.s2 = encodeSide k.1)
    (hsig : f.getSc FP.RN.sig2 = if k.1 = ι then -σ else σ) :
    Stage (PR pp) (FP.childCallS FP.RN.H2) f (KCt X q₀ ι σ w H' fuel kl f) rsView
      (stepL (kidLaw X cp fuel ι σ w H') k (rsView f)) := by
  classical
  have hF : (kidLaw X cp fuel ι σ w H' k).Valid := X.valid_childGate _ _ (hrecV _ _ _ _ _)
  have hrs : rsView f = .ok (f.getAr FP.RN.rels) := by simp [rsView, ht]
  have hKCN := hKC.2.2.2.1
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
  have KC2 : KC X q₀ ι σ w H' fuel kl f2 :=
    hKC.pres P2 (by decide) (by decide)
  have hrs2 : rsView f2 = .ok (f2.getAr FP.RN.rels) := by simp [rsView, ht2]
  have hrels2 : f2.getAr FP.RN.rels = f.getAr FP.RN.rels := P2.2 _ (by decide)
  unfold FP.childCallS
  refine Stage.seqs_det (procs := PR pp) [_] (by simp)
    [FP.callA FP.Idx.gcd [FP.RN.p, FP.RN.N] FP.RN.tmp,
     .assign FP.RN.g (FP.ix FP.RN.tmp (FP.C 0))] (f' := f2) ⟨f1, d1, f2, d2, rfl⟩ ?_
  refine Stage.ite ?_
  have hb2 : f2.getSc FP.RN.b = w.2 := by rw [P2.1 _ (by decide)]; exact hKC.2.2.2.2.2.1
  have hKCt : ∀ (c : ℤ), KC X q₀ ι σ w H' fuel kl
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
    have hdet := Stage.det (procs := PR pp) (J := KCt X q₀ ι σ w H' fuel kl f) rsView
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
    have hdet := Stage.det (procs := PR pp) (J := KCt X q₀ ι σ w H' fuel kl f) rsView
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
    have hdet := Stage.det (procs := PR pp) (J := KCt X q₀ ι σ w H' fuel kl f) rsView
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
  have ha2 : f2.getSc FP.RN.a = w.1 := by rw [P2.1 _ (by decide)]; exact hKC.2.2.2.2.1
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
  have KC4 : KC X q₀ ι σ w H' fuel kl f4 := hKC.pres P4 (by decide) (by decide)
  have ht4 : f4.getSc FP.RN.tag = 0 := by rw [P4.1 _ (by decide)]; exact ht
  have hrels4 : f4.getAr FP.RN.rels = f.getAr FP.RN.rels := P4.2 _ (by decide)
  have s2' : f4.getSc FP.RN.s2 = encodeSide k.1 := by rw [P4.1 _ (by decide)]; exact hs2
  have p' : f4.getSc FP.RN.p = k.2 := by rw [P4.1 _ (by decide)]; exact hp
  have cr' : f4.getSc FP.RN.cr = (DescCtx.childRes k.2 w : ℕ) := by simp [hf4]
  have sig2' : f4.getSc FP.RN.sig2 = if k.1 = ι then -σ else σ := by
    rw [P4.1 _ (by decide)]; exact hsig
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := KC4
  have hcf : calleeFrame f4 [FP.RN.s2, FP.RN.p, FP.RN.cr, FP.RN.sig2, FP.RN.fuel2]
      [FP.RN.nil, FP.RN.ctx, FP.RN.H2, FP.RN.prm] =
      (algFrame X.C q₀ X.c₁ X.c₂ k.1 k.2 (DescCtx.childRes k.2 w) H'
        (if k.1 = ι then -σ else σ) fuel).setAr 0 (f4.getAr FP.RN.nil) := by
    simp only [calleeFrame, algFrame, Frame.setAr, List.map_cons, List.map_nil, setPad]
    simp [s2', p', cr', sig2', c7, c9, c8, c10]
  have hIH := IH k.1 k.2 (DescCtx.childRes k.2 w) H' (if k.1 = ι then -σ else σ) hk
    (f4.getAr FP.RN.nil)
  have hcall := Stage.call_out (procs := PR pp) (p := FP.Idx.algNode)
    (args := [FP.RN.s2, FP.RN.p, FP.RN.cr, FP.RN.sig2, FP.RN.fuel2])
    (arrArgs := [FP.RN.nil, FP.RN.ctx, FP.RN.H2, FP.RN.prm]) (o := FP.RN.cres) (fr := f4)
    (by rw [hcf]; exact hIH)
  have hFk : kidLaw X cp fuel ι σ w H' k = (X.algNodeCap cp fuel k.1 k.2
      (DescCtx.childRes k.2 w) H' (if k.1 = ι then -σ else σ)) := by
    simp [kidLaw, DescCtx.childGate, hA, hB, hC]
  have hmain : Stage (PR pp) (FP.seqs [
      .call FP.Idx.algNode [FP.RN.s2, FP.RN.p, FP.RN.cr, FP.RN.sig2, FP.RN.fuel2]
        [FP.RN.nil, FP.RN.ctx, FP.RN.H2, FP.RN.prm] [] [FP.RN.cres],
      .ite (.eq (FP.ix FP.RN.cres (FP.C 0)) (FP.C 0)) (.assign FP.RN.tag (FP.C 1))
        (.ite (.eq (FP.ix FP.RN.cres (FP.C 0)) (FP.C 1))
          (.seq (.assign FP.RN.g (FP.ix FP.RN.cres (FP.C 1))) (.assign FP.RN.tag (FP.C 3)))
          (FP.appendRange FP.RN.rels FP.RN.cres FP.RN.i (FP.C 1) (.len FP.RN.cres)))])
      f4 (KCt X q₀ ι σ w H' fuel kl f) rsView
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
    have hKC' : KC X q₀ ι σ w H' fuel kl f'' ∧ f''.getSc FP.RN.t = f.getSc FP.RN.t := by
      refine ⟨KC.pres ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ hPf (by decide) (by decide), ?_⟩
      rw [hPf.1 _ (by decide), P4.1 _ (by decide)]
    have hr' : (f4.setAr FP.RN.cres l).getAr FP.RN.rels = f.getAr FP.RN.rels := by
      rw [Frame.getAr_setAr, if_neg (by decide), hrels4]
    have hdet := Stage.det (procs := PR pp) (J := KCt X q₀ ι σ w H' fuel kl f) rsView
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

theorem flatMap_pair_getD {α : Type} (u v : α → ℤ) :
    ∀ (kl : List α) (i : ℕ) (hi : i < kl.length),
      (kl.flatMap fun k => [u k, v k]).getD (2 * i) 0 = u kl[i] ∧
      (kl.flatMap fun k => [u k, v k]).getD (2 * i + 1) 0 = v kl[i] := by
  intro kl
  induction kl with
  | nil => intro i hi; simp at hi
  | cons a l ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      have h := ih i (by simpa using hi)
      have e1 : 2 * (i + 1) = 2 * i + 2 := by ring
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, e1]
      constructor
      · simpa using h.1
      · simpa using h.2

theorem encodeSide_inj (a b : Side) : encodeSide a = encodeSide b ↔ a = b := by
  cases a <;> cases b <;> simp [encodeSide]

theorem stepL_notok (F : Side × ℕ → Dist (DOut (List NodeRec))) (k : Side × ℕ) (s : RS)
    (hs : ∀ ws, s ≠ .ok ws) : stepL F k s = Dist.pure s := by
  cases s with
  | fail => rfl
  | split g => rfl
  | ok ws => exact absurd rfl (hs ws)

/-! ### Skeleton: the sub-lemmas -/

section Skeleton

variable (pp : ParamProgs)

/-- **The history copy** (`H2 := H ++ [(a, b, f₁(a), f₂(a))]`), the leaf `formEval` twice. -/
theorem det_hist (X : DescCtx) (q₀ : ℕ) (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ)
    (fuel : ℕ) (w : ℤ × ℤ)
    (hform : ∀ (c : X.C.Vec) (a b : ℤ), ∃ T0 S0 : ℝ, (FP.stdLib pp).formEval.DetFr
      ⟨[], [X.C.input ++ X.C.encVec c ++ [a, b]]⟩ [X.C.f c a b] T0 S0)
    (f : Frame) (hf : AccD X q₀ ι q rq H σ fuel w f) :
    ∃ f₁, DetRun (PR pp) ((acceptPre (LIx pp)).take 7) f f₁ ∧
      Pres [FP.RN.i, FP.RN.fi] [FP.RN.fin, FP.RN.tmp, FP.RN.H2] f f₁ ∧
      f₁.getAr FP.RN.H2 = FP.histWord (histOf X H w) := by
  obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18,
    l19, l20, l21, l22, l23⟩, ha, hb, -⟩ := hf
  -- step 1: copy
  have c1 := DetE.clear (procs := PR pp) FP.RN.H2 f
  set g0 := f.setAr FP.RN.H2 [] with hg0
  obtain ⟨g1, c2, e1, p1⟩ := appendA_det (procs := PR pp) FP.RN.H2 FP.RN.H FP.RN.i g0 (by decide)
  have H1 : g1.getAr FP.RN.H2 = FP.histWord H := by
    rw [e1]; simp [hg0, l22]
  have P1 : Pres [FP.RN.i] [FP.RN.H2] f g1 :=
    ((Pres.setAr FP.RN.H2 [] f).trans p1).mono (by simp) (by simp)
  -- steps 2, 3: the pair
  have c3 := DetE.push (procs := PR pp) FP.RN.H2 (FP.V FP.RN.a) g1
  set g2 := g1.setAr FP.RN.H2 (g1.getAr FP.RN.H2 ++ [evalE g1 (FP.V FP.RN.a)]) with hg2
  have ea : evalE g1 (FP.V FP.RN.a) = w.1 := by
    simp [evalE, FP.V, P1.1 FP.RN.a (by decide), ha]
  have c4 := DetE.push (procs := PR pp) FP.RN.H2 (FP.V FP.RN.b) g2
  set g3 := g2.setAr FP.RN.H2 (g2.getAr FP.RN.H2 ++ [evalE g2 (FP.V FP.RN.b)]) with hg3
  have eb : evalE g2 (FP.V FP.RN.b) = w.2 := by
    simp [evalE, FP.V, hg2, P1.1 FP.RN.b (by decide), hb]
  have P3 : Pres [FP.RN.i] [FP.RN.H2] f g3 :=
    ((P1.trans (Pres.setAr FP.RN.H2 _ g1)).trans (Pres.setAr FP.RN.H2 _ g2)).mono
      (by simp) (by simp)
  have H3 : g3.getAr FP.RN.H2 = FP.histWord H ++ [w.1, w.2] := by
    rw [hg3]; simp only [Frame.getAr_setAr, ite_true]; rw [eb, hg2]
    simp only [Frame.getAr_setAr, ite_true, H1, ea]; simp
  -- step 4: f₁(a)
  have hd3 : g3.getSc FP.RN.d = X.C.P.d := by rw [P3.1 _ (by decide)]; exact l9
  have ha3 : g3.getSc FP.RN.a = w.1 := by rw [P3.1 _ (by decide)]; exact ha
  have hb3 : g3.getSc FP.RN.b = w.2 := by rw [P3.1 _ (by decide)]; exact hb
  have hc3 : g3.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂ := by
    rw [P3.2 _ (by decide)]; exact l21
  obtain ⟨g4, c5, e4, p4⟩ := det_formEval pp X q₀ w hform .one g3 hd3 ha3 hb3 hc3
  have c6 := DetE.push (procs := PR pp) FP.RN.H2 (FP.V FP.RN.fi) g4
  set g5 := g4.setAr FP.RN.H2 (g4.getAr FP.RN.H2 ++ [evalE g4 (FP.V FP.RN.fi)]) with hg5
  have P5 : Pres [FP.RN.i, FP.RN.fi] [FP.RN.fin, FP.RN.tmp, FP.RN.H2] f g5 :=
    ((P3.trans p4).trans (Pres.setAr FP.RN.H2 _ g4)).mono (by simp) (by simp)
  have H5 : g5.getAr FP.RN.H2 = FP.histWord H ++ [w.1, w.2, X.fs .one w] := by
    rw [hg5]; simp only [Frame.getAr_setAr, ite_true]
    rw [p4.2 FP.RN.H2 (by decide), H3]; simp [evalE, FP.V, e4]
  -- step 5: f₂(a)
  have hd5 : g5.getSc FP.RN.d = X.C.P.d := by rw [P5.1 _ (by decide)]; exact l9
  have ha5 : g5.getSc FP.RN.a = w.1 := by rw [P5.1 _ (by decide)]; exact ha
  have hb5 : g5.getSc FP.RN.b = w.2 := by rw [P5.1 _ (by decide)]; exact hb
  have hc5 : g5.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂ := by
    rw [P5.2 _ (by decide)]; exact l21
  obtain ⟨g6, c7, e6, p6⟩ := det_formEval pp X q₀ w hform .two g5 hd5 ha5 hb5 hc5
  have c8 := DetE.push (procs := PR pp) FP.RN.H2 (FP.V FP.RN.fi) g6
  have P7 : Pres [FP.RN.i, FP.RN.fi] [FP.RN.fin, FP.RN.tmp, FP.RN.H2] f
      (g6.setAr FP.RN.H2 (g6.getAr FP.RN.H2 ++ [evalE g6 (FP.V FP.RN.fi)])) :=
    ((P5.trans p6).trans (Pres.setAr FP.RN.H2 _ g6)).mono (by simp) (by simp)
  refine ⟨_, ⟨g1, DetE.seq c1 c2, g2, c3, g3, c4, g4, c5, g5, c6, g6, c7, _, c8, rfl⟩, P7, ?_⟩
  simp only [Frame.getAr_setAr, ite_true]
  rw [p6.2 FP.RN.H2 (by decide), H5]
  simp [evalE, FP.V, e6, FP.histWord, histOf]

/-- **`ycp`, `cdS`, `cdO`**: `Y_{kk} = y(j)` and the leading coefficients of the two sides. -/
theorem det_ycd (X : DescCtx) (q₀ : ℕ) (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ)
    (fuel : ℕ) (w : ℤ × ℤ) (f₀ : Frame) (hf : AccD X q₀ ι q rq H σ fuel w f₀) (f : Frame)
    (hPres : Pres [FP.RN.i, FP.RN.fi] [FP.RN.fin, FP.RN.tmp, FP.RN.H2] f₀ f) :
    ∃ f₁, DetRun (PR pp) (((acceptPre (LIx pp)).drop 7).take 4) f f₁ ∧
      Pres [FP.RN.ycp, FP.RN.cdS, FP.RN.cdO] [FP.RN.kids] f f₁ ∧
      f₁.getSc FP.RN.ycp = (X.C.P.ycap (X.C.P.bucket q) : ℤ) ∧
      f₁.getSc FP.RN.cdS = X.cds ι ∧ f₁.getSc FP.RN.cdO = X.cds ι.other ∧
      f₁.getAr FP.RN.kids = [] := by
  obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18,
    l19, l20, l21, l22, l23⟩, ha, hb, hj, hkk, -⟩ := hf
  have hsc : ∀ x, x ≠ FP.RN.i → x ≠ FP.RN.fi → f.getSc x = f₀.getSc x :=
    fun x h1 h2 => hPres.1 x (by simp [h1, h2])
  have har : ∀ a, a ≠ FP.RN.fin → a ≠ FP.RN.tmp → a ≠ FP.RN.H2 → f.getAr a = f₀.getAr a :=
    fun a h1 h2 h3 => hPres.2 a (by simp [h1, h2, h3])
  have fkk : f.getSc FP.RN.kk = ((min (X.C.P.bucket q + 2) X.C.P.J : ℕ) : ℤ) := by
    rw [hsc _ (by decide) (by decide)]; exact hkk
  have fJ : f.getSc FP.RN.J = X.C.P.J := by rw [hsc _ (by decide) (by decide)]; exact l10
  have fM : f.getSc FP.RN.M = X.C.P.M := by rw [hsc _ (by decide) (by decide)]; exact l11
  have fW : f.getSc FP.RN.W = X.C.P.W := by rw [hsc _ (by decide) (by decide)]; exact l12
  have fd : f.getSc FP.RN.d = X.C.P.d := by rw [hsc _ (by decide) (by decide)]; exact l9
  have fside : f.getSc FP.RN.side = encodeSide ι := by
    rw [hsc _ (by decide) (by decide)]; exact l1
  have fother : f.getSc FP.RN.other = encodeSide ι.other := by
    rw [hsc _ (by decide) (by decide), encodeSide_other]; exact l20
  have fprm : f.getAr FP.RN.prm = FP.paramWord X.C.P := by
    rw [har _ (by decide) (by decide) (by decide)]; exact l23
  have fctx : f.getAr FP.RN.ctx = FactorProgram.descentInput X.C q₀ X.c₁ X.c₂ := by
    rw [har _ (by decide) (by decide) (by decide)]; exact l21
  have d1 := yAt_det (procs := PR pp) X.C.P FP.RN.ycp (FP.V FP.RN.kk) f fprm fJ
    (min (X.C.P.bucket q + 2) X.C.P.J) (by simpa [FP.V, evalE] using fkk)
  set f1 := f.setSc FP.RN.ycp (X.C.P.Y (min (X.C.P.bucket q + 2) X.C.P.J)) with hf1
  have d2 := DetE.assign (procs := PR pp) FP.RN.cdS (FP.cdE (FP.V FP.RN.side)) f1
  have e2 : evalE f1 (FP.cdE (FP.V FP.RN.side)) = X.cds ι := by
    refine evalE_cdE X q₀ f1 ι _ ?_ ?_ ?_ ?_ ?_
    · simp (config := {decide := true}) [hf1, evalE, FP.V, fside]
    · simp (config := {decide := true}) [hf1, fM]
    · simp (config := {decide := true}) [hf1, fW]
    · simp (config := {decide := true}) [hf1, fd]
    · simp [hf1, fctx]
  rw [e2] at d2
  set f2 := f1.setSc FP.RN.cdS (X.cds ι) with hf2
  have d3 := DetE.assign (procs := PR pp) FP.RN.cdO (FP.cdE (FP.V FP.RN.other)) f2
  have e3 : evalE f2 (FP.cdE (FP.V FP.RN.other)) = X.cds ι.other := by
    refine evalE_cdE X q₀ f2 ι.other _ ?_ ?_ ?_ ?_ ?_
    · simp (config := {decide := true}) [hf2, hf1, evalE, FP.V, fother]
    · simp (config := {decide := true}) [hf2, hf1, fM]
    · simp (config := {decide := true}) [hf2, hf1, fW]
    · simp (config := {decide := true}) [hf2, hf1, fd]
    · simp [hf2, hf1, fctx]
  rw [e3] at d3
  set f3 := f2.setSc FP.RN.cdO (X.cds ι.other) with hf3
  have d4 := DetE.clear (procs := PR pp) FP.RN.kids f3
  refine ⟨f3.setAr FP.RN.kids [], ⟨f1, d1, f2, d2, f3, d3, _, d4, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := (Pres.setSc FP.RN.ycp (X.C.P.Y (min (X.C.P.bucket q + 2) X.C.P.J) : ℤ) f).trans
      ((Pres.setSc FP.RN.cdS (X.cds ι) f1).trans ((Pres.setSc FP.RN.cdO (X.cds ι.other) f2).trans
        (Pres.setAr FP.RN.kids [] f3)))
    exact this.mono (by simp) (by simp)
  · simp (config := {decide := true}) [hf3, hf2, hf1, Params.ycap]
  · simp (config := {decide := true}) [hf3, hf2]
  · simp (config := {decide := true}) [hf3]
  · simp

/-- **The children list**: two `childPrimes` calls and the copy loops, then `rels := []`,
`tag := 0`, `fuel2 := fuel - 1`. -/
theorem det_kids (X : DescCtx) (q₀ : ℕ) (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ)
    (fuel : ℕ) (w : ℤ × ℤ)
    (hcp : (PR pp).getD FP.Idx.childPrimes .skip = FP.childPrimesS)
    (f₀ : Frame) (hf : AccD X q₀ ι q rq H σ fuel w f₀) (f : Frame)
    (hPres : Pres [FP.RN.i, FP.RN.fi, FP.RN.ycp, FP.RN.cdS, FP.RN.cdO]
      [FP.RN.fin, FP.RN.tmp, FP.RN.H2, FP.RN.kids] f₀ f)
    (hycp : f.getSc FP.RN.ycp = (X.C.P.ycap (X.C.P.bucket q) : ℤ))
    (hcdS : f.getSc FP.RN.cdS = X.cds ι) (hcdO : f.getSc FP.RN.cdO = X.cds ι.other)
    (hk : f.getAr FP.RN.kids = []) :
    ∃ f₁, DetRun (PR pp) ((acceptPre (LIx pp)).drop 11) f f₁ ∧
      Pres [FP.RN.t, FP.RN.tag, FP.RN.fuel2] [FP.RN.kt, FP.RN.kids, FP.RN.rels, FP.RN.tmp]
        f f₁ ∧
      f₁.getAr FP.RN.kids = (X.kidsOf ι q (X.C.P.bucket q) w).flatMap
        (fun k => [encodeSide k.1, (k.2 : ℤ)]) ∧
      f₁.getSc FP.RN.tag = 0 ∧ f₁.getAr FP.RN.rels = [] ∧ f₁.getSc FP.RN.fuel2 = fuel := by
  obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18,
    l19, l20, l21, l22, l23⟩, ha, hb, hj, hkk, h1, h2, hfc, hfc2⟩ := hf
  have hsc : ∀ x, x ≠ FP.RN.i → x ≠ FP.RN.fi → x ≠ FP.RN.ycp → x ≠ FP.RN.cdS →
      x ≠ FP.RN.cdO → f.getSc x = f₀.getSc x :=
    fun x h1 h2 h3 h4 h5 => hPres.1 x (by simp [h1, h2, h3, h4, h5])
  have har : ∀ a, a ≠ FP.RN.fin → a ≠ FP.RN.tmp → a ≠ FP.RN.H2 → a ≠ FP.RN.kids →
      f.getAr a = f₀.getAr a :=
    fun a h1 h2 h3 h4 => hPres.2 a (by simp [h1, h2, h3, h4])
  have fB : f.getSc FP.RN.B = X.C.P.B := by
    rw [hsc _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l13
  have fside : f.getSc FP.RN.side = encodeSide ι := by
    rw [hsc _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l1
  have fother : f.getSc FP.RN.other = encodeSide ι.other := by
    rw [hsc _ (by decide) (by decide) (by decide) (by decide) (by decide), encodeSide_other]
    exact l20
  have ffuel : f.getSc FP.RN.fuel = ((fuel + 1 : ℕ) : ℤ) := by
    rw [hsc _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact l5
  have ffc : f.getAr FP.RN.facC = FP.facWord (X.fs ι w / q).toNat := by
    rw [har _ (by decide) (by decide) (by decide) (by decide)]; exact hfc
  have ffc2 : f.getAr FP.RN.facC2 = FP.facWord (X.fs ι.other w).toNat := by
    rw [har _ (by decide) (by decide) (by decide) (by decide)]; exact hfc2
  -- the two lists of primes
  set M1 : List ℤ := ((DescCtx.childPrimes (X.fs ι w / q) X.C.P.B
    (X.C.P.ycap (X.C.P.bucket q)) (X.cds ι)).map fun p : ℕ => (p : ℤ)) with hM1
  set M2 : List ℤ := ((DescCtx.childPrimes (X.fs ι.other w) X.C.P.B
    (X.C.P.ycap (X.C.P.bucket q)) (X.cds ι.other)).map fun p : ℕ => (p : ℤ)) with hM2
  have c1 : LawEx (PR pp) (.call FP.Idx.childPrimes [FP.RN.B, FP.RN.ycp, FP.RN.cdS]
      [FP.RN.nil, FP.RN.facC] [] [FP.RN.kt]) f (fun o' => o'.fr)
      (Dist.pure (f.setAr FP.RN.kt M1)) := by
    have := childPrimesCall_law' (procs := PR pp) hcp f FP.RN.B FP.RN.ycp FP.RN.cdS FP.RN.facC
      FP.RN.kt (X.fs ι w / q).toNat (by omega) ffc
    rw [fB, hycp, hcdS, Int.toNat_of_nonneg (by omega : 0 ≤ X.fs ι w / q)] at this
    simpa [hM1] using this
  set g1 := f.setAr FP.RN.kt M1 with hg1
  have g1side : g1.getSc FP.RN.side = encodeSide ι := by simp [hg1, fside]
  obtain ⟨g2, c2, k2, p2⟩ := det_pushPairs (procs := PR pp) FP.RN.side g1 (encodeSide ι) M1 []
    g1side (by simp [hg1]) (by simp (config := {decide := true}) [hg1, hk]) (by decide)
  have c3 : LawEx (PR pp) (.call FP.Idx.childPrimes [FP.RN.B, FP.RN.ycp, FP.RN.cdO]
      [FP.RN.nil, FP.RN.facC2] [] [FP.RN.kt]) g2 (fun o' => o'.fr)
      (Dist.pure (g2.setAr FP.RN.kt M2)) := by
    have hB2 : g2.getSc FP.RN.B = X.C.P.B := by rw [p2.1 _ (by decide)]; simp [hg1, fB]
    have hy2 : g2.getSc FP.RN.ycp = (X.C.P.ycap (X.C.P.bucket q) : ℤ) := by
      rw [p2.1 _ (by decide)]; simp [hg1, hycp]
    have hc2 : g2.getSc FP.RN.cdO = X.cds ι.other := by
      rw [p2.1 _ (by decide)]; simp [hg1, hcdO]
    have hf2 : g2.getAr FP.RN.facC2 = FP.facWord (X.fs ι.other w).toNat := by
      rw [p2.2 _ (by decide)]; simp [hg1, ffc2]
    have := childPrimesCall_law' (procs := PR pp) hcp g2 FP.RN.B FP.RN.ycp FP.RN.cdO FP.RN.facC2
      FP.RN.kt (X.fs ι.other w).toNat (by omega) hf2
    rw [hB2, hy2, hc2, Int.toNat_of_nonneg (by omega : 0 ≤ X.fs ι.other w)] at this
    simpa [hM2] using this
  set g3 := g2.setAr FP.RN.kt M2 with hg3
  have g3other : g3.getSc FP.RN.other = encodeSide ι.other := by
    simp [hg3]; rw [p2.1 _ (by decide)]; simp [hg1, fother]
  obtain ⟨g4, c4, k4, p4⟩ := det_pushPairs (procs := PR pp) FP.RN.other g3 (encodeSide ι.other)
    M2 (M1.flatMap fun p => [encodeSide ι, p]) g3other (by simp [hg3])
    (by simp (config := {decide := true}) [hg3, k2]) (by decide)
  have c5 := DetE.clear (procs := PR pp) FP.RN.rels g4
  have c6 := DetE.assign (procs := PR pp) FP.RN.tag (FP.C 0) (g4.setAr FP.RN.rels [])
  set g5 := g4.setAr FP.RN.rels [] with hg5
  set g6 := g5.setSc FP.RN.tag (evalE g5 (FP.C 0)) with hg6
  have c7 := DetE.assign (procs := PR pp) FP.RN.fuel2 (.sub (FP.V FP.RN.fuel) (FP.C 1)) g6
  have g3fuel : g3.getSc FP.RN.fuel = ((fuel + 1 : ℕ) : ℤ) := by
    rw [hg3, Frame.getSc_setAr, p2.1 FP.RN.fuel (by decide), hg1, Frame.getSc_setAr, ffuel]
  have g4fuel : g4.getSc FP.RN.fuel = ((fuel + 1 : ℕ) : ℤ) := by
    rw [p4.1 FP.RN.fuel (by decide), g3fuel]
  have g6fuel : g6.getSc FP.RN.fuel = ((fuel + 1 : ℕ) : ℤ) := by
    rw [hg6, Frame.getSc_setSc, if_neg (by decide), hg5, Frame.getSc_setAr, g4fuel]
  have hfu : evalE g6 (.sub (FP.V FP.RN.fuel) (FP.C 1)) = fuel := by
    simp [evalE, FP.V, FP.C, g6fuel]
  rw [hfu] at c7
  refine ⟨_, ⟨g1, c1, g2, c2, g3, c3, g4, c4, g5, c5, g6, c6, _, c7, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have := ((((((Pres.setAr FP.RN.kt M1 f).trans p2).trans (Pres.setAr FP.RN.kt M2 g2)).trans
      p4).trans (Pres.setAr FP.RN.rels [] g4)).trans (Pres.setSc FP.RN.tag _ g5)).trans
      (Pres.setSc FP.RN.fuel2 (fuel : ℤ) g6)
    exact this.mono (by simp) (by simp)
  · simp (config := {decide := true}) [hg6, hg5, k4, kidsOf_flat X ι q (X.C.P.bucket q) w, hM1, hM2]
  · simp (config := {decide := true}) [hg6, evalE, FP.C]
  · simp (config := {decide := true}) [hg6, hg5]
  · simp

/-- **One iteration of the children loop** (`acceptBody; t := t + 1`) at the child `kl[t₀]`. -/
theorem stage_iter (X : DescCtx) (q₀ : ℕ) (ι : Side) (σ : ℤ) (fuel : ℕ) (w : ℤ × ℤ)
    (cp : Caps) (H' : List HEntry) (kl : List (Side × ℕ))
    (hpg : (PR pp).getD FP.Idx.gcd .skip = FP.gcdS)
    (hpm : (PR pp).getD FP.Idx.modInv .skip = FP.modInvS)
    (hQ : ∀ k ∈ kl, QOK X.C.P k.2 (DescCtx.childRes k.2 w))
    (hrecV : ∀ ι' q' rq' H' σ', (X.algNodeCap cp fuel ι' q' rq' H' σ').Valid)
    (IH : ∀ ι' q' rq' H'' σ', QOK X.C.P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame X.C q₀ X.c₁ X.c₂ ι' q' rq' H'' σ' fuel).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0) ((X.algNodeCap cp fuel ι' q' rq' H'' σ').map encodeAlgOut))
    (t₀ : ℕ) (ht₀ : t₀ < kl.length) (f : Frame) (hKC : KC X q₀ ι σ w H' fuel kl f)
    (ht : f.getSc FP.RN.t = t₀) :
    Stage (PR pp) (.seq acceptBody (.assign FP.RN.t (.add (.var FP.RN.t) (.const 1)))) f
      (fun f' => KC X q₀ ι σ w H' fuel kl f' ∧ f'.getSc FP.RN.t = t₀ + 1) rsView
      (stepL (kidLaw X cp fuel ι σ w H') kl[t₀] (rsView f)) := by
  classical
  set k := kl[t₀] with hk
  have hkQ : QOK X.C.P k.2 (DescCtx.childRes k.2 w) := hQ k (List.getElem_mem ht₀)
  have hF : (kidLaw X cp fuel ι σ w H' k).Valid := X.valid_childGate _ _ (hrecV _ _ _ _ _)
  have hvalid : (stepL (kidLaw X cp fuel ι σ w H') k (rsView f)).Valid := by
    unfold stepL
    cases rsView f with
    | fail => exact Dist.valid_pure _
    | split g => exact Dist.valid_pure _
    | ok ws => exact Dist.valid_map _ hF
  have hbody : Stage (PR pp) acceptBody f
      (fun f' => KC X q₀ ι σ w H' fuel kl f' ∧ f'.getSc FP.RN.t = t₀) rsView
      (stepL (kidLaw X cp fuel ι σ w H') k (rsView f)) := by
    unfold acceptBody FP.when
    refine Stage.ite ?_
    by_cases ht0 : f.getSc FP.RN.tag = 0
    · have hc : evalE f (.eq (FP.V FP.RN.tag) (FP.C 0)) ≠ 0 := by
        simp [evalE, FP.V, FP.C, ht0]
      rw [ite_eq_left hc]
      have hk1 := flatMap_pair_getD (fun k : Side × ℕ => encodeSide k.1) (fun k => (k.2 : ℤ)) kl
        t₀ ht₀
      have e1 : evalE f (FP.ix FP.RN.kids (.mul (FP.C 2) (FP.V FP.RN.t))) = encodeSide k.1 := by
        simp only [evalE, FP.ix, FP.C, FP.V, hKC.1, ht]
        have : ((2 : ℤ) * (t₀ : ℤ)).toNat = 2 * t₀ := by omega
        rw [this]; exact hk1.1
      have d1 := DetE.assign (procs := PR pp) FP.RN.s2
        (FP.ix FP.RN.kids (.mul (FP.C 2) (FP.V FP.RN.t))) f
      rw [e1] at d1
      set f1 := f.setSc FP.RN.s2 (encodeSide k.1) with hf1
      have e2 : evalE f1 (FP.ix FP.RN.kids (.add (.mul (FP.C 2) (FP.V FP.RN.t)) (FP.C 1))) =
          k.2 := by
        simp only [evalE, FP.ix, FP.C, FP.V]
        have h1 : f1.getAr FP.RN.kids = f.getAr FP.RN.kids := by simp [hf1]
        have h2 : f1.getSc FP.RN.t = t₀ := by
          rw [hf1, Frame.getSc_setSc, if_neg (by decide), ht]
        rw [h1, h2, hKC.1]
        have : ((2 : ℤ) * (t₀ : ℤ) + 1).toNat = 2 * t₀ + 1 := by omega
        rw [this]; exact hk1.2
      have d2 := DetE.assign (procs := PR pp) FP.RN.p
        (FP.ix FP.RN.kids (.add (.mul (FP.C 2) (FP.V FP.RN.t)) (FP.C 1))) f1
      rw [e2] at d2
      set f2 := f1.setSc FP.RN.p (k.2 : ℤ) with hf2
      have hs2' : f2.getSc FP.RN.s2 = encodeSide k.1 := by simp [hf2, hf1]
      have hside2 : f2.getSc FP.RN.side = encodeSide ι := by simp [hf2, hf1, hKC.2.1]
      have hsig2 : f2.getSc FP.RN.sig = σ := by simp [hf2, hf1, hKC.2.2.1]
      obtain ⟨f3, d3, hsg3, P3⟩ : ∃ f3, DetE (PR pp)
          (.ite (.eq (FP.V FP.RN.s2) (FP.V FP.RN.side))
            (.assign FP.RN.sig2 (.sub (FP.C 0) (FP.V FP.RN.sig)))
            (.assign FP.RN.sig2 (FP.V FP.RN.sig))) f2 f3 ∧
          f3.getSc FP.RN.sig2 = (if k.1 = ι then -σ else σ) ∧
          Pres [FP.RN.sig2] [] f2 f3 := by
        by_cases hkι : k.1 = ι
        · have hc : evalE f2 (.eq (FP.V FP.RN.s2) (FP.V FP.RN.side)) ≠ 0 := by
            simp [evalE, FP.V, hs2', hside2, hkι]
          refine ⟨_, DetE.ite_pos hc (DetE.assign FP.RN.sig2 _ f2), ?_, Pres.setSc _ _ f2⟩
          simp [hkι, evalE, FP.C, FP.V, hsig2]
        · have hc : evalE f2 (.eq (FP.V FP.RN.s2) (FP.V FP.RN.side)) = 0 := by
            have : encodeSide k.1 ≠ encodeSide ι := fun h => hkι ((encodeSide_inj _ _).1 h)
            simp [evalE, FP.V, hs2', hside2, this]
          refine ⟨_, DetE.ite_neg hc (DetE.assign FP.RN.sig2 _ f2), ?_, Pres.setSc _ _ f2⟩
          simp [hkι, evalE, FP.V, hsig2]
      have P3' : Pres [FP.RN.s2, FP.RN.p, FP.RN.sig2] [] f f3 :=
        (((Pres.setSc FP.RN.s2 _ f).trans (Pres.setSc FP.RN.p _ f1)).trans P3).mono
          (by simp) (by simp)
      have KC3 : KC X q₀ ι σ w H' fuel kl f3 := hKC.pres P3' (by decide) (by decide)
      have ht3 : f3.getSc FP.RN.tag = 0 := by rw [P3'.1 _ (by decide)]; exact ht0
      have hp3 : f3.getSc FP.RN.p = k.2 := by
        rw [P3.1 _ (by decide)]; simp [hf2]
      have hs23 : f3.getSc FP.RN.s2 = encodeSide k.1 := by
        rw [P3.1 _ (by decide)]; exact hs2'
      have hrs3 : rsView f3 = rsView f := by
        simp only [rsView]
        rw [P3'.1 FP.RN.tag (by decide), P3'.1 FP.RN.g (by decide),
          P3'.2 FP.RN.rels (by decide)]
      have hcc := stage_childCall pp X q₀ ι σ fuel w cp H' kl hpg hpm hrecV IH k hkQ f3 KC3 ht3
        hp3 hs23 hsg3
      rw [hrs3] at hcc
      have ht3t : f3.getSc FP.RN.t = t₀ := by rw [P3'.1 _ (by decide)]; exact ht
      refine Stage.seqs_det (procs := PR pp) _ (by simp)
        [.assign FP.RN.s2 _, .assign FP.RN.p _,
          .ite (.eq (FP.V FP.RN.s2) (FP.V FP.RN.side))
            (.assign FP.RN.sig2 (.sub (FP.C 0) (FP.V FP.RN.sig)))
            (.assign FP.RN.sig2 (FP.V FP.RN.sig))] (f' := f3) ⟨f1, d1, f2, d2, f3, d3, rfl⟩ ?_
      exact hcc.mono (fun f' hf' => ⟨hf'.1, by rw [hf'.2, ht3t]⟩)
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
        (J := fun f'' => KC X q₀ ι σ w H' fuel kl f'' ∧ f''.getSc FP.RN.t = t₀ + 1) rsView
        (DetE.assign (procs := PR pp) FP.RN.t (.add (.var FP.RN.t) (.const 1)) f')
        ⟨hf'.1.pres (Pres.setSc FP.RN.t _ f') (by decide) (by decide), by
          simp [evalE, hf'.2]⟩
      have e : rsView (f'.setSc FP.RN.t (evalE f' (.add (.var FP.RN.t) (.const 1)))) =
          rsView f' := by
        simp (config := {decide := true}) [rsView]
      rw [e] at hd
      exact hd)
  exact hfull.congr hvalid (eqE_bind_pure _)

/-- **The children loop** (`acceptLoop`) from the running state. -/
theorem stage_loop (X : DescCtx) (q₀ : ℕ) (ι : Side) (σ : ℤ) (fuel : ℕ) (w : ℤ × ℤ)
    (cp : Caps) (H' : List HEntry) (kl : List (Side × ℕ))
    (hpg : (PR pp).getD FP.Idx.gcd .skip = FP.gcdS)
    (hpm : (PR pp).getD FP.Idx.modInv .skip = FP.modInvS)
    (hQ : ∀ k ∈ kl, QOK X.C.P k.2 (DescCtx.childRes k.2 w))
    (hrecV : ∀ ι' q' rq' H' σ', (X.algNodeCap cp fuel ι' q' rq' H' σ').Valid)
    (IH : ∀ ι' q' rq' H'' σ', QOK X.C.P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame X.C q₀ X.c₁ X.c₂ ι' q' rq' H'' σ' fuel).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0) ((X.algNodeCap cp fuel ι' q' rq' H'' σ').map encodeAlgOut))
    (f : Frame) (hKC : KC X q₀ ι σ w H' fuel kl f) :
    Stage (PR pp) acceptLoop f (fun f' => KC X q₀ ι σ w H' fuel kl f') rsView
      (LL (kidLaw X cp fuel ι σ w H') (rsView f) kl) := by
  have hF : ∀ k, (kidLaw X cp fuel ι σ w H' k).Valid := fun k =>
    X.valid_childGate _ _ (hrecV _ _ _ _ _)
  have hlen : ∀ f', KC X q₀ ι σ w H' fuel kl f' →
      evalE f' (.div (.len FP.RN.kids) (.const 2)) = (kl.length : ℤ) := by
    intro f' h
    simp [evalE, h.1, kidsFlat_length]
  have key : ∀ (n : ℕ) (t₀ : ℕ) (f' : Frame), kl.length - t₀ = n → t₀ ≤ kl.length →
      KC X q₀ ι σ w H' fuel kl f' → f'.getSc FP.RN.t = t₀ →
      Stage (PR pp) (.while (.lt (.var FP.RN.t) (.div (.len FP.RN.kids) (.const 2)))
        (.seq acceptBody (.assign FP.RN.t (.add (.var FP.RN.t) (.const 1))))) f'
        (fun f'' => KC X q₀ ι σ w H' fuel kl f'') rsView
        (LL (kidLaw X cp fuel ι σ w H') (rsView f') (kl.drop t₀)) := by
    intro n
    induction n with
    | zero =>
      intro t₀ f' hn ht hKC' hT
      have h0 : t₀ = kl.length := by omega
      have hc : evalE f' (.lt (.var FP.RN.t) (.div (.len FP.RN.kids) (.const 2))) = 0 := by
        have h2 := hlen f' hKC'
        simp only [evalE] at h2
        simp [evalE, hT, h0, h2]
      have := Stage.while_exit (procs := PR pp)
        (body := .seq acceptBody (.assign FP.RN.t (.add (.var FP.RN.t) (.const 1))))
        (J := fun f'' => KC X q₀ ι σ w H' fuel kl f'') rsView hc hKC'
      rw [h0, List.drop_length]
      simpa [LL] using this
    | succ n ih =>
      intro t₀ f' hn ht hKC' hT
      have hlt : t₀ < kl.length := by omega
      have hc : evalE f' (.lt (.var FP.RN.t) (.div (.len FP.RN.kids) (.const 2))) ≠ 0 := by
        have h2 := hlen f' hKC'
        simp only [evalE] at h2
        simp [evalE, hT, h2, hlt]
      refine Stage.while_step hc ?_
      have hit := stage_iter pp X q₀ ι σ fuel w cp H' kl hpg hpm hQ hrecV IH t₀ hlt f' hKC' hT
      have hdrop : kl.drop t₀ = kl[t₀] :: kl.drop (t₀ + 1) := List.drop_eq_getElem_cons hlt
      rw [hdrop]
      exact Stage.seq (K := fun s => LL (kidLaw X cp fuel ι σ w H' ) s (kl.drop (t₀ + 1)))
        (fun s => valid_LL X _ hF _ s) hit
        (fun f'' hf'' => ih (t₀ + 1) f'' (by omega) (by omega) hf''.1 hf''.2)
  have hassign := DetE.assign (procs := PR pp) FP.RN.t (FP.C 0) f
  refine Stage.seq_det (J := fun f' => KC X q₀ ι σ w H' fuel kl f') hassign ?_
  have hKC0 : KC X q₀ ι σ w H' fuel kl (f.setSc FP.RN.t (evalE f (FP.C 0))) := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hKC
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have := key kl.length 0 (f.setSc FP.RN.t (evalE f (FP.C 0))) (by simp) (Nat.zero_le _) hKC0
    (by simp [evalE, FP.C])
  have e : rsView (f.setSc FP.RN.t (evalE f (FP.C 0))) = rsView f := by
    simp (config := {decide := true}) [rsView]
  rw [e] at this
  simpa using this

/-- **The output after the loop** (`acceptEnd`). -/
theorem stage_end (X : DescCtx) (q₀ : ℕ) (ι : Side) (σ : ℤ) (fuel : ℕ) (w : ℤ × ℤ)
    (H' : List HEntry) (kl : List (Side × ℕ)) (f : Frame) (hKC : KC X q₀ ι σ w H' fuel kl f) :
    Stage (PR pp) acceptEnd f (fun _ => True) (fun f => f.getAr 0)
      (Dist.pure (postW ι σ w (rsView f))) := by
  obtain ⟨-, hside, hsig, -, ha, hb, -⟩ := hKC
  unfold acceptEnd
  refine Stage.ite ?_
  by_cases h0 : f.getSc FP.RN.tag = 0
  · have hc : evalE f (.eq (FP.V FP.RN.tag) (FP.C 0)) ≠ 0 := by simp [evalE, FP.V, FP.C, h0]
    rw [ite_eq_left hc]
    obtain ⟨f1, d1, g1, p1⟩ := setOutP (procs := PR pp)
      [FP.C 2, FP.V FP.RN.side, FP.V FP.RN.a, FP.V FP.RN.b, FP.V FP.RN.sig]
      (hx_cv _ (by simp [FP.C, FP.V])) f
    obtain ⟨f2, d2, g2, p2⟩ := appendA_det (procs := PR pp) 0 FP.RN.rels FP.RN.i f1 (by decide)
    have hrs : rsView f = .ok (f.getAr FP.RN.rels) := by simp [rsView, h0]
    have heq : f2.getAr 0 = postW ι σ w (rsView f) := by
      rw [g2, g1, p1.2 FP.RN.rels (by decide), hrs]
      simp [postW, evalE, FP.C, FP.V, hside, hsig, ha, hb]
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
      have heq : f1.getAr 0 = postW ι σ w (rsView f) := by
        rw [g1, hrs]; simp [postW, evalE, FP.C, FP.V]
      have := Stage.det (procs := PR pp) (J := fun _ => True) (fun f => f.getAr 0)
        (show LawEx (PR pp) _ f (fun o => o.fr) (Dist.pure f1) from d1) trivial
      rw [← heq]; exact this
    · have hc3 : ¬ evalE f (.eq (FP.V FP.RN.tag) (FP.C 3)) ≠ 0 := by
        simp [evalE, FP.V, FP.C, h3]
      rw [ite_eq_right hc3]
      obtain ⟨f1, d1, g1, p1⟩ := setOutP (procs := PR pp) [FP.C 0]
        (hx_cv _ (by simp [FP.C, FP.V])) f
      have hrs : rsView f = .fail := by simp [rsView, h0, h3]
      have heq : f1.getAr 0 = postW ι σ w (rsView f) := by
        rw [g1, hrs]; simp [postW, evalE, FP.C]
      have := Stage.det (procs := PR pp) (J := fun _ => True) (fun f => f.getAr 0)
        (show LawEx (PR pp) _ f (fun o => o.fr) (Dist.pure f1) from d1) trivial
      rw [← heq]; exact this

/-- **The model of the loop matches `algAcceptG`** (case `j + 3 ≤ J`). -/
theorem LL_final (X : DescCtx) (cp : Caps) (fuel : ℕ) (ι : Side) (q : ℕ) (H : List HEntry)
    (σ : ℤ) (w : ℤ × ℤ) (hj : X.C.P.bucket q + 3 ≤ X.C.P.J) :
    Dist.EqE ((LL (kidLaw X cp fuel ι σ w (histOf X H w)) (.ok [])
        (X.kidsOf ι q (X.C.P.bucket q) w)).bind fun s => Dist.pure (postW ι σ w s))
      ((X.algAcceptG (X.algNodeCap cp fuel) ι q (X.C.P.bucket q) H σ w).map encodeAlgOut) := by
  intro φ
  rw [Dist.expect_bind]
  simp only [Dist.expect_pure]
  rw [LL_expect]
  unfold DescCtx.algAcceptG
  rw [ite_eq_left hj]
  simp only [Dist.expect_map, DOut.bindD, Dist.expect_bind, Function.comp_def]
  refine Dist.expect_congr fun o _ => ?_
  cases o <;> simp [gW, encodeAlgOut, encodeNodeRec]

theorem evalE_le_jJ (f : Frame) :
    evalE f (FP.le (.add (FP.V FP.RN.j) (FP.C 3)) (FP.V FP.RN.J)) ≠ 0 ↔
      f.getSc FP.RN.j + 3 ≤ f.getSc FP.RN.J := by
  simp only [FP.le, FP.V, FP.C, evalE]
  by_cases h : f.getSc FP.RN.J < f.getSc FP.RN.j + 3 <;> simp [h] <;> omega

theorem acceptPre_split (L : FP.LibIx) : acceptPre L = (acceptPre L).take 7 ++
    (((acceptPre L).drop 7).take 4 ++ (acceptPre L).drop 11) := by
  have e1 := List.take_append_drop 7 (acceptPre L)
  have e2 := List.take_append_drop 4 ((acceptPre L).drop 7)
  rw [List.drop_drop] at e2
  rw [e2, e1]

/-- **The accepting branch** (`nodeAcceptS`), in terms of the data of the node. -/
theorem accept_stage (X : DescCtx) (q₀ : ℕ) (ι : Side) (q rq : ℕ)
    (H : List HEntry) (σ : ℤ) (fuel : ℕ) (w : ℤ × ℤ) (cp : Caps)
    (hform : ∀ (c : X.C.Vec) (a b : ℤ), ∃ T0 S0 : ℝ, (FP.stdLib pp).formEval.DetFr
      ⟨[], [X.C.input ++ X.C.encVec c ++ [a, b]]⟩ [X.C.f c a b] T0 S0)
    (hy : ∀ j, X.C.P.ycap j ≤ X.C.P.Q0)
    (hcp : (PR pp).getD FP.Idx.childPrimes .skip = FP.childPrimesS)
    (hpg : (PR pp).getD FP.Idx.gcd .skip = FP.gcdS)
    (hpm : (PR pp).getD FP.Idx.modInv .skip = FP.modInvS)
    (hrecV : ∀ ι' q' rq' H' σ', (X.algNodeCap cp fuel ι' q' rq' H' σ').Valid)
    (IH : ∀ ι' q' rq' H'' σ', QOK X.C.P q' rq' → ∀ Y : List ℤ,
      Stage (PR pp) ((PR pp).getD FP.Idx.algNode .skip)
        ((algFrame X.C q₀ X.c₁ X.c₂ ι' q' rq' H'' σ' fuel).setAr 0 Y) (fun _ => True)
        (fun f => f.getAr 0) ((X.algNodeCap cp fuel ι' q' rq' H'' σ').map encodeAlgOut))
    (f : Frame) (hf : AccD X q₀ ι q rq H σ fuel w f) :
    Stage (PR pp) (FP.nodeAcceptS (LIx pp)) f (fun _ => True) (fun f => f.getAr 0)
      ((X.algAcceptG (X.algNodeCap cp fuel) ι q (X.C.P.bucket q) H σ w).map encodeAlgOut) := by
  classical
  have hv : ((X.algAcceptG (X.algNodeCap cp fuel) ι q (X.C.P.bucket q) H σ w).map
      encodeAlgOut).Valid := Dist.valid_map _ (X.valid_algAcceptG hrecV _ _ _ _ _ _)
  rw [nodeAcceptS_eq]
  refine Stage.ite ?_
  have hjv : f.getSc FP.RN.j = X.C.P.bucket q := hf.2.2.2.1
  have hJf : f.getSc FP.RN.J = X.C.P.J := hf.1.2.2.2.2.2.2.2.2.2.1
  by_cases hb3 : X.C.P.bucket q + 3 ≤ X.C.P.J
  · have hc : evalE f (FP.le (.add (FP.V FP.RN.j) (FP.C 3)) (FP.V FP.RN.J)) ≠ 0 := by
      rw [evalE_le_jJ, hjv, hJf]; exact_mod_cast hb3
    rw [ite_eq_left hc]
    obtain ⟨f₁, d1, p1, hH1⟩ := det_hist pp X q₀ ι q rq H σ fuel w hform f hf
    obtain ⟨f₂, d2, p2, hy2, hcS, hcO, hk2⟩ := det_ycd pp X q₀ ι q rq H σ fuel w f hf f₁ p1
    have p12 : Pres [FP.RN.i, FP.RN.fi, FP.RN.ycp, FP.RN.cdS, FP.RN.cdO]
        [FP.RN.fin, FP.RN.tmp, FP.RN.H2, FP.RN.kids] f f₂ :=
      (p1.trans p2).mono (by simp) (by simp)
    obtain ⟨f₃, d3, p3, hk3, ht3, hr3, hf3⟩ :=
      det_kids pp X q₀ ι q rq H σ fuel w hcp f hf f₂ p12 hy2 hcS hcO hk2
    have hrun : DetRun (PR pp) (acceptPre (LIx pp)) f f₃ := by
      rw [acceptPre_split]
      exact DetRun.append d1 (DetRun.append d2 d3)
    have p123 := (p1.trans (p2.trans p3))
    have hKC : KC X q₀ ι σ w (histOf X H w) fuel (X.kidsOf ι q (X.C.P.bucket q) w) f₃ := by
      obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18,
        l19, l20, l21, l22, l23⟩, ha, hb, -⟩ := hf
      refine ⟨hk3, ?_, ?_, ?_, ?_, ?_, hf3, ?_, ?_, ?_⟩
      · rw [p123.1 _ (by simp)]; exact l1
      · rw [p123.1 _ (by simp)]; exact l4
      · rw [p123.1 _ (by simp)]; exact l6
      · rw [p123.1 _ (by simp)]; exact ha
      · rw [p123.1 _ (by simp)]; exact hb
      · rw [(p2.trans p3).2 _ (by simp)]; exact hH1
      · rw [p123.2 _ (by simp)]; exact l21
      · rw [p123.2 _ (by simp)]; exact l23
    have hrs : rsView f₃ = .ok [] := by simp [rsView, ht3, hr3]
    have hQ : ∀ k ∈ X.kidsOf ι q (X.C.P.bucket q) w, QOK X.C.P k.2 (DescCtx.childRes k.2 w) :=
      fun k hk => DescCtx.qok_kid (P := X.C.P) hy rfl hk w
    have hloop := stage_loop pp X q₀ ι σ fuel w cp (histOf X H w)
      (X.kidsOf ι q (X.C.P.bucket q) w) hpg hpm hQ hrecV IH f₃ hKC
    rw [hrs] at hloop
    have hseq : Stage (PR pp) (.seq acceptLoop acceptEnd) f₃ (fun _ => True)
        (fun f => f.getAr 0)
        ((LL (kidLaw X cp fuel ι σ w (histOf X H w)) (.ok [])
          (X.kidsOf ι q (X.C.P.bucket q) w)).bind fun s => Dist.pure (postW ι σ w s)) :=
      Stage.seq (K := fun s => Dist.pure (postW ι σ w s)) (fun _ => Dist.valid_pure _) hloop
        (fun f' hf' => stage_end pp X q₀ ι σ fuel w _ _ f' hf')
    have hfull := Stage.seqs_det (procs := PR pp) [acceptLoop, acceptEnd] (by simp)
      (acceptPre (LIx pp)) hrun hseq
    exact hfull.congr hv (LL_final X cp fuel ι q H σ w hb3)
  · have hc : ¬ evalE f (FP.le (.add (FP.V FP.RN.j) (FP.C 3)) (FP.V FP.RN.J)) ≠ 0 := by
      rw [evalE_le_jJ, hjv, hJf]; exact_mod_cast hb3
    rw [ite_eq_right hc]
    obtain ⟨f', hd, hg'⟩ := DetE.setOut (procs := PR pp)
      [FP.C 2, FP.V FP.RN.side, FP.V FP.RN.a, FP.V FP.RN.b, FP.V FP.RN.sig]
      (by
        intro e he f l
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl <;> simp [FP.C, FP.V, evalE]) f
    have hst := Stage.det (procs := PR pp) (J := fun _ => True) (fun f => f.getAr 0)
      (show LawEx (PR pp) acceptShort f (fun o => o.fr) (Dist.pure f') from hd) trivial
    refine hst.congr hv ?_
    obtain ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18,
        l19, l20, l21, l22, l23⟩, ha, hb, -⟩ := hf
    have hev : f'.getAr 0 = [2, encodeSide ι, w.1, w.2, σ] := by
      rw [hg']; simp [FP.C, FP.V, evalE, l1, l4, ha, hb]
    intro φ
    simp only [Dist.expect_map, Dist.expect_pure, Function.comp_def]
    simp [DescCtx.algAcceptG, hb3, hev, encodeAlgOut, encodeNodeRec, Dist.expect_map]

end Skeleton

end IntegerFactorization
