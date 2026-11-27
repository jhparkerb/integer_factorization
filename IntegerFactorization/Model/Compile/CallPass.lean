import IntegerFactorization.Model.Compile.CopyPass

/-!
# The call passes

`callPreCode'`: build the callee frame on `E` (arrays last to first, then the scalars last to
first, so that the cells come out in the order of `encFrame`), push the caller frame onto `L`,
and install the callee frame on `R`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem RepE.of_all {ctx : List (Sym A)} {fr : Frame} {es : List ℤ} {c : MCfg A}
    (h : RepE A ctx fr es c) {ctx' : List (Sym A)} {fr' : Frame} {es' : List ℤ} {c' : MCfg A}
    (hR : c'.stk .R = encFrame A fr') (hL : c'.stk .L = ctx')
    (hE : c'.stk .E = (es'.map (encInt A)).flatten)
    (hrest : ∀ k, k ≠ .R → k ≠ .L → k ≠ .E → c'.stk k = c.stk k) : RepE A ctx' fr' es' c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨hR, hL, hE, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hrest (.W i) (by simp) (by simp) (by simp), h4 i]
  · intro i
    rw [hrest (.aL i) (by simp) (by simp) (by simp), hrest (.aR i) (by simp) (by simp) (by simp)]
    exact h5 i
  · rw [hrest .out (by simp) (by simp) (by simp), h6]
  · rw [hrest .inp (by simp) (by simp) (by simp), h7]

theorem sum_map_le_mul (xs : List ℕ) (T K : ℕ → ℕ) (m : ℕ) (h : ∀ x, T x ≤ K x * m) :
    (xs.map T).sum ≤ (xs.map K).sum * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have := h x
    nlinarith

/-- Time of copying scalar `x` (see `varCode_gen`). -/
def Tvar (fr : Frame) (x : ℕ) : ℕ :=
  11 * (((fr.sc.take x).map (encInt A)).flatten).length +
    18 * (encInt A (fr.getSc x)).length + 18 * x + 60

/-- Time of copying array `arr` (see `arrCode_gen`). -/
def Tarr (fr : Frame) (arr : ℕ) : ℕ :=
  6 * ((fr.sc.map (encInt A)).flatten).length + 9 + 1 +
    (11 * (((fr.ar.take arr).map (encList A)).flatten).length +
    18 * (encList A (fr.getAr arr)).length + 18 * arr +
    5 * (encList A fr.sc).length + 60) + 1

theorem Tvar_le (fr : Frame) (x : ℕ) : Tvar (A := A) fr x ≤ (18 * x + 100) * (fr.size + 1) := by
  have hb := Frame.bitlen_getSc_le fr x
  have hcs : (((fr.sc.take x).map (encInt A)).flatten).length ≤ fr.size := by
    have h1 := length_flatten_map_encInt (A := A) (fr.sc.take x)
    have h2 : Frame.listSize (fr.sc.take x) ≤ Frame.listSize fr.sc := by
      unfold Frame.listSize
      have := List.take_append_drop x fr.sc
      calc ((fr.sc.take x).map fun z => bitlen z + 1).sum + 1
          ≤ ((fr.sc.take x).map fun z => bitlen z + 1).sum +
            ((fr.sc.drop x).map fun z => bitlen z + 1).sum + 1 := by omega
        _ = (fr.sc.map fun z => bitlen z + 1).sum + 1 := by
          conv_rhs => rw [← this]
          simp
    have h3 : Frame.listSize fr.sc ≤ fr.size := by unfold Frame.size; omega
    unfold Frame.listSize at h2 h3
    omega
  have hlen := length_encInt A (fr.getSc x)
  unfold Tvar
  nlinarith [Nat.zero_le (x * fr.size)]

theorem Tarr_le (fr : Frame) (arr : ℕ) :
    Tarr (A := A) fr arr ≤ (18 * arr + 140) * (fr.size + 1) := by
  have hcs : ((fr.sc.map (encInt A)).flatten).length ≤ fr.size := by
    have := length_encList A fr.sc
    simp only [encList, List.length_append, List.length_singleton] at this
    unfold Frame.size; omega
  have hsc : (encList A fr.sc).length ≤ fr.size := by
    rw [length_encList]; unfold Frame.size; omega
  have hLa : (encList A (fr.getAr arr)).length ≤ fr.size := by
    rw [length_encList]; exact Frame.listSize_getAr_le fr arr
  have hTK : (((fr.ar.take arr).map (encList A)).flatten).length ≤ fr.size := by
    rw [length_flatten_map_encList]
    have := List.take_append_drop arr fr.ar
    have h2 : ((fr.ar.take arr).map Frame.listSize).sum ≤ (fr.ar.map Frame.listSize).sum := by
      calc ((fr.ar.take arr).map Frame.listSize).sum
          ≤ ((fr.ar.take arr).map Frame.listSize).sum +
            ((fr.ar.drop arr).map Frame.listSize).sum := Nat.le_add_right _ _
        _ = (fr.ar.map Frame.listSize).sum := by
          conv_rhs => rw [← this]
          simp
    unfold Frame.size; omega
  unfold Tarr
  nlinarith [Nat.zero_le (arr * fr.size)]

theorem Sp.seq' {a b : Code A} {c : MCfg A} {Q₁ Q₂ : MCfg A → Prop} {T₁ T₂ S₁ S₂ T S : ℕ}
    (h₁ : Sp A a c Q₁ T₁ S₁) (h₂ : ∀ c', Q₁ c' → Sp A b c' Q₂ T₂ S₂) (hT : T₁ + T₂ + 1 ≤ T)
    (hS : max S₁ S₂ ≤ S) : Sp A (.seq a b) c Q₂ T S :=
  (Sp.seq h₁ h₂).mono (fun _ h => h) hT hS

theorem CopyPost.trans {fr : Frame} {l₁ l₂ : List (Sym A)} {c c₁ c₂ : MCfg A}
    (h₁ : CopyPost fr l₁ c c₁) (h₂ : CopyPost fr l₂ c₁ c₂) :
    CopyPost fr (l₂ ++ l₁) c c₂ := by
  obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩ := h₁
  obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6⟩ := h₂
  refine ⟨⟨b1, b2, b3, ?_⟩, fun k p q r t => by rw [b5 k p q r t, a5 k p q r t], ?_⟩
  · rw [b4, a4]; simp
  · simp only [List.length_append]; omega

theorem pushList_post (l : List (Sym A)) (fr : Frame) (c : MCfg A) (e : List (Sym A))
    (h : FrE fr e c) :
    Sp A (pushList .E l) c (CopyPost fr l c) (2 * l.length + 1) (c.size + l.length) := by
  refine (pushList_sp .E l c).mono (fun c' ⟨h1, h2⟩ => ?_) le_rfl le_rfl
  obtain ⟨hR, hW0, hW1, hE⟩ := h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, h2⟩
  · rw [h1]; simp [hR]
  · rw [h1]; simp [hW0]
  · rw [h1]; simp [hW1]
  · rw [h1]; simp
  · intro k a1 a2 a3 a4
    rw [h1]; simp [Function.update_apply, a4]

/-- Before a call. -/
def callPreCode' (args arrArgs : List ℕ) : Code A :=
  .seq (pushList .E [.endF])
    (.seq (seqList arrCode' arrArgs.reverse)
      (.seq (pushList .E [.endL])
        (.seq (seqList varCode' args.reverse)
          (.seq (moveAll .R .L) (.seq (moveAll .E (.W 1)) (moveAll (.W 1) .R))))))

theorem calleeFrame_enc (fr : Frame) (args arrArgs : List ℕ) :
    encFrame A (calleeFrame fr args arrArgs) =
      (args.reverse.reverse.map fun x => encInt A (fr.getSc x)).flatten ++
        ((Sym.endL : Sym A) :: ((arrArgs.reverse.reverse.map fun a =>
          encList A (fr.getAr a)).flatten ++ [Sym.endF])) := by
  simp [encFrame, calleeFrame, encList, List.map_map, Function.comp_def]

/-- The last three moves of a call. -/
theorem callPre_tail (ctx : List (Sym A)) (fr callee : Frame) (c cD : MCfg A)
    (h : Rep A ctx fr c) (hcp : CopyPost fr (encFrame A callee) c cD) :
    Sp A (.seq (moveAll .R .L) (.seq (moveAll .E (.W 1)) (moveAll (.W 1) .R))) cD
      (Rep A ((encFrame A fr).reverse ++ ctx) callee)
      (5 * (encFrame A fr).length + 10 * (encFrame A callee).length + 30) cD.size := by
  have hRL : (Stk.R : Stk A) ≠ .L := by simp
  have hEW1 : (Stk.E : Stk A) ≠ .W 1 := by simp
  have hW1R : (Stk.W 1 : Stk A) ≠ .R := by simp
  obtain ⟨⟨hR, hW0, hW1, hE⟩, hrest, hsz⟩ := hcp
  have hE0 : c.stk .E = [] := by simpa using h.2.2.1
  rw [hE0, List.append_nil] at hE
  have hLc : cD.stk .L = ctx := by
    rw [hrest .L (by simp) (by simp) (by simp) (by simp)]; exact h.2.1
  have hm1 := moveAll_sp (.R : Stk A) .L hRL _ cD hR
  have hlenE : (encFrame A callee).length = (encFrame A callee).length := rfl
  have hinner : ∀ c₅ : MCfg A, (c₅.stk = Function.update (Function.update cD.stk .R []) .L
      ((encFrame A fr).reverse ++ cD.stk .L) ∧ c₅.size = cD.size) →
      Sp A (.seq (moveAll .E (.W 1)) (moveAll (.W 1) .R)) c₅
        (Rep A ((encFrame A fr).reverse ++ ctx) callee)
        (10 * (encFrame A callee).length + 17) cD.size := by
    rintro c₅ ⟨h5a, h5b⟩
    have hE5 : c₅.stk .E = encFrame A callee := by rw [h5a]; simp [hE]
    have hm2 := moveAll_sp (.E : Stk A) (.W 1) hEW1 _ c₅ hE5
    have hinner2 : ∀ c₆ : MCfg A, (c₆.stk = Function.update (Function.update c₅.stk .E [])
        (.W 1) ((encFrame A callee).reverse ++ c₅.stk (.W 1)) ∧ c₆.size = c₅.size) →
        Sp A (moveAll (.W 1) .R) c₆ (Rep A ((encFrame A fr).reverse ++ ctx) callee)
          (5 * (encFrame A callee).length + 8) cD.size := by
      rintro c₆ ⟨h6a, h6b⟩
      have hW16 : c₆.stk (.W 1) = (encFrame A callee).reverse := by
        rw [h6a, h5a]; simp [hW1]
      have hm3 := moveAll_sp (.W 1 : Stk A) .R hW1R _ c₆ hW16
      refine hm3.mono (fun c₇ ⟨h7a, h7b⟩ => ?_) (by simp) (by omega)
      refine h.of_all ?_ ?_ ?_ ?_
      · rw [h7a]
        simp [h6a, h5a]
      · rw [h7a, h6a, h5a]
        simp [Function.update_apply, hR, hLc]
      · rw [h7a, h6a]; simp
      · intro k a1 a2 a3
        rw [h7a, Function.update_of_ne a1]
        by_cases hk1 : k = .W 1
        · subst hk1; simp [h.2.2.2.1 1]
        · rw [Function.update_of_ne hk1, h6a, Function.update_of_ne hk1,
            Function.update_of_ne a3, h5a, Function.update_of_ne a2, Function.update_of_ne a1]
          by_cases hk0 : k = .W 0
          · subst hk0; rw [hW0, h.2.2.2.1 0]
          · exact hrest k a1 hk0 hk1 a3
    exact Sp.seq' (T₁ := 5 * (encFrame A callee).length + 8) (S₁ := cD.size) (T₂ := 5 *
      (encFrame A callee).length + 8) (S₂ := cD.size) (hm2.mono (fun c' h => h) le_rfl
      (by omega)) hinner2 (by omega) (by omega)
  exact Sp.seq' (T₁ := 5 * (encFrame A fr).length + 8) (S₁ := cD.size) (T₂ := 10 *
    (encFrame A callee).length + 17) (S₂ := cD.size) (hm1.mono (fun c' h => h) le_rfl le_rfl)
    hinner (by omega) (by omega)

theorem callPre_core (args arrArgs : List ℕ) (ctx : List (Sym A)) (fr : Frame) (c : MCfg A)
    (h : Rep A ctx fr c) :
    Sp A (callPreCode' args arrArgs) c
      (Rep A ((encFrame A fr).reverse ++ ctx) (calleeFrame fr args arrArgs))
      ((arrArgs.reverse.map (Tarr (A := A) fr)).sum + (args.reverse.map (Tvar (A := A) fr)).sum +
        args.length + arrArgs.length + 5 * (encFrame A fr).length +
        10 * (encFrame A (calleeFrame fr args arrArgs)).length + 45)
      (c.size + (encFrame A (calleeFrame fr args arrArgs)).length) := by
  have h0 : FrE fr [] c := ⟨h.1, h.2.2.2.1 0, h.2.2.2.1 1, by simpa using h.2.2.1⟩
  set callee := calleeFrame fr args arrArgs with hcallee
  have hcal : encFrame A callee =
      (args.reverse.reverse.map fun x => encInt A (fr.getSc x)).flatten ++
        (([Sym.endL] : List (Sym A)) ++ (((arrArgs.reverse.reverse.map fun a =>
          encList A (fr.getAr a)).flatten) ++ [Sym.endF])) := by
    rw [hcallee, calleeFrame_enc]; simp
  have hvar : ∀ (x : ℕ) (c : MCfg A) (e : List (Sym A)), FrE fr e c →
      Sp A (varCode' x) c (CopyPost fr (encInt A (fr.getSc x)) c) (Tvar (A := A) fr x)
        (c.size + (encInt A (fr.getSc x)).length) :=
    fun x c e he => varCode_gen x fr c e he
  have harr : ∀ (x : ℕ) (c : MCfg A) (e : List (Sym A)), FrE fr e c →
      Sp A (arrCode' x) c (CopyPost fr (encList A (fr.getAr x)) c) (Tarr (A := A) fr x)
        (c.size + (encList A (fr.getAr x)).length) :=
    fun x c e he => arrCode_gen x fr c e he
  have hsD := seqList_sp fr varCode' (fun x => encInt A (fr.getSc x)) (Tvar (A := A) fr) hvar
  have hsB := seqList_sp fr arrCode' (fun x => encList A (fr.getAr x)) (Tarr (A := A) fr) harr
  set D : List (Sym A) := (args.reverse.reverse.map fun x => encInt A (fr.getSc x)).flatten
    with hD
  set B : List (Sym A) := (arrArgs.reverse.reverse.map fun a => encList A (fr.getAr a)).flatten
    with hB
  -- stage D and the tail
  have hStageD : ∀ cC : MCfg A,
      CopyPost fr (([Sym.endL] : List (Sym A)) ++ (B ++ [Sym.endF])) c cC →
      Sp A (.seq (seqList varCode' args.reverse)
        (.seq (moveAll .R .L) (.seq (moveAll .E (.W 1)) (moveAll (.W 1) .R)))) cC
        (Rep A ((encFrame A fr).reverse ++ ctx) callee)
        ((args.reverse.map (Tvar (A := A) fr)).sum + args.length + 1 + 1 +
          (5 * (encFrame A fr).length + 10 * (encFrame A callee).length + 30))
        (c.size + (encFrame A callee).length) := by
    intro cC hcC
    have h1 := hsD args.reverse cC _ hcC.1
    have hlen := congrArg List.length hcal
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hcs := hcC.2.2
    simp only [List.length_append, List.length_cons, List.length_nil] at hcs
    refine Sp.seq' (T₁ := (args.reverse.map (Tvar (A := A) fr)).sum + args.length + 1)
      (S₁ := cC.size + D.length) (T₂ := 5 * (encFrame A fr).length +
        10 * (encFrame A callee).length + 30) (S₂ := c.size + (encFrame A callee).length)
      (h1.mono (fun c' h => h) (by simp) le_rfl) (fun cD hcD => ?_) (by omega) (by omega)
    have hall : CopyPost fr (encFrame A callee) c cD := by
      rw [hcal]; exact CopyPost.trans hcC hcD
    refine (callPre_tail ctx fr callee c cD h hall).mono (fun c' h => h) le_rfl ?_
    have := hall.2.2
    omega
  have hStageC : ∀ cB : MCfg A, CopyPost fr (B ++ [Sym.endF]) c cB →
      Sp A (.seq (pushList .E [.endL]) (.seq (seqList varCode' args.reverse)
        (.seq (moveAll .R .L) (.seq (moveAll .E (.W 1)) (moveAll (.W 1) .R))))) cB
        (Rep A ((encFrame A fr).reverse ++ ctx) callee)
        (3 + ((args.reverse.map (Tvar (A := A) fr)).sum + args.length + 1 + 1 +
          (5 * (encFrame A fr).length + 10 * (encFrame A callee).length + 30)) + 1)
        (c.size + (encFrame A callee).length) := by
    intro cB hcB
    refine Sp.seq' (T₁ := 2 * [(Sym.endL : Sym A)].length + 1)
      (S₁ := cB.size + [(Sym.endL : Sym A)].length) (S₂ := c.size + (encFrame A callee).length)
      (pushList_post [.endL] fr cB _ hcB.1) (fun cC hcC => hStageD cC (CopyPost.trans hcB hcC))
      (by simp) ?_
    have hlen := congrArg List.length hcal
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hs := hcB.2.2
    simp only [List.length_append, List.length_cons, List.length_nil] at hs
    simp only [List.length_cons, List.length_nil, max_le_iff]
    omega
  have hStageB : ∀ cA : MCfg A, CopyPost fr [Sym.endF] c cA →
      Sp A (.seq (seqList arrCode' arrArgs.reverse) (.seq (pushList .E [.endL])
        (.seq (seqList varCode' args.reverse)
          (.seq (moveAll .R .L) (.seq (moveAll .E (.W 1)) (moveAll (.W 1) .R)))))) cA
        (Rep A ((encFrame A fr).reverse ++ ctx) callee)
        ((arrArgs.reverse.map (Tarr (A := A) fr)).sum + arrArgs.length + 1 + 1 +
          (3 + ((args.reverse.map (Tvar (A := A) fr)).sum + args.length + 1 + 1 +
          (5 * (encFrame A fr).length + 10 * (encFrame A callee).length + 30)) + 1))
        (c.size + (encFrame A callee).length) := by
    intro cA hcA
    refine Sp.seq' (T₁ := (arrArgs.reverse.map (Tarr (A := A) fr)).sum + arrArgs.length + 1)
      (S₁ := cA.size + B.length) (S₂ := c.size + (encFrame A callee).length)
      ((hsB arrArgs.reverse cA _ hcA.1).mono (fun c' h => h) (by simp) le_rfl)
      (fun cB hcB => hStageC cB (CopyPost.trans hcA hcB))
      (by omega) ?_
    have hlen := congrArg List.length hcal
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have hs := hcA.2.2
    simp only [List.length_cons, List.length_nil] at hs
    simp only [max_le_iff]
    omega
  unfold callPreCode'
  refine Sp.seq' (T₁ := 2 * [(Sym.endF : Sym A)].length + 1)
    (S₁ := c.size + [(Sym.endF : Sym A)].length) (S₂ := c.size + (encFrame A callee).length)
    (pushList_post [.endF] fr c _ h0) (fun cA hcA => hStageB cA hcA) (by simp; omega) ?_
  have hlen := congrArg List.length hcal
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  simp only [List.length_cons, List.length_nil, max_le_iff]
  omega

theorem exists_callPre_bound (args arrArgs : List ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (c : MCfg A), Rep A ctx fr c →
      Sp A code c (Rep A ((encFrame A fr).reverse ++ ctx) (calleeFrame fr args arrArgs))
        (C * (fr.size + (calleeFrame fr args arrArgs).size + 1))
        (ctx.length + C * (fr.size + (calleeFrame fr args arrArgs).size + 1)) := by
  set KA := (arrArgs.reverse.map fun a => 18 * a + 140).sum with hKA
  set KV := (args.reverse.map fun x => 18 * x + 100).sum with hKV
  refine ⟨callPreCode' args arrArgs, KA + KV + args.length + arrArgs.length + 60,
    fun ctx fr c h => ?_⟩
  have hc := h.size_eq
  have hlf := length_encFrame A fr
  have hlc := length_encFrame A (calleeFrame fr args arrArgs)
  have hA : (arrArgs.reverse.map (Tarr (A := A) fr)).sum ≤ KA * (fr.size + 1) :=
    sum_map_le_mul _ _ _ _ (fun a => Tarr_le fr a)
  have hV : (args.reverse.map (Tvar (A := A) fr)).sum ≤ KV * (fr.size + 1) :=
    sum_map_le_mul _ _ _ _ (fun x => Tvar_le fr x)
  simp only [List.map_nil, List.flatten_nil, List.length_nil] at hc
  set m := fr.size + (calleeFrame fr args arrArgs).size + 1 with hm
  have hm1 : fr.size + 1 ≤ m := by omega
  refine (callPre_core args arrArgs ctx fr c h).mono (fun c' h => h) ?_ ?_
  · have e1 : KA * (fr.size + 1) ≤ KA * m := Nat.mul_le_mul_left _ hm1
    have e2 : KV * (fr.size + 1) ≤ KV * m := Nat.mul_le_mul_left _ hm1
    have e3 : args.length * 1 ≤ args.length * m := Nat.mul_le_mul_left _ (by omega)
    have e4 : arrArgs.length * 1 ≤ arrArgs.length * m := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · nlinarith [Nat.zero_le (KA * m), Nat.zero_le (KV * m), Nat.zero_le (args.length * m),
      Nat.zero_le (arrArgs.length * m)]

end Compile

end IntegerFactorization.Model
