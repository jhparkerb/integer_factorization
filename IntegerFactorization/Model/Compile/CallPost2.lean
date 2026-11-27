import IntegerFactorization.Model.Compile.CallPost

/-!
# The pass after a call: growth of frames and the steps

Each returned value is copied from the callee frame, the frames are exchanged, the value is
stored, and the frames are exchanged back (`StepEx`). The steps compose (`StepEx.comp`).
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-! ### Growth of a frame under `setSc` and `setAr` -/

theorem sum_drop_succ_le {α : Type} (g : α → ℕ) (l : List α) (x : ℕ) :
    ((l.drop (x + 1)).map g).sum ≤ ((l.drop x).map g).sum := by
  rw [← List.tail_drop]
  cases l.drop x with
  | nil => simp
  | cons b t => simp

theorem sum_setPad_le {α : Type} (g : α → ℕ) (l : List α) (x : ℕ) (a d : α) :
    ((setPad l x a d).map g).sum ≤ (l.map g).sum + g a + x * g d := by
  unfold setPad
  split_ifs with hx
  · rw [List.set_eq_take_append_cons_drop]
    simp only [hx, ite_true, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have h1 := sum_drop_succ_le g l x
    have h2 : (l.map g).sum = ((l.take x).map g).sum + ((l.drop x).map g).sum := by
      conv_lhs => rw [← List.take_append_drop x l]
      simp
    omega
  · simp only [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, smul_eq_mul]
    have : (x - l.length) * g d ≤ x * g d := Nat.mul_le_mul_right _ (by omega)
    omega

theorem size_setSc_le (fr : Frame) (x : ℕ) (v : ℤ) :
    (fr.setSc x v).size ≤ fr.size + bitlen v + x + 1 := by
  unfold Frame.size Frame.setSc Frame.listSize
  have h := sum_setPad_le (fun z : ℤ => bitlen z + 1) fr.sc x v 0
  have h0 : bitlen (0 : ℤ) = 0 := by simp [bitlen]
  simp only [h0] at h
  simp only
  omega

theorem size_setAr_le (fr : Frame) (x : ℕ) (l : List ℤ) :
    (fr.setAr x l).size ≤ fr.size + Frame.listSize l + x := by
  unfold Frame.size Frame.setAr
  have h := sum_setPad_le Frame.listSize fr.ar x l []
  have h0 : Frame.listSize [] = 1 := by simp [Frame.listSize]
  simp only [h0] at h
  simp only
  omega

/-! ### Steps -/

/-- A step of the pass after a call: code that changes the caller frame `f` (reversed on `L`,
above `ctx`) to `upd o f`, using the callee frame `o` on `R`; the cost is linear in
`f.size + o.size + 1`, and the frame grows by at most `N * o.size + G`. -/
def StepEx (upd : Frame → Frame → Frame) : Prop :=
  ∃ (code : Code A) (K N G : ℕ),
    (∀ o f, (upd o f).size ≤ f.size + N * o.size + G) ∧
    ∀ (ctx : List (Sym A)), CtxOK ctx → ∀ (f o : Frame) (c : MCfg A),
      Rep A ((encFrame A f).reverse ++ ctx) o c →
      Sp A code c (Rep A ((encFrame A (upd o f)).reverse ++ ctx) o)
        (K * (f.size + o.size + 1)) (ctx.length + K * (f.size + o.size + 1))

theorem StepEx.id : StepEx (A := A) (fun _ f => f) := by
  refine ⟨.op _root_.id, 2, 0, 0, fun o f => by simp, fun ctx _ f o c h => ?_⟩
  have hs := RepE.size_eq h
  have h1 := length_encFrame A f
  have h2 := length_encFrame A o
  simp only [List.length_append, List.length_reverse, List.map_nil, List.flatten_nil,
    List.length_nil] at hs
  refine (Sp.op _root_.id c).mono (fun c' hc' => by subst hc'; exact h) (by omega) (by omega)

theorem StepEx.comp {u₁ u₂ : Frame → Frame → Frame} (h₁ : StepEx (A := A) u₁)
    (h₂ : StepEx (A := A) u₂) : StepEx (A := A) (fun o f => u₂ o (u₁ o f)) := by
  obtain ⟨c₁, K₁, N₁, G₁, g₁, s₁⟩ := h₁
  obtain ⟨c₂, K₂, N₂, G₂, g₂, s₂⟩ := h₂
  refine ⟨.seq c₁ c₂, K₁ + K₂ * (N₁ + G₁ + 1) + 1, N₁ + N₂, G₁ + G₂, fun o f => ?_,
    fun ctx hctx f o c h => ?_⟩
  · have := g₁ o f
    have := g₂ o (u₁ o f)
    beta_reduce
    rw [Nat.add_mul]
    omega
  · set X := f.size + o.size + 1 with hX
    have hXpos : 1 ≤ X := by omega
    have hY : (u₁ o f).size + o.size + 1 ≤ (N₁ + G₁ + 1) * X := by
      have := g₁ o f
      have e1 : N₁ * o.size ≤ N₁ * X := Nat.mul_le_mul_left _ (by omega)
      have e2 : G₁ * 1 ≤ G₁ * X := Nat.mul_le_mul_left _ hXpos
      have e3 : (N₁ + G₁ + 1) * X = N₁ * X + G₁ * X + X := by ring
      omega
    have hK : (K₁ + K₂ * (N₁ + G₁ + 1) + 1) * X =
        K₁ * X + K₂ * ((N₁ + G₁ + 1) * X) + X := by ring
    have key := Sp.seq (T₁ := K₁ * X) (T₂ := K₂ * ((N₁ + G₁ + 1) * X)) (S₁ := ctx.length + K₁ * X)
      (S₂ := ctx.length + K₂ * ((N₁ + G₁ + 1) * X)) (s₁ ctx hctx f o c h) (fun c' h' => by
        refine (s₂ ctx hctx (u₁ o f) o c' h').mono (fun c'' h'' => h'') ?_ le_rfl |>.mono
          (fun c'' h'' => h'') le_rfl (by
            have := Nat.mul_le_mul_left K₂ hY
            omega)
        exact Nat.mul_le_mul_left K₂ hY)
    refine key.mono (fun c' h => h) (by omega) ?_
    simp only [max_le_iff]
    constructor <;> omega

theorem stepEx_list (u : ℕ → Frame → Frame → Frame) (hu : ∀ i, StepEx (A := A) (u i))
    (is : List ℕ) : StepEx (A := A) (fun o f => is.foldl (fun f i => u i o f) f) := by
  induction is with
  | nil => exact StepEx.id
  | cons i is ih => exact (hu i).comp ih

theorem RepX.size_eq {ctx : List (Sym A)} {fr : Frame} {e : List (Sym A)} {c : MCfg A}
    (h : RepX ctx fr e c) : c.size = ctx.length + (encFrame A fr).length + e.length := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  unfold SM.Cfg.size
  have hsub : ({Stk.L, Stk.R, Stk.E} : Finset (Stk A)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (f := fun k => (c.stk k).length) (by
    intro k _ hk
    cases k with
    | inp => simp [h7]
    | out => simp [h6]
    | L => simp at hk
    | R => simp at hk
    | E => simp at hk
    | W i => simp [h4 i]
    | aL i => simp [(h5 i).1]
    | aR i => simp [(h5 i).2])]
  simp [h1, h2, h3]
  omega

/-- Run `c₁`, exchange the frames, run `c₂`, exchange back. -/
def stepCode (c₁ c₂ : Code A) : Code A := .seq c₁ (.seq swapCode (.seq c₂ swapCode))

theorem stepCode_sp (c₁ c₂ : Code A) (ctx : List (Sym A)) (hctx : CtxOK ctx) (f o f' : Frame)
    (e : List (Sym A)) (c : MCfg A) (T₁ S₁ T₂ S₂ : ℕ)
    (h₁ : Sp A c₁ c (RepX ((encFrame A f).reverse ++ ctx) o e) T₁ S₁)
    (h₂ : ∀ m : MCfg A, RepX ((encFrame A o).reverse ++ ctx) f e m →
      Sp A c₂ m (Rep A ((encFrame A o).reverse ++ ctx) f') T₂ S₂) :
    Sp A (stepCode c₁ c₂) c (Rep A ((encFrame A f').reverse ++ ctx) o)
      (T₁ + (15 * (encFrame A o).length + 5 * (encFrame A f).length + 50) + T₂ +
        (15 * (encFrame A f').length + 5 * (encFrame A o).length + 50) + 3)
      (max (max S₁ ((encFrame A f).length + ctx.length + (encFrame A o).length + e.length))
        (max S₂ (ctx.length + (encFrame A o).length + (encFrame A f').length))) := by
  unfold stepCode
  refine Sp.seq' (T₁ := T₁) (S₁ := S₁) (S₂ := max ((encFrame A f).length + ctx.length +
      (encFrame A o).length + e.length) (max S₂ (ctx.length + (encFrame A o).length +
      (encFrame A f').length))) (T₂ := (15 * (encFrame A o).length + 5 * (encFrame A f).length + 50)
      + T₂ + (15 * (encFrame A f').length + 5 * (encFrame A o).length + 50) + 2) h₁
    (fun m₁ hm₁ => ?_) (by omega) (by omega)
  have hs1 := RepX.size_eq hm₁
  simp only [List.length_append, List.length_reverse] at hs1
  refine Sp.seq' (T₁ := 15 * (encFrame A o).length + 5 * (encFrame A f).length + 50)
    (S₁ := m₁.size) (T₂ := T₂ + (15 * (encFrame A f').length + 5 * (encFrame A o).length + 50)
      + 1) (S₂ := max S₂ (ctx.length + (encFrame A o).length + (encFrame A f').length))
    (swap_sp ctx hctx o f e m₁ hm₁) (fun m₂ hm₂ => ?_) (by omega) (by omega)
  refine Sp.seq' (T₁ := T₂) (S₁ := S₂) (T₂ := 15 * (encFrame A f').length +
    5 * (encFrame A o).length + 50) (S₂ := ctx.length + (encFrame A o).length +
    (encFrame A f').length) (h₂ m₂ hm₂) (fun m₃ hm₃ => ?_) (by omega) (by omega)
  have hs3 := RepX.size_eq (show RepX ((encFrame A o).reverse ++ ctx) f' [] m₃ from hm₃)
  simp only [List.length_append, List.length_reverse, List.length_nil] at hs3
  refine (swap_sp ctx hctx f' o [] m₃ hm₃).mono (fun m h => h) le_rfl (by omega)

theorem scStepEx (i x : ℕ) : StepEx (A := A) (fun o f => f.setSc x (o.getSc i)) := by
  obtain ⟨cv, Cv, hv⟩ := exists_var_bound (A := A) i
  obtain ⟨cs, Cs, hs⟩ := exists_storeSc_bound (A := A) x
  refine ⟨stepCode cv cs, Cv + Cs + 15 * x + 200, 1, x + 1,
    fun o f => ?_, fun ctx hctx f o c h => ?_⟩
  · beta_reduce
    have := size_setSc_le f x (o.getSc i)
    have := Frame.bitlen_getSc_le o i
    omega
  · beta_reduce
    set X := f.size + o.size + 1 with hX
    have hXpos : 1 ≤ X := by omega
    set v := o.getSc i with hv'
    have hbv : bitlen v ≤ o.size := Frame.bitlen_getSc_le o i
    have hf' : (f.setSc x v).size ≤ f.size + bitlen v + x + 1 := size_setSc_le f x v
    have hxX : x ≤ x * X := Nat.le_mul_of_pos_right _ hXpos
    have eCv : Cv * (o.size + 1) ≤ Cv * X := Nat.mul_le_mul_left _ (by omega)
    have eCs : Cs * (f.size + bitlen v + 1) ≤ Cs * X := Nat.mul_le_mul_left _ (by omega)
    have hK : (Cv + Cs + 15 * x + 200) * X = Cv * X + Cs * X + 15 * (x * X) + 200 * X := by ring
    have hcs := RepE.size_eq h
    have h1 := length_encFrame A f
    have h2 := length_encFrame A o
    have h3 := length_encFrame A (f.setSc x v)
    have hlv := length_encInt A v
    simp only [List.length_append, List.length_reverse, List.map_nil, List.flatten_nil,
      List.length_nil] at hcs
    have key := stepCode_sp cv cs ctx hctx f o (f.setSc x v)
      ((([v] : List ℤ).map (encInt A)).flatten) c (Cv * (o.size + 1))
      (c.size + Cv * (o.size + 1)) (Cs * (f.size + bitlen v + 1))
      (((encFrame A o).reverse ++ ctx).length + Cs * (f.size + bitlen v + 1))
      ((hv ((encFrame A f).reverse ++ ctx) o [] c h).mono (fun c' h' => h'.toX) le_rfl le_rfl)
      (fun m hm => hs ((encFrame A o).reverse ++ ctx) f v m hm.toE)
    refine key.mono (fun c' h' => h') ?_ ?_
    · nlinarith
    · simp only [List.length_append, List.length_reverse, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, max_le_iff]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-! ### Arrays -/

theorem arrCopy_sp (arr : ℕ) (ctx : List (Sym A)) (o : Frame) (c : MCfg A)
    (h : Rep A ctx o c) :
    Sp A (arrCode' arr) c (RepX ctx o (encList A (o.getAr arr)))
      ((18 * arr + 140) * (o.size + 1)) (c.size + (encList A (o.getAr arr)).length) := by
  have hFr : FrE o ([] : List (Sym A)) c :=
    ⟨h.1, h.2.2.2.1 0, h.2.2.2.1 1, by simpa using h.2.2.1⟩
  have hE0 : c.stk .E = [] := by simpa using h.2.2.1
  have hc := arrCode_gen (A := A) arr o c [] hFr
  have hTa := Tarr_le (A := A) o arr
  refine hc.mono (fun c' ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩ => ?_) hTa le_rfl
  refine h.toX.of_all a1 ?_ (by rw [a4, hE0]; simp) ?_
  · rw [a5 .L (by simp) (by simp) (by simp) (by simp)]; exact h.2.1
  · intro k hR hL hE
    by_cases hk0 : k = .W 0
    · subst hk0; rw [a2, h.2.2.2.1 0]
    · by_cases hk1 : k = .W 1
      · subst hk1; rw [a3, h.2.2.2.1 1]
      · exact a5 k hR hk0 hk1 hE

theorem RepX.toRep {ctx : List (Sym A)} {fr : Frame} {e : List (Sym A)} {c : MCfg A}
    (h : RepX ctx fr e c) : Rep A ctx fr ⟨c.reg, Function.update c.stk .E []⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, by simp, fun i => by simpa using h4 i,
    fun i => ⟨by simpa using (h5 i).1, by simpa using (h5 i).2⟩, by simpa using h6,
    by simpa using h7⟩

theorem replaceArr_sp (arr : ℕ) (ctx : List (Sym A)) (f : Frame) (l' : List ℤ) (m : MCfg A)
    (h : RepX ctx f (encList A l') m) :
    Sp A (replaceArrCode' arr) m (Rep A ctx (f.setAr arr l'))
      ((40 * arr + 160) * (f.size + Frame.listSize l' + 1))
      (m.size + arr + 1) := by
  have hr := replaceArr_core arr ctx f l' m ⟨m.reg, Function.update m.stk .E []⟩ h.toRep h.2.2.1
    (fun k hk => by simp [Function.update_of_ne hk])
  have hL := cells_padtake_ar_le (A := A) f.ar arr
  have hF : (f.ar.map Frame.listSize).sum ≤ f.size := by unfold Frame.size; omega
  have hcs : ((f.sc.map (encInt A)).flatten).length ≤ f.size := by
    have := length_encList A f.sc
    simp only [encList, List.length_append, List.length_singleton] at this
    unfold Frame.size; omega
  have hcl := cells_getAr_le (A := A) f arr
  have hcE : ((l'.map (encInt A)).flatten).length ≤ Frame.listSize l' := by
    have := length_encList A l'
    simp only [encList, List.length_append, List.length_singleton] at this
    omega
  refine hr.mono (fun c' h => h) ?_ le_rfl
  nlinarith [Nat.zero_le (arr * f.size), Nat.zero_le (arr * Frame.listSize l')]

theorem arStepEx (i x : ℕ) : StepEx (A := A) (fun o f => f.setAr x (o.getAr i)) := by
  refine ⟨stepCode (arrCode' i) (replaceArrCode' x), 18 * i + 55 * x + 500, 1, x,
    fun o f => ?_, fun ctx hctx f o c h => ?_⟩
  · beta_reduce
    have := size_setAr_le f x (o.getAr i)
    have := Frame.listSize_getAr_le o i
    omega
  · beta_reduce
    set X := f.size + o.size + 1 with hX
    have hXpos : 1 ≤ X := by omega
    set l := o.getAr i with hl
    have hlo : Frame.listSize l ≤ o.size := Frame.listSize_getAr_le o i
    have hf' : (f.setAr x l).size ≤ f.size + Frame.listSize l + x := size_setAr_le f x l
    have hxX : x ≤ x * X := Nat.le_mul_of_pos_right _ hXpos
    have hiX : i ≤ i * X := Nat.le_mul_of_pos_right _ hXpos
    have e1 : (18 * i + 140) * (o.size + 1) ≤ (18 * i + 140) * X :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : (40 * x + 160) * (f.size + Frame.listSize l + 1) ≤ (40 * x + 160) * X :=
      Nat.mul_le_mul_left _ (by omega)
    have hK : (18 * i + 55 * x + 500) * X = 18 * (i * X) + 55 * (x * X) + 500 * X := by ring
    have e3 : (18 * i + 140) * X = 18 * (i * X) + 140 * X := by ring
    have e4 : (40 * x + 160) * X = 40 * (x * X) + 160 * X := by ring
    have hcs := RepE.size_eq h
    have h1 := length_encFrame A f
    have h2 := length_encFrame A o
    have h3 := length_encFrame A (f.setAr x l)
    have hll := length_encList A l
    simp only [List.length_append, List.length_reverse, List.map_nil, List.flatten_nil,
      List.length_nil] at hcs
    have key := stepCode_sp (arrCode' i) (replaceArrCode' x) ctx hctx f o (f.setAr x l)
      (encList A l) c ((18 * i + 140) * (o.size + 1))
      (c.size + (encList A l).length) ((40 * x + 160) * (f.size + Frame.listSize l + 1))
      (((encFrame A o).reverse ++ ctx).length + (encFrame A f).length + (encList A l).length +
        x + 1)
      (arrCopy_sp i ((encFrame A f).reverse ++ ctx) o c h)
      (fun m hm => by
        have hms := RepX.size_eq hm
        exact (replaceArr_sp x ((encFrame A o).reverse ++ ctx) f l m hm).mono (fun c' h' => h')
          le_rfl (by omega))
    refine key.mono (fun c' h' => h') ?_ ?_
    · nlinarith
    · simp only [List.length_append, List.length_reverse, max_le_iff]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

/-! ### The whole pass -/

theorem stepEx_ret (rets arrRets : List ℕ) :
    StepEx (A := A) (fun o f => retFrame f o rets arrRets) := by
  have h1 := stepEx_list (A := A) (fun i o f => f.setSc (rets.getD i 0) (o.getSc i))
    (fun i => scStepEx i (rets.getD i 0)) (List.range rets.length)
  have h2 := stepEx_list (A := A) (fun i o f => f.setAr (arrRets.getD i 0) (o.getAr i))
    (fun i => arStepEx i (arrRets.getD i 0)) (List.range arrRets.length)
  exact h1.comp h2

/-- The code after a call: the steps, then discard the callee frame and bring the caller frame
back. -/
def callPostCode' (code : Code A) : Code A :=
  .seq code (.seq (dropThrough .R isEndF) frameBack)

theorem exists_callPost_bound (rets arrRets : List ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)), CtxOK ctx → ∀ (fr ofr : Frame) (c : MCfg A),
      Rep A ((encFrame A fr).reverse ++ ctx) ofr c →
      Sp A code c (Rep A ctx (retFrame fr ofr rets arrRets))
        (C * (fr.size + ofr.size + 1)) (ctx.length + C * (fr.size + ofr.size + 1)) := by
  obtain ⟨code, K, N, G, hg, hs⟩ := stepEx_ret (A := A) rets arrRets
  beta_reduce at hg hs
  refine ⟨callPostCode' code, K + 5 * N + 5 * G + 50, fun ctx hctx fr ofr c h => ?_⟩
  set X := fr.size + ofr.size + 1 with hX
  have hXpos : 1 ≤ X := by omega
  set f' := retFrame fr ofr rets arrRets with hf'
  have hg' : f'.size ≤ fr.size + N * ofr.size + G := hg ofr fr
  have e1 : N * ofr.size ≤ N * X := Nat.mul_le_mul_left _ (by omega)
  have e2 : G ≤ G * X := Nat.le_mul_of_pos_right _ hXpos
  have hK : (K + 5 * N + 5 * G + 50) * X = K * X + 5 * (N * X) + 5 * (G * X) + 50 * X := by ring
  have hlo := length_encFrame A ofr
  have hlf := length_encFrame A f'
  have hlf0 := length_encFrame A fr
  obtain ⟨cells, hcells, hnf⟩ := encFrame_split (A := A) ofr
  have hlc := congrArg List.length hcells
  simp only [List.length_append, List.length_singleton] at hlc
  refine Sp.seq' (T₁ := K * X) (S₁ := ctx.length + K * X) (T₂ := 4 * ofr.size + 5 * f'.size + 40)
    (S₂ := ctx.length + (N + G + 3) * X) (hs ctx hctx fr ofr c h) (fun c₁ h₁ => ?_) ?_ ?_
  · beta_reduce at h₁
    have hs1 := RepE.size_eq h₁
    simp only [List.length_append, List.length_reverse, List.map_nil, List.flatten_nil,
      List.length_nil] at hs1
    rw [← hf'] at hs1
    have hc1 : c₁.size ≤ ctx.length + (N + G + 3) * X := by
      have e3 : (N + G + 3) * X = N * X + G * X + 3 * X := by ring
      omega
    have hR : c₁.stk .R = cells ++ Sym.endF :: [] := by rw [h₁.1, hcells]
    have hd := dropThrough_sp (.R : Stk A) isEndF cells hnf .endF rfl [] c₁ hR
    refine Sp.seq' (T₁ := 4 * ofr.size + 7) (S₁ := c₁.size) (T₂ := 5 * f'.size + 30)
      (S₂ := c₁.size) (hd.mono (fun c' h' => h') (by omega) le_rfl) (fun c₂ ⟨h2a, h2b⟩ => ?_)
      (by omega) (by simp only [max_self]; omega)
    have hL2 : c₂.stk .L = (encFrame A f').reverse ++ ctx := by
      rw [h2a]; simp [h₁.2.1]; rfl
    have hf := frameBack_sp ctx hctx f' c₂ hL2
    refine (hf.mono (fun c₃ ⟨h3a, h3b⟩ => ?_) (by omega) (by omega))
    refine h₁.of_all ?_ ?_ ?_ ?_
    · rw [h3a]; simp [h2a]
    · rw [h3a]; simp
    · rw [h3a]; simp [h2a, h₁.2.2.1]
    · intro k hk1 hk2 hk3
      rw [h3a, h2a]
      simp [Function.update_of_ne hk1, Function.update_of_ne hk2]
  · have : 5 * f'.size ≤ 5 * (N * X) + 5 * (G * X) + 5 * fr.size := by omega
    nlinarith
  · simp only [max_le_iff]
    refine ⟨by nlinarith, ?_⟩
    have := RepE.size_eq h
    nlinarith

end Compile

end IntegerFactorization.Model
