import IntegerFactorization.Model.Compile.ArithAdd

/-!
# Opposite signs: subtract the smaller magnitude from the larger (pure facts)
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem digs_len (n v : ℕ) : (digs n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [digs, ih]

theorem digs_zero (n : ℕ) : digs n 0 = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih => simp [digs, ih, List.replicate_succ]

theorem digs_eq (M : ℕ) :
    ∀ D : ℕ, D < 2 ^ M → digs M D = Nat.bits D ++ List.replicate (M - D.size) false := by
  induction M with
  | zero => intro D hD; simp at hD; subst hD; simp [digs]
  | succ M ih =>
    intro D hD
    by_cases h0 : D = 0
    · subst h0
      have := digs_zero (M + 1)
      simpa using this
    · have hs := size_half D
      simp only [h0, ↓reduceIte] at hs
      have h2 : D / 2 < 2 ^ M := by rw [pow_succ] at hD; omega
      rw [digs, ih _ h2, bits_eq_cons D h0]
      have : M + 1 - D.size = M - (D / 2).size := by omega
      rw [this]; simp

theorem digsL_rev (M D : ℕ) (hD : D < 2 ^ M) :
    (digsL A M D).reverse = List.replicate (M - D.size) .b0 ++ (bitsL A D).reverse := by
  rw [digsL, digs_eq M D hD]
  simp [bitsL, bitSym, List.map_replicate]

theorem isB0_rev (D : ℕ) : isB0 (A := A) (bitsL A D).reverse.head? = false := by
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    by_cases h0 : D = 0
    · subst h0; simp [bitsL_zero, isB0]
    · rw [bitsL_cons D h0, List.reverse_cons]
      by_cases h1 : D / 2 = 0
      · have hD : D % 2 = 1 := by omega
        simp [h1, bitsL_zero, hD, bitSym, isB0]
      · have hne : (bitsL A (D / 2)).reverse ≠ [] := by
          rw [Ne, List.reverse_eq_nil_iff, bitsL_cons _ h1]; simp
        rw [List.head?_append_of_ne_nil _ hne]
        exact ih _ (by omega)

/-- The difference of two naturals, as a natural. -/
def ndiff (X Y : ℕ) : ℕ := if X < Y then Y - X else X - Y

/-- Postcondition of the subtraction pass. -/
def SubOut (rest : List (Sym A)) (fa fb : Bool) (X Y : ℕ) (c c' : MCfg A) (K : ℕ) : Prop :=
  c'.stk .E = rest ∧ c'.stk (.W 1) = [] ∧ c'.stk (.W 2) = [] ∧ c'.stk (.W 3) = [] ∧
    c'.stk (.W 0) = (digsL A (max X.size Y.size) (ndiff X Y)).reverse ∧
    c'.reg.flag 5 = decide (X < Y) ∧ c'.reg.flag 1 = fa ∧ c'.reg.flag 2 = fb ∧ Fr c c' ∧
    c'.size ≤ c.size + K

theorem SubOut.mono {rest : List (Sym A)} {fa fb : Bool} {X Y : ℕ} {c c' : MCfg A} {K K' : ℕ}
    (h : SubOut rest fa fb X Y c c' K) (hK : K ≤ K') : SubOut rest fa fb X Y c c' K' := by
  obtain ⟨a, b, d, e, f, g, i, j, k, l⟩ := h
  exact ⟨a, b, d, e, f, g, i, j, k, by omega⟩

/-- State after the first subtraction pass. -/
def Sub1 (rest : List (Sym A)) (fa fb : Bool) (X Y : ℕ) (c c' : MCfg A) : Prop :=
  c'.stk .E = rest ∧ c'.stk (.W 1) = [] ∧ c'.stk (.W 2) = [] ∧ c'.stk (.W 3) = [] ∧
    c'.stk (.W 0) = (digsL A (max X.size Y.size) (subVal (max X.size Y.size) X Y 0)).reverse ∧
    c'.reg.flag 3 = decide (X < Y) ∧ c'.reg.flag 1 = fa ∧ c'.reg.flag 2 = fb ∧ Fr c c' ∧
    c'.size ≤ c.size + 2 * (max X.size Y.size + 1)

theorem sub1_sp (rest : List (Sym A)) (fa fb : Bool) (X Y : ℕ) (c c₁ : MCfg A)
    (h : CoreIn rest X Y fa fb c₁) (hf3 : c₁.reg.flag 3 = false) (hfr : Fr c c₁)
    (hs : c₁.size ≤ c.size) :
    Sp A (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) subSpec) c₁ (Sub1 rest fa fb X Y c)
      (12 * (max X.size Y.size + 1) + 3) (c.size + 2 * (max X.size Y.size + 1)) := by
  obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2⟩ := h
  have h2 := subRun_sp X.size Y.size X Y (Nat.lt_size_self X) (Nat.lt_size_self Y) c₁
    (by rw [hW2, bitsL_eq_digsL]) (by rw [hW1, bitsL_eq_digsL])
  rw [hf3] at h2
  refine h2.mono (fun c' ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ => ?_) le_rfl (by omega)
  refine ⟨?_, p2, p1, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [p5 .E (by simp) (by simp) (by simp) (by simp), hE]
  · rw [p4, hW3]
  · rw [p3, hW0]; simp
  · rw [p6]; simp
  · rw [p8.1 1 ⟨by decide, by decide⟩, hf1]
  · rw [p8.1 2 ⟨by decide, by decide⟩, hf2]
  · intro k hk
    rw [p5 k (fun e => by subst e; simp [Wk] at hk) (fun e => by subst e; simp [Wk] at hk)
      (fun e => by subst e; simp [Wk] at hk) (fun e => by subst e; simp [Wk] at hk)]
    exact hfr k hk

theorem brF_sp (rest : List (Sym A)) (fa fb : Bool) (X Y : ℕ) (c c₂ : MCfg A)
    (h : Sub1 rest fa fb X Y c c₂) (hlt : ¬ X < Y) :
    Sp A (.op fun r => r.setFlag 5 false) c₂
      (fun c' => SubOut rest fa fb X Y c c' (2 * (max X.size Y.size + 1))) 1 c₂.size := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := h
  refine (opStage _ c₂).mono (fun c' ⟨a, b, d⟩ => ?_) le_rfl le_rfl
  have hv : subVal (max X.size Y.size) X Y 0 = ndiff X Y := by
    have : Y + 0 ≤ X := by omega
    simp only [subVal, ndiff, hlt, this, ↓reduceIte]
    omega
  refine ⟨by rw [a]; exact p1, by rw [a]; exact p2, by rw [a]; exact p3, by rw [a]; exact p4,
    by rw [a, p5, hv], by rw [b]; simp [Reg.setFlag, hlt], ?_, ?_, ?_, by omega⟩
  · rw [b]; simpa [Reg.setFlag] using p7
  · rw [b]; simpa [Reg.setFlag] using p8
  · intro k hk; rw [a]; exact p9 k hk

theorem brT_zip (rest : List (Sym A)) (fa fb : Bool) (X Y : ℕ) (hlt : X < Y) (c c₅ : MCfg A)
    (hE : c₅.stk .E = rest) (hW0 : c₅.stk (.W 0) = []) (hW1 : c₅.stk (.W 1) =
      digsL A (max X.size Y.size) (subVal (max X.size Y.size) X Y 0))
    (hW2 : c₅.stk (.W 2) = []) (hW3 : c₅.stk (.W 3) = []) (hf3 : c₅.reg.flag 3 = false)
    (hf5 : c₅.reg.flag 5 = true) (hf1 : c₅.reg.flag 1 = fa) (hf2 : c₅.reg.flag 2 = fb)
    (hfr : Fr c c₅) (hsz : c₅.size ≤ c.size + 2 * (max X.size Y.size + 1)) :
    Sp A (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) subSpec) c₅
      (fun c' => SubOut rest fa fb X Y c c' (4 * (max X.size Y.size + 1)))
      (12 * (max X.size Y.size + 1) + 3) (c₅.size + 2 * (max X.size Y.size + 1)) := by
  have hY : Y < 2 ^ max X.size Y.size :=
    lt_of_lt_of_le (Nat.lt_size_self Y) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  have hV : subVal (max X.size Y.size) X Y 0 < 2 ^ max X.size Y.size := by
    have : ¬ Y + 0 ≤ X := by omega
    simp only [subVal, this, ↓reduceIte]
    omega
  have h2 := subRun_sp 0 (max X.size Y.size) 0 (subVal (max X.size Y.size) X Y 0) (by simp) hV c₅
    (by rw [hW2]; simp [digsL, digs]) hW1
  rw [hf3] at h2
  refine h2.mono (fun c' ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ => ?_) le_rfl (by omega)
  have hd : (2 : ℕ) ^ max X.size Y.size + 0 - (2 ^ max X.size Y.size + X - Y) = Y - X := by omega
  refine ⟨?_, p2, p1, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · rw [p5 .E (by simp) (by simp) (by simp) (by simp), hE]
  · rw [p4, hW3]
  · rw [p3, hW0, max_eq_right (Nat.zero_le _)]
    have hVd : subVal (max X.size Y.size) X Y 0 = 2 ^ max X.size Y.size + X - Y := by
      have h1 : ¬ Y + 0 ≤ X := by omega
      simp only [subVal, h1, ↓reduceIte]; omega
    have : subVal (max X.size Y.size) 0 (subVal (max X.size Y.size) X Y 0) (Bool.toNat false) =
        ndiff X Y := by
      rw [hVd]
      have h2 : ¬ (2 ^ max X.size Y.size + X - Y) + 0 ≤ 0 := by omega
      simp only [subVal, h2, ndiff, hlt, ↓reduceIte, Bool.toNat_false]
      omega
    rw [this]; simp
  · rw [p8.1 5 ⟨by decide, by decide⟩, hf5]; simp [hlt]
  · rw [p8.1 1 ⟨by decide, by decide⟩, hf1]
  · rw [p8.1 2 ⟨by decide, by decide⟩, hf2]
  · intro k hk
    rw [p5 k (fun e => by subst e; simp [Wk] at hk) (fun e => by subst e; simp [Wk] at hk)
      (fun e => by subst e; simp [Wk] at hk) (fun e => by subst e; simp [Wk] at hk)]
    exact hfr k hk

/-- The branch for `X < Y`: complement the result of the first pass. -/
def brTCode : Code A :=
  .seq (.op fun r => r.setFlag 5 true)
    (.seq (moveAll (.W 0) (.W 1))
      (.seq (.op fun r => r.setFlag 3 false)
        (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) subSpec)))

theorem brT_mid (rest : List (Sym A)) (fa fb : Bool) (X Y : ℕ) (hlt : X < Y) (c c₄ : MCfg A)
    (hE : c₄.stk .E = rest) (hW0 : c₄.stk (.W 0) = []) (hW1 : c₄.stk (.W 1) =
      digsL A (max X.size Y.size) (subVal (max X.size Y.size) X Y 0))
    (hW2 : c₄.stk (.W 2) = []) (hW3 : c₄.stk (.W 3) = [])
    (hf5 : c₄.reg.flag 5 = true) (hf1 : c₄.reg.flag 1 = fa) (hf2 : c₄.reg.flag 2 = fb)
    (hfr : Fr c c₄) (hsz : c₄.size ≤ c.size + 2 * (max X.size Y.size + 1)) :
    Sp A (.seq (.op fun r => r.setFlag 3 false) (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) subSpec))
      c₄ (fun c' => SubOut rest fa fb X Y c c' (4 * (max X.size Y.size + 1)))
      (1 + (12 * (max X.size Y.size + 1) + 3) + 1) (c₄.size + 2 * (max X.size Y.size + 1)) := by
  have hh := Sp.seqB (T₁ := 1) (T₂ := 12 * (max X.size Y.size + 1) + 3) (e₁ := 0) (d := 0)
    (e := 2 * (max X.size Y.size + 1)) (E := 2 * (max X.size Y.size + 1))
    (opStage (fun r => r.setFlag 3 false) c₄) (by omega) (fun c' ⟨a, b, d⟩ => by omega)
    (fun c₅ ⟨a, b, d⟩ => brT_zip rest fa fb X Y hlt c c₅ (by rw [a]; exact hE)
      (by rw [a]; exact hW0) (by rw [a]; exact hW1) (by rw [a]; exact hW2)
      (by rw [a]; exact hW3) (by rw [b]; simp [Reg.setFlag])
      (by rw [b]; simpa [Reg.setFlag] using hf5) (by rw [b]; simpa [Reg.setFlag] using hf1)
      (by rw [b]; simpa [Reg.setFlag] using hf2) (fun k hk => by rw [a]; exact hfr k hk)
      (by omega)) (by omega) (by omega)
  exact hh.mono (fun c' h => h) le_rfl (by omega)

theorem brT_move (rest : List (Sym A)) (fa fb : Bool) (X Y : ℕ) (hlt : X < Y) (c c₂ c₃ : MCfg A)
    (h : Sub1 rest fa fb X Y c c₂) (hs : c₃.stk = c₂.stk ∧ c₃.reg = c₂.reg.setFlag 5 true ∧
      c₃.size = c₂.size) :
    Sp A (.seq (moveAll (.W 0) (.W 1)) (.seq (.op fun r => r.setFlag 3 false)
      (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) subSpec))) c₃
      (fun c' => SubOut rest fa fb X Y c c' (4 * (max X.size Y.size + 1)))
      (5 * max X.size Y.size + 8 + (1 + (12 * (max X.size Y.size + 1) + 3) + 1) + 1)
      (c₃.size + 2 * (max X.size Y.size + 1)) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := h
  obtain ⟨a, b, d⟩ := hs
  have hne : (Stk.W 0 : Stk A) ≠ .W 1 := by simp
  have hm := moveAll_sp (.W 0) (.W 1) hne
    ((digsL A (max X.size Y.size) (subVal (max X.size Y.size) X Y 0)).reverse) c₃
    (by rw [a, p5])
  have hm' := hm.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
    (pres_moveAll (by simp) (by simp) _ _)
  have hlen : ((digsL A (max X.size Y.size) (subVal (max X.size Y.size) X Y 0)).reverse).length
      = max X.size Y.size := by simp [digsL, digs_len]
  rw [hlen] at hm'
  refine (Sp.seqB (T₁ := 5 * max X.size Y.size + 8)
    (T₂ := 1 + (12 * (max X.size Y.size + 1) + 3) + 1) (e₁ := 0) (d := 0)
    (e := 2 * (max X.size Y.size + 1)) (E := 2 * (max X.size Y.size + 1)) hm' (by omega)
    (fun c' h => by omega) (fun c₄ ⟨⟨q1, q2⟩, q3⟩ => ?_) (by omega) (by omega)).mono
    (fun c' h => h) le_rfl le_rfl
  obtain ⟨t1, t2, t3⟩ := pt_of_upd2 hne q1
  have hk : ∀ k, k ≠ .W 0 → k ≠ .W 1 → c₄.stk k = c₂.stk k := fun k h1 h2 => by
    rw [t3 k h1 h2, a]
  refine brT_mid rest fa fb X Y hlt c c₄ ?_ t1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · rw [hk .E (by simp) (by simp), p1]
  · rw [t2, a, p2]; simp
  · rw [hk (.W 2) (by simp) (by simp), p3]
  · rw [hk (.W 3) (by simp) (by simp), p4]
  · rw [q3.1 5 (by decide), b]; simp [Reg.setFlag]
  · rw [q3.1 1 (by decide), b]; simpa [Reg.setFlag] using p7
  · rw [q3.1 2 (by decide), b]; simpa [Reg.setFlag] using p8
  · intro k hk'
    rw [hk k (fun e => by subst e; simp [Wk] at hk') (fun e => by subst e; simp [Wk] at hk')]
    exact p9 k hk'

theorem brT_sp (rest : List (Sym A)) (fa fb : Bool) (X Y : ℕ) (hlt : X < Y) (c c₂ : MCfg A)
    (h : Sub1 rest fa fb X Y c c₂) :
    Sp A brTCode c₂ (fun c' => SubOut rest fa fb X Y c c' (4 * (max X.size Y.size + 1)))
      (1 + (5 * max X.size Y.size + 8 + (1 + (12 * (max X.size Y.size + 1) + 3) + 1) + 1) + 1)
      (c₂.size + 2 * (max X.size Y.size + 1)) := by
  have hh := Sp.seqB (T₁ := 1) (T₂ := 5 * max X.size Y.size + 8 +
    (1 + (12 * (max X.size Y.size + 1) + 3) + 1) + 1) (e₁ := 0) (d := 0)
    (e := 2 * (max X.size Y.size + 1)) (E := 2 * (max X.size Y.size + 1))
    (opStage (fun r => r.setFlag 5 true) c₂) (by omega) (fun c' ⟨a, b, d⟩ => by omega)
    (fun c₃ hs => brT_move rest fa fb X Y hlt c c₂ c₃ h hs) (by omega) (by omega)
  exact hh.mono (fun c' h => h) le_rfl le_rfl

/-- Subtract the magnitudes: `|X - Y|` as `max (X.size) (Y.size)` digits on `W 0`. -/
def subPart : Code A :=
  .seq (.op fun r => r.setFlag 3 false)
    (.seq (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) subSpec)
      (.ite (fun r => r.flag 3) brTCode (.op fun r => r.setFlag 5 false)))

theorem subIte_sp (rest : List (Sym A)) (fa fb : Bool) (X Y : ℕ) (c c₂ : MCfg A)
    (h : Sub1 rest fa fb X Y c c₂) :
    Sp A (.ite (fun r => r.flag 3) brTCode (.op fun r => r.setFlag 5 false)) c₂
      (fun c' => SubOut rest fa fb X Y c c' (4 * (max X.size Y.size + 1)))
      (1 + (1 + (5 * max X.size Y.size + 8 + (1 + (12 * (max X.size Y.size + 1) + 3) + 1) + 1)
        + 1)) (c₂.size + 2 * (max X.size Y.size + 1)) := by
  have hf : c₂.reg.flag 3 = decide (X < Y) := h.2.2.2.2.2.1
  have hT : ∀ ht : X < Y, Sp A brTCode c₂
      (fun c' => SubOut rest fa fb X Y c c' (4 * (max X.size Y.size + 1)))
      (1 + (5 * max X.size Y.size + 8 + (1 + (12 * (max X.size Y.size + 1) + 3) + 1) + 1) + 1)
      (c₂.size + 2 * (max X.size Y.size + 1)) := fun ht => brT_sp rest fa fb X Y ht c c₂ h
  have hF : ∀ hlt : ¬ X < Y, Sp A (.op fun r => r.setFlag 5 false) c₂
      (fun c' => SubOut rest fa fb X Y c c' (4 * (max X.size Y.size + 1)))
      (1 + (5 * max X.size Y.size + 8 + (1 + (12 * (max X.size Y.size + 1) + 3) + 1) + 1) + 1)
      (c₂.size + 2 * (max X.size Y.size + 1)) := fun hlt =>
    (brF_sp rest fa fb X Y c c₂ h hlt).mono (fun c' h => h.mono (by omega)) (by omega) (by omega)
  have := Sp.ite (cnd := fun r => r.flag 3) (a := brTCode) (b := .op fun r => r.setFlag 5 false)
    (c := c₂)
    (Q := fun c' => SubOut rest fa fb X Y c c' (4 * (max X.size Y.size + 1)))
    (fun ht => hT (by simpa [hf] using ht)) (fun hf' => hF (by simpa [hf] using hf'))
  exact this.mono (fun c' h => h) (by omega) le_rfl

theorem subPart_tail (rest : List (Sym A)) (fa fb : Bool) (X Y : ℕ) (c c₁ : MCfg A)
    (hI : CoreIn rest X Y fa fb c₁) (hf3 : c₁.reg.flag 3 = false) (hfr : Fr c c₁)
    (hs : c₁.size = c.size) :
    Sp A (.seq (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) subSpec)
      (.ite (fun r => r.flag 3) brTCode (.op fun r => r.setFlag 5 false))) c₁
      (fun c' => SubOut rest fa fb X Y c c' (4 * (max X.size Y.size + 1)))
      (12 * (max X.size Y.size + 1) + 3 + (1 + (1 + (5 * max X.size Y.size + 8 +
        (1 + (12 * (max X.size Y.size + 1) + 3) + 1) + 1) + 1)) + 1)
      (c.size + 4 * (max X.size Y.size + 1)) := by
  have h1 := sub1_sp rest fa fb X Y c c₁ hI hf3 hfr hs.le
  obtain ⟨T2, hT2⟩ : ∃ T, T = 1 + (1 + (5 * max X.size Y.size + 8 +
        (1 + (12 * (max X.size Y.size + 1) + 3) + 1) + 1) + 1) := ⟨_, rfl⟩
  have h2 : ∀ c₂ : MCfg A, Sub1 rest fa fb X Y c c₂ →
      Sp A (.ite (fun r => r.flag 3) brTCode (.op fun r => r.setFlag 5 false)) c₂
        (fun c' => SubOut rest fa fb X Y c c' (4 * (max X.size Y.size + 1))) T2
        (c₂.size + 2 * (max X.size Y.size + 1)) := fun c₂ h =>
    (subIte_sp rest fa fb X Y c c₂ h).mono (fun c' h => h) (by omega) le_rfl
  have hh := Sp.seqB (T₂ := T2) (e₁ := 2 * (max X.size Y.size + 1))
    (d := 2 * (max X.size Y.size + 1)) (e := 2 * (max X.size Y.size + 1))
    (E := 4 * (max X.size Y.size + 1)) h1 (by omega)
    (fun c' h => by have := h.2.2.2.2.2.2.2.2.2; omega) h2
    (by omega) (by omega)
  exact hh.mono (fun c' h => h) (by omega) (by omega)

theorem subPart_sp (rest : List (Sym A)) (fa fb : Bool) (X Y : ℕ) (c : MCfg A)
    (hI : CoreIn rest X Y fa fb c) :
    Sp A subPart c (fun c' => SubOut rest fa fb X Y c c' (4 * (max X.size Y.size + 1)))
      (1 + (12 * (max X.size Y.size + 1) + 3 + (1 + (1 + (5 * max X.size Y.size + 8 +
        (1 + (12 * (max X.size Y.size + 1) + 3) + 1) + 1) + 1)) + 1) + 1)
      (c.size + 4 * (max X.size Y.size + 1)) := by
  unfold subPart
  obtain ⟨T2, hT2⟩ : ∃ T, T = 12 * (max X.size Y.size + 1) + 3 + (1 + (1 +
      (5 * max X.size Y.size + 8 + (1 + (12 * (max X.size Y.size + 1) + 3) + 1) + 1) + 1)) + 1 :=
    ⟨_, rfl⟩
  have h2 : ∀ c₁ : MCfg A, (c₁.stk = c.stk ∧ c₁.reg = c.reg.setFlag 3 false ∧
      c₁.size = c.size) → Sp A (.seq (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) subSpec)
      (.ite (fun r => r.flag 3) brTCode (.op fun r => r.setFlag 5 false))) c₁
      (fun c' => SubOut rest fa fb X Y c c' (4 * (max X.size Y.size + 1))) T2
      (c₁.size + 4 * (max X.size Y.size + 1)) := by
    rintro c₁ ⟨a, b, d⟩
    obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2⟩ := hI
    refine (subPart_tail rest fa fb X Y c c₁ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ (fun k _ => by rw [a])
      d).mono (fun c' h => h) (by omega) (by omega)
    · rw [a]; exact hE
    · rw [a]; exact hW0
    · rw [a]; exact hW1
    · rw [a]; exact hW2
    · rw [a]; exact hW3
    · rw [b]; simpa [Reg.setFlag] using hf1
    · rw [b]; simpa [Reg.setFlag] using hf2
    · rw [b]; simp [Reg.setFlag]
  have hh := Sp.seqB (T₁ := 1) (T₂ := T2) (e₁ := 0) (d := 0)
    (e := 4 * (max X.size Y.size + 1)) (E := 4 * (max X.size Y.size + 1))
    (opStage (fun r => r.setFlag 3 false) c) (by omega) (fun c' ⟨a, b, d⟩ => by omega) h2
    (by omega) (by omega)
  exact hh.mono (fun c' h => h) (by omega) (by omega)

/-- Magnitude and sign of a sum of opposite signs. -/
theorem diff_sign (fa fb : Bool) (hne : fa ≠ fb) (X Y : ℕ) :
    (vsg fa X + vsg fb Y).natAbs = ndiff X Y ∧
    decide (vsg fa X + vsg fb Y < 0) =
      (decide (ndiff X Y ≠ 0) && if decide (X < Y) = true then fb else fa) := by
  cases fa <;> cases fb <;> simp [vsg, ndiff] at hne ⊢
  all_goals split_ifs <;> constructor <;> simp_all
  all_goals first | omega | (by_cases h : Y < X <;> simp [h] <;> omega)

theorem pres_stripLoop (fl bf) (hf0 : ¬ fl 0) (hb0 : ¬ bf 0) (Z : Stk A) (fnz : Fin 8)
    (hfn : ¬ fl fnz) : Pres fl bf (stripLoop Z fnz) :=
  ⟨fun r x => rsame_setBuf hb0 r x, fun _ => RSame.refl _ _ _,
    ⟨trivial, fun _ => RSame.refl _ _ _⟩,
    fun _ => (rsame_setFlag hf0 _ _).trans (rsame_setFlag hfn _ _)⟩

/-- Strip the leading zeros of `W 0` (flag `6`: something is left). -/
def stripPart : Code A :=
  .seq (.op fun r => r.setFlag 0 true) (stripLoop (.W 0) 6)

theorem stripPart_sp (M D : ℕ) (hD : D < 2 ^ M) (c : MCfg A)
    (h : c.stk (.W 0) = (digsL A M D).reverse) :
    Sp A stripPart c (fun c' => c'.stk = Function.update c.stk (.W 0) (bitsL A D).reverse ∧
      c'.reg.flag 6 = decide (D ≠ 0) ∧
      RSame (fun i => i ≠ 0 ∧ i ≠ 6) (fun j => j ≠ 0) c.reg c'.reg ∧ c'.size ≤ c.size)
      (1 + (5 * (M - D.size) + 10) + 1) (c.size + 1) := by
  have h1 := stripLoop_sp (.W 0) 6 (by decide) (bitsL A D).reverse (isB0_rev D) (M - D.size)
    (⟨c.reg.setFlag 0 true, c.stk⟩ : MCfg A) (by rw [← digsL_rev M D hD]; exact h)
    (by simp [Reg.setFlag])
  have e : (⟨c.reg.setFlag 0 true, c.stk⟩ : MCfg A).size = c.size := rfl
  have h2 := (Sp.op_seq (fun r : Reg A => r.setFlag 0 true) h1 (by omega))
  refine (h2.pres (fl := fun i => i ≠ 0 ∧ i ≠ 6) (bf := fun j => j ≠ 0) ⟨fun r => rsame_setFlag
    (by simp) r _, pres_stripLoop _ _ (by simp) (by simp) _ _ (by simp)⟩).mono ?_ le_rfl le_rfl
  rintro c' ⟨⟨q1, q2, q3, q4⟩, q5⟩
  refine ⟨q1, ?_, q5, q4⟩
  rw [q3]
  by_cases hD0 : D = 0
  · subst hD0; simp [bitsL_zero]
  · rw [bitsL_cons D hD0]
    simp [hD0]

theorem fin_stageZ (rest : List (Sym A)) (z : ℤ) (m : ℕ) (c c₃ : MCfg A)
    (hc : c₃.stk .E = rest ∧ c₃.stk (.W 0) = (bitsL A z.natAbs).reverse ∧
      decide (z < 0) = c₃.reg.flag 4 ∧ c₃.stk (.W 1) = [] ∧ c₃.stk (.W 2) = [] ∧
      c₃.stk (.W 3) = [] ∧ Fr c c₃ ∧ c₃.size ≤ c.size + m) :
    Sp A finishCode c₃ (fun c' => CoreOut rest z c c' (m + 1))
      (5 * bitlen z + 10) (c₃.size + 1) := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  refine (finish_sp z c₃ rest q1 q2 q3).mono
    (fun c' ⟨p1, p2, p3, p4⟩ => ⟨p1, fun i => ?_, fun k hk => ?_, by omega⟩) le_rfl le_rfl
  · by_cases hi : i = 0
    · subst hi; exact p2
    · rw [p3 _ (by simp) (fun e => hi (by injection e))]
      fin_cases i <;> simp_all
  · rw [p3 k (fun e => by subst e; simp [Wk] at hk) (fun e => by subst e; simp [Wk] at hk)]
    exact q7 k hk

/-- The sign (flag 4) from the strip result and the saved borrow. -/
def signOp : Code A :=
  .op fun r => r.setFlag 4 (r.flag 6 && (if r.flag 5 then r.flag 2 else r.flag 1))

theorem diffFin_sp (rest : List (Sym A)) (fa fb : Bool) (hne : fa ≠ fb) (X Y : ℕ)
    (c c₂ : MCfg A) (h : SubOut rest fa fb X Y c c₂ (4 * (max X.size Y.size + 1))) :
    Sp A (.seq stripPart (.seq signOp finishCode)) c₂
      (fun c' => CoreOut rest (vsg fa X + vsg fb Y) c c'
        (4 * (max X.size Y.size + 1) + 1))
      (1 + (5 * (max X.size Y.size - (ndiff X Y).size) + 10) + 1 +
        (1 + (5 * (ndiff X Y).size + 10) + 1) + 1) (c₂.size + 2) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := h
  obtain ⟨hz1, hz2⟩ := diff_sign fa fb hne X Y
  have hD : ndiff X Y < 2 ^ max X.size Y.size := by
    have hX : X < 2 ^ max X.size Y.size :=
      lt_of_lt_of_le (Nat.lt_size_self X) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    have hY : Y < 2 ^ max X.size Y.size :=
      lt_of_lt_of_le (Nat.lt_size_self Y) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    unfold ndiff; split_ifs <;> omega
  have hs := stripPart_sp (max X.size Y.size) (ndiff X Y) hD c₂ p5
  have hbl : bitlen (vsg fa X + vsg fb Y) = (ndiff X Y).size := by
    unfold bitlen; rw [hz1]
  have hfin : ∀ c₃ : MCfg A, (c₃.stk = Function.update c₂.stk (.W 0) (bitsL A (ndiff X Y)).reverse ∧
      c₃.reg.flag 6 = decide (ndiff X Y ≠ 0) ∧
      RSame (fun i => i ≠ 0 ∧ i ≠ 6) (fun j => j ≠ 0) c₂.reg c₃.reg ∧ c₃.size ≤ c₂.size) →
      Sp A (.seq signOp finishCode) c₃
        (fun c' => CoreOut rest (vsg fa X + vsg fb Y) c c' (4 * (max X.size Y.size + 1) + 1))
        (1 + (5 * (ndiff X Y).size + 10) + 1) (c₃.size + 1) := by
    rintro c₃ ⟨q1, q2, q3, q4⟩
    have hk : ∀ k, k ≠ .W 0 → c₃.stk k = c₂.stk k := fun k hk => by
      rw [q1, Function.update_of_ne hk]
    refine (Sp.seqB (T₁ := 1) (T₂ := 5 * (ndiff X Y).size + 10) (e₁ := 0) (d := 0) (e := 1)
      (E := 1) (opStage (fun r => r.setFlag 4 (r.flag 6 && (if r.flag 5 then r.flag 2
        else r.flag 1))) c₃) (by omega) (fun c' ⟨a, b, d⟩ => by omega)
      (fun c₄ ⟨a, b, d⟩ => ?_) (by omega) (by omega)).mono (fun c' h => h) le_rfl le_rfl
    have hf5 : c₄.reg.flag 5 = decide (X < Y) := by
      rw [b]; simp [Reg.setFlag]; rw [q3.1 5 ⟨by decide, by decide⟩]; exact p6
    have hf4 : c₄.reg.flag 4 = (decide (ndiff X Y ≠ 0) &&
        if decide (X < Y) = true then fb else fa) := by
      rw [b]
      simp only [Reg.setFlag, Function.update_self]
      rw [q2, q3.1 5 ⟨by decide, by decide⟩, q3.1 2 ⟨by decide, by decide⟩,
        q3.1 1 ⟨by decide, by decide⟩, p6, p7, p8]
    have hW0 : c₄.stk (.W 0) = (bitsL A (vsg fa X + vsg fb Y).natAbs).reverse := by
      rw [a, q1, hz1]; simp
    refine fin_stageZ rest _ (4 * (max X.size Y.size + 1)) c c₄ ⟨?_, hW0, ?_, ?_, ?_, ?_, ?_,
      by omega⟩ |>.mono (fun c' h => h) (by omega) le_rfl
    · rw [a, hk .E (by simp), p1]
    · rw [hf4]; exact hz2
    · rw [a, hk _ (by simp), p2]
    · rw [a, hk _ (by simp), p3]
    · rw [a, hk _ (by simp), p4]
    · intro k hk'
      rw [a, hk k (fun e => by subst e; simp [Wk] at hk')]
      exact p9 k hk'
  have hh := Sp.seqB (T₁ := 1 + (5 * (max X.size Y.size - (ndiff X Y).size) + 10) + 1)
    (T₂ := 1 + (5 * (ndiff X Y).size + 10) + 1) (e₁ := 1) (d := 0) (e := 1) (E := 2)
    hs (by omega) (fun c' ⟨a, b, d, e⟩ => by omega) hfin (by omega) (by omega)
  exact hh.mono (fun c' h => h) le_rfl le_rfl

/-- Opposite signs. -/
def addDiff : Code A := .seq subPart (.seq stripPart (.seq signOp finishCode))

theorem size_ndiff_le (X Y : ℕ) : (ndiff X Y).size ≤ max X.size Y.size := by
  rw [Nat.size_le]
  have hX : X < 2 ^ max X.size Y.size :=
    lt_of_lt_of_le (Nat.lt_size_self X) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hY : Y < 2 ^ max X.size Y.size :=
    lt_of_lt_of_le (Nat.lt_size_self Y) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  unfold ndiff; split_ifs <;> omega

theorem CoreOut.mono {rest : List (Sym A)} {z : ℤ} {c c' : MCfg A} {d d' : ℕ}
    (h : CoreOut rest z c c' d) (hd : d ≤ d') : CoreOut rest z c c' d' :=
  ⟨h.1, h.2.1, h.2.2.1, by have := h.2.2.2; omega⟩

theorem addDiff_sp (rest : List (Sym A)) (fa fb : Bool) (hne : fa ≠ fb) (X Y : ℕ) (c : MCfg A)
    (hI : CoreIn rest X Y fa fb c) :
    Sp A addDiff c (fun c' => CoreOut rest (vsg fa X + vsg fb Y) c c'
      (4 * max X.size Y.size + 5)) (100 * (max X.size Y.size + 2))
      (c.size + 4 * max X.size Y.size + 6) := by
  have hnd := size_ndiff_le X Y
  unfold addDiff
  have hh := Sp.seqB (T₂ := 1 + (5 * (max X.size Y.size - (ndiff X Y).size) + 10) + 1 +
        (1 + (5 * (ndiff X Y).size + 10) + 1) + 1) (e₁ := 4 * (max X.size Y.size + 1)) (d := 4 *
        (max X.size Y.size + 1)) (e := 2) (E := 4 * (max X.size Y.size + 1) + 2)
    (subPart_sp rest fa fb X Y c hI) (by omega) (fun c' h => by have := h.2.2.2.2.2.2.2.2.2; omega)
    (fun c₂ h => diffFin_sp rest fa fb hne X Y c c₂ h |>.mono (fun c' h => h) le_rfl (by omega))
    (by omega) (by omega)
  exact hh.mono (fun c' h => h.mono (by omega)) (by omega) (by omega)

theorem size_add_le (X Y : ℕ) : (X + Y).size ≤ max X.size Y.size + 1 := by
  rw [Nat.size_le]
  have hX : X < 2 ^ max X.size Y.size :=
    lt_of_lt_of_le (Nat.lt_size_self X) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hY : Y < 2 ^ max X.size Y.size :=
    lt_of_lt_of_le (Nat.lt_size_self Y) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  rw [pow_succ]; omega

/-- Add the signed magnitudes held on `W 1`, `W 2` (flags `2`, `1`), result onto `E`. -/
def addCore : Code A := .ite (fun r => decide (r.flag 1 = r.flag 2)) addSame addDiff

theorem addCore_sp (rest : List (Sym A)) (X Y : ℕ) (fa fb : Bool) (hX : fa = true → X ≠ 0)
    (c : MCfg A)
    (hI : CoreIn rest X Y fa fb c) :
    Sp A addCore c (fun c' => CoreOut rest (vsg fa X + vsg fb Y) c c'
      (4 * max X.size Y.size + 5)) (100 * (max X.size Y.size + 2) + 1)
      (c.size + 4 * max X.size Y.size + 6) := by
  have hs := size_add_le X Y
  unfold addCore
  refine (Sp.ite (T := 100 * (max X.size Y.size + 2)) (S := c.size + 4 * max X.size Y.size + 6)
    (fun ht => ?_) (fun hf => ?_)).mono (fun c' h => h) le_rfl le_rfl
  · have hab : fa = fb := by
      have := hI.2.2.2.2.2.1; have h2 := hI.2.2.2.2.2.2
      simpa [this, h2] using ht
    subst hab
    exact (addSame_sp rest X Y fa (fun h => by have := hX h; omega) c hI).mono
      (fun c' h => h.mono (by omega)) (by omega) (by omega)
  · have hab : fa ≠ fb := by
      have := hI.2.2.2.2.2.1; have h2 := hI.2.2.2.2.2.2
      intro e; subst e; simp [this, h2] at hf
    exact addDiff_sp rest fa fb hab X Y c hI

end Compile

end IntegerFactorization.Model
