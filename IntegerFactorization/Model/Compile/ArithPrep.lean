import IntegerFactorization.Model.Compile.ArithDiff

/-!
# Unpacking both operands, and the signed add/subtract subroutines
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- Unpack `b` onto `W 1` (sign in flag `2`, flipped when `flip`), then `a` onto `W 2`
(sign in flag `1`). -/
def prepCode (flip : Bool) : Code A :=
  .seq (unpackCode (.W 1) 2) (.seq (unpackCode (.W 2) 1)
    (.op fun r => r.setFlag 2 (xor (r.flag 2) flip)))

theorem RepE.stk_W {ctx : List (Sym A)} {fr : Frame} {es : List ℤ} {c : MCfg A}
    (h : RepE A ctx fr es c) (i : Fin 4) : c.stk (.W i) = [] := h.2.2.2.1 i

theorem RepE.ofCore {ctx : List (Sym A)} {fr : Frame} {es es' : List ℤ} {c c' : MCfg A}
    (h : RepE A ctx fr es c) (hfr : Fr c c') (hE : c'.stk .E = (es'.map (encInt A)).flatten)
    (hW : ∀ i, c'.stk (.W i) = []) : RepE A ctx fr es' c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨?_, ?_, hE, hW, fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hfr .R rfl, h1]
  · rw [hfr .L rfl, h2]
  · rw [hfr (.aL i) rfl, (h5 i).1]
  · rw [hfr (.aR i) rfl, (h5 i).2]
  · rw [hfr .out rfl, h6]
  · rw [hfr .inp rfl, h7]

theorem prep_sp (flip : Bool) (a b : ℤ) (rest : List (Sym A)) (c : MCfg A)
    (hE : c.stk .E = encInt A b ++ (encInt A a ++ rest)) (hW : ∀ i, c.stk (.W i) = []) :
    Sp A (prepCode flip) c (fun c' => CoreIn rest a.natAbs b.natAbs (decide (a < 0))
      (xor (decide (b < 0)) flip) c' ∧ Fr c c' ∧ c'.size ≤ c.size)
      (11 * bitlen a + 11 * bitlen b + 60) (c.size + 0) := by
  unfold prepCode
  have h1 := unpack_sp (.W 1) 2 (by simp) (by simp) (by decide) b (encInt A a ++ rest) c hE
    (hW 0)
  have h2 : ∀ c₁ : MCfg A, (c₁.stk .E = encInt A a ++ rest ∧ c₁.stk (.W 0) = [] ∧
      c₁.stk (.W 1) = bitsL A b.natAbs ++ c.stk (.W 1) ∧
      (∀ k, k ≠ .E → k ≠ .W 0 → k ≠ .W 1 → c₁.stk k = c.stk k) ∧
      c₁.reg.flag 2 = decide (b < 0) ∧
      RSame (fun i => i ≠ 0 ∧ i ≠ 2) (fun j => j ≠ 0) c.reg c₁.reg ∧ c₁.size + 1 = c.size) →
      Sp A (.seq (unpackCode (.W 2) 1) (.op fun r => r.setFlag 2 (xor (r.flag 2) flip))) c₁
        (fun c' => CoreIn rest a.natAbs b.natAbs (decide (a < 0)) (xor (decide (b < 0)) flip) c' ∧
          Fr c c' ∧ c'.size ≤ c.size)
        (11 * bitlen a + 25 + 1 + 1) (c₁.size + 0) := by
    rintro c₁ ⟨q1, q2, q3, q4, q5, q6, q7⟩
    have h3 := unpack_sp (.W 2) 1 (by simp) (by simp) (by decide) a rest c₁ q1 q2
    refine (Sp.seqB (T₁ := 11 * bitlen a + 25) (T₂ := 1) (e₁ := 0) (d := 0) (e := 0) (E := 0)
      h3 (by omega)
      (fun c' h => by have := h.2.2.2.2.2.2; omega)
      (fun c₂ ⟨r1, r2, r3, r4, r5, r6, r7⟩ => ?_) (by omega) (by omega)).mono
      (fun c' h => h) (by omega) (by omega)
    refine (opStage (fun r => r.setFlag 2 (xor (r.flag 2) flip)) c₂).mono
      (fun c₃ ⟨t1, t2, t3⟩ => ?_) le_rfl (by omega)
    have hW1 : c₂.stk (.W 1) = bitsL A b.natAbs := by
      rw [r4 _ (by simp) (by simp) (by simp), q3, hW 1]; simp
    have hW3 : c₂.stk (.W 3) = [] := by
      rw [r4 _ (by simp) (by simp) (by simp), q4 _ (by simp) (by simp) (by simp)]; exact hW 3
    have hW2 : c₂.stk (.W 2) = bitsL A a.natAbs := by
      rw [r3, q4 _ (by simp) (by simp) (by simp), hW 2]; simp
    refine ⟨⟨by rw [t1]; exact r1, by rw [t1]; exact r2, by rw [t1]; exact hW1,
      by rw [t1]; exact hW2, by rw [t1]; exact hW3, ?_, ?_⟩, ?_, by omega⟩
    · rw [t2]; simp [Reg.setFlag, r5]
    · rw [t2]
      simp only [Reg.setFlag, Function.update_self]
      rw [r6.1 2 ⟨by decide, by decide⟩, q5]
    · intro k hk
      rw [t1, r4 k (fun e => by subst e; simp [Wk] at hk) (fun e => by subst e; simp [Wk] at hk)
        (fun e => by subst e; simp [Wk] at hk),
        q4 k (fun e => by subst e; simp [Wk] at hk) (fun e => by subst e; simp [Wk] at hk)
        (fun e => by subst e; simp [Wk] at hk)]
  have hh := Sp.seqB (T₁ := 11 * bitlen b + 25) (T₂ := 11 * bitlen a + 25 + 1 + 1) (e₁ := 0)
    (d := 0) (e := 0) (E := 0) h1 (by omega)
    (fun c' h => by have := h.2.2.2.2.2.2; omega) h2 (by omega) (by omega)
  exact hh.mono (fun c' h => h) (by omega) (by omega)

theorem vsg_self (a : ℤ) : vsg (decide (a < 0)) a.natAbs = a := by
  unfold vsg
  by_cases h : a < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.1 h)]

theorem vsg_flip (b : ℤ) (flip : Bool) :
    vsg (xor (decide (b < 0)) flip) b.natAbs = if flip then -b else b := by
  cases flip <;> simp [vsg_self]
  unfold vsg
  by_cases h : b < 0 <;> simp [h] <;> omega

theorem addsub_sp (flip : Bool) (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (a b : ℤ)
    (c : MCfg A) (h : RepE A ctx fr (b :: a :: es) c) :
    Sp A (.seq (prepCode flip) addCore) c
      (RepE A ctx fr ((a + if flip then -b else b) :: es))
      (11 * bitlen a + 11 * bitlen b + 60 + (100 * (max (bitlen a) (bitlen b) + 2) + 1) + 1)
      (c.size + 4 * max (bitlen a) (bitlen b) + 6) := by
  have hE : c.stk .E = encInt A b ++ (encInt A a ++ (es.map (encInt A)).flatten) := by
    rw [h.2.2.1]; simp
  have hp := prep_sp flip a b ((es.map (encInt A)).flatten) c hE h.stk_W
  have h2 : ∀ c₁ : MCfg A, (CoreIn ((es.map (encInt A)).flatten) a.natAbs b.natAbs
      (decide (a < 0)) (xor (decide (b < 0)) flip) c₁ ∧ Fr c c₁ ∧ c₁.size ≤ c.size) →
      Sp A addCore c₁ (RepE A ctx fr ((a + if flip then -b else b) :: es))
        (100 * (max (bitlen a) (bitlen b) + 2) + 1)
        (c₁.size + (4 * max (bitlen a) (bitlen b) + 6)) := by
    rintro c₁ ⟨hI, hfr, hsz⟩
    have hcore := addCore_sp (A := A) ((es.map (encInt A)).flatten) a.natAbs b.natAbs
      (decide (a < 0)) (xor (decide (b < 0)) flip)
      (fun hh => by have : a < 0 := by simpa using hh
                    omega) c₁ hI
    have hbl : max a.natAbs.size b.natAbs.size = max (bitlen a) (bitlen b) := rfl
    rw [hbl] at hcore
    refine hcore.mono (fun c' ⟨q1, q2, q3, q4⟩ => ?_) le_rfl (by omega)
    rw [vsg_self, vsg_flip] at q1
    exact h.ofCore (hfr.trans q3) (by rw [q1]; simp) q2
  have hh := Sp.seqB (T₁ := 11 * bitlen a + 11 * bitlen b + 60)
    (T₂ := 100 * (max (bitlen a) (bitlen b) + 2) + 1) (e₁ := 0) (d := 0)
    (e := 4 * max (bitlen a) (bitlen b) + 6) (E := 4 * max (bitlen a) (bitlen b) + 6) hp
    (by omega) (fun c' h => by have := h.2.2; omega) h2 (by omega) (by omega)
  exact hh.mono (fun c' h => h) (by omega) (by omega)

end Compile

end IntegerFactorization.Model
