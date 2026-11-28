import IntegerFactorization.Model.Compile.ArithMul2

/-!
# Multiplication: preparation and the whole subroutine
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- The tentative sign of a product. -/
def mulSign (A : KTM) (a b : ℤ) : Sym A :=
  if xor (decide (a < 0)) (decide (b < 0)) then .neg else .pos

/-- Unpack `b` and `a`, push the tentative sign, and start the loop flag. -/
def mulPrep : Code A :=
  .seq (unpackCode (.W 1) 2)
    (.seq (unpackCode (.W 2) 1)
      (.seq (.push .E fun r => if xor (r.flag 1) (r.flag 2) then .neg else .pos)
        (.op fun r => r.setFlag 5 true)))

theorem mulPrep_sp (a b : ℤ) (restE : List (Sym A)) (c : MCfg A)
    (hE : c.stk .E = encInt A b ++ (encInt A a ++ restE)) (h0 : c.stk (.W 0) = [])
    (h1 : c.stk (.W 1) = []) (h2 : c.stk (.W 2) = []) :
    Sp A mulPrep c (fun c' => c'.stk .E = mulSign A a b :: restE ∧
      c'.stk (.W 1) = bitsL A b.natAbs ∧ c'.stk (.W 2) = bitsL A a.natAbs ∧
      c'.stk (.W 0) = [] ∧ (∀ k, k ≠ .E → k ≠ .W 0 → k ≠ .W 1 → k ≠ .W 2 → c'.stk k = c.stk k) ∧
      c'.reg.flag 5 = true ∧ c'.size + 1 = c.size)
      (11 * bitlen b + 11 * bitlen a + 60) c.size := by
  unfold mulPrep
  refine Sp.seq (T₁ := 11 * bitlen b + 25) (T₂ := 11 * bitlen a + 34) (S₂ := c.size)
    (unpack_sp (.W 1) 2 (by simp) (by simp) (by decide) b _ c hE h0)
    (fun c₁ ⟨p1, p2, p3, p4, p5, p6, p7⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  refine Sp.seq (T₁ := 11 * bitlen a + 25) (T₂ := 6) (S₂ := c.size)
    (unpack_sp (.W 2) 1 (by simp) (by simp) (by decide) a restE c₁ p1 p2)
    (fun c₂ ⟨r1, r2, r3, r4, r5, r6, r7⟩ => ?_) |>.mono (fun c' h => h) (by omega)
    (by simp only [max_le_iff]; omega)
  have hf2 : c₂.reg.flag 2 = decide (b < 0) := by
    rw [r6.1 2 (by decide)]; exact p5
  have hc1 := size_push c₂ c₂.reg .E
    (if xor (c₂.reg.flag 1) (c₂.reg.flag 2) then Sym.neg else Sym.pos)
  refine Sp.seq (T₁ := 1) (T₂ := 1) (S₂ := c.size) (Sp.push .E _ c₂) (fun c₃ hc₃ => ?_)
    |>.mono (fun c' h => h) (by omega) (by omega)
  subst hc₃
  refine (Sp.op _ _).mono (fun c' hc' => ?_) le_rfl (by omega)
  subst hc'
  have hf1 : c₂.reg.flag 1 = decide (a < 0) := r5
  have hW1 : c₂.stk (.W 1) = bitsL A b.natAbs := by
    rw [r4 _ (by simp) (by simp) (by simp), p3, h1]; simp
  have hW2 : c₂.stk (.W 2) = bitsL A a.natAbs := by
    rw [r3, p4 _ (by simp) (by simp) (by simp), h2]; simp
  refine ⟨?_, ?_, ?_, ?_, fun k k0 k1 k2 k3 => ?_, ?_, ?_⟩
  · dsimp only
    rw [Function.update_self, r1, hf1, hf2]
    simp [mulSign]
  · dsimp only
    rw [Function.update_of_ne (by simp), hW1]
  · dsimp only
    rw [Function.update_of_ne (by simp), hW2]
  · dsimp only
    rw [Function.update_of_ne (by simp), r2]
  · dsimp only
    rw [Function.update_of_ne k0, r4 k k0 k1 k3, p4 k k0 k1 k2]
  · show (c₂.reg.setFlag 5 true).flag 5 = true
    rw [Reg.setFlag_flag_same]
  · change Cfg.size (⟨c₂.reg, Function.update c₂.stk .E
      ((if xor (c₂.reg.flag 1) (c₂.reg.flag 2) then Sym.neg else Sym.pos) :: c₂.stk .E)⟩ :
        MCfg A) + 1 = _
    omega

/-- After the loop: strip, fix the sign, move onto `E`, and clear `a`. -/
def mulTail : Code A := .seq stripPrep (.seq signMove (dropAll (.W 2)))

theorem mulTail_sp (a n vf hf : ℕ) (hv : vf < 2 ^ n) (sg : Sym A) (restE : List (Sym A))
    (c : MCfg A) (hE : c.stk .E = sg :: restE) (h0 : c.stk (.W 0) = bitsL A hf)
    (h2 : c.stk (.W 2) = bitsL A a) (hin : c.stk .inp = (digsL A n vf).reverse) :
    Sp A mulTail c (fun c' => c'.stk .E = bitsL A (vf + 2 ^ n * hf) ++
        (if vf + 2 ^ n * hf = 0 then Sym.pos else sg) :: restE ∧
      c'.stk (.W 0) = [] ∧ c'.stk (.W 2) = [] ∧ c'.stk .inp = [] ∧
      (∀ k, k ≠ .E → k ≠ .W 0 → k ≠ .W 2 → k ≠ .inp → c'.stk k = c.stk k) ∧ c'.size ≤ c.size)
      (10 * hf.size + 5 * n + 30 + (5 * (vf + 2 ^ n * hf).size + 14) + (4 * a.size + 8) + 2)
      (c.size + 1) := by
  unfold mulTail
  refine Sp.seq (T₁ := 10 * hf.size + 5 * n + 30)
    (T₂ := (5 * (vf + 2 ^ n * hf).size + 14) + (4 * a.size + 8) + 1) (S₂ := c.size + 1)
    (stripPrep_sp n vf hf hv c h0 hin) (fun c₆ ⟨q1, q2, q3, q4, q5⟩ => ?_)
    |>.mono (fun c' h => h) (by omega) (by omega)
  have hE6 : c₆.stk .E = sg :: restE := by rw [q4 _ (by simp) (by simp), hE]
  have hW26 : c₆.stk (.W 2) = bitsL A a := by rw [q4 _ (by simp) (by simp), h2]
  refine Sp.seq (T₁ := 5 * (vf + 2 ^ n * hf).size + 14) (T₂ := 4 * a.size + 8) (S₂ := c.size + 1)
    (signMove_sp (vf + 2 ^ n * hf) c₆ sg restE hE6 q1 q3) (fun c₇ ⟨r1, r2, r3, r4⟩ => ?_)
    |>.mono (fun c' h => h) (by omega) (by simp only [max_le_iff]; omega)
  have hW27 : c₇.stk (.W 2) = bitsL A a := by rw [r3 _ (by simp) (by simp), hW26]
  have hl := length_bitsL (A := A) a
  refine (dropAll_sp (.W 2) _ c₇ hW27).mono (fun c' ⟨u1, u2⟩ => ?_) (by omega) (by omega)
  refine ⟨?_, ?_, ?_, ?_, fun k k0 k1 k2 k3 => ?_, by omega⟩
  · rw [u1, Function.update_of_ne (by simp), r1]
  · rw [u1, Function.update_of_ne (by simp), r3 _ (by simp) (by simp), q2]
  · rw [u1, Function.update_self]
  · rw [u1, Function.update_of_ne (by simp), r2]
  · rw [u1, Function.update_of_ne k2, r3 k k0 k3, q4 k k1 k3]

theorem size_mul_le (a Y : ℕ) : (a * Y).size ≤ a.size + Y.size := by
  apply Nat.size_le.2
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self Y)

/-- The loop over the bits of `b`, then the result onto `E`. -/
def mulBody : Code A := .seq mulLoop mulTail

theorem mulBody_sp (a Y : ℕ) (sg : Sym A) (restE : List (Sym A)) (c : MCfg A)
    (hE : c.stk .E = sg :: restE) (h1 : c.stk (.W 1) = bitsL A Y)
    (h2 : c.stk (.W 2) = bitsL A a) (h0 : c.stk (.W 0) = []) (h3 : c.stk (.W 3) = [])
    (hout : c.stk .out = []) (hin : c.stk .inp = []) (hf : c.reg.flag 5 = true) :
    Sp A mulBody c (fun c' => c'.stk .E = bitsL A (a * Y) ++
        (if a * Y = 0 then Sym.pos else sg) :: restE ∧
      c'.stk (.W 0) = [] ∧ c'.stk (.W 1) = [] ∧ c'.stk (.W 2) = [] ∧ c'.stk (.W 3) = [] ∧
      c'.stk .out = [] ∧ c'.stk .inp = [] ∧
      (∀ k, k ≠ .E → k ≠ .W 0 → k ≠ .W 1 → k ≠ .W 2 → k ≠ .W 3 → k ≠ .out → k ≠ .inp →
        c'.stk k = c.stk k) ∧ c'.size ≤ c.size + a.size)
      (Y.size * (22 * a.size + 81) + 40 * a.size + 15 * Y.size + 120)
      (c.size + 3 * a.size + 14) := by
  unfold mulBody
  have hl := mulLoop_sp (A := A) a (22 * a.size + 81) le_rfl Y 0 0 0 [] c h1 h2
    (by rw [h0]; simp [bitsL_zero]) h3 hout (by rw [hin]; simp [digsL, digs]) hf (by simp)
    (by simp)
  have hla := length_bitsL (A := A) a
  refine Sp.seqA (T₁ := Y.size * (22 * a.size + 81) + 8) (T₂ := 40 * a.size + 15 * Y.size + 100)
    (e := 1) (d := a.size)
    (hl.mono (S' := c.size + 3 * a.size + 14) (fun c' h => h) le_rfl
      (by simp only [Nat.size_zero, Nat.sub_zero]; omega))
    (fun c' ⟨vf, hf', w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ => ?_)
    (fun c₅ ⟨vf, hf', w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ => ?_)
    |>.mono (fun c' h => h) (by omega) (by simp only [max_le_iff]; omega)
  · have := size_le_of_lt hf' a w9
    simp only [Nat.size_zero] at w11
    omega
  · simp only [zero_add] at w6 w8 w10
    have hhf := size_le_of_lt hf' a w9
    have hP : vf + 2 ^ Y.size * hf' = a * Y := by simpa using w10
    have := mulTail_sp a Y.size vf hf' w8 sg restE c₅ (by rw [w7 _ (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp), hE]) w3 w2 (by simpa using w6)
    rw [hP] at this
    have hs := size_mul_le a Y
    refine this.mono (fun c' ⟨u1, u2, u3, u4, u5, u6⟩ => ?_) (by omega) le_rfl
    refine ⟨u1, u2, ?_, u3, ?_, ?_, u4, fun k k0 k1 k2 k3 k4 k5 k6 => ?_, ?_⟩
    · rw [u5 _ (by simp) (by simp) (by simp) (by simp), w1]
    · rw [u5 _ (by simp) (by simp) (by simp) (by simp), w4]
    · rw [u5 _ (by simp) (by simp) (by simp) (by simp), w5]
    · rw [u5 k k0 k1 k3 k6, w7 k k1 k2 k3 k4 k5 k6]
    · simp only [Nat.size_zero] at w11
      omega

theorem sign_mul (a b : ℤ) :
    signSym (A := A) (a * b) = if a.natAbs * b.natAbs = 0 then .pos else mulSign A a b := by
  rcases lt_trichotomy a 0 with ha | ha | ha <;> rcases lt_trichotomy b 0 with hb | hb | hb
  · have := mul_pos_of_neg_of_neg ha hb
    simp [signSym, mulSign, ha, hb, this.not_gt, Int.natAbs_eq_zero, ha.ne, hb.ne]
  · subst hb; simp [signSym]
  · have := mul_neg_of_neg_of_pos ha hb
    simp [signSym, mulSign, ha, hb.not_gt, this, Int.natAbs_eq_zero, ha.ne, hb.ne']
  · subst ha; simp [signSym]
  · subst ha; simp [signSym]
  · subst ha; simp [signSym]
  · have := mul_neg_of_pos_of_neg ha hb
    simp [signSym, mulSign, ha.not_gt, hb, this, Int.natAbs_eq_zero, ha.ne', hb.ne]
  · subst hb; simp [signSym]
  · have := mul_pos ha hb
    simp [signSym, mulSign, ha.not_gt, hb.not_gt, this.not_gt, Int.natAbs_eq_zero, ha.ne',
      hb.ne']

/-- **Multiplication.** -/
theorem exists_mulCode : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (a b : ℤ) (c : MCfg A),
      RepE A ctx fr (b :: a :: es) c →
      Sp A code c (RepE A ctx fr (BinOp.eval .mul a b :: es))
        (C * BinOp.cost .mul (bitlen a) (bitlen b))
        (c.size + C * (bitlen a + bitlen b + 1)) := by
  refine ⟨.seq mulPrep mulBody, 200, fun ctx fr es a b c hc => ?_⟩
  obtain ⟨hR, hL, hE, hW, hAk, hout, hinp⟩ := hc
  have hrest : c.stk .E = encInt A b ++ (encInt A a ++ (es.map (encInt A)).flatten) := by
    rw [hE]; simp
  have hla : bitlen a = a.natAbs.size := rfl
  have hlb : bitlen b = b.natAbs.size := rfl
  have hp := mulPrep_sp a b (es.map (encInt A)).flatten c hrest (hW 0) (hW 1) (hW 2)
  have hx : (a.natAbs * b.natAbs).size ≤ a.natAbs.size + b.natAbs.size := size_mul_le _ _
  refine Sp.seq (Q₂ := RepE A ctx fr (BinOp.eval .mul a b :: es))
    (T₁ := 11 * bitlen b + 11 * bitlen a + 60)
    (T₂ := b.natAbs.size * (22 * a.natAbs.size + 81) + 40 * a.natAbs.size + 15 * b.natAbs.size
      + 120) (S₂ := c.size + 3 * a.natAbs.size + 14) hp
    (fun c₁ ⟨p1, p2, p3, p4, p5, p6, p7⟩ => ?_) |>.mono (fun c' h => h) ?_ ?_
  · have h3 : c₁.stk (.W 3) = [] := by
      rw [p5 _ (by simp) (by simp) (by simp) (by simp)]; exact hW 3
    have hout' : c₁.stk .out = [] := by
      rw [p5 _ (by simp) (by simp) (by simp) (by simp)]; exact hout
    have hin' : c₁.stk .inp = [] := by
      rw [p5 _ (by simp) (by simp) (by simp) (by simp)]; exact hinp
    refine (mulBody_sp a.natAbs b.natAbs (mulSign A a b) _ c₁ p1 p2 p3 p4 h3 hout' hin' p6).mono
      (fun c' ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩ => ?_) le_rfl (by omega)
    have hk : ∀ k, k ≠ .E → k ≠ .W 0 → k ≠ .W 1 → k ≠ .W 2 → k ≠ .W 3 → k ≠ .out →
        k ≠ .inp → c'.stk k = c.stk k := fun k k0 k1 k2 k3 k4 k5 k6 => by
      rw [u8 k k0 k1 k2 k3 k4 k5 k6, p5 k k0 k1 k2 k3]
    refine ⟨?_, ?_, ?_, fun i => ?_, fun i => ?_, u6, u7⟩
    · rw [hk _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hR]
    · rw [hk _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp), hL]
    · rw [u1]
      have : ((BinOp.eval .mul a b :: es).map (encInt A)).flatten =
          encInt A (a * b) ++ (es.map (encInt A)).flatten := by
        simp [BinOp.eval]
      rw [this, encInt_eq, sign_mul, Int.natAbs_mul]
      simp [bitsL]
    · fin_cases i
      · exact u2
      · exact u3
      · exact u4
      · exact u5
    · rw [hk _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp),
        hk _ (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)]
      exact hAk i
  · simp only [BinOp.cost, mulCost, hla, hlb]
    have e1 : (a.natAbs.size + 1) * (b.natAbs.size + 1) =
        a.natAbs.size * b.natAbs.size + a.natAbs.size + b.natAbs.size + 1 := by ring
    have e2 : b.natAbs.size * (22 * a.natAbs.size + 81) =
        22 * (a.natAbs.size * b.natAbs.size) + 81 * b.natAbs.size := by ring
    omega
  · simp only [hla, hlb]
    simp only [max_le_iff]
    omega

end Compile

end IntegerFactorization.Model
