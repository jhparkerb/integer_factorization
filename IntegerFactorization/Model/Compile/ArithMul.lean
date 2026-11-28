import IntegerFactorization.Model.Compile.ArithAsm

/-!
# Multiplication

Shift-and-add on the high accumulator: the bits of `b` are consumed least significant first,
each round adds `a` (when the bit is set) to the accumulator `h`, emits the low bit of the sum
onto the result stack and shifts. `a` is kept by echoing it through the zip loop.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-! ### The echoing adder -/

/-- The addition step that also leaves the popped `x` cell in `buf 1`. -/
def addEStep (r : Reg A) : Reg A := (addStep r).setBuf 1 (r.buf 0)

/-- Addition with echo: the sum goes to `Z`, the cells of `X` to `T`. -/
def addESpec : ZSpec A where
  step := addEStep
  oz := fun r => r.buf 0
  ot := fun r => r.buf 1

/-- Registers with the same flags, state and scanned symbols. -/
def Req (r r' : Reg A) : Prop := r.flag = r'.flag ∧ r.q = r'.q ∧ r.rd = r'.rd

theorem addE_reg (r r' : Reg A) (h : Req r r') (xo yo : Option (Sym A)) :
    Req (zipReg addSpec r xo yo) (zipReg addESpec r' xo yo) ∧
    (zipReg addSpec r xo yo).buf 0 = (zipReg addESpec r' xo yo).buf 0 ∧
    (zipReg addESpec r' xo yo).buf 1 = xo := by
  obtain ⟨hf, hq, hrd⟩ := h
  simp only [zipReg, addSpec, addESpec, addEStep, addStep, Reg.setBuf, Reg.setFlag, Req]
  rw [← hf, ← hq, ← hrd]
  simp

theorem zipSem_addE (n : ℕ) : ∀ (xs ys : List (Sym A)) (r r' : Reg A), Req r r' →
    ∀ res, zipSem addSpec n xs ys r = some res →
    ∃ res', zipSem addESpec n xs ys r' = some res' ∧ res'.xs = res.xs ∧ res'.ys = res.ys ∧
      res'.zs = res.zs ∧ res'.ts = xs.take res.iters ∧ res'.iters = res.iters ∧
      Req res.r res'.r := by
  induction n with
  | zero => intro xs ys r r' _ res h; simp [zipSem] at h
  | succ n ih =>
    intro xs ys r r' hr res h
    obtain ⟨h1, h2, h3⟩ := addE_reg r r' hr xs.head? ys.head?
    have hfl : (zipReg addSpec r xs.head? ys.head?).flag 0 =
        (zipReg addESpec r' xs.head? ys.head?).flag 0 := by rw [h1.1]
    unfold zipSem at h ⊢
    by_cases hc : (zipReg addSpec r xs.head? ys.head?).flag 0 = true
    · have hc' := hfl ▸ hc
      simp only [hc, hc', ↓reduceIte] at h ⊢
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨s', hs', e1, e2, e3, e4, e5, e6⟩ := ih _ _ _ _ h1 s hs
      refine ⟨⟨s'.xs, s'.ys, (addESpec.oz (zipReg addESpec r' xs.head? ys.head?)).toList ++ s'.zs,
        (addESpec.ot (zipReg addESpec r' xs.head? ys.head?)).toList ++ s'.ts, s'.r,
        s'.iters + 1⟩, by rw [hs']; rfl, e1, e2, ?_, ?_, ?_, e6⟩
      · change ((zipReg addESpec r' xs.head? ys.head?).buf 0).toList ++ s'.zs =
          ((zipReg addSpec r xs.head? ys.head?).buf 0).toList ++ s.zs
        rw [e3, ← h2]
      · change ((zipReg addESpec r' xs.head? ys.head?).buf 1).toList ++ s'.ts = _
        rw [h3, e4]
        show xs.head?.toList ++ xs.tail.take s.iters = xs.take (s.iters + 1)
        cases xs <;> simp
      · show s'.iters + 1 = s.iters + 1
        rw [e5]
    · have hc2 : (zipReg addSpec r xs.head? ys.head?).flag 0 = false := by simpa using hc
      have hc' : (zipReg addESpec r' xs.head? ys.head?).flag 0 = false := hfl ▸ hc2
      simp only [hc2, hc', Bool.false_eq_true, ↓reduceIte] at h ⊢
      cases h
      refine ⟨_, rfl, rfl, rfl, ?_, ?_, rfl, h1⟩
      · change ((zipReg addESpec r' xs.head? ys.head?).buf 0).toList =
          ((zipReg addSpec r xs.head? ys.head?).buf 0).toList
        rw [← h2]
      · change ((zipReg addESpec r' xs.head? ys.head?).buf 1).toList = xs.take 1
        rw [h3]
        cases xs <;> simp

/-! ### Helpers -/

theorem zipSem_drop (st : ZSpec A) (n : ℕ) : ∀ (xs ys : List (Sym A)) (r : Reg A) (res : ZRes A),
    zipSem st n xs ys r = some res → res.xs = xs.drop res.iters ∧ res.ys = ys.drop res.iters := by
  induction n with
  | zero => intro xs ys r res h; simp [zipSem] at h
  | succ n ih =>
    intro xs ys r res h
    unfold zipSem at h
    by_cases hc : (zipReg st r xs.head? ys.head?).flag 0 = true
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨e1, e2⟩ := ih _ _ _ s hs
      refine ⟨?_, ?_⟩
      · show s.xs = xs.drop (s.iters + 1)
        rw [e1]; cases xs <;> simp
      · show s.ys = ys.drop (s.iters + 1)
        rw [e2]; cases ys <;> simp
    · have hc' : (zipReg st r xs.head? ys.head?).flag 0 = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte] at h
      cases h
      exact ⟨by simp, by simp⟩

theorem size_frame (S : Finset (Stk A)) (c c' : MCfg A) (h : ∀ k, k ∉ S → c'.stk k = c.stk k) :
    c'.size + ∑ k ∈ S, (c.stk k).length = c.size + ∑ k ∈ S, (c'.stk k).length := by
  unfold SM.Cfg.size
  have h1 := Finset.sum_add_sum_compl S (fun k => (c.stk k).length)
  have h2 := Finset.sum_add_sum_compl S (fun k => (c'.stk k).length)
  have h3 : ∑ k ∈ Sᶜ, (c'.stk k).length = ∑ k ∈ Sᶜ, (c.stk k).length :=
    Finset.sum_congr rfl fun k hk => by rw [h k (Finset.mem_compl.1 hk)]
  omega

theorem size_frame6 (c c' : MCfg A)
    (h : ∀ k, k ≠ .W 0 → k ≠ .W 1 → k ≠ .W 2 → k ≠ .W 3 → k ≠ .out → k ≠ .inp →
      c'.stk k = c.stk k) :
    c'.size + ((c.stk (.W 0)).length + (c.stk (.W 1)).length + (c.stk (.W 2)).length +
      (c.stk (.W 3)).length + (c.stk .out).length + (c.stk .inp).length) =
    c.size + ((c'.stk (.W 0)).length + (c'.stk (.W 1)).length + (c'.stk (.W 2)).length +
      (c'.stk (.W 3)).length + (c'.stk .out).length + (c'.stk .inp).length) := by
  have := size_frame ({.W 0, .W 1, .W 2, .W 3, .out, .inp} : Finset (Stk A)) c c' (by
    intro k hk
    apply h <;> intro e <;> subst e <;> simp at hk)
  simpa [Finset.sum_insert, add_assoc] using this

theorem moveAll_pt {fl bf : _} (hf : ¬ fl 0) (hb : ¬ bf 0) (src dst : Stk A) (hne : src ≠ dst)
    (ys : List (Sym A)) (c : MCfg A) (hc : c.stk src = ys) :
    Sp A (moveAll src dst) c (fun c' => c'.stk src = [] ∧ c'.stk dst = ys.reverse ++ c.stk dst ∧
      (∀ k, k ≠ src → k ≠ dst → c'.stk k = c.stk k) ∧ c'.size = c.size ∧
      RSame fl bf c.reg c'.reg) (5 * ys.length + 8) c.size := by
  refine ((moveAll_sp src dst hne ys c hc).pres (pres_moveAll hf hb src dst)).mono
    (fun c' ⟨⟨q1, q2⟩, q3⟩ => ?_) le_rfl le_rfl
  obtain ⟨t1, t2, t3⟩ := pt_of_upd2 hne q1
  exact ⟨t1, t2, t3, q2, q3⟩

/-! ### One addition round -/

theorem size_add_le (X h : ℕ) : (X + h).size ≤ max X.size h.size + 1 := by
  have h1 : X + h < 2 ^ (max X.size h.size + 1) := by
    have a1 : X < 2 ^ max X.size h.size :=
      lt_of_lt_of_le (Nat.lt_size_self X) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
    have a2 : h < 2 ^ max X.size h.size :=
      lt_of_lt_of_le (Nat.lt_size_self h) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
    rw [pow_succ]; omega
  exact Nat.size_le.2 h1

theorem length_bitsL (n : ℕ) : (bitsL A n).length = n.size := by
  simp [bitsL, ← Nat.size_eq_bits_len]

/-- The zip half of an addition round. -/
theorem addZip_sp (X h : ℕ) (c : MCfg A) (h2 : c.stk (.W 2) = bitsL A X)
    (h0 : c.stk (.W 0) = bitsL A h) (h3 : c.stk (.W 3) = []) (hout : c.stk .out = []) :
    Sp A (.seq (.op fun r => r.setFlag 3 false) (zipRunCode (.W 2) (.W 0) (.W 3) .out addESpec))
      c (fun c₂ => c₂.stk (.W 2) = [] ∧ c₂.stk (.W 0) = [] ∧
        c₂.stk (.W 3) = (bitsL A (X + h)).reverse ∧ c₂.stk .out = (bitsL A X).reverse ∧
        (∀ k, k ≠ .W 2 → k ≠ .W 0 → k ≠ .W 3 → k ≠ .out → c₂.stk k = c.stk k) ∧
        RSame (fun i => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c.reg c₂.reg ∧
        c₂.size + h.size = c.size + (X + h).size)
      (12 * max X.size h.size + 30) (c.size + 2 * max X.size h.size + 4) := by
  have hlX := length_bitsL (A := A) X
  have hlh := length_bitsL (A := A) h
  have hlS := length_bitsL (A := A) (X + h)
  refine Sp.seq (T₁ := 1) (T₂ := 12 * max X.size h.size + 28)
    (S₂ := c.size + 2 * max X.size h.size + 4) (Sp.op _ c) (fun c₁ hc₁ => ?_)
    |>.mono (fun c' h => h) (by omega) (by simp; omega)
  subst hc₁
  set ρ : Reg A := ((fun r : Reg A => r.setFlag 3 false) c.reg).setFlag 0 true with hρ
  have hρ3 : ρ.flag 3 = false := by
    rw [hρ, setFlag0_flag3]; simp [Reg.setFlag]
  obtain ⟨res, hres, r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
    add_sem_aux (A := A) (X + h + (ρ.flag 3).toNat) X h ρ rfl
  have hdr := zipSem_drop addSpec _ _ _ _ _ (hres _ le_rfl)
  obtain ⟨res', hres', e1, e2, e3, e4, e5, e6⟩ :=
    zipSem_addE res.iters (bitsL A X) (bitsL A h) ρ ρ ⟨rfl, rfl, rfl⟩ res (hres _ le_rfl)
  have hz := zipRun_sp (.W 2) (.W 0) (.W 3) .out (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) addESpec
    (⟨(fun r : Reg A => r.setFlag 3 false) c.reg, c.stk⟩ : MCfg A) res.iters res'
    (by show zipSem addESpec _ (c.stk (.W 2)) (c.stk (.W 0)) ρ = _; rw [h2, h0]; exact hres')
  have htake : (bitsL A X).take res.iters = bitsL A X := by
    apply List.take_of_length_le
    have := hdr.1
    rw [r1] at this
    exact List.drop_eq_nil_iff.1 this.symm
  rw [hρ3] at r4
  simp only [Bool.toNat_false, add_zero] at r4
  have hM : res.iters ≤ max X.size h.size + 2 := r8.1
  have hc1 : (⟨c.reg.setFlag 3 false, c.stk⟩ : MCfg A).size = c.size := rfl
  have hc1' : (⟨(fun r : Reg A => r.setFlag 3 false) c.reg, c.stk⟩ : MCfg A).size = c.size := rfl
  refine (hz.mono (fun c₂ ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_) (by omega) (by omega))
  have hW3 : c₂.stk (.W 3) = (bitsL A (X + h)).reverse := by
    rw [q4, e3, r4]; simp [h3]
  have hout' : c₂.stk .out = (bitsL A X).reverse := by
    rw [q5, e4, htake]; simp [hout]
  have hW2' : c₂.stk (.W 2) = [] := by rw [q2, e1, r1]
  have hW0' : c₂.stk (.W 0) = [] := by rw [q3, e2, r2]
  have hW1 : c₂.stk (.W 1) = c.stk (.W 1) := q6 _ (by simp) (by simp) (by simp) (by simp)
  have hin : c₂.stk .inp = c.stk .inp := q6 _ (by simp) (by simp) (by simp) (by simp)
  have hs2 : c₂.size + h.size = c.size + (X + h).size := by
    have := size_frame6 c c₂ (fun k a _ c d e _ => q6 k c a d e)
    rw [h2, h0, h3, hout, hW3, hout', hW2', hW0', hW1, hin] at this
    simp only [List.length_reverse, hlX, hlh, hlS, List.length_nil] at this
    omega
  refine ⟨hW2', hW0', hW3, hout', q6, ?_, hs2⟩
  rw [q1]
  have hA : RSame (fun i : Fin 8 => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c.reg ρ := by
    refine ⟨fun i hi => ?_, fun _ h => h.elim, rfl, rfl⟩
    simp [hρ, Reg.setFlag, Function.update_of_ne hi.1, Function.update_of_ne hi.2]
  refine hA.trans (r7.trans ⟨fun i _ => ?_, fun _ h => h.elim, ?_, ?_⟩)
  · rw [e6.1]
  · rw [e6.2.1]
  · rw [e6.2.2]

/-- The two moves that finish an addition round. -/
theorem addMoves_sp (X N : ℕ) (c₂ : MCfg A) (hW2 : c₂.stk (.W 2) = [])
    (hW0 : c₂.stk (.W 0) = []) (hW3 : c₂.stk (.W 3) = (bitsL A N).reverse)
    (hout : c₂.stk .out = (bitsL A X).reverse) :
    Sp A (.seq (moveAll (.W 3) (.W 0)) (moveAll .out (.W 2))) c₂
      (fun c' => c'.stk (.W 2) = bitsL A X ∧ c'.stk (.W 0) = bitsL A N ∧ c'.stk (.W 3) = [] ∧
        c'.stk .out = [] ∧
        (∀ k, k ≠ .W 2 → k ≠ .W 0 → k ≠ .W 3 → k ≠ .out → c'.stk k = c₂.stk k) ∧
        RSame (fun i => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c₂.reg c'.reg ∧ c'.size = c₂.size)
      (5 * N.size + 5 * X.size + 17) c₂.size := by
  have hlX := length_bitsL (A := A) X
  have hlN := length_bitsL (A := A) N
  refine Sp.seqA (T₁ := 5 * N.size + 8) (T₂ := 5 * X.size + 8) (e := 0) (d := 0)
    (moveAll_pt (fl := fun i : Fin 8 => i ≠ 0 ∧ i ≠ 3) (bf := fun _ => False) (by simp)
      (by simp) (.W 3) (.W 0) (by simp) _ c₂ hW3 |>.mono (fun c' h => h)
      (by simp [hlN]) le_rfl)
    (fun c' hc' => by have := hc'.2.2.2.1; omega) (fun c₃ ⟨t1, t2, t3, t4, t5⟩ => ?_)
    |>.mono (fun c' h => h) (by omega) (by simp only [max_le_iff]; omega)
  have hy : c₃.stk .out = (bitsL A X).reverse := by
    rw [t3 .out (by simp) (by simp), hout]
  refine (moveAll_pt (fl := fun i : Fin 8 => i ≠ 0 ∧ i ≠ 3) (bf := fun _ => False) (by simp)
    (by simp) .out (.W 2) (by simp) _ c₃ hy).mono (fun c₄ ⟨u1, u2, u3, u4, u5⟩ => ?_)
    (by simp [hlX]) (Nat.le_add_right _ _)
  have hW2c : c₃.stk (.W 2) = [] := by rw [t3 _ (by simp) (by simp), hW2]
  refine ⟨?_, ?_, ?_, u1, ?_, t5.trans u5, by omega⟩
  · rw [u2, hW2c]; simp
  · rw [u3 _ (by simp) (by simp), t2, hW0]; simp
  · rw [u3 _ (by simp) (by simp), t1]
  · intro k ka kb kc kd
    rw [u3 k kd ka, t3 k kc kb]

/-- `W 0 := W 2 + W 0`, keeping `W 2` (echoed through `out`); `W 3`, `out` empty. -/
def addRound : Code A :=
  .seq (.seq (.op fun r => r.setFlag 3 false) (zipRunCode (.W 2) (.W 0) (.W 3) .out addESpec))
    (.seq (moveAll (.W 3) (.W 0)) (moveAll .out (.W 2)))

theorem addRound_sp (X h : ℕ) (c : MCfg A) (h2 : c.stk (.W 2) = bitsL A X)
    (h0 : c.stk (.W 0) = bitsL A h) (h3 : c.stk (.W 3) = []) (hout : c.stk .out = []) :
    Sp A addRound c (fun c' => c'.stk (.W 2) = bitsL A X ∧ c'.stk (.W 0) = bitsL A (X + h) ∧
      c'.stk (.W 3) = [] ∧ c'.stk .out = [] ∧
      (∀ k, k ≠ .W 2 → k ≠ .W 0 → k ≠ .W 3 → k ≠ .out → c'.stk k = c.stk k) ∧
      RSame (fun i => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c.reg c'.reg ∧
      c'.size + h.size = c.size + (X + h).size)
      (22 * max X.size h.size + 70) (c.size + 2 * max X.size h.size + 10) := by
  have hsz := size_add_le X h
  refine Sp.seqA (T₁ := 12 * max X.size h.size + 30) (T₂ := 10 * max X.size h.size + 30)
    (e := 0) (d := max X.size h.size + 1) (addZip_sp X h c h2 h0 h3 hout)
    (fun c₂ hq => by have := hq.2.2.2.2.2.2; omega) (fun c₂ ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_)
    |>.mono (fun c' h => h) (by omega) (by simp only [max_le_iff]; omega)
  refine (addMoves_sp X (X + h) c₂ q1 q2 q3 q4).mono (fun c' ⟨u1, u2, u3, u4, u5, u6, u7⟩ => ?_)
    (by omega) (Nat.le_add_right _ _)
  refine ⟨u1, u2, u3, u4, fun k a b d e => ?_, q6.trans u6, by omega⟩
  rw [u5 k a b d e, q5 k a b d e]

/-! ### Emitting a bit, the round -/

/-- Move the low bit of `W 0` (a zero if `W 0` is empty) onto `inp` (the result stack). -/
def popPush : Code A :=
  .seq (.pop (.W 0) fun r y => r.setBuf 0 y) (.push .inp fun r => (r.buf 0).getD .b0)

theorem popPush_sp (t : ℕ) (c : MCfg A) (h0 : c.stk (.W 0) = bitsL A t) :
    Sp A popPush c (fun c' => c'.stk (.W 0) = bitsL A (t / 2) ∧
      c'.stk .inp = bitSym A (decide (t % 2 = 1)) :: c.stk .inp ∧
      (∀ k, k ≠ .W 0 → k ≠ .inp → c'.stk k = c.stk k) ∧
      RSame (fun _ => True) (fun j => j ≠ 0) c.reg c'.reg ∧
      c'.size + (bitsL A t).length = c.size + (bitsL A (t / 2)).length + 1) 3 (c.size + 1) := by
  unfold popPush
  have hb : (bitsL A t).head?.getD .b0 = bitSym A (decide (t % 2 = 1)) := by
    by_cases ht : t = 0
    · subst ht; simp [bitsL_zero, bitSym]
    · rw [bitsL_cons t ht]; rfl
  refine Sp.seq (T₁ := 1) (T₂ := 1) (S₂ := c.size + 1) (popTo_sp (.W 0) 0 c)
    (fun c₁ ⟨q1, q2, q3⟩ => ?_)
    |>.mono (fun c' h => h) (by omega) (by simp)
  have hbuf : c₁.reg.buf 0 = (bitsL A t).head? := by rw [q1, h0]; simp [Reg.setBuf]
  have hs1 := size_frame {Stk.W 0} c c₁ (fun k hk => by
    rw [q2, Function.update_of_ne (by simpa using hk)])
  have hW1 : c₁.stk (.W 0) = bitsL A (t / 2) := by
    rw [q2, Function.update_self, h0, tail_bitsL]
  simp only [Finset.sum_singleton] at hs1
  rw [h0, hW1] at hs1
  refine (Sp.push' .inp (fun r => (r.buf 0).getD .b0) c₁ (c.size + 1) (by omega)).mono
    (fun c' hc' => ?_) le_rfl le_rfl
  subst hc'
  have hsz := size_push c₁ c₁.reg .inp ((c₁.reg.buf 0).getD .b0)
  refine ⟨?_, ?_, fun k a b => ?_, ?_, by omega⟩
  · change (Function.update c₁.stk .inp ((c₁.reg.buf 0).getD .b0 :: c₁.stk .inp)) (.W 0) = _
    rw [Function.update_of_ne (show Stk.W 0 ≠ Stk.inp by simp), q2, Function.update_self, h0]
    simp [tail_bitsL]
  · change (Function.update c₁.stk .inp ((c₁.reg.buf 0).getD .b0 :: c₁.stk .inp)) .inp = _
    rw [Function.update_self, hbuf, hb, q2, Function.update_of_ne (show Stk.inp ≠ Stk.W 0 by simp)]
  · change (Function.update c₁.stk .inp ((c₁.reg.buf 0).getD .b0 :: c₁.stk .inp)) k = _
    rw [Function.update_of_ne b, q2, Function.update_of_ne a]
  · refine ⟨fun _ _ => ?_, fun j hj => ?_, ?_, ?_⟩
    · rw [q1]; rfl
    · rw [q1]
      have : j ≠ 0 := hj
      simp [Reg.setBuf, Function.update_of_ne this]
    · show c₁.reg.q = c.reg.q
      rw [q1]; rfl
    · show c₁.reg.rd = c.reg.rd
      rw [q1]; rfl

/-- Add `a` to the accumulator when the bit in `buf 0` is set. -/
def condAdd : Code A := .ite (fun r => isOne (r.buf 0)) addRound (.op id)

theorem condAdd_sp (a h : ℕ) (bβ : Bool) (c : MCfg A) (hb : c.reg.buf 0 = some (bitSym A bβ))
    (h2 : c.stk (.W 2) = bitsL A a) (h0 : c.stk (.W 0) = bitsL A h) (h3 : c.stk (.W 3) = [])
    (hout : c.stk .out = []) :
    Sp A condAdd c (fun c' => c'.stk (.W 2) = bitsL A a ∧
      c'.stk (.W 0) = bitsL A (h + bβ.toNat * a) ∧ c'.stk (.W 3) = [] ∧ c'.stk .out = [] ∧
      (∀ k, k ≠ .W 2 → k ≠ .W 0 → k ≠ .W 3 → k ≠ .out → c'.stk k = c.stk k) ∧
      RSame (fun i => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c.reg c'.reg ∧
      c'.size + h.size = c.size + (h + bβ.toNat * a).size)
      (22 * max a.size h.size + 71) (c.size + 2 * max a.size h.size + 10) := by
  unfold condAdd
  have hi : isOne (c.reg.buf 0) = bβ := by rw [hb]; cases bβ <;> simp [isOne, bitSym]
  refine (Sp.ite (T := 22 * max a.size h.size + 70) (S := c.size + 2 * max a.size h.size + 10)
    ?_ ?_).mono (fun c' h => h) le_rfl le_rfl
  · intro hc
    have hbt : bβ = true := by rw [← hi]; exact hc
    subst hbt
    refine (addRound_sp a h c h2 h0 h3 hout).mono (fun c' ⟨u1, u2, u3, u4, u5, u6, u7⟩ => ?_)
      le_rfl le_rfl
    refine ⟨u1, ?_, u3, u4, u5, u6, ?_⟩
    · rw [u2]; simp [bitsL, add_comm]
    · simpa [add_comm] using u7
  · intro hc
    have hbt : bβ = false := by rw [← hi]; exact hc
    subst hbt
    refine (Sp.op id c).mono (fun c' hc' => ?_) (by omega) (by omega)
    subst hc'
    exact ⟨h2, by simpa using h0, h3, hout, fun _ _ _ _ _ => rfl, RSame.refl _ _ _, by simp⟩

theorem toNat_decide_mod (n : ℕ) : (decide (n % 2 = 1)).toNat = n % 2 := by
  by_cases h : n % 2 = 1 <;> simp [h] <;> omega

theorem roundTail_sp (a h : ℕ) (bβ : Bool) (c : MCfg A)
    (hb : c.reg.buf 0 = some (bitSym A bβ)) (h2 : c.stk (.W 2) = bitsL A a)
    (h0 : c.stk (.W 0) = bitsL A h) (h3 : c.stk (.W 3) = []) (hout : c.stk .out = []) :
    Sp A (.seq condAdd popPush) c (fun c' => c'.stk (.W 2) = bitsL A a ∧
      c'.stk (.W 0) = bitsL A ((h + bβ.toNat * a) / 2) ∧ c'.stk (.W 3) = [] ∧
      c'.stk .out = [] ∧
      c'.stk .inp = bitSym A (decide ((h + bβ.toNat * a) % 2 = 1)) :: c.stk .inp ∧
      (∀ k, k ≠ .W 0 → k ≠ .W 2 → k ≠ .W 3 → k ≠ .out → k ≠ .inp → c'.stk k = c.stk k) ∧
      c'.reg.flag 5 = c.reg.flag 5 ∧
      c'.size + h.size = c.size + ((h + bβ.toNat * a) / 2).size + 1)
      (22 * max a.size h.size + 75) (c.size + 2 * max a.size h.size + 10) := by
  have hsz := size_add_le (h) (bβ.toNat * a)
  have hba : (bβ.toNat * a).size ≤ a.size := by
    cases bβ <;> simp [Bool.toNat]
  have hmax : (h + bβ.toNat * a).size ≤ max a.size h.size + 1 := by
    have := size_add_le h (bβ.toNat * a)
    have h5 : max h.size (bβ.toNat * a).size ≤ max a.size h.size := by
      apply max_le (le_max_right _ _) (le_trans hba (le_max_left _ _))
    omega
  refine Sp.seqA (T₁ := 22 * max a.size h.size + 71) (T₂ := 3) (e := 1)
    (d := max a.size h.size + 1) (condAdd_sp a h bβ c hb h2 h0 h3 hout)
    (fun c₃ hq => by have := hq.2.2.2.2.2.2; omega)
    (fun c₃ ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_) |>.mono (fun c' h => h) (by omega)
    (by simp only [max_le_iff]; omega)
  refine (popPush_sp _ c₃ q2).mono (fun c' ⟨u1, u2, u3, u4, u5⟩ => ?_) le_rfl le_rfl
  have hl1 := length_bitsL (A := A) (h + bβ.toNat * a)
  have hl2 := length_bitsL (A := A) ((h + bβ.toNat * a) / 2)
  refine ⟨?_, u1, ?_, ?_, ?_, fun k k0 k2 k3 k4 k5 => ?_, ?_, by omega⟩
  · rw [u3 _ (by simp) (by simp), q1]
  · rw [u3 _ (by simp) (by simp), q3]
  · rw [u3 _ (by simp) (by simp), q4]
  · rw [u2, q5 _ (by simp) (by simp) (by simp) (by simp)]
  · rw [u3 k k0 k5, q5 k k2 k0 k3 k4]
  · rw [u4.1 5 trivial, q6.1 5 (by simp)]

/-- One round: consume one bit of `b` (flag 5 says whether there was one). -/
def roundBody : Code A :=
  .seq (.pop (.W 1) fun r y => r.setBuf 0 y)
    (.seq (.op fun r => r.setFlag 5 (r.buf 0).isSome)
      (.ite (fun r => r.flag 5) (.seq condAdd popPush) (.op id)))

theorem round_succ_sp (a h Yr : ℕ) (hY : Yr ≠ 0) (c : MCfg A) (h1 : c.stk (.W 1) = bitsL A Yr)
    (h2 : c.stk (.W 2) = bitsL A a) (h0 : c.stk (.W 0) = bitsL A h) (h3 : c.stk (.W 3) = [])
    (hout : c.stk .out = []) :
    Sp A roundBody c (fun c' => c'.stk (.W 1) = bitsL A (Yr / 2) ∧ c'.stk (.W 2) = bitsL A a ∧
      c'.stk (.W 0) = bitsL A ((h + (Yr % 2) * a) / 2) ∧ c'.stk (.W 3) = [] ∧ c'.stk .out = [] ∧
      c'.stk .inp = bitSym A (decide ((h + (Yr % 2) * a) % 2 = 1)) :: c.stk .inp ∧
      (∀ k, k ≠ .W 0 → k ≠ .W 1 → k ≠ .W 2 → k ≠ .W 3 → k ≠ .out → k ≠ .inp →
        c'.stk k = c.stk k) ∧ c'.reg.flag 5 = true ∧
      c'.size + h.size = c.size + ((h + (Yr % 2) * a) / 2).size)
      (22 * max a.size h.size + 80) (c.size + 2 * max a.size h.size + 10) := by
  unfold roundBody
  have hY' : bitsL A Yr = bitSym A (decide (Yr % 2 = 1)) :: bitsL A (Yr / 2) := bitsL_cons Yr hY
  rw [hY'] at h1
  refine Sp.seq (T₁ := 1) (T₂ := 22 * max a.size h.size + 78)
    (S₂ := c.size + 2 * max a.size h.size + 10) (popBuf_sp (.W 1) c _ _ h1)
    (fun c₁ ⟨p1, p2, p3⟩ => ?_) |>.mono (fun c' h => h) (by omega)
    (by simp only [max_le_iff]; omega)
  refine Sp.seq (T₁ := 1) (T₂ := 22 * max a.size h.size + 76)
    (S₂ := c.size + 2 * max a.size h.size + 10) (Sp.op _ c₁) (fun c₂ hc₂ => ?_)
    |>.mono (fun c' h => h) (by omega) (by simp only [max_le_iff]; omega)
  subst hc₂
  have hbuf : c₁.reg.buf 0 = some (bitSym A (decide (Yr % 2 = 1))) := by
    rw [p2]; simp [Reg.setBuf]
  have hf5 : ((⟨(fun r : Reg A => r.setFlag 5 (r.buf 0).isSome) c₁.reg, c₁.stk⟩ :
      MCfg A).reg).flag 5 = true := by
    show (c₁.reg.setFlag 5 (c₁.reg.buf 0).isSome).flag 5 = true
    rw [Reg.setFlag_flag_same, hbuf]; rfl
  have hc2 : (⟨(fun r : Reg A => r.setFlag 5 (r.buf 0).isSome) c₁.reg, c₁.stk⟩ : MCfg A).size =
      c₁.size := rfl
  have hst : ∀ k, k ≠ .W 1 → c₁.stk k = c.stk k := fun k hk => by
    rw [p1, Function.update_of_ne hk]
  have hW1 : c₁.stk (.W 1) = bitsL A (Yr / 2) := by rw [p1, Function.update_self]
  refine (Sp.ite (T := 22 * max a.size h.size + 75) (S := c.size + 2 * max a.size h.size + 10)
    ?_ ?_).mono (fun c' h => h) (by omega) le_rfl
  · intro _
    have := roundTail_sp a h (decide (Yr % 2 = 1))
      (⟨(fun r : Reg A => r.setFlag 5 (r.buf 0).isSome) c₁.reg, c₁.stk⟩ : MCfg A) (by
        show (c₁.reg.setFlag 5 _).buf 0 = _; exact hbuf)
      (by rw [show c₁.stk (.W 2) = c.stk (.W 2) from hst _ (by simp)]; exact h2)
      (by rw [show c₁.stk (.W 0) = c.stk (.W 0) from hst _ (by simp)]; exact h0)
      (by rw [show c₁.stk (.W 3) = c.stk (.W 3) from hst _ (by simp)]; exact h3)
      (by rw [show c₁.stk .out = c.stk .out from hst _ (by simp)]; exact hout)
    rw [toNat_decide_mod] at this
    refine this.mono (fun c' ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩ => ?_) le_rfl (by omega)
    refine ⟨?_, u1, u2, u3, u4, ?_, fun k k0 k1 k2 k3 k4 k5 => ?_, ?_, by omega⟩
    · rw [u6 _ (by simp) (by simp) (by simp) (by simp) (by simp), hW1]
    · rw [u5, hst _ (by simp)]
    · rw [u6 k k0 k2 k3 k4 k5, hst k k1]
    · rw [u7]; exact hf5
  · intro hf
    rw [hf5] at hf
    exact absurd hf (by simp)

theorem round_zero_sp (c : MCfg A) (h1 : c.stk (.W 1) = []) :
    Sp A roundBody c (fun c' => c'.stk = c.stk ∧ c'.reg.flag 5 = false ∧ c'.size = c.size)
      6 c.size := by
  unfold roundBody
  refine Sp.seq (T₁ := 1) (T₂ := 4) (S₂ := c.size) (popBuf_nil_sp (.W 1) c h1)
    (fun c₁ ⟨p1, p2, p3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  refine Sp.seq (T₁ := 1) (T₂ := 2) (S₂ := c.size) (Sp.op _ c₁) (fun c₂ hc₂ => ?_)
    |>.mono (fun c' h => h) (by omega) (by simp only [max_le_iff]; omega)
  subst hc₂
  have hc2 : (⟨c₁.reg.setFlag 5 (c₁.reg.buf 0).isSome, c₁.stk⟩ : MCfg A).size = c₁.size := rfl
  have hf5 : ((⟨(fun r : Reg A => r.setFlag 5 (r.buf 0).isSome) c₁.reg, c₁.stk⟩ :
      MCfg A).reg).flag 5 = false := by
    show (c₁.reg.setFlag 5 (c₁.reg.buf 0).isSome).flag 5 = false
    rw [Reg.setFlag_flag_same, p2]; simp [Reg.setBuf]
  refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) (by omega) le_rfl
  · intro hf; rw [hf5] at hf; exact absurd hf (by simp)
  · intro _
    refine (Sp.op id _).mono (fun c' hc' => ?_) le_rfl (by omega)
    subst hc'
    exact ⟨p1, hf5, p3⟩

theorem digs_snoc (k : ℕ) : ∀ (v b : ℕ), v < 2 ^ k → b ≤ 1 →
    digs (k + 1) (v + 2 ^ k * b) = digs k v ++ [decide (b = 1)] := by
  induction k with
  | zero =>
    intro v b hv hb
    have : v = 0 := by simpa using hv
    subst this
    interval_cases b <;> simp [digs]
  | succ k ih =>
    intro v b hv hb
    have e0 : 2 ^ (k + 1) * b = 2 * (2 ^ k * b) := by ring
    have e1 : (v + 2 ^ (k + 1) * b) % 2 = v % 2 := by
      rw [e0]; omega
    have e2 : (v + 2 ^ (k + 1) * b) / 2 = v / 2 + 2 ^ k * b := by
      rw [e0]; omega
    rw [digs, e1, e2, ih (v / 2) b (by rw [pow_succ] at hv; omega) hb]
    rfl

theorem mul_inv (P v bt h' a Y' h β : ℕ) (e1 : h + β * a = 2 * h' + bt) :
    v + P * bt + P * 2 * (h' + a * Y') = v + P * (h + a * (β + 2 * Y')) := by
  have : P * (h + a * (β + 2 * Y')) = P * (h + β * a) + P * 2 * (a * Y') := by ring
  rw [this, e1]; ring

/-- The loop over the bits of `b`. -/
def mulLoop : Code A := .while (fun r => r.flag 5) roundBody

/-- Postcondition of the multiplication loop (stack part). -/
def MulPost (a Yr k v h : ℕ) (R0 : List (Sym A)) (c c' : MCfg A) : Prop :=
  ∃ vf hf : ℕ, c'.stk (.W 1) = [] ∧ c'.stk (.W 2) = bitsL A a ∧ c'.stk (.W 0) = bitsL A hf ∧
    c'.stk (.W 3) = [] ∧ c'.stk .out = [] ∧
    c'.stk .inp = (digsL A (k + Yr.size) vf).reverse ++ R0 ∧
    (∀ k', k' ≠ .W 0 → k' ≠ .W 1 → k' ≠ .W 2 → k' ≠ .W 3 → k' ≠ .out → k' ≠ .inp →
      c'.stk k' = c.stk k') ∧
    vf < 2 ^ (k + Yr.size) ∧ hf < 2 ^ a.size ∧
    vf + 2 ^ (k + Yr.size) * hf = v + 2 ^ k * (h + a * Yr) ∧ c'.size + h.size = c.size + hf.size

theorem mulLoop_zero_sp (a k v h : ℕ) (R0 : List (Sym A)) (c : MCfg A)
    (h1 : c.stk (.W 1) = bitsL A 0) (h2 : c.stk (.W 2) = bitsL A a)
    (h0 : c.stk (.W 0) = bitsL A h) (h3 : c.stk (.W 3) = []) (hout : c.stk .out = [])
    (hin : c.stk .inp = (digsL A k v).reverse ++ R0) (hf : c.reg.flag 5 = true) (hv : v < 2 ^ k)
    (hh : h < 2 ^ a.size) : Sp A mulLoop c (MulPost a 0 k v h R0 c) 8 c.size := by
  have hb := round_zero_sp c (by rw [h1]; simp [bitsL_zero])
  have hl : ∀ c₁ : MCfg A, (c₁.stk = c.stk ∧ c₁.reg.flag 5 = false ∧ c₁.size = c.size) →
      Sp A mulLoop c₁ (MulPost a 0 k v h R0 c) 1 c.size := by
    rintro c₁ ⟨u1, u2, u3⟩
    refine (Sp.whileF (cnd := fun r => r.flag 5) (body := roundBody) (c := c₁) u2).mono
      (fun c' hc' => ?_) le_rfl (by omega)
    subst hc'
    refine ⟨v, h, ?_, ?_, ?_, ?_, ?_, ?_, fun k' _ _ _ _ _ _ => ?_, ?_, ?_, ?_, ?_⟩
    · rw [u1, h1]; simp [bitsL_zero]
    · rw [u1, h2]
    · rw [u1, h0]
    · rw [u1, h3]
    · rw [u1, hout]
    · rw [u1, hin]; simp
    · rw [u1]
    · simpa using hv
    · exact hh
    · simp
    · omega
  exact (Sp.whileT (cnd := fun r => r.flag 5) hf hb hl).mono (fun c' h => h) (by omega)
    (by simp)

theorem size_le_of_lt (h a : ℕ) (hh : h < 2 ^ a.size) : h.size ≤ a.size :=
  Nat.size_le.2 hh

theorem mulLoop_sp (a Tr : ℕ) (hTr : 22 * a.size + 81 ≤ Tr) : ∀ (Yr k v h : ℕ)
    (R0 : List (Sym A)) (c : MCfg A), c.stk (.W 1) = bitsL A Yr → c.stk (.W 2) = bitsL A a →
    c.stk (.W 0) = bitsL A h → c.stk (.W 3) = [] → c.stk .out = [] →
    c.stk .inp = (digsL A k v).reverse ++ R0 → c.reg.flag 5 = true → v < 2 ^ k →
    h < 2 ^ a.size →
    Sp A mulLoop c (MulPost a Yr k v h R0 c) (Yr.size * Tr + 8)
      (c.size + (a.size - h.size) + 2 * a.size + 12) := by
  intro Yr
  induction Yr using Nat.strong_induction_on with
  | _ Yr ih =>
    intro k v h R0 c h1 h2 h0 h3 hout hin hf hv hh
    by_cases hY : Yr = 0
    · subst hY
      refine (mulLoop_zero_sp a k v h R0 c h1 h2 h0 h3 hout hin hf hv hh).mono (fun c' h => h)
        (by simp) (by omega)
    · have hsh := size_le_of_lt h a hh
      have hr := round_succ_sp a h Yr hY c h1 h2 h0 h3 hout
      have hmax : max a.size h.size = a.size := max_eq_left hsh
      rw [hmax] at hr
      have hlt : Yr / 2 < Yr := by omega
      have hYs : Yr.size = (Yr / 2).size + 1 := by
        have := size_half Yr
        simp only [hY, ↓reduceIte] at this
        exact this
      have hl : ∀ c₁ : MCfg A, (c₁.stk (.W 1) = bitsL A (Yr / 2) ∧ c₁.stk (.W 2) = bitsL A a ∧
          c₁.stk (.W 0) = bitsL A ((h + (Yr % 2) * a) / 2) ∧ c₁.stk (.W 3) = [] ∧
          c₁.stk .out = [] ∧
          c₁.stk .inp = bitSym A (decide ((h + (Yr % 2) * a) % 2 = 1)) :: c.stk .inp ∧
          (∀ k, k ≠ .W 0 → k ≠ .W 1 → k ≠ .W 2 → k ≠ .W 3 → k ≠ .out → k ≠ .inp →
            c₁.stk k = c.stk k) ∧ c₁.reg.flag 5 = true ∧
          c₁.size + h.size = c.size + ((h + (Yr % 2) * a) / 2).size) →
          Sp A mulLoop c₁ (MulPost a Yr k v h R0 c) ((Yr / 2).size * Tr + 8)
            (c.size + (a.size - h.size) + 2 * a.size + 12) := by
        rintro c₁ ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9⟩
        have halt : a < 2 ^ a.size := Nat.lt_size_self a
        have hβ : Yr % 2 = 0 ∨ Yr % 2 = 1 := Nat.mod_two_eq_zero_or_one Yr
        have hh' : (h + (Yr % 2) * a) / 2 < 2 ^ a.size := by
          rcases hβ with hb | hb <;> simp only [hb, zero_mul, one_mul] <;> omega
        have hsz' := size_le_of_lt _ _ hh'
        have hbt : (h + (Yr % 2) * a) % 2 ≤ 1 := by omega
        have hsn := digs_snoc k v ((h + (Yr % 2) * a) % 2) hv hbt
        have hin' : c₁.stk .inp = (digsL A (k + 1) (v + 2 ^ k * ((h + (Yr % 2) * a) % 2))).reverse
            ++ R0 := by
          rw [u6, hin]
          simp only [digsL, hsn, List.map_append, List.reverse_append]
          simp [bitSym]
        have hv' : v + 2 ^ k * ((h + (Yr % 2) * a) % 2) < 2 ^ (k + 1) := by
          rw [pow_succ]
          have : 2 ^ k * ((h + (Yr % 2) * a) % 2) ≤ 2 ^ k := by
            calc 2 ^ k * ((h + (Yr % 2) * a) % 2) ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ hbt
              _ = 2 ^ k := by ring
          omega
        refine (ih (Yr / 2) hlt (k + 1) _ _ R0 c₁ u1 u2 u3 u4 u5 hin' u8 hv' hh').mono
          (fun c' ⟨vf, hf', w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ => ?_) (by omega)
          (by omega)
        refine ⟨vf, hf', w1, w2, w3, w4, w5, ?_, fun k' k0 k1 k2 k3 k4 k5 => ?_, ?_, w9, ?_, ?_⟩
        · rw [w6, hYs]; rw [show k + 1 + (Yr / 2).size = k + ((Yr / 2).size + 1) by ring]
        · rw [w7 k' k0 k1 k2 k3 k4 k5, u7 k' k0 k1 k2 k3 k4 k5]
        · rw [hYs, ← add_assoc]; rw [show k + (Yr / 2).size + 1 = k + 1 + (Yr / 2).size by ring]
          exact w8
        · rw [hYs, show k + ((Yr / 2).size + 1) = k + 1 + (Yr / 2).size by ring, w10, pow_succ]
          have e1 : h + (Yr % 2) * a =
              2 * ((h + (Yr % 2) * a) / 2) + (h + (Yr % 2) * a) % 2 := by omega
          have e3 := mul_inv (2 ^ k) v ((h + (Yr % 2) * a) % 2) ((h + (Yr % 2) * a) / 2) a
            (Yr / 2) h (Yr % 2) e1
          have e4 : Yr % 2 + 2 * (Yr / 2) = Yr := by omega
          rw [e4] at e3
          exact e3
        · omega
      refine (Sp.whileT (cnd := fun r => r.flag 5) hf hr hl).mono (fun c' h => h) ?_ ?_
      · have hmul : Yr.size * Tr = (Yr / 2).size * Tr + Tr := by rw [hYs]; ring
        omega
      · simp only [max_le_iff]; omega

end Compile

end IntegerFactorization.Model
