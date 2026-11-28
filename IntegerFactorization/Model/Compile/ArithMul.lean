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

end Compile

end IntegerFactorization.Model
