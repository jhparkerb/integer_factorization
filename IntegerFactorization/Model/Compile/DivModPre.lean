import IntegerFactorization.Model.Compile.DivModFin

/-!
# Long division: preloading the top bits of the dividend

The lock-step zip of the divisor (without its low bit) with the dividend (`preSpec`).
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem preReg (r : Reg A) (xo yo : Option (Sym A)) :
    (zipReg preSpec r xo yo).flag 0 = (xo.isSome && yo.isSome) ∧
    (zipReg preSpec r xo yo).buf 0 = xo ∧ (zipReg preSpec r xo yo).buf 1 = yo ∧
    (∀ i : Fin 8, i ≠ 0 → (zipReg preSpec r xo yo).flag i = r.flag i) ∧
    (zipReg preSpec r xo yo).q = r.q ∧ (zipReg preSpec r xo yo).rd = r.rd := by
  refine ⟨?_, ?_, ?_, fun i hi => ?_, rfl, rfl⟩
  · simp [zipReg, preSpec, Reg.setBuf, Reg.setFlag]
  · simp [zipReg, preSpec, Reg.setBuf, Reg.setFlag]
  · simp [zipReg, preSpec, Reg.setBuf, Reg.setFlag]
  · simp [zipReg, preSpec, Reg.setBuf, Reg.setFlag, Function.update_of_ne hi]

/-- The semantics of the preload zip: it stops at the first iteration in which one of the two
lists is exhausted; the cells of `ys` go to `Z`, those of `xs` to `T`. -/
theorem preSem (xs ys : List (Sym A)) (r : Reg A) :
    ∃ res, (∀ n, min xs.length ys.length + 1 ≤ n → zipSem preSpec n xs ys r = some res) ∧
      res.xs = xs.drop (min xs.length ys.length + 1) ∧
      res.ys = ys.drop (min xs.length ys.length + 1) ∧
      res.zs = ys.take (min xs.length ys.length + 1) ∧
      res.ts = xs.take (min xs.length ys.length + 1) ∧ res.iters = min xs.length ys.length + 1 ∧
      RSame (fun i => i ≠ 0) (fun _ => False) r res.r ∧ res.r.flag 0 = false := by
  induction xs generalizing ys r with
  | nil =>
    obtain ⟨hf, hb0, hb1, hfl, hq, hrd⟩ := preReg r none ys.head?
    refine ⟨⟨[].tail, ys.tail, (preSpec.oz (zipReg preSpec r none ys.head?)).toList,
      (preSpec.ot (zipReg preSpec r none ys.head?)).toList, zipReg preSpec r none ys.head?,
      1⟩, ?_, ?_, ?_, ?_, ?_, rfl, ⟨fun i hi => (hfl i hi), fun _ h => h.elim, hq, hrd⟩, ?_⟩
    · intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn ⊢; omega⟩
      simp [zipSem, hf]
    · simp
    · simp
    · change ((zipReg preSpec r none ys.head?).buf 1).toList = _
      rw [hb1]; cases ys <;> simp
    · change ((zipReg preSpec r none ys.head?).buf 0).toList = _
      rw [hb0]; simp
    · simp [hf]
  | cons x xs ih =>
    cases ys with
    | nil =>
      obtain ⟨hf, hb0, hb1, hfl, hq, hrd⟩ := preReg r (some x) none
      refine ⟨⟨(x :: xs).tail, [].tail, (preSpec.oz (zipReg preSpec r (some x) none)).toList,
        (preSpec.ot (zipReg preSpec r (some x) none)).toList, zipReg preSpec r (some x) none,
        1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ⟨fun i hi => (hfl i hi), fun _ h => h.elim, hq, hrd⟩, ?_⟩
      · intro n hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn ⊢; omega⟩
        simp [zipSem, hf]
      · simp
      · simp
      · change ((zipReg preSpec r (some x) none).buf 1).toList = _
        rw [hb1]; simp
      · change ((zipReg preSpec r (some x) none).buf 0).toList = _
        rw [hb0]; simp
      · simp
      · simp [hf]
    | cons y ys =>
      obtain ⟨hf, hb0, hb1, hfl, hq, hrd⟩ := preReg r (some x) (some y)
      obtain ⟨res, hres, h1, h2, h3, h4, h5, h6, h7⟩ :=
        ih ys (zipReg preSpec r (some x) (some y))
      refine ⟨⟨res.xs, res.ys, (preSpec.oz (zipReg preSpec r (some x) (some y))).toList ++
        res.zs, (preSpec.ot (zipReg preSpec r (some x) (some y))).toList ++ res.ts, res.r,
        res.iters + 1⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h7⟩
      · intro n hn
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hn ⊢; omega⟩
        have := hres m (by simp at hn; omega)
        simp [zipSem, hf, this]
      · simp only [List.length_cons, Nat.add_min_add_right]
        rw [h1]; simp [Nat.add_assoc]
      · simp only [List.length_cons, Nat.add_min_add_right]
        rw [h2]; simp [Nat.add_assoc]
      · simp only [List.length_cons, Nat.add_min_add_right]
        change ((zipReg preSpec r (some x) (some y)).buf 1).toList ++ res.zs = _
        rw [hb1, h3]; simp [List.take_succ_cons]
      · simp only [List.length_cons, Nat.add_min_add_right]
        change ((zipReg preSpec r (some x) (some y)).buf 0).toList ++ res.ts = _
        rw [hb0, h4]; simp [List.take_succ_cons]
      · simp only [List.length_cons, Nat.add_min_add_right]
        simp [h5]
      · exact ⟨fun i hi => by rw [h6.1 i hi]; exact hfl i hi, fun _ h => h.elim,
          by rw [h6.2.2.1]; exact hq, by rw [h6.2.2.2]; exact hrd⟩

theorem take_drop_pre {α : Type} (l : List α) (k p : ℕ) (hk : k = p ∨ (k = p + 1 ∧ p = l.length)) :
    l.take k = l.take p ∧ l.drop k = l.drop p := by
  rcases hk with rfl | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · simp

/-- A loop state after the preload. -/
theorem LS.of_pre {rest : List (Sym A)} {base : ℕ} {fa fb : Bool} {X Y R' : ℕ}
    {as' : List Bool} {c c' : MCfg A} (h : PreIn rest base fa fb X Y c) (hfr : Fr c c')
    (hE : c'.stk .E = .endL :: rest) (hW0 : c'.stk (.W 0) = [])
    (hW1 : c'.stk (.W 1) = bitsL A Y) (hW2 : c'.stk (.W 2) = bitsL A R')
    (hW3 : c'.stk (.W 3) = as'.map (bitSym A)) (hf1 : c'.reg.flag 1 = fa)
    (hf2 : c'.reg.flag 2 = fb) : LS rest base fa fb Y R' [] as' c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨by simpa using hE, hW0, hW1, hW2, hW3, hf1, hf2, ?_⟩
  have := size_of_fr hfr
  have l1 := length_bitsL (A := A) Y
  have l2 := length_bitsL (A := A) X
  have l3 := length_bitsL (A := A) R'
  rw [h1, h2, h3, h4, h5, hE, hW0, hW1, hW2, hW3] at this
  simp only [List.length_map, List.length_reverse, List.length_cons,
    List.length_nil, l1, l2, l3] at this
  simp only [List.length_nil]
  omega

theorem rev_take_bits (X p : ℕ) (hp : p ≤ X.size) :
    (((bitsL A X).reverse).take p).reverse =
      bitsL A (bval ((Nat.bits X).reverse.take p)) := by
  have h := bits_bval_take X p hp
  unfold bitsL
  rw [← List.map_reverse, ← List.map_take, ← List.map_reverse]
  congr 1
  have := congrArg List.reverse h
  rw [List.reverse_reverse] at this
  exact this.symm

theorem drop_bits (X p : ℕ) :
    ((bitsL A X).reverse).drop p = ((Nat.bits X).reverse.drop p).map (bitSym A) := by
  unfold bitsL
  rw [← List.map_reverse, List.map_drop]

theorem isOne_bitSym (b : Bool) : isOne (some (bitSym A b)) = b := by
  cases b <;> simp [isOne, bitSym]

/-- Preloading the top `min |X| |Y|` bits of the dividend. -/
theorem pre_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (X Y : ℕ) (hY : Y ≠ 0)
    (c : MCfg A) (h : PreIn rest base fa fb X Y c) :
    Sp A preCode c (fun c' => LS rest base fa fb Y
        (bval ((Nat.bits X).reverse.take (min X.size Y.size))) []
        ((Nat.bits X).reverse.drop (min X.size Y.size)) c' ∧ Fr c c')
      (30 * (Y.size + 2)) (c.size + 2 * (Y.size + 2)) := by
  have h' := h
  obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2, hsz⟩ := h'
  have hy := bitsL_cons (A := A) Y hY
  have hW1' : c.stk (.W 1) = bitSym A (decide (Y % 2 = 1)) :: bitsL A (Y / 2) := by
    rw [hW1, hy]
  have hYh : Y.size = (Y / 2).size + 1 := by
    have := size_half Y; simp [hY] at this; exact this
  have hlX := length_bitsL (A := A) X
  have hlY2 := length_bitsL (A := A) (Y / 2)
  unfold preCode
  obtain ⟨K, hK⟩ : ∃ K, K = c.size + 2 * (Y.size + 2) := ⟨_, rfl⟩
  refine Sp.seq (T₁ := 1) (T₂ := 1 + (12 * Y.size + 3 + (5 * Y.size + 8 + 1 + 1) + 1) + 1)
    (S₂ := K) ((popBuf_sp (.W 1) c _ _ hW1').mono (fun c' h => h) (T' := 1) (S' := K)
      le_rfl (by omega))
    (fun c₁ ⟨q1, q2, q3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  refine Sp.seq (T₁ := 1) (T₂ := 12 * Y.size + 3 + (5 * Y.size + 8 + 1 + 1) + 1)
    (S₂ := K) ((opStage (fun r : Reg A => r.setFlag 6 (isOne (r.buf 0))) c₁).mono
      (fun c' h => h) (T' := 1) (S' := K) le_rfl (by omega))
    (fun c₂ ⟨a2, b2, d2⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  have c1k : ∀ k : Stk A, k ≠ .W 1 → c₁.stk k = c.stk k := fun k hk => by
    rw [q1, Function.update_of_ne hk]
  have c1W1 : c₁.stk (.W 1) = bitsL A (Y / 2) := by rw [q1, Function.update_self]
  have c2k : ∀ k : Stk A, c₂.stk k = c₁.stk k := fun k => by rw [a2]
  have c2f6 : c₂.reg.flag 6 = decide (Y % 2 = 1) := by
    rw [b2]; simp [Reg.setFlag, q2, isOne_bitSym]
  have c2f : ∀ i : Fin 8, i ≠ 6 → c₂.reg.flag i = c.reg.flag i := fun i hi => by
    rw [b2]; simp [Reg.setFlag, Function.update_of_ne hi, q2, Reg.setBuf]
  have c2W3 : c₂.stk (.W 3) = (bitsL A X).reverse := by
    rw [c2k, c1k _ (by simp)]; exact hW3
  have c2W2 : c₂.stk (.W 2) = [] := by rw [c2k, c1k _ (by simp)]; exact hW2
  have c2W0 : c₂.stk (.W 0) = [] := by rw [c2k, c1k _ (by simp)]; exact hW0
  have c2W1 : c₂.stk (.W 1) = bitsL A (Y / 2) := by rw [c2k]; exact c1W1
  have c2sz : c₂.size = c₁.size := d2
  obtain ⟨res, hres, r1, r2, r3, r4, r5, r6, r7⟩ :=
    preSem (c₂.stk (.W 1)) (c₂.stk (.W 3)) (c₂.reg.setFlag 0 true)
  have hz := zipRun_sp (.W 1) (.W 3) (.W 2) (.W 0) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) preSpec c₂ _ res (hres _ le_rfl)
  have hk1 : res.iters = min X.size Y.size ∨ (res.iters = min X.size Y.size + 1 ∧
      min X.size Y.size = ((bitsL A X).reverse).length) := by
    rw [r5, c2W1, c2W3]
    simp only [length_bitsL, List.length_reverse]
    omega
  rw [← r5] at r1 r2 r3 r4
  simp only [c2W1, c2W3] at r1 r2 r3 r4
  have hl1 : res.iters ≤ Y.size := by
    rw [r5, c2W1, c2W3]; simp only [length_bitsL, List.length_reverse]; omega
  obtain ⟨tk, td⟩ := take_drop_pre ((bitsL A X).reverse) _ (min X.size Y.size) hk1
  have hp : min X.size Y.size ≤ X.size := min_le_left _ _
  refine Sp.seq (T₁ := 12 * res.iters + 3) (T₂ := 5 * Y.size + 8 + 1 + 1)
    (S₂ := K) (hz.mono (fun c' h => h) (T' := 12 * res.iters + 3) (S' := K) (by omega)
      (by omega)) (fun c₃ ⟨s1, s2, s3, s4, s5, s6, s7⟩ => ?_) |>.mono (fun c' h => h)
    (by omega) (by omega)
  have c3W2 : c₃.stk (.W 2) = bitsL A (bval ((Nat.bits X).reverse.take (min X.size Y.size))) := by
    rw [s4, r3, tk, c2W2, List.append_nil, rev_take_bits X _ hp]
  have c3W3 : c₃.stk (.W 3) = ((Nat.bits X).reverse.drop (min X.size Y.size)).map (bitSym A) := by
    rw [s3, r2, td, drop_bits]
  have c3W0 : c₃.stk (.W 0) = res.ts.reverse := by rw [s5, c2W0]; simp
  have c3k : ∀ k : Stk A, k ≠ .W 1 → k ≠ .W 3 → k ≠ .W 2 → k ≠ .W 0 →
      c₃.stk k = c₂.stk k := s6
  have hfr3 : Fr c₂ c₃ := fun k hk => by
    refine s6 k ?_ ?_ ?_ ?_ <;> (rintro rfl; simp [Wk] at hk)
  have c3f : ∀ i : Fin 8, i ≠ 0 → c₃.reg.flag i = c₂.reg.flag i := fun i hi => by
    rw [s1, r6.1 i hi]; simp [Reg.setFlag, Function.update_of_ne hi]
  have hts : res.ts = (bitsL A (Y / 2)).take res.iters := r4
  have hlts : res.ts.reverse.length ≤ Y.size := by
    rw [hts]; simp; omega
  have hne : (Stk.W 0 : Stk A) ≠ .W 1 := by simp
  have hm := moveAll_sp (.W 0) (.W 1) hne res.ts.reverse c₃ c3W0
  have hmp := hm.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
    (pres_moveAll (by simp) (by simp) _ _)
  refine Sp.seq (T₁ := 5 * Y.size + 8) (T₂ := 1) (S₂ := K)
    (hmp.mono (fun c' h => h) (T' := 5 * Y.size + 8) (S' := K) (by omega) (by omega))
    (fun c₄ ⟨⟨m1, m2⟩, m3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  obtain ⟨t1, t2, t3⟩ := pt_of_upd2 hne m1
  have c4W1 : c₄.stk (.W 1) = bitsL A (Y / 2) := by
    rw [t2, List.reverse_reverse, s2, r1, r4, List.take_append_drop]
  have c4k : ∀ k : Stk A, k ≠ .W 0 → k ≠ .W 1 → c₄.stk k = c₃.stk k := t3
  have c4f : ∀ i : Fin 8, i ≠ 0 → c₄.reg.flag i = c.reg.flag i ∨ i = 6 := fun i hi => by
    by_cases h6 : i = 6
    · exact Or.inr h6
    · left; rw [m3.1 i hi, c3f i hi, c2f i h6]
  have c4f6 : c₄.reg.flag 6 = decide (Y % 2 = 1) := by
    rw [m3.1 6 (by decide), c3f 6 (by decide), c2f6]
  have hfr1 : Fr c c₁ := Fr.of_upd (a := .W 1) (by simp [Wk]) q1
  have hfr4 : Fr c₃ c₄ := fr_of_update m1 (by simp [Wk]) (by simp [Wk])
  have c4sz : c₄.size + 1 ≤ K := by
    have := length_bitsL (A := A) Y
    omega
  refine (Sp.push (.W 1) (fun r => bitSym A (r.flag 6)) c₄).mono (fun c₅ hc₅ => ?_) le_rfl
    (by omega)
  have c5s : c₅.stk = Function.update c₄.stk (.W 1) (bitSym A (decide (Y % 2 = 1)) ::
      c₄.stk (.W 1)) := by rw [hc₅]; simp [c4f6]
  have c5r : c₅.reg = c₄.reg := by rw [hc₅]
  have hfr5 : Fr c₄ c₅ := Fr.of_upd (a := .W 1) (by simp [Wk]) c5s
  have hfr : Fr c c₅ := hfr1.trans ((Fr.of_stk a2).trans (hfr3.trans (hfr4.trans hfr5)))
  have h5k : ∀ k : Stk A, k ≠ .W 1 → c₅.stk k = c₄.stk k := fun k hk => by
    rw [c5s, Function.update_of_ne hk]
  refine ⟨LS.of_pre h hfr ?_ ?_ ?_ ?_ ?_ ?_ ?_, hfr⟩
  · rw [h5k _ (by simp), c4k _ (by simp) (by simp), s6 _ (by simp) (by simp) (by simp)
      (by simp), c2k, c1k _ (by simp)]
    exact hE
  · rw [h5k _ (by simp), t1]
  · rw [c5s, Function.update_self, c4W1, hy]
  · rw [h5k _ (by simp), c4k _ (by simp) (by simp), c3W2]
  · rw [h5k _ (by simp), c4k _ (by simp) (by simp), c3W3]
  · rw [c5r]
    rcases c4f 1 (by decide) with h1 | h1
    · rw [h1]; exact hf1
    · exact absurd h1 (by decide)
  · rw [c5r]
    rcases c4f 2 (by decide) with h1 | h1
    · rw [h1]; exact hf2
    · exact absurd h1 (by decide)

end Compile

end IntegerFactorization.Model
