import IntegerFactorization.Model.Compile.DivModFin

/-!
# Long division: the case `b ≠ 0`
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem pre_lt (X Y : ℕ) (hY : Y ≠ 0) :
    bval ((Nat.bits X).reverse.take (min X.size Y.size)) < 2 * Y := by
  have h1 := bval_lt ((Nat.bits X).reverse.take (min X.size Y.size))
  have hl : ((Nat.bits X).reverse.take (min X.size Y.size)).length = min X.size Y.size := by
    rw [List.length_take, List.length_reverse, Nat.size_eq_bits_len]; omega
  rw [hl] at h1
  have hYs : 0 < Y.size := Nat.size_pos.2 (by omega)
  have h2 : 2 ^ (Y.size - 1) ≤ Y := Nat.lt_size.1 (by omega)
  have h3 : 2 ^ min X.size Y.size ≤ 2 ^ Y.size :=
    Nat.pow_le_pow_right (by norm_num) (min_le_right _ _)
  have h4 : 2 ^ Y.size = 2 * 2 ^ (Y.size - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem pre_len (X Y : ℕ) :
    ((Nat.bits X).reverse.drop (min X.size Y.size)).length = X.size - Y.size := by
  rw [List.length_drop, List.length_reverse, Nat.size_eq_bits_len]
  omega

theorem pre_quot (X Y R q : ℕ) (as : List Bool) (hY : Y ≠ 0)
    (h : Y * q + R = bval ((Nat.bits X).reverse.take (min X.size Y.size)) * 2 ^ as.length +
      bval as)
    (has : as = (Nat.bits X).reverse.drop (min X.size Y.size)) (hR : R < Y) :
    q = X / Y ∧ R = X % Y := by
  have hs := bval_take_drop (Nat.bits X).reverse (min X.size Y.size)
  rw [bval_bits] at hs
  simp only [List.length_reverse, Nat.size_eq_bits_len] at hs
  subst has
  have hl : ((Nat.bits X).reverse.drop (min X.size Y.size)).length = X.size - Y.size :=
    pre_len X Y
  have hl2 : X.size - Y.size = X.size - min X.size Y.size := by omega
  rw [hl, hl2] at h
  have := (Nat.div_mod_unique (Nat.pos_of_ne_zero hY) (a := X) (d := q) (c := R)).2
    ⟨by omega, hR⟩
  exact ⟨this.1.symm, this.2.symm⟩

/-- The case `b ≠ 0`. -/
theorem main_sp (op : BinOp) (hop : op = .div ∨ op = .mod) (rest : List (Sym A)) (fa fb : Bool)
    (X Y : ℕ) (hY : Y ≠ 0) (c : MCfg A) (hI : CoreIn rest X Y fa fb c) :
    Sp A (mainCode op) c (fun c' => CoreOut rest (fixZ op fa fb Y (X / Y) (X % Y)) c c'
      (12 * (X.size + Y.size + 4)))
      (400 * ((X.size - Y.size + 1) * (Y.size + 3) + X.size + Y.size + 4))
      (c.size + 12 * (X.size + Y.size + 4)) := by
  obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2⟩ := hI
  have hlX := length_bitsL (A := A) X
  have hlY := length_bitsL (A := A) Y
  have hszc : X.size + Y.size ≤ c.size := by
    have := size_split c
    rw [hW1, hW2] at this
    omega
  obtain ⟨base, hbase⟩ : ∃ base, base + Y.size + X.size = c.size + 1 :=
    ⟨c.size + 1 - Y.size - X.size, by omega⟩
  have hmv := moveAll_sp (.W 2) (.W 3) (by simp) (bitsL A X) c hW2
  have hmvp := hmv.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
    (pres_moveAll (by simp) (by simp) _ _)
  unfold mainCode
  obtain ⟨K, hK⟩ : ∃ K, K = c.size + 12 * (X.size + Y.size + 4) := ⟨_, rfl⟩
  refine Sp.seq (T₁ := 5 * X.size + 8) (T₂ := 1 + (30 * (Y.size + 2) +
    (200 * ((X.size - Y.size + 1) * (Y.size + 3)) + 20 + 300 * (X.size - Y.size + 1 +
      Y.size + 3) + 1) + 1) + 1) (S₂ := K)
    (hmvp.mono (fun c' h => h) (T' := 5 * X.size + 8) (S' := K) (by simp [hlX]) (by omega))
    (fun c₁ ⟨⟨q1, q2⟩, q3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  have hfr1 : Fr c c₁ := fr_of_update q1 (by simp [Wk]) (by simp [Wk])
  refine Sp.seq (T₁ := 1) (T₂ := 30 * (Y.size + 2) +
    (200 * ((X.size - Y.size + 1) * (Y.size + 3)) + 20 + 300 * (X.size - Y.size + 1 +
      Y.size + 3) + 1) + 1) (S₂ := K)
    ((Sp.push .E (fun _ => .endL) c₁).mono (fun c' h => h) (T' := 1) (S' := K) le_rfl
      (by have := size_push c₁ c₁.reg .E .endL; omega))
    (fun c₂ hc₂ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  have c2s : c₂.stk = Function.update c₁.stk .E (.endL :: c₁.stk .E) := by rw [hc₂]
  have c2r : c₂.reg = c₁.reg := by rw [hc₂]
  have c2sz : c₂.size = c₁.size + 1 := by
    rw [hc₂]; exact size_push c₁ c₁.reg .E .endL
  have c1k : ∀ k : Stk A, k ≠ .W 2 → k ≠ .W 3 → c₁.stk k = c.stk k := fun k h2 h3 => by
    rw [q1, Function.update_of_ne h3, Function.update_of_ne h2]
  have hfr2 : Fr c c₂ := hfr1.trans (Fr.of_upd (a := .E) (by simp [Wk]) c2s)
  have hpre : PreIn rest base fa fb X Y c₂ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [c2s, Function.update_self, c1k _ (by simp) (by simp), hE]
    · rw [c2s, Function.update_of_ne (by simp), c1k _ (by simp) (by simp)]; exact hW0
    · rw [c2s, Function.update_of_ne (by simp), c1k _ (by simp) (by simp)]; exact hW1
    · rw [c2s, Function.update_of_ne (by simp), q1, Function.update_of_ne (by simp),
        Function.update_self]
    · rw [c2s, Function.update_of_ne (by simp), q1, Function.update_self, hW3]; simp
    · rw [c2r, q3.1 1 (by decide)]; exact hf1
    · rw [c2r, q3.1 2 (by decide)]; exact hf2
    · omega
  have hp := pre_sp rest base fa fb X Y hY c₂ hpre
  refine Sp.seq (T₁ := 30 * (Y.size + 2)) (T₂ := 200 * ((X.size - Y.size + 1) * (Y.size + 3)) +
    20 + 300 * (X.size - Y.size + 1 + Y.size + 3) + 1) (S₂ := K)
    (hp.mono (fun c' h => h) (T' := 30 * (Y.size + 2)) (S' := K) le_rfl (by omega))
    (fun c₃ ⟨hL3, hfr3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  have hR0 := pre_lt X Y hY
  have hszc2 := hpre.2.2.2.2.2.2.2
  have hl := loop_sp rest base fa fb Y [] _ _ c₃ hR0 hL3
  rw [pre_len X Y] at hl
  have hszL3 := hL3.2.2.2.2.2.2.2
  simp only [List.length_nil] at hszL3
  have hlen3 : ((Nat.bits X).reverse.drop (min X.size Y.size)).length = X.size - Y.size :=
    pre_len X Y
  have hbl : bval ((Nat.bits X).reverse.take (min X.size Y.size)) < 2 ^ min X.size Y.size := by
    have h1 := bval_lt ((Nat.bits X).reverse.take (min X.size Y.size))
    have hl' : ((Nat.bits X).reverse.take (min X.size Y.size)).length = min X.size Y.size := by
      rw [List.length_take, List.length_reverse, Nat.size_eq_bits_len]; omega
    rwa [hl'] at h1
  have hszR0 : (bval ((Nat.bits X).reverse.take (min X.size Y.size))).size ≤ Y.size := by
    rw [Nat.size_le]
    exact lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by norm_num) (min_le_right _ _))
  refine Sp.seq (T₁ := 200 * ((X.size - Y.size + 1) * (Y.size + 3)) + 20)
    (T₂ := 300 * (X.size - Y.size + 1 + Y.size + 3)) (S₂ := K)
    (hl.mono (fun c' h => h) (T' := 200 * ((X.size - Y.size + 1) * (Y.size + 3)) + 20)
      (S' := K) le_rfl (by omega))
    (fun c₄ ⟨hL4, hfr4⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  obtain ⟨hr, hwl, hsp⟩ := divRounds_spec Y _ hR0
    ((Nat.bits X).reverse.drop (min X.size Y.size))
  obtain ⟨r, hrdef⟩ : ∃ r, r = (divRounds Y (bval ((Nat.bits X).reverse.take
    (min X.size Y.size))) ((Nat.bits X).reverse.drop (min X.size Y.size))).1 := ⟨_, rfl⟩
  obtain ⟨ws, hwsdef⟩ : ∃ ws, ws = (divRounds Y (bval ((Nat.bits X).reverse.take
    (min X.size Y.size))) ((Nat.bits X).reverse.drop (min X.size Y.size))).2 := ⟨_, rfl⟩
  rw [← hrdef] at hr hsp hL4
  rw [← hwsdef] at hwl hsp hL4
  simp only [List.nil_append] at hL4
  have hq := pre_quot X Y r (bval ws) _ hY hsp rfl hr
  have hszL4 := hL4.2.2.2.2.2.2.2
  simp only [List.length_nil] at hszL4
  have hrl := size_le_size_of_lt hr
  have hfr : Fr c c₄ := hfr2.trans (hfr3.trans hfr4)
  rcases hop with rfl | rfl
  · refine (divFinal_sp rest base fa fb Y r ws hr c₄ hL4).mono (fun c₅ ho => ?_)
      (by omega) (by omega)
    rw [hq.1, hq.2] at ho
    exact ⟨ho.1, ho.2.1, hfr.trans ho.2.2.1, by have := ho.2.2.2; omega⟩
  · refine (modFinal_sp rest base fa fb Y r ws hr c₄ hL4).mono (fun c₅ ho => ?_)
      (by omega) (by omega)
    rw [hq.1, hq.2] at ho
    exact ⟨ho.1, ho.2.1, hfr.trans ho.2.2.1, by have := ho.2.2.2; omega⟩

end Compile

end IntegerFactorization.Model
