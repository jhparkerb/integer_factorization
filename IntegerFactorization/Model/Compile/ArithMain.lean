import IntegerFactorization.Model.Compile.ArithCmp

/-!
# `add`, `sub`, `lt`, `eq` on the evaluation stack
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem bitlen_addsub_le (a b : ℤ) (flip : Bool) :
    bitlen (a + if flip then -b else b) ≤ max (bitlen a) (bitlen b) + 1 := by
  have h1 : (a + if flip then -b else b).natAbs ≤ a.natAbs + b.natAbs := by
    cases flip <;> simp <;> omega
  unfold bitlen
  exact (Nat.size_le_size h1).trans (size_add_le _ _)

/-- Size of a configuration with `z` on top of the evaluation stack. -/
theorem RepE.size_le_of_cons {ctx : List (Sym A)} {fr : Frame} {es : List ℤ} {a b z : ℤ}
    {c c' : MCfg A} (h : RepE A ctx fr (b :: a :: es) c) (h' : RepE A ctx fr (z :: es) c') :
    c'.size ≤ c.size + bitlen z + 1 := by
  rw [h'.size_eq, h.size_eq]
  simp [length_encInt]
  omega

theorem addsub_sp' (flip : Bool) (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (a b : ℤ)
    (c : MCfg A) (h : RepE A ctx fr (b :: a :: es) c) :
    Sp A (.seq (prepCode flip) addCore) c (RepE A ctx fr ((a + if flip then -b else b) :: es))
      (400 * (max (bitlen a) (bitlen b) + 1))
      (c.size + 4 * max (bitlen a) (bitlen b) + 6) := by
  refine (addsub_sp flip ctx fr es a b c h).mono (fun c' h => h) ?_ le_rfl
  omega

theorem exists_addCode (flip : Bool) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (a b : ℤ) (c : MCfg A),
      RepE A ctx fr (b :: a :: es) c →
      Sp A code c (RepE A ctx fr ((a + if flip then -b else b) :: es))
        (C * (max (bitlen a) (bitlen b) + 1)) (c.size + C * (bitlen a + bitlen b + 1)) := by
  refine ⟨.seq (prepCode flip) addCore, 400, fun ctx fr es a b c h => ?_⟩
  refine (addsub_sp' flip ctx fr es a b c h).mono (fun c' h => h) le_rfl ?_
  omega

theorem exists_ltCode : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (a b : ℤ) (c : MCfg A),
      RepE A ctx fr (b :: a :: es) c →
      Sp A code c (RepE A ctx fr ((if a < b then 1 else 0) :: es))
        (C * (max (bitlen a) (bitlen b) + 1)) (c.size + C * (bitlen a + bitlen b + 1)) := by
  refine ⟨.seq (.seq (prepCode true) addCore) ltFin, 1000, fun ctx fr es a b c h => ?_⟩
  have h1 := addsub_sp' true ctx fr es a b c h
  have hb := bitlen_addsub_le a b true
  have h2 : ∀ c₁ : MCfg A, RepE A ctx fr ((a + if true then -b else b) :: es) c₁ →
      Sp A ltFin c₁ (RepE A ctx fr ((if a < b then 1 else 0) :: es))
        (10 * bitlen (a + if true then -b else b) + 25 + 4 + 1) (c₁.size + 2) := by
    intro c₁ hc₁
    refine (ltFin_sp ctx fr es _ c₁ hc₁).mono (fun c' h' => ?_) le_rfl le_rfl
    have : (a + if true then -b else b) < 0 ↔ a < b := by simp only [↓reduceIte]; omega
    rw [if_congr this rfl rfl] at h'
    exact h'
  have hh := Sp.seqB (T₁ := 400 * (max (bitlen a) (bitlen b) + 1))
    (T₂ := 10 * bitlen (a + if true then -b else b) + 25 + 4 + 1)
    (e₁ := 4 * max (bitlen a) (bitlen b) + 6) (d := max (bitlen a) (bitlen b) + 2) (e := 2)
    (E := 4 * max (bitlen a) (bitlen b) + 8)
    h1 (by omega)
    (fun c' hc' => by have := h.size_le_of_cons hc'; omega) h2 (by omega) (by omega)
  refine hh.mono (fun c' h => h) (by omega) (by omega)

theorem exists_eqCode : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (a b : ℤ) (c : MCfg A),
      RepE A ctx fr (b :: a :: es) c →
      Sp A code c (RepE A ctx fr ((if a = b then 1 else 0) :: es))
        (C * (max (bitlen a) (bitlen b) + 1)) (c.size + C * (bitlen a + bitlen b + 1)) := by
  refine ⟨.seq (.seq (prepCode true) addCore) eqFin, 1000, fun ctx fr es a b c h => ?_⟩
  have h1 := addsub_sp' true ctx fr es a b c h
  have hb := bitlen_addsub_le a b true
  have h2 : ∀ c₁ : MCfg A, RepE A ctx fr ((a + if true then -b else b) :: es) c₁ →
      Sp A eqFin c₁ (RepE A ctx fr ((if a = b then 1 else 0) :: es))
        (4 * bitlen (a + if true then -b else b) + 16 + 4 + 1) (c₁.size + 2) := by
    intro c₁ hc₁
    refine (eqFin_sp ctx fr es _ c₁ hc₁).mono (fun c' h' => ?_) le_rfl le_rfl
    have : (a + if true then -b else b) = 0 ↔ a = b := by simp only [↓reduceIte]; omega
    rw [if_congr this rfl rfl] at h'
    exact h'
  have hh := Sp.seqB (T₁ := 400 * (max (bitlen a) (bitlen b) + 1))
    (T₂ := 4 * bitlen (a + if true then -b else b) + 16 + 4 + 1)
    (e₁ := 4 * max (bitlen a) (bitlen b) + 6) (d := max (bitlen a) (bitlen b) + 2) (e := 2)
    (E := 4 * max (bitlen a) (bitlen b) + 8)
    h1 (by omega)
    (fun c' hc' => by have := h.size_le_of_cons hc'; omega) h2 (by omega) (by omega)
  refine hh.mono (fun c' h => h) (by omega) (by omega)

/-- `add`, `sub`, `lt`, `eq` (the statement of `exists_arithCode` for these operations). -/
theorem exists_arith4Code (op : BinOp) (hop : op = .add ∨ op = .sub ∨ op = .lt ∨ op = .eq) :
    ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (a b : ℤ) (c : MCfg A),
      RepE A ctx fr (b :: a :: es) c →
      Sp A code c (RepE A ctx fr (op.eval a b :: es))
        (C * op.cost (bitlen a) (bitlen b)) (c.size + C * (bitlen a + bitlen b + 1)) := by
  rcases hop with rfl | rfl | rfl | rfl
  · obtain ⟨code, C, h⟩ := exists_addCode (A := A) false
    exact ⟨code, C, fun ctx fr es a b c hc => by
      simpa [BinOp.eval, BinOp.cost, linCost] using h ctx fr es a b c hc⟩
  · obtain ⟨code, C, h⟩ := exists_addCode (A := A) true
    exact ⟨code, C, fun ctx fr es a b c hc => by
      simpa [BinOp.eval, BinOp.cost, linCost, sub_eq_add_neg] using h ctx fr es a b c hc⟩
  · obtain ⟨code, C, h⟩ := exists_ltCode (A := A)
    exact ⟨code, C, fun ctx fr es a b c hc => by
      simpa [BinOp.eval, BinOp.cost, linCost] using h ctx fr es a b c hc⟩
  · obtain ⟨code, C, h⟩ := exists_eqCode (A := A)
    exact ⟨code, C, fun ctx fr es a b c hc => by
      simpa [BinOp.eval, BinOp.cost, linCost] using h ctx fr es a b c hc⟩

end Compile

end IntegerFactorization.Model
