import IntegerFactorization.Model.Compile.Basic
import IntegerFactorization.Model.Compile.SpKit
import IntegerFactorization.Model.Compile.PassKit
import IntegerFactorization.Model.Compile.FramePass
import IntegerFactorization.Model.Compile.ArrayPass
import IntegerFactorization.Model.Compile.PopPass
import IntegerFactorization.Model.Compile.OutPass
import IntegerFactorization.Model.Compile.SkipPass
import IntegerFactorization.Model.Compile.CallPass
import IntegerFactorization.Model.Compile.AtBlock
import IntegerFactorization.Model.Compile.SetPass
import IntegerFactorization.Model.Compile.CallPost2
import IntegerFactorization.Model.Compile.GetPass2
import IntegerFactorization.Model.Compile.ArithMain
import IntegerFactorization.Model.Compile.ArithMul3
import IntegerFactorization.Model.Compile.DivMod

/-!
# Stack layout of the compiled machine and its subroutines (skeleton)

Design note `docs/design/compile.md`, §4. Everything is parametrised by the AKS machine
`A : KTM` of classical input C8.

* **Stacks** (`Stk`): input, output, `L`/`R` (the frame tape: `R` holds the current frame with
  the head at its left end, `L` holds the saved frames of the callers, nearest first), `E` (the
  evaluation stack), four work stacks, and two stacks per tape of `A`.
* **Integers**: binary magnitude, least significant bit on top, closed by a sign symbol
  (`encInt`, `bitlen z + 1` cells). **Lists**: the entries, closed by `endL` (`encList`,
  `Frame.listSize` cells). **Frames**: scalars, then arrays, closed by `endF` (`encFrame`,
  `Frame.size + 1` cells).
* **Invariant** `RepE ctx fr es c`: `R` holds `fr`, `L` holds `ctx`, `E` holds the integers
  `es`, every other stack is empty. `Rep` is the case `es = []` (between statements).
* **Subroutines**: for each primitive, a statement asserting that `SM` code with the stated
  effect and cost exists (`exists_…`), and the code chosen from it (`…Code`). The costs are the
  charges of `Model/Prog.lean` up to a constant; this is where the correspondence of the cost
  model with the multitape machine is proved.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable (A : KTM)

/-- **Schoolbook arithmetic, division.** `div` and `mod`: restoring long division that first
loads the top `|b| - 1` bits of `a` and then produces one quotient bit per `O(|b|)` steps
(`Int` division is `ediv`/`emod`: `a / 0 = 0`, `a % 0 = a`); see `DivMod.lean`. -/
theorem exists_divModCode (op : BinOp) (hop : op = .div ∨ op = .mod) :
    ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (a b : ℤ) (c : MCfg A),
      RepE A ctx fr (b :: a :: es) c →
      Sp A code c (RepE A ctx fr (op.eval a b :: es))
        (C * op.cost (bitlen a) (bitlen b)) (c.size + C * (bitlen a + bitlen b + 1)) :=
  exists_divMod op hop

/-- **Schoolbook arithmetic, the other operations.** `add`, `sub`, `lt`, `eq`: signed-digit
ripple-carry pass; `mul`: shift-and-add, one addition of `|a| + 1` cells per bit of `b`. -/
theorem exists_arithCode (op : BinOp) (hop : op ≠ .div ∧ op ≠ .mod) :
    ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (a b : ℤ) (c : MCfg A),
      RepE A ctx fr (b :: a :: es) c →
      Sp A code c (RepE A ctx fr (op.eval a b :: es))
        (C * op.cost (bitlen a) (bitlen b)) (c.size + C * (bitlen a + bitlen b + 1)) := by
  by_cases hm : op = .mul
  · subst hm; exact exists_mulCode
  · refine exists_arith4Code (A := A) op ?_
    obtain ⟨h1, h2⟩ := hop
    cases op <;> simp_all

/-- **Schoolbook arithmetic.** Each binary operation replaces the two top entries `b`, `a` of
the evaluation stack by `a ∘ b`, in time `O(BinOp.cost)` and `O(|a| + |b|)` extra space. -/
theorem exists_binopCode (op : BinOp) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (a b : ℤ) (c : MCfg A),
      RepE A ctx fr (b :: a :: es) c →
      Sp A code c (RepE A ctx fr (op.eval a b :: es))
        (C * op.cost (bitlen a) (bitlen b)) (c.size + C * (bitlen a + bitlen b + 1)) := by
  by_cases h : op = .div ∨ op = .mod
  · exact exists_divModCode A op h
  · exact exists_arithCode A op (by tauto)

/-! ### Reading the frame -/

/-- Push a constant. -/
theorem exists_constCode (z : ℤ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
      Sp A code c (RepE A ctx fr (z :: es)) C (c.size + C) := by
  refine ⟨pushList .E (encInt A z), 2 * (bitlen z + 1) + 1, fun ctx fr es c h => ?_⟩
  refine (pushList_sp .E (encInt A z) c).mono (fun c' ⟨h1, _⟩ => ?_) (by rw [length_encInt])
    (by rw [length_encInt]; omega)
  refine h.setE h1 ?_
  obtain ⟨_, _, h3, _⟩ := h
  simp [h3]

/-- Push scalar `x`: one pass over the frame (the seek charge) and back. -/
theorem exists_varCode (x : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
      Sp A code c (RepE A ctx fr (fr.getSc x :: es))
        (C * (fr.size + 1)) (c.size + C * (fr.size + 1)) := by
  exact exists_var_bound x

/-- Replace the index `i` on top of the evaluation stack by entry `i` of array `arr`: one pass
over the frame, counting down a copy of `i` (amortised `O(1)` per entry passed). -/
theorem exists_getCode (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (i : ℤ) (c : MCfg A),
      RepE A ctx fr (i :: es) c →
      Sp A code c (RepE A ctx fr ((fr.getAr arr).getD i.toNat 0 :: es))
        (C * (fr.size + bitlen i + 1)) (c.size + C * (fr.size + bitlen i + 1)) := by
  exact exists_get_bound arr

/-- Push the length of array `arr`: one pass over the frame with a binary counter. -/
theorem exists_lenCode (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
      Sp A code c (RepE A ctx fr (((fr.getAr arr).length : ℤ) :: es))
        (C * (fr.size + 1)) (c.size + C * (fr.size + 1)) := by
  exact exists_len_bound arr

/-- **Expressions.** Evaluation of `e` pushes its value, in time `O(fr.size + 1 + costE fr e)`
(one seek per leaf, and the number of leaves is a constant of the program) and `O(fr.size + 1)`
extra space (`exists_bitlen_evalE_le`). Induction on `e` from the four lemmas above and
`exists_binopCode`. -/
theorem exists_evalBinop (op : BinOp) (a b : Expr)
    (ha : ∃ (code : Code A) (C : ℕ),
      ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
        Sp A code c (RepE A ctx fr (evalE fr a :: es))
          (C * (fr.size + 1 + costE fr a)) (c.size + C * (fr.size + 1)))
    (hb : ∃ (code : Code A) (C : ℕ),
      ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
        Sp A code c (RepE A ctx fr (evalE fr b :: es))
          (C * (fr.size + 1 + costE fr b)) (c.size + C * (fr.size + 1))) :
    ∃ (code : Code A) (C : ℕ),
      ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
        Sp A code c (RepE A ctx fr (op.eval (evalE fr a) (evalE fr b) :: es))
          (C * (fr.size + 1 + costE fr a + costE fr b +
            op.cost (bitlen (evalE fr a)) (bitlen (evalE fr b))))
          (c.size + C * (fr.size + 1)) := by
  obtain ⟨ca, Ca, ha⟩ := ha
  obtain ⟨cb, Cb, hb⟩ := hb
  obtain ⟨cop, Cop, hop⟩ := exists_binopCode A op
  obtain ⟨ka, hka⟩ := exists_bitlen_evalE_le a
  obtain ⟨kb, hkb⟩ := exists_bitlen_evalE_le b
  refine ⟨.seq ca (.seq cb cop), Ca + Cb + Cop + Cb * ka + Cop * ka + Cop * kb + ka + kb + 4,
    fun ctx fr es c h => ?_⟩
  set X := fr.size + 1 with hX
  set va := evalE fr a with hva
  set vb := evalE fr b with hvb
  set Ka := ka * X with hKa
  have hua : bitlen va ≤ ka * X := hka fr
  have hub : bitlen vb ≤ kb * X := hkb fr
  have hXpos : 1 ≤ X := by omega
  set C := Ca + Cb + Cop + Cb * ka + Cop * ka + Cop * kb + ka + kb + 4 with hC
  have hS : ∀ n : ℕ, n ≤ C * X → c.size + n ≤ c.size + C * X := fun n hn => by omega
  have h1 := ha ctx fr es c h
  rw [← hX] at h1
  have key : Sp A (.seq ca (.seq cb cop)) c (RepE A ctx fr (op.eval va vb :: es))
      (Ca * (X + costE fr a) + (Cb * (X + costE fr b) +
        Cop * op.cost (bitlen va) (bitlen vb) + 1) + 1) (c.size + C * X) := by
    refine Sp.seq (T₁ := Ca * (X + costE fr a)) (S₁ := c.size + C * X)
      (S₂ := c.size + C * X) (h1.mono (fun c' h => h) le_rfl (hS _ (by
        have : Ca ≤ C := by omega
        nlinarith [Nat.mul_le_mul_right X this]))) (fun c₁ h₁ => ?_) |>.mono
      (fun c' h => h) le_rfl (by simp)
    have hs1 := h.size_push h₁
    rw [← hva] at hs1
    have h2 := hb ctx fr (va :: es) c₁ h₁
    rw [← hX] at h2
    refine Sp.seq (T₁ := Cb * (X + costE fr b)) (S₁ := c.size + C * X)
      (T₂ := Cop * op.cost (bitlen va) (bitlen vb)) (S₂ := c.size + C * X)
      (h2.mono (fun c' h => h) le_rfl (by
        have h3 : Cb * X + bitlen va + 1 + c.size ≤ c.size + C * X := by
          have : (Cb + ka + 1) * X ≤ C * X := Nat.mul_le_mul_right X (by omega)
          nlinarith
        omega)) (fun c₂ h₂ => ?_) |>.mono (fun c' h => h) le_rfl (by simp)
    have hs2 := h₁.size_push h₂
    rw [← hvb] at hs2
    have h3 := hop ctx fr es va vb c₂ h₂
    refine h3.mono (fun c' h => h) le_rfl ?_
    have hcoef : (ka + kb + 2 + Cop * ka + Cop * kb + Cop) * X ≤ C * X :=
      Nat.mul_le_mul_right X (by omega)
    have e1 : Cop * (bitlen va + bitlen vb + 1) ≤ Cop * (ka * X + kb * X + X) :=
      Nat.mul_le_mul_left Cop (by omega)
    nlinarith
  refine key.mono (fun c' h => h) ?_ le_rfl
  have hCa : Ca ≤ C := by omega
  have hCb : Cb ≤ C := by omega
  have hCop : Cop ≤ C := by omega
  set Y := X + costE fr a + costE fr b + op.cost (bitlen va) (bitlen vb) with hY
  have e1 : Ca * (X + costE fr a) ≤ Ca * Y := Nat.mul_le_mul_left Ca (by omega)
  have e2 : Cb * (X + costE fr b) ≤ Cb * Y := Nat.mul_le_mul_left Cb (by omega)
  have e3 : Cop * op.cost (bitlen va) (bitlen vb) ≤ Cop * Y := Nat.mul_le_mul_left Cop (by omega)
  have e4 : (Ca + Cb + Cop + 2) * Y ≤ C * Y := Nat.mul_le_mul_right Y (by omega)
  nlinarith

theorem exists_evalCode (e : Expr) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
      Sp A code c (RepE A ctx fr (evalE fr e :: es))
        (C * (fr.size + 1 + costE fr e)) (c.size + C * (fr.size + 1)) := by
  induction e with
  | const z =>
    obtain ⟨cc, Cc, hc⟩ := exists_constCode A z
    refine ⟨cc, Cc, fun ctx fr es c h => (hc ctx fr es c h).mono (fun c' h => h) ?_ ?_⟩
    · exact Nat.le_mul_of_pos_right _ (by omega)
    · nlinarith [Nat.zero_le (Cc * fr.size)]
  | var x =>
    obtain ⟨cv, Cv, hv⟩ := exists_varCode A x
    refine ⟨cv, Cv, fun ctx fr es c h => (hv ctx fr es c h).mono (fun c' h => h) ?_ le_rfl⟩
    exact Nat.mul_le_mul_left _ (by omega)
  | len arr =>
    obtain ⟨cv, Cv, hv⟩ := exists_lenCode A arr
    refine ⟨cv, Cv, fun ctx fr es c h => (hv ctx fr es c h).mono (fun c' h => h) ?_ le_rfl⟩
    exact Nat.mul_le_mul_left _ (by simp only [costE]; omega)
  | add a b iha ihb =>
    obtain ⟨code, C, hC⟩ := exists_evalBinop A .add a b iha ihb
    refine ⟨code, C, fun ctx fr es c h => (hC ctx fr es c h).mono (fun c' h => h) ?_ le_rfl⟩
    exact Nat.mul_le_mul_left _ (by simp only [costE, BinOp.cost, linCost]; omega)
  | sub a b iha ihb =>
    obtain ⟨code, C, hC⟩ := exists_evalBinop A .sub a b iha ihb
    refine ⟨code, C, fun ctx fr es c h => (hC ctx fr es c h).mono (fun c' h => h) ?_ le_rfl⟩
    exact Nat.mul_le_mul_left _ (by simp only [costE, BinOp.cost, linCost]; omega)
  | lt a b iha ihb =>
    obtain ⟨code, C, hC⟩ := exists_evalBinop A .lt a b iha ihb
    refine ⟨code, C, fun ctx fr es c h => (hC ctx fr es c h).mono (fun c' h => h) ?_ le_rfl⟩
    exact Nat.mul_le_mul_left _ (by simp only [costE, BinOp.cost, linCost]; omega)
  | eq a b iha ihb =>
    obtain ⟨code, C, hC⟩ := exists_evalBinop A .eq a b iha ihb
    refine ⟨code, C, fun ctx fr es c h => (hC ctx fr es c h).mono (fun c' h => h) ?_ le_rfl⟩
    exact Nat.mul_le_mul_left _ (by simp only [costE, BinOp.cost, linCost]; omega)
  | mul a b iha ihb =>
    obtain ⟨code, C, hC⟩ := exists_evalBinop A .mul a b iha ihb
    refine ⟨code, C, fun ctx fr es c h => (hC ctx fr es c h).mono (fun c' h => h) ?_ le_rfl⟩
    exact Nat.mul_le_mul_left _ (by simp only [costE, BinOp.cost, mulCost]; omega)
  | div a b iha ihb =>
    obtain ⟨code, C, hC⟩ := exists_evalBinop A .div a b iha ihb
    refine ⟨code, C, fun ctx fr es c h => (hC ctx fr es c h).mono (fun c' h => h) ?_ le_rfl⟩
    exact Nat.mul_le_mul_left _ (by simp only [costE, BinOp.cost]; omega)
  | mod a b iha ihb =>
    obtain ⟨code, C, hC⟩ := exists_evalBinop A .mod a b iha ihb
    refine ⟨code, C, fun ctx fr es c h => (hC ctx fr es c h).mono (fun c' h => h) ?_ le_rfl⟩
    exact Nat.mul_le_mul_left _ (by simp only [costE, BinOp.cost]; omega)
  | get arr i ih =>
    obtain ⟨ci, Ci, hi⟩ := ih
    obtain ⟨cg, Cg, hg⟩ := exists_getCode A arr
    obtain ⟨ki, hki⟩ := exists_bitlen_evalE_le i
    refine ⟨.seq ci cg, Ci + Cg * (ki + 1) + ki + 3, fun ctx fr es c h => ?_⟩
    set X := fr.size + 1 with hX
    set vi := evalE fr i with hvi
    have hb : bitlen vi ≤ costE fr i := bitlen_evalE_le_costE fr i
    have hu : bitlen vi ≤ ki * X := hki fr
    have hXpos : 1 ≤ X := by omega
    set C := Ci + Cg * (ki + 1) + ki + 3 with hC
    have h1 := hi ctx fr es c h
    rw [← hX] at h1
    have key : Sp A (.seq ci cg) c
        (RepE A ctx fr ((fr.getAr arr).getD vi.toNat 0 :: es))
        (Ci * (X + costE fr i) + Cg * (fr.size + bitlen vi + 1) + 1) (c.size + C * X) := by
      refine Sp.seq (T₁ := Ci * (X + costE fr i)) (T₂ := Cg * (fr.size + bitlen vi + 1))
        (S₁ := c.size + C * X) (S₂ := c.size + C * X)
        (h1.mono (fun c' h => h) le_rfl (by
          have : Ci ≤ C := by omega
          nlinarith [Nat.mul_le_mul_right X this])) (fun c₁ h₁ => ?_) |>.mono
        (fun c' h => h) le_rfl (by simp)
      have hs1 := h.size_push h₁
      rw [← hvi] at hs1
      refine (hg ctx fr es vi c₁ h₁).mono (fun c' h => h) le_rfl ?_
      have e1 : Cg * (fr.size + bitlen vi + 1) ≤ Cg * (X + ki * X) :=
        Nat.mul_le_mul_left Cg (by omega)
      have e2 : (ki + 1 + Cg * (ki + 1)) * X ≤ C * X := Nat.mul_le_mul_right X (by omega)
      nlinarith
    refine key.mono (fun c' h => h) ?_ le_rfl
    have hY : X + costE fr i ≤ X + costE fr (.get arr i) := by simp only [costE]; omega
    have e1 : Ci * (X + costE fr i) ≤ Ci * (X + costE fr (.get arr i)) :=
      Nat.mul_le_mul_left Ci hY
    have e2 : Cg * (fr.size + bitlen vi + 1) ≤ Cg * (X + costE fr (.get arr i)) :=
      Nat.mul_le_mul_left Cg (by simp only [costE] at hY ⊢; omega)
    have hCg : Cg ≤ Cg * (ki + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have e3 : (Ci + Cg + 1) * (X + costE fr (.get arr i)) ≤ C * (X + costE fr (.get arr i)) :=
      Nat.mul_le_mul_right _ (by omega)
    have e4 : 1 ≤ X + costE fr (.get arr i) := by omega
    nlinarith

/-! ### Writing the frame -/

/-- Pop the value `v` and store it in scalar `x` (padding the scalars with zeros up to `x`; the
padding is at most the constant `x`). The frame is rewritten in one pass. -/
theorem exists_storeScCode (x : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (v : ℤ) (c : MCfg A), RepE A ctx fr [v] c →
      Sp A code c (Rep A ctx (fr.setSc x v))
        (C * (fr.size + bitlen v + 1)) (ctx.length + C * (fr.size + bitlen v + 1)) := by
  exact exists_storeSc_bound x

/-- `set`: pop the value `v` and the index `i`, and store `v` at index `i` of array `arr`,
padding with zeros; each padding cell costs one unit (the padding charge of `exec`). -/
theorem exists_setArrCode (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (v i : ℤ) (c : MCfg A), RepE A ctx fr [v, i] c →
      Sp A code c (Rep A ctx (fr.setAr arr (setPad (fr.getAr arr) i.toNat v 0)))
        (C * (fr.size + bitlen i + bitlen v + (i.toNat + 1 - (fr.getAr arr).length) + 1))
        (ctx.length +
          C * (fr.size + bitlen i + bitlen v + (i.toNat + 1 - (fr.getAr arr).length) + 1)) := by
  exact exists_setArr_bound arr

/-- `push`: pop the value `v` and append it to array `arr`. -/
theorem exists_pushArrCode (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (v : ℤ) (c : MCfg A), RepE A ctx fr [v] c →
      Sp A code c (Rep A ctx (fr.setAr arr (fr.getAr arr ++ [v])))
        (C * (fr.size + bitlen v + 1)) (ctx.length + C * (fr.size + bitlen v + 1)) := by
  exact exists_pushArr_bound arr

/-- `pop`: drop the last entry of array `arr`. -/
theorem exists_popArrCode (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (c : MCfg A), Rep A ctx fr c →
      Sp A code c (Rep A ctx (fr.setAr arr (fr.getAr arr).dropLast))
        (C * (fr.size + 1)) (ctx.length + C * (fr.size + 1)) := by
  exact exists_popArr_bound arr

/-- `clear`: empty array `arr`. -/
theorem exists_clearArrCode (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (c : MCfg A), Rep A ctx fr c →
      Sp A code c (Rep A ctx (fr.setAr arr []))
        (C * (fr.size + 1)) (ctx.length + C * (fr.size + 1)) := by
  exact exists_clearArr_bound arr

/-- Pop the value of a condition into `flag 0`. -/
theorem exists_flagCode : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (v : ℤ) (c : MCfg A), RepE A ctx fr [v] c →
      Sp A code c (fun c' => Rep A ctx fr c' ∧ c'.reg.flag 0 = decide (v ≠ 0))
        (C * (bitlen v + 1)) c.size := by
  refine ⟨popFlag, 18, fun ctx fr v c h => ?_⟩
  have hE : c.stk .E = encInt A v := by
    obtain ⟨_, _, h3, _⟩ := h
    simpa using h3
  refine (popFlag_sp c v hE).mono (fun c' ⟨h1, h2⟩ => ⟨h.setE h1 rfl, h2⟩) (by omega) le_rfl


/-- `coin x`: read one coin and store it in scalar `x`. This is the only code that reads a
coin, and it reads exactly one. -/
theorem exists_coinCode (x : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (procs : List (Code A)) (ω : ℕ → Bool) (pos : ℕ) (ctx : List (Sym A)) (fr : Frame)
      (c : MCfg A), Rep A ctx fr c →
      ∃ c' t s, Run procs ω code c pos c' (pos + 1) t s ∧
        Rep A ctx (fr.setSc x (if ω pos then 1 else 0)) c' ∧
        t ≤ C * (fr.size + 1) ∧ s ≤ ctx.length + C * (fr.size + 1) := by
  obtain ⟨cs, C₀, hS⟩ := exists_storeScCode A x
  let wr : Code A := .seq (.ite (fun r => r.flag 0) (pushList .E (encInt A 1))
    (pushList .E (encInt A 0))) cs
  refine ⟨.seq (.coin fun r b => r.setFlag 0 b) wr, 2 * C₀ + 9, ?_⟩
  intro procs ω pos ctx fr c h
  set b := ω pos with hb
  set c₁ : MCfg A := ⟨c.reg.setFlag 0 b, c.stk⟩ with hc₁
  have hR1 : RepE A ctx fr [] c₁ := h
  have hcs : c.size = ctx.length + (fr.size + 1) := by
    have := h.size_eq; have h2 := length_encFrame A fr; simp at this; omega
  have hc1s : c₁.size = c.size := rfl
  have hbv : bitlen (if b then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> simp [bitlen]
  have hrest : Sp A wr c₁ (Rep A ctx (fr.setSc x (if b then 1 else 0)))
      (7 + C₀ * (fr.size + 2)) (ctx.length + (C₀ + 3) * (fr.size + 2)) := by
    have hp : ∀ v : ℤ, (v = 0 ∨ v = 1) → Sp A (pushList .E (encInt A v)) c₁
        (RepE A ctx fr [v]) 5 (c₁.size + 2) := by
      intro v hv
      have hl : (encInt A v).length ≤ 2 := by
        rcases hv with rfl | rfl <;> simp [encInt, bitSym]
      refine (pushList_sp .E (encInt A v) c₁).mono (fun c' ⟨h1, _⟩ => ?_) (by omega)
        (by omega)
      refine hR1.setE h1 ?_
      obtain ⟨_, _, h3, _⟩ := hR1
      simp [h3]
    have hI : Sp A (.ite (fun r => r.flag 0) (pushList .E (encInt A 1))
        (pushList .E (encInt A 0))) c₁ (RepE A ctx fr [if b then 1 else 0]) (5 + 1)
        (c₁.size + 2) := by
      refine Sp.ite ?_ ?_
      · intro hf
        have : b = true := by simpa [hc₁] using hf
        simp only [this, ite_true]; exact hp 1 (Or.inr rfl)
      · intro hf
        have : b = false := by simpa [hc₁] using hf
        simp only [this]; exact hp 0 (Or.inl rfl)
    have hw : ∀ c₂, RepE A ctx fr [if b then 1 else 0] c₂ →
        Sp A cs c₂ (Rep A ctx (fr.setSc x (if b then 1 else 0)))
          (C₀ * (fr.size + 2)) (ctx.length + (C₀ + 3) * (fr.size + 2)) := by
      intro c₂ h2
      refine (hS ctx fr _ c₂ h2).mono (fun c' h => h) ?_ ?_
      · nlinarith [Nat.zero_le C₀]
      · nlinarith [Nat.zero_le C₀]
    exact (Sp.seq (T₁ := 5 + 1) (T₂ := C₀ * (fr.size + 2)) (S₂ := ctx.length + (C₀ + 3) *
      (fr.size + 2)) hI hw).mono (fun c' h => h) (by omega) (by
        rw [max_le_iff]; constructor <;> nlinarith [Nat.zero_le C₀])
  obtain ⟨c₂, t, sp, hr, hq, ht, hsp⟩ := hrest procs ω (pos + 1)
  refine ⟨c₂, 1 + t + 1, max c.size sp, Run.seq (Run.coin _ c pos) hr, hq, ?_, ?_⟩
  · nlinarith
  · rw [max_le_iff]
    constructor
    · nlinarith [Nat.zero_le C₀]
    · nlinarith [Nat.zero_le C₀]

/-! ### Calls -/

/-- Before a call: build the callee frame from the arguments (one seek per argument, plus the
size of what is copied), move the caller frame onto `L`, and install the callee frame on `R`. -/
theorem exists_callPreCode (args arrArgs : List ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (c : MCfg A), Rep A ctx fr c →
      Sp A code c (Rep A ((encFrame A fr).reverse ++ ctx) (calleeFrame fr args arrArgs))
        (C * (fr.size + (calleeFrame fr args arrArgs).size + 1))
        (ctx.length + C * (fr.size + (calleeFrame fr args arrArgs).size + 1)) := by
  exact exists_callPre_bound args arrArgs

/-- After a call: extract the results from the callee's final frame `ofr`, discard it, move the
caller frame back from `L`, and store the results.

Generalised (2026-11-27, hypothesis added) — the original statement was false: the caller frame
is stored reversed on `L` and not delimited from the cells below it, so for arbitrary `ctx` two
different pairs `(fr, ctx)` give the same `L` (e.g. `rets = arrRets = []`, `fr₁ = ⟨[0], []⟩`,
`ctx = []` against `fr₂ = ⟨[], []⟩`, `ctx = [pos]`). The added hypothesis `ctx = [] ∨ ctx` starts
with the `endF` of the next saved frame is what the simulation supplies: `sim_exec` starts with
`ctx = []`, and `exists_callPreCode` extends `ctx` by `(encFrame fr).reverse`, which starts with
`endF` (only the last cell of `encFrame` is an `endF`). It is the weakest hypothesis under which
the delimiter is the next `endF` (`CtxOK`). `sim_exec` (`Sim.lean`) must carry it. -/
theorem exists_callPostCode (rets arrRets : List ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr ofr : Frame) (c : MCfg A),
      (ctx = [] ∨ ctx.head? = some Sym.endF) →
      Rep A ((encFrame A fr).reverse ++ ctx) ofr c →
      Sp A code c (Rep A ctx (retFrame fr ofr rets arrRets))
        (C * (fr.size + ofr.size + 1)) (ctx.length + C * (fr.size + ofr.size + 1)) := by
  obtain ⟨code, C, hb⟩ := exists_callPost_bound (A := A) rets arrRets
  exact ⟨code, C, fun ctx fr ofr c hc h => hb ctx (CtxOK.of_or hc) fr ofr c h⟩

/-! ### The AKS machine as a subroutine: one tape is two stacks -/

/-- The tape symbol stored in a stack cell. -/
def symG : Sym A → A.Γ
  | .aks g _ => g
  | _ => default

/-- Stacks `aL i`, `aR i` represent tape `i` of the `KTM` configuration `kc`: `aR i` holds the
cells from the head rightwards, `aL i` the cells to the left of the head (nearest first), cells
beyond the stacks are blank, the cell with index `0` carries the origin mark; the register
holds the state. -/
def TapesRep (kc : A.Cfg) (c : MCfg A) : Prop :=
  c.reg.q = kc.q ∧ ∀ i : Fin A.k,
    (∀ j : ℕ, ((c.stk (.aR i))[j]?.map (symG A)).getD default = kc.tape i (kc.head i + j)) ∧
    (∀ j : ℕ, ((c.stk (.aL i))[j]?.map (symG A)).getD default = kc.tape i (kc.head i - 1 - j)) ∧
    (∀ j : ℕ, ∀ x, (c.stk (.aR i))[j]? = some x → ∃ g, x = .aks g (decide (kc.head i + j = 0))) ∧
    (∀ j : ℕ, ∀ x, (c.stk (.aL i))[j]? = some x →
      ∃ g, x = .aks g (decide (kc.head i - 1 - j = 0)))

/-- **`KTM` → `SM` embedding (one tape = two stacks).** There is code that runs the machine `A`
(fed the constant coin `false`) from a representation of its initial configuration until it
halts: `O(1)` stack operations per transition (pop the `k` scanned cells, apply `δ`, push the
written cells, shift one cell between the two halves of each tape that moves, creating a blank
at a stack bottom), so time `O(t + 1)` and extra space `O(S_A + 1)`. The other stacks are not
touched. -/
theorem exists_ktmCode : ∃ (code : Code A) (C : ℕ),
    ∀ (n t : ℕ) (c : MCfg A), A.Halted (A.cfg n (fun _ => false) t) →
      TapesRep A (A.initCfg n) c →
      ∀ (procs : List (Code A)) (ω : ℕ → Bool) (pos : ℕ),
        ∃ c' T S, Run procs ω code c pos c' pos T S ∧
          TapesRep A (A.cfg n (fun _ => false) t) c' ∧
          (∀ k, (∀ i, k ≠ .aL i ∧ k ≠ .aR i) → c'.stk k = c.stk k) ∧
          T ≤ C * (t + 1) ∧
          (S : ℕ∞) ≤ c.size + C * (A.space n (fun _ => false) + 1) := by
  sorry

/-- The charge of `primeTest` dominates the cost of the AKS machine of classical input C8
(`AKSMachineSpec`: `C · (log₂ n)^11 + C` transitions, `C · (log₂ n)^7 + C` cells), since
`log₂ n ≤ bitlen n`. -/
theorem logb_le_bitlen (n : ℕ) (hn : 2 ≤ n) : Real.logb 2 n ≤ (bitlen (n : ℤ) : ℝ) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_natCast]
  have h := Nat.lt_size_self n
  have : bitlen (n : ℤ) = Nat.size n := by simp [bitlen]
  rw [this]
  exact_mod_cast h.le

/-- **`primeTest`.** Replace the top `v` of the evaluation stack by `1` if `v` is a prime and
`0` otherwise, at the charge of `exec`: time `O((bitlen v + 1)^11)`, extra space
`O((bitlen v + 1)^7)`. For `v < 2` the answer is immediate. Otherwise: write `v` most significant
bit first on the input tape of `A` (stack `aR kin`, origin mark on the first cell), run
`exists_ktmCode`, walk the output tape back to the origin mark and read the answer
(`KTM.Outputs`), then empty the tape stacks (their total length is at most the running time of
`A`). The bounds are `AKSMachineSpec` with `logb 2 v ≤ bitlen v`. -/
theorem exists_primeCode (hA : AKSMachineSpec A) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (v : ℤ) (c : MCfg A),
      RepE A ctx fr (v :: es) c →
      Sp A code c (RepE A ctx fr ((if v.toNat.Prime ∧ 0 ≤ v then 1 else 0) :: es))
        (C * (bitlen v + 1) ^ 11) (c.size + C * (bitlen v + 1) ^ 7) := by
  sorry

/-! ### Input and output -/

/-- **Input-decode phase.** From the initial configuration (the bits of `N` on `inp`, least
significant on top) build the main frame `⟨[N], []⟩` on `R`, in `O(|N| + 1)` time and space.
This is the `|N|` term of `compile`. -/
theorem exists_initCode : ∃ (code : Code A) (C : ℕ),
    ∀ (N : ℕ) (c : MCfg A),
      c.stk = (fun k => if k = .inp then (Nat.bits N).map (bitSym A) else []) →
      Sp A code c (Rep A [] ⟨[(N : ℤ)], []⟩) (C * (Nat.size N + 1)) (C * (Nat.size N + 1)) := by
  have hWI : (Stk.inp : Stk A) ≠ .W 0 := by simp
  have hWR : (Stk.W 0 : Stk A) ≠ .R := by simp
  refine ⟨.seq (pushList .R [.pos, .endL, .endF])
    (.seq (moveAll .inp (.W 0)) (moveAll (.W 0) .R)), 40, fun N c hc => ?_⟩
  set n := (Nat.bits N).length with hn
  have hn2 : n = Nat.size N := hn.trans (Nat.size_eq_bits_len N)
  have hcs : c.size = n := by
    unfold SM.Cfg.size
    rw [hc]
    have : ∀ x : Stk A, ((if x = Stk.inp then (Nat.bits N).map (bitSym A) else []) :
        List (Sym A)).length = if x = .inp then (Nat.bits N).length else 0 := by
      intro x; split_ifs <;> simp
    simp [this, hn]
  have hinp : c.stk .inp = (Nat.bits N).map (bitSym A) := by rw [hc]; simp
  have hp := pushList_sp .R ([.pos, .endL, .endF] : List (Sym A)) c
  have key : Sp A (.seq (pushList .R [.pos, .endL, .endF])
      (.seq (moveAll .inp (.W 0)) (moveAll (.W 0) .R))) c (Rep A [] ⟨[(N : ℤ)], []⟩)
      (7 + (5 * n + 8 + (5 * n + 8) + 1) + 1)
      (max (c.size + 3) (max (c.size + 3) (c.size + 3))) := by
    refine Sp.seq (T₁ := 7) (S₁ := c.size + 3) (T₂ := 5 * n + 8 + (5 * n + 8) + 1)
      (S₂ := max (c.size + 3) (c.size + 3)) (hp.mono (fun c' h => h) (by simp) (by simp))
      (fun c₁ ⟨h1a, h1b⟩ => ?_) |>.mono (fun c' h => h) le_rfl le_rfl
    have h1b' : c₁.size = c.size + 3 := by simpa using h1b
    have hI1 : c₁.stk .inp = (Nat.bits N).map (bitSym A) := by
      rw [h1a]; simp [hinp]
    have h2 := moveAll_sp (.inp : Stk A) (.W 0) hWI _ c₁ hI1
    refine Sp.seq (T₁ := 5 * n + 8) (S₁ := c₁.size) (T₂ := 5 * n + 8)
      (S₂ := c.size + 3) (h2.mono (fun c' h => h) (by simp [hn]) le_rfl)
      (fun c₂ ⟨h2a, h2b⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
    have hW2 : c₂.stk (.W 0) = ((Nat.bits N).map (bitSym A)).reverse := by
      rw [h2a, h1a]; simp [hc]
    have h3 := moveAll_sp (.W 0) (.R : Stk A) hWR _ c₂ rfl
    refine (h3.mono (fun c₃ ⟨h3a, h3b⟩ => ?_) (by rw [hW2]; simp [hn]) (by omega))
    have hR2 : c₂.stk .R = [.pos, .endL, .endF] := by rw [h2a, h1a]; simp [hc]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h3a]
      simp [hW2, hR2, encFrame, encList, encInt, signSym]
    · simp [h3a, h2a, h1a, hc]
    · simp [h3a, h2a, h1a, hc]
    · intro i
      by_cases hi : i = 0
      · subst hi; simp [h3a]
      · simp [h3a, h2a, h1a, hc, hi]
    · intro i; simp [h3a, h2a, h1a, hc]
    · simp [h3a, h2a, h1a, hc]
    · simp [h3a, h2a, h1a, hc]
  exact key.mono (fun c' h => h) (by omega) (by omega)

/-- **Output phase.** Write `encodeOut` of array `0` of the final main frame on the output
stack (first symbol on top), in `O(fr.size + 1)` time and space. -/
theorem exists_outCode : ∃ (code : Code A) (C : ℕ),
    ∀ (fr : Frame) (c : MCfg A), Rep A [] fr c →
      Sp A code c (fun c' => c'.stk .out = (encodeOut (fr.getAr 0)).map Sym.o)
        (C * (fr.size + 1)) (C * (fr.size + 1)) := by
  exact exists_out_bound

end Compile

end IntegerFactorization.Model
