import IntegerFactorization.Model.Compile.DivModPure

/-!
# Long division on the work stacks (paper §2.1: division with remainder, cost `divCost`)

Plan of the subroutine for `a / b`, `a % b` (`Int.ediv`/`Int.emod`), after `prepCode` has
unpacked `|a|` onto `W 2` and `|b|` onto `W 1` (least significant bit on top, signs in flags
`1`, `2`):

* `b = 0` (`W 1` empty): `a / 0 = 0`, `a % 0 = a` (`zeroCode`).
* otherwise `mainCode`: reverse `|a|` onto `W 3` (most significant bit on top), put the
  sentinel `endL` on `E` (the quotient bits are pushed above it), **preload** the top
  `min(|a|, |b|)` bits into the remainder `W 2` (a lock-step zip of `W 3` with `W 1` minus its
  least significant bit: the divisor counts, and is echoed back through `W 0`); then run
  `la - lb + 1` **rounds**: subtract `W 1` from `W 2` by a zip over the sentinel-guarded
  `W 3`, echoing the divisor digits onto `W 0`; if there is a borrow, add the divisor back
  (second zip, echo again); move the new remainder and divisor back; push the quotient bit onto
  `E`; shift the next bit of the dividend into the remainder. Finally the sign fix-ups of
  `Int.ediv`/`Int.emod` for negative `a` (`q + 1` and `|b| - r` when the remainder is nonzero)
  are done by `addCore` on the magnitudes (`fixZ`).

Flags: `0` loop condition, `1`, `2` signs of `a`, `b`, `3` borrow/carry, `4` sign for `finish`,
`5` internal to `addCore`, `6` (low bit of the divisor / quotient nonzero), `7` strip result.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-! ### The codes -/

/-- Flag `f` := whether stack `k` is nonempty (the stack is unchanged). -/
def peekNZ (k : Stk A) (f : Fin 8) : Code A :=
  .seq (.pop k fun r y => r.setBuf 0 y)
    (.seq (condPush k fun r => r.buf 0) (.op fun r => r.setFlag f (r.buf 0).isSome))

/-- Subtraction with the digits of the second operand echoed onto `T`. -/
def subEcho : ZSpec A where
  step := subStep
  oz := fun r => r.buf 0
  ot := fun r => r.buf 1

/-- Addition with the digits of the second operand echoed onto `T`. -/
def addEcho : ZSpec A where
  step := addStep
  oz := fun r => r.buf 0
  ot := fun r => r.buf 1

/-- Preloading: the loop continues while both cells exist; the cell of `Y` is pushed onto `Z`
(also in the last iteration), the cell of `X` onto `T`. -/
def preSpec : ZSpec A where
  step := fun r => r.setFlag 0 ((r.buf 0).isSome && (r.buf 1).isSome)
  oz := fun r => r.buf 1
  ot := fun r => r.buf 0

/-- Strip the leading zeros on top of `Z` (flag `fnz`: something is left). -/
def stripCode (Z : Stk A) (fnz : Fin 8) : Code A :=
  .seq (.op fun r => r.setFlag 0 true) (stripLoop Z fnz)

/-- Move cells from `src` to `dst` down to the sentinel `endL`, and discard the sentinel. -/
def moveS (src dst : Stk A) : Code A :=
  .seq (moveUntil src dst isEndL) (.pop src fun r _ => r)

/-- No borrow: the quotient bit is `1`, the difference is the new remainder. -/
def acceptBr : Code A :=
  .seq (moveS (.W 3) (.W 2)) (.seq (moveAll (.W 0) (.W 1)) (.push .E fun _ => bitSym A true))

/-- Borrow: add the divisor back; the quotient bit is `0`. -/
def rejectBr : Code A :=
  .seq (moveS (.W 3) (.W 2)) (.seq (moveAll (.W 0) (.W 1))
    (.seq (.op fun r => r.setFlag 3 false) (.seq (.push (.W 3) fun _ => .endL)
      (.seq (zipRunCode (.W 2) (.W 1) (.W 3) (.W 0) addEcho)
        (.seq (.pop (.W 3) fun r _ => r) (.seq (stripCode (.W 3) 7)
          (.seq (moveS (.W 3) (.W 2)) (.seq (moveAll (.W 0) (.W 1))
            (.push .E fun _ => bitSym A false)))))))))

/-- One round: compare-and-subtract the divisor `W 1` from the remainder `W 2`. -/
def roundCode : Code A :=
  .seq (.op fun r => r.setFlag 3 false) (.seq (.push (.W 3) fun _ => .endL)
    (.seq (zipRunCode (.W 2) (.W 1) (.W 3) (.W 0) subEcho)
      (.seq (stripCode (.W 3) 7) (.ite (fun r => r.flag 3) rejectBr acceptBr))))

/-- Shift the next dividend bit (top of `W 3`) into the remainder `W 2`. -/
def shiftCode : Code A :=
  .seq (.pop (.W 3) fun r y => r.setBuf 0 y)
    (.seq (.pop (.W 2) fun r y => r.setBuf 1 y)
      (.seq (condPush (.W 2) fun r => r.buf 1)
        (.ite (fun r => isB0 (r.buf 0) && (r.buf 1).isNone) (.op id)
          (.push (.W 2) fun r => (r.buf 0).getD .b0))))

/-- The loop body: shift, round, look at the remaining dividend bits. -/
def loopBody : Code A := .seq shiftCode (.seq roundCode (peekNZ (.W 3) 0))

/-- All rounds. -/
def loopCode : Code A :=
  .seq roundCode (.seq (peekNZ (.W 3) 0) (.while (fun r => r.flag 0) loopBody))

/-- Preload the top bits of the dividend `W 3` into the remainder `W 2`, counting with the
divisor `W 1` (its low bit is parked in flag `6`). -/
def preCode : Code A :=
  .seq (.pop (.W 1) fun r y => r.setBuf 0 y)
    (.seq (.op fun r => r.setFlag 6 (isOne (r.buf 0)))
      (.seq (zipRunCode (.W 1) (.W 3) (.W 2) (.W 0) preSpec)
        (.seq (moveAll (.W 0) (.W 1)) (.push (.W 1) fun r => bitSym A (r.flag 6)))))

/-- Fix-up for `mod`. -/
def modFinal : Code A :=
  .seq (dropThrough .E isEndL)
    (.seq (peekNZ (.W 2) 7)
      (.seq (.op fun r => (r.setFlag 1 (r.flag 1 && r.flag 7)).setFlag 2 false)
        (.seq (.ite (fun r => r.flag 1) (.op id) (dropAll (.W 1))) addCore)))

/-- Fix-up for `div`. -/
def divFinal : Code A :=
  .seq (moveUntil .E (.W 0) isEndL) (.seq (.pop .E fun r _ => r)
    (.seq (stripCode (.W 0) 7) (.seq (.op fun r => r.setFlag 6 (r.flag 7))
      (.seq (peekNZ (.W 2) 7) (.seq (dropAll (.W 2)) (.seq (dropAll (.W 1))
        (.seq (.ite (fun r => r.flag 1 && r.flag 7) (.push (.W 1) fun _ => bitSym A true) (.op id))
          (.seq (moveAll (.W 0) (.W 2))
            (.seq (.op fun r => (r.setFlag 1 (xor (r.flag 1) (r.flag 2) &&
                (r.flag 6 || (r.flag 1 && r.flag 7)))).setFlag 2
                (xor (r.flag 1) (r.flag 2) && (r.flag 6 || (r.flag 1 && r.flag 7))))
              addCore)))))))))

/-- Fix-up code of the main case. -/
def finalCode : BinOp → Code A
  | .div => divFinal
  | _ => modFinal

/-- The case `b ≠ 0`. -/
def mainCode (op : BinOp) : Code A :=
  .seq (moveAll (.W 2) (.W 3)) (.seq (.push .E fun _ => .endL)
    (.seq preCode (.seq loopCode (finalCode op))))

/-- The case `b = 0`. -/
def zeroCode : BinOp → Code A
  | .div => .seq (dropAll (.W 2)) (.seq (.op fun r => (r.setFlag 1 false).setFlag 2 false) addCore)
  | _ => addCore

/-- Integer division and modulus on the evaluation stack. -/
def divModCode (op : BinOp) : Code A :=
  .seq (prepCode false) (.seq (peekNZ (.W 1) 7)
    (.ite (fun r => r.flag 7) (mainCode op) (zeroCode op)))

/-! ### Loop states -/

/-- The loop state: quotient bits `qs` (most significant first) on `E` above the sentinel, the
divisor on `W 1`, the remainder `R` on `W 2`, the rest `as` of the dividend on `W 3`
(most significant bit on top); `base` accounts for all other cells. -/
def LS (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R : ℕ) (qs as : List Bool)
    (c : MCfg A) : Prop :=
  c.stk .E = qs.reverse.map (bitSym A) ++ .endL :: rest ∧ c.stk (.W 0) = [] ∧
    c.stk (.W 1) = bitsL A Y ∧ c.stk (.W 2) = bitsL A R ∧ c.stk (.W 3) = as.map (bitSym A) ∧
    c.reg.flag 1 = fa ∧ c.reg.flag 2 = fb ∧
    c.size = base + qs.length + Y.size + R.size + as.length

/-! ### Stage lemmas -/

theorem peekNZ_sp (k : Stk A) (f : Fin 8) (c : MCfg A) :
    Sp A (peekNZ k f) c (fun c' => c'.stk = c.stk ∧ c'.reg.flag f = (c.stk k).head?.isSome ∧
      (∀ i, i ≠ f → c'.reg.flag i = c.reg.flag i) ∧ c'.size = c.size) 10 (c.size + 1) := by
  sorry

/-- One round: the divisor is subtracted from the remainder when possible (`divStep`). -/
theorem round_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R : ℕ) (qs as : List Bool)
    (c : MCfg A) (h : LS rest base fa fb Y R qs as c) :
    Sp A roundCode c (fun c' => LS rest base fa fb Y (divStep Y R).1
        (qs ++ [(divStep Y R).2]) as c' ∧ Fr c c')
      (150 * (max R.size Y.size + 2)) (c.size + 4 * (max R.size Y.size + 3)) := by
  sorry

/-- Shift the next bit of the dividend into the remainder. -/
theorem shift_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R : ℕ) (qs : List Bool)
    (a : Bool) (as : List Bool) (c : MCfg A) (h : LS rest base fa fb Y R qs (a :: as) c) :
    Sp A shiftCode c (fun c' => LS rest base fa fb Y (2 * R + a.toNat) qs as c' ∧ Fr c c')
      12 (c.size + 1) := by
  sorry

/-- All rounds (induction on the remaining dividend bits). -/
theorem loop_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y : ℕ) (qs : List Bool) :
    ∀ (as : List Bool) (R : ℕ) (c : MCfg A), R < 2 * Y →
    LS rest base fa fb Y R qs as c →
    Sp A loopCode c (fun c' => LS rest base fa fb Y (divRounds Y R as).1
        (qs ++ (divRounds Y R as).2) [] c' ∧ Fr c c')
      (200 * ((as.length + 1) * (Y.size + 3)) + 20)
      (c.size + as.length + 1 + 4 * (Y.size + 4)) := by
  sorry

/-- The state before the preload. -/
def PreIn (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (X Y : ℕ) (c : MCfg A) : Prop :=
  c.stk .E = .endL :: rest ∧ c.stk (.W 0) = [] ∧ c.stk (.W 1) = bitsL A Y ∧
    c.stk (.W 2) = [] ∧ c.stk (.W 3) = (bitsL A X).reverse ∧ c.reg.flag 1 = fa ∧
    c.reg.flag 2 = fb ∧ c.size = base + Y.size + X.size

/-- Preloading the top `min |X| |Y|` bits of the dividend. -/
theorem pre_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (X Y : ℕ) (hY : Y ≠ 0)
    (c : MCfg A) (h : PreIn rest base fa fb X Y c) :
    Sp A preCode c (fun c' => LS rest base fa fb Y
        (bval ((Nat.bits X).reverse.take (min X.size Y.size))) []
        ((Nat.bits X).reverse.drop (min X.size Y.size)) c' ∧ Fr c c')
      (30 * (Y.size + 2)) (c.size + 2 * (Y.size + 2)) := by
  sorry

/-- The fix-up for `mod`. -/
theorem modFinal_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R : ℕ) (qs : List Bool)
    (hY : Y ≠ 0) (hR : R < Y) (c : MCfg A) (h : LS rest base fa fb Y R qs [] c) :
    Sp A modFinal c (fun c' => CoreOut rest (fixZ .mod fa fb Y (bval qs) R) c c'
      (4 * Y.size + 5)) (300 * (qs.length + Y.size + 3))
      (c.size + 6 * (qs.length + Y.size + 3)) := by
  sorry

/-- The fix-up for `div`. -/
theorem divFinal_sp (rest : List (Sym A)) (base : ℕ) (fa fb : Bool) (Y R : ℕ) (qs : List Bool)
    (hY : Y ≠ 0) (hR : R < Y) (c : MCfg A) (h : LS rest base fa fb Y R qs [] c) :
    Sp A divFinal c (fun c' => CoreOut rest (fixZ .div fa fb Y (bval qs) R) c c'
      (4 * qs.length + 9)) (300 * (qs.length + Y.size + 3))
      (c.size + 6 * (qs.length + Y.size + 3)) := by
  sorry

/-- The case `b ≠ 0`. -/
theorem main_sp (op : BinOp) (hop : op = .div ∨ op = .mod) (rest : List (Sym A)) (fa fb : Bool)
    (X Y : ℕ) (hY : Y ≠ 0) (c : MCfg A) (hI : CoreIn rest X Y fa fb c) :
    Sp A (mainCode op) c (fun c' => CoreOut rest (fixZ op fa fb Y (X / Y) (X % Y)) c c'
      (12 * (X.size + Y.size + 4)))
      (400 * ((X.size - Y.size + 1) * (Y.size + 3) + X.size + Y.size + 4))
      (c.size + 12 * (X.size + Y.size + 4)) := by
  sorry

/-- The case `b = 0`. -/
theorem zero_sp (op : BinOp) (hop : op = .div ∨ op = .mod) (rest : List (Sym A)) (fa : Bool)
    (X : ℕ) (hX : fa = true → X ≠ 0) (c : MCfg A) (hI : CoreIn rest X 0 fa false c) :
    Sp A (zeroCode op) c (fun c' => CoreOut rest (zeroZ op fa X) c c' (4 * X.size + 5))
      (200 * (X.size + 2)) (c.size + 4 * X.size + 6) := by
  sorry

end Compile

end IntegerFactorization.Model
