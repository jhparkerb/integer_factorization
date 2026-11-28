import IntegerFactorization.Model.Compile.ArithMain

/-!
# Long division: the pure part

Restoring long division on bit lists (paper §2.1, schoolbook division with remainder; the
stack-level subroutine is in `DivModStage.lean`), the sign conventions of `Int.ediv`/`Int.emod`,
and the cost estimate `divCost`.

`bval` reads a bit list most significant bit first. `divRounds Y R as` runs the rounds of the
algorithm from the remainder `R` (with `R < 2 Y`), shifting in the bits `as` one by one, and
returns the final remainder and the quotient bits produced.
-/

namespace IntegerFactorization.Model

namespace Compile

/-- A list of bits, most significant first, as a number. -/
def bval (l : List Bool) : ℕ := l.foldl (fun n b => 2 * n + b.toNat) 0

/-- One round of restoring division: subtract `Y` from `R` when possible; the quotient bit says
whether it was. -/
def divStep (Y R : ℕ) : ℕ × Bool := if Y ≤ R then (R - Y, true) else (R, false)

/-- The rounds: after each round, shift in the next bit of the dividend. -/
def divRounds (Y : ℕ) : ℕ → List Bool → ℕ × List Bool
  | R, [] => ((divStep Y R).1, [(divStep Y R).2])
  | R, a :: as =>
    ((divRounds Y (2 * (divStep Y R).1 + a.toNat) as).1,
      (divStep Y R).2 :: (divRounds Y (2 * (divStep Y R).1 + a.toNat) as).2)

/-- Correctness of the rounds: remainder `< Y`, one quotient bit per round, and
`R 2^|as| + as = Y q + r`. -/
theorem divRounds_spec (Y R : ℕ) (hY : Y ≠ 0) (hR : R < 2 * Y) (as : List Bool) :
    (divRounds Y R as).1 < Y ∧ (divRounds Y R as).2.length = as.length + 1 ∧
      Y * bval (divRounds Y R as).2 + (divRounds Y R as).1 = R * 2 ^ as.length + bval as := by
  sorry

/-- The bits of `X`, most significant first, read back. -/
theorem bval_bits (X : ℕ) : bval (Nat.bits X).reverse = X := by
  sorry

/-- Splitting a bit list. -/
theorem bval_take_drop (l : List Bool) (p : ℕ) :
    bval l = bval (l.take p) * 2 ^ (l.length - p) + bval (l.drop p) := by
  sorry

/-- A bit list below `2 ^ length`. -/
theorem bval_lt (l : List Bool) : bval l < 2 ^ l.length := by
  sorry

/-- Number of bits of the top part of `X`: normalized again. -/
theorem bits_bval_take (X p : ℕ) (hp : p ≤ X.size) :
    (Nat.bits (bval ((Nat.bits X).reverse.take p))).reverse = (Nat.bits X).reverse.take p := by
  sorry

/-- A bit list with leading zeros, as a number and its normalized bits. -/
theorem map_bitSym_eq {A : KTM} (ws : List Bool) :
    ws.map (bitSym A) = List.replicate (ws.length - (bval ws).size) (Sym.b0) ++
      (bitsL A (bval ws)).reverse := by
  sorry

/-- The value of the fix-up stage, from the natural quotient `q` and remainder `r` of the
magnitudes (`Y = |b| ≠ 0`), the signs of `a`, `b` being `fa`, `fb`. -/
def fixZ (op : BinOp) (fa fb : Bool) (Y q r : ℕ) : ℤ :=
  match op with
  | .div => vsg (xor fa fb) (q + if fa && decide (r ≠ 0) then 1 else 0)
  | _ => if fa && decide (r ≠ 0) then ((Y - r : ℕ) : ℤ) else (r : ℤ)

/-- The value of the case `b = 0`. -/
def zeroZ (op : BinOp) (fa : Bool) (X : ℕ) : ℤ :=
  match op with
  | .div => 0
  | _ => vsg fa X

/-- `Int.ediv`/`Int.emod` through the magnitudes. -/
theorem eval_eq_fixZ (op : BinOp) (hop : op = .div ∨ op = .mod) (a b : ℤ) (hb : b ≠ 0) :
    op.eval a b = fixZ op (decide (a < 0)) (decide (b < 0)) b.natAbs
      (a.natAbs / b.natAbs) (a.natAbs % b.natAbs) := by
  sorry

theorem eval_zero (op : BinOp) (hop : op = .div ∨ op = .mod) (a : ℤ) :
    op.eval a 0 = zeroZ op (decide (a < 0)) a.natAbs := by
  sorry

/-- The cost of the algorithm is within a constant of `divCost`. -/
theorem cost_le_divCost (la lb : ℕ) :
    (la - lb + 1) * (lb + 3) + la + lb + 4 ≤ 6 * divCost la lb := by
  sorry

end Compile

end IntegerFactorization.Model
