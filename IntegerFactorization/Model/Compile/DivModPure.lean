import IntegerFactorization.Model.Compile.ArithMain
import IntegerFactorization.Model.Compile.ArithMul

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

theorem bval_foldl (n : ℕ) (l : List Bool) :
    l.foldl (fun n b => 2 * n + b.toNat) n = n * 2 ^ l.length + bval l := by
  induction l generalizing n with
  | nil => simp [bval]
  | cons x l ih =>
    have h1 := ih (2 * n + x.toNat)
    have h2 := ih (2 * 0 + x.toNat)
    simp only [bval, List.foldl_cons, List.length_cons] at h1 h2 ⊢
    rw [h1, h2, pow_succ]
    ring

theorem bval_nil : bval [] = 0 := rfl

theorem bval_cons (x : Bool) (l : List Bool) : bval (x :: l) = x.toNat * 2 ^ l.length + bval l := by
  have := bval_foldl x.toNat l
  simp only [bval, List.foldl_cons] at this ⊢
  rw [← this]; simp

theorem bval_append (l₁ l₂ : List Bool) :
    bval (l₁ ++ l₂) = bval l₁ * 2 ^ l₂.length + bval l₂ := by
  simp only [bval, List.foldl_append]
  exact bval_foldl _ _

theorem bval_snoc (l : List Bool) (x : Bool) : bval (l ++ [x]) = 2 * bval l + x.toNat := by
  rw [bval_append]; simp [bval]; ring

theorem bval_replicate_false (k : ℕ) : bval (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, bval_cons, ih]; simp

theorem divStep_lt (Y R : ℕ) (hR : R < 2 * Y) : (divStep Y R).1 < Y := by
  unfold divStep; split_ifs <;> omega

theorem divStep_eq (Y R : ℕ) : R = Y * (divStep Y R).2.toNat + (divStep Y R).1 := by
  unfold divStep; split_ifs with h <;> simp; omega

/-- Correctness of the rounds: remainder `< Y`, one quotient bit per round, and
`R 2^|as| + as = Y q + r`. -/
theorem divRounds_spec (Y R : ℕ) (hR : R < 2 * Y) (as : List Bool) :
    (divRounds Y R as).1 < Y ∧ (divRounds Y R as).2.length = as.length + 1 ∧
      Y * bval (divRounds Y R as).2 + (divRounds Y R as).1 = R * 2 ^ as.length + bval as := by
  induction as generalizing R with
  | nil =>
    simp only [divRounds, List.length_nil, List.length_singleton, pow_zero, bval_nil]
    refine ⟨divStep_lt Y R hR, trivial, ?_⟩
    have := divStep_eq Y R
    rw [bval_cons]; simp only [List.length_nil, pow_zero, bval_nil]
    nlinarith only [this]
  | cons a as ih =>
    have hlt := divStep_lt Y R hR
    obtain ⟨h1, h2, h3⟩ := ih (2 * (divStep Y R).1 + a.toNat) (by cases a <;> simp <;> omega)
    simp only [divRounds, List.length_cons]
    refine ⟨h1, by rw [h2], ?_⟩
    rw [bval_cons, bval_cons, h2, pow_succ]
    have := divStep_eq Y R
    set b := (divStep Y R).2.toNat
    set r := (divStep Y R).1
    set w := bval (divRounds Y (2 * r + a.toNat) as).2
    set rr := (divRounds Y (2 * r + a.toNat) as).1
    have e1 : Y * (b * (2 ^ as.length * 2) + w) + rr = 2 * Y * b * 2 ^ as.length +
        (Y * w + rr) := by ring
    rw [e1, h3, this]
    ring

/-- The bits of `X`, most significant first, read back. -/
theorem bval_bits (X : ℕ) : bval (Nat.bits X).reverse = X := by
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    by_cases hX : X = 0
    · subst hX; simp [bval]
    · rw [bits_eq_cons X hX, List.reverse_cons, bval_snoc, ih (X / 2) (by omega)]
      have := digit_eq X
      omega

/-- Splitting a bit list. -/
theorem bval_take_drop (l : List Bool) (p : ℕ) :
    bval l = bval (l.take p) * 2 ^ (l.length - p) + bval (l.drop p) := by
  conv_lhs => rw [← List.take_append_drop p l]
  rw [bval_append, List.length_drop]

/-- A bit list below `2 ^ length`. -/
theorem bval_lt (l : List Bool) : bval l < 2 ^ l.length := by
  induction l with
  | nil => simp [bval]
  | cons x l ih =>
    rw [bval_cons, List.length_cons, pow_succ]
    cases x <;> simp <;> omega

theorem bval_pos_of_head (l : List Bool) (h : l.head? = some true) : bval l ≠ 0 := by
  cases l with
  | nil => simp at h
  | cons x l =>
    simp at h; subst h
    rw [bval_cons]; simp

theorem bits_of_normal (ws : List Bool) (h : ∀ b, ws.head? = some b → b = true) :
    (Nat.bits (bval ws)).reverse = ws := by
  induction ws using List.reverseRecOn with
  | nil => simp [bval]
  | append_singleton l x ih =>
    rw [bval_snoc]
    by_cases hl : l = []
    · subst hl
      have : x = true := h x (by simp)
      subst this
      simp [bval]
    · have hh : ∀ b, l.head? = some b → b = true := by
        intro b hb
        apply h
        cases l with
        | nil => exact absurd rfl hl
        | cons y l => simpa using hb
      have hne : bval l ≠ 0 := by
        apply bval_pos_of_head
        cases l with
        | nil => exact absurd rfl hl
        | cons y l => simp [hh y rfl]
      have := Nat.bits_append_bit (bval l) x (fun h0 => absurd h0 hne)
      have e : 2 * bval l + x.toNat = Nat.bit x (bval l) := by
        cases x <;> simp [Nat.bit]
      rw [e, this, List.reverse_cons, ih hh]

theorem head_rev_bits (X : ℕ) (hX : X ≠ 0) : (Nat.bits X).reverse.head? = some true := by
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    rw [bits_eq_cons X hX, List.reverse_cons]
    by_cases h1 : X / 2 = 0
    · have hd : X % 2 = 1 := by omega
      simp [h1, hd]
    · have hne : (Nat.bits (X / 2)).reverse ≠ [] := by
        rw [Ne, List.reverse_eq_nil_iff, bits_eq_cons _ h1]; simp
      rw [List.head?_append_of_ne_nil _ hne]
      exact ih _ (by omega) h1

/-- Number of bits of the top part of `X`: normalized again. -/
theorem bits_bval_take (X p : ℕ) (hp : p ≤ X.size) :
    (Nat.bits (bval ((Nat.bits X).reverse.take p))).reverse = (Nat.bits X).reverse.take p := by
  apply bits_of_normal
  intro b hb
  by_cases hX : X = 0
  · subst hX; simp at hb
  · have hp0 : p ≠ 0 := by
      rintro rfl; simp at hb
    have hlen : 0 < (Nat.bits X).reverse.length := by
      rw [List.length_reverse, Nat.size_eq_bits_len]
      exact Nat.size_pos.2 (by omega)
    have : ((Nat.bits X).reverse.take p).head? = (Nat.bits X).reverse.head? := by
      cases hl : (Nat.bits X).reverse with
      | nil => rw [hl] at hlen; simp at hlen
      | cons y l =>
        cases p with
        | zero => exact absurd rfl hp0
        | succ p => simp
    rw [this, head_rev_bits X hX] at hb
    simpa using hb.symm

theorem exists_strip (ws : List Bool) :
    ∃ (k : ℕ) (ws' : List Bool), ws = List.replicate k false ++ ws' ∧
      ∀ b, ws'.head? = some b → b = true := by
  induction ws with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons x l ih =>
    cases x with
    | true => exact ⟨0, true :: l, rfl, by simp⟩
    | false =>
      obtain ⟨k, ws', h1, h2⟩ := ih
      exact ⟨k + 1, ws', by rw [h1]; simp [List.replicate_succ], h2⟩

/-- A bit list with leading zeros, as a number and its normalized bits. -/
theorem map_bitSym_eq {A : KTM} (ws : List Bool) :
    ws.map (bitSym A) = List.replicate (ws.length - (bval ws).size) (Sym.b0) ++
      (bitsL A (bval ws)).reverse := by
  obtain ⟨k, ws', h1, h2⟩ := exists_strip ws
  have hv : bval ws = bval ws' := by
    rw [h1, bval_append, bval_replicate_false]; simp
  have hb := bits_of_normal ws' h2
  have hsz : (bval ws).size = ws'.length := by
    rw [hv, ← Nat.size_eq_bits_len]
    have := congrArg List.length hb
    simpa using this
  have hlen : ws.length - (bval ws).size = k := by
    rw [hsz, h1]; simp
  rw [hlen]
  have : (bitsL A (bval ws)).reverse = ws'.map (bitSym A) := by
    rw [hv]; unfold bitsL; rw [← List.map_reverse, hb]
  rw [this]
  conv_lhs => rw [h1]
  simp [List.map_replicate, bitSym]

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

/-- `Int.ediv`/`Int.emod` by a positive natural number, through the magnitude. -/
theorem ediv_emod_nat (a : ℤ) (Y : ℕ) (hY : Y ≠ 0) :
    a / (Y : ℤ) = (if 0 ≤ a then ((a.natAbs / Y : ℕ) : ℤ) else
      -((a.natAbs / Y + (if a.natAbs % Y = 0 then 0 else 1) : ℕ) : ℤ)) ∧
    a % (Y : ℤ) = (if 0 ≤ a ∨ a.natAbs % Y = 0 then ((a.natAbs % Y : ℕ) : ℤ) else
      ((Y - a.natAbs % Y : ℕ) : ℤ)) := by
  have hXe : (a.natAbs : ℤ) = Y * ((a.natAbs / Y : ℕ) : ℤ) + ((a.natAbs % Y : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod a.natAbs Y).symm
  have hr : a.natAbs % Y < Y := Nat.mod_lt _ (by omega)
  have ha := Int.natAbs_eq a
  have hpos : (0 : ℤ) < Y := by omega
  generalize a.natAbs / Y = q at *
  generalize a.natAbs % Y = r at *
  by_cases ha0 : 0 ≤ a
  · simp only [ha0, true_or, ↓reduceIte]
    rw [Int.ediv_emod_unique hpos]
    have : (a.natAbs : ℤ) = a := by omega
    refine ⟨?_, by omega, by omega⟩
    nlinarith
  · by_cases hr0 : r = 0
    · simp only [ha0, hr0, or_true, ↓reduceIte, Nat.add_zero, Nat.cast_zero]
      subst hr0
      simp only [Nat.cast_zero, add_zero] at hXe
      rw [Int.ediv_emod_unique hpos]
      have : (a.natAbs : ℤ) = -a := by omega
      refine ⟨?_, by omega, by omega⟩
      nlinarith
    · simp only [ha0, hr0, or_self, ↓reduceIte]
      rw [Int.ediv_emod_unique hpos]
      have : (a.natAbs : ℤ) = -a := by omega
      refine ⟨?_, by omega, by omega⟩
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      nlinarith

/-- `Int.ediv`/`Int.emod` through the magnitudes. -/
theorem eval_eq_fixZ (op : BinOp) (hop : op = .div ∨ op = .mod) (a b : ℤ) (hb : b ≠ 0) :
    op.eval a b = fixZ op (decide (a < 0)) (decide (b < 0)) b.natAbs
      (a.natAbs / b.natAbs) (a.natAbs % b.natAbs) := by
  have hY : b.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hb
  obtain ⟨h1, h2⟩ := ediv_emod_nat a b.natAbs hY
  have e1 : a / b = (if b < 0 then -(a / (b.natAbs : ℤ)) else a / (b.natAbs : ℤ)) := by
    by_cases hb0 : b < 0
    · have : b = -(b.natAbs : ℤ) := by omega
      rw [ite_eq_left hb0]; conv_lhs => rw [this]
      exact Int.ediv_neg _ _
    · have : b = (b.natAbs : ℤ) := by omega
      rw [ite_eq_right hb0]; conv_lhs => rw [this]
  have e2 : a % b = a % (b.natAbs : ℤ) := by
    by_cases hb0 : b < 0
    · have : b = -(b.natAbs : ℤ) := by omega
      conv_lhs => rw [this]
      exact Int.emod_neg _ _
    · have : b = (b.natAbs : ℤ) := by omega
      conv_lhs => rw [this]
  generalize a.natAbs / b.natAbs = q at *
  generalize a.natAbs % b.natAbs = r at *
  rcases hop with rfl | rfl
  · simp only [BinOp.eval, fixZ, e1, h1]
    by_cases ha0 : a < 0
    · have ha1 : ¬ 0 ≤ a := by omega
      by_cases hb0 : b < 0 <;> by_cases hr0 : r = 0 <;> simp [ha0, ha1, hb0, hr0, vsg]
    · have ha1 : 0 ≤ a := by omega
      by_cases hb0 : b < 0 <;> by_cases hr0 : r = 0 <;> simp [ha0, ha1, hb0, hr0, vsg]
  · simp only [BinOp.eval, fixZ, e2, h2]
    by_cases ha0 : a < 0
    · have ha1 : ¬ 0 ≤ a := by omega
      by_cases hr0 : r = 0 <;> simp [ha0, ha1, hr0]
    · have ha1 : 0 ≤ a := by omega
      by_cases hr0 : r = 0 <;> simp [ha0, ha1, hr0]
theorem eval_zero (op : BinOp) (hop : op = .div ∨ op = .mod) (a : ℤ) :
    op.eval a 0 = zeroZ op (decide (a < 0)) a.natAbs := by
  rcases hop with rfl | rfl
  · simp [BinOp.eval, zeroZ]
  · simp [BinOp.eval, zeroZ, vsg_self]

/-- The cost of the algorithm is within a constant of `divCost`. -/
theorem cost_le_divCost (la lb : ℕ) :
    (la - lb + 1) * (lb + 3) + la + lb + 4 ≤ 8 * divCost la lb := by
  unfold divCost mulCost
  rcases le_total lb la with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : lb + d - lb + 1 = d + 1 := by omega
    rw [e]
    rcases le_total ((lb + d + 1) * (lb + 1)) ((d + 1) * (lb + 1) + (lb + d) + lb + 1) with
      hh | hh
    · rw [min_eq_left hh]; nlinarith
    · rw [min_eq_right hh]; nlinarith
  · have e : la - lb + 1 = 1 := by omega
    rw [e]
    rcases le_total ((la + 1) * (lb + 1)) (1 * (lb + 1) + la + lb + 1) with hh | hh
    · rw [min_eq_left hh]; nlinarith
    · rw [min_eq_right hh]; nlinarith

end Compile

end IntegerFactorization.Model
