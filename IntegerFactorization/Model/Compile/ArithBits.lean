import IntegerFactorization.Model.Compile.ArithZip

/-!
# Digit-serial addition and subtraction: the pure semantics

`addSpec`/`subSpec` are zip steps (`ArithZip.lean`) on magnitudes stored least significant bit
first as `bitSym` cells. The carry/borrow lives in `flag 3`, the loop condition in `flag 0`,
the output bit is left in `buf 0`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- The magnitude `n` as stack cells, least significant bit first. -/
def bitsL (A : KTM) (n : ℕ) : List (Sym A) := (Nat.bits n).map (bitSym A)

/-- Is the cell the bit `1`? (`none` and anything else count as `0`.) -/
def isOne : Option (Sym A) → Bool
  | some .b1 => true
  | _ => false

theorem bits_eq_cons (n : ℕ) (hn : n ≠ 0) :
    Nat.bits n = decide (n % 2 = 1) :: Nat.bits (n / 2) := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : m ≠ 0 := by omega
    rw [Nat.bit0_bits m hm]
    have : (2 * m) % 2 = 0 := by omega
    have h2 : 2 * m / 2 = m := by omega
    simp [this, h2]
  · rw [Nat.bit1_bits]
    have : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    simp [this, h2]

theorem bitsL_zero : bitsL A 0 = [] := by simp [bitsL]

theorem bitsL_cons (n : ℕ) (hn : n ≠ 0) :
    bitsL A n = bitSym A (decide (n % 2 = 1)) :: bitsL A (n / 2) := by
  simp [bitsL, bits_eq_cons n hn]

theorem head_bitsL (n : ℕ) : isOne (A := A) (bitsL A n).head? = decide (n % 2 = 1) := by
  by_cases hn : n = 0
  · subst hn; simp [bitsL_zero, isOne]
  · rw [bitsL_cons n hn]
    cases h : decide (n % 2 = 1) <;> simp [isOne, bitSym]

theorem isSome_head_bitsL (n : ℕ) : (bitsL A n).head?.isSome = decide (n ≠ 0) := by
  by_cases hn : n = 0
  · subst hn; simp [bitsL_zero]
  · rw [bitsL_cons n hn]; simp [hn]

theorem tail_bitsL (n : ℕ) : (bitsL A n).tail = bitsL A (n / 2) := by
  by_cases hn : n = 0
  · subst hn; simp [bitsL_zero]
  · rw [bitsL_cons n hn]; rfl

/-! ### Addition -/

/-- Ripple-carry addition step: carry in `flag 3`, output bit in `buf 0`, `flag 0` = continue. -/
def addStep (r : Reg A) : Reg A :=
  let x := isOne (r.buf 0)
  let y := isOne (r.buf 1)
  let c := r.flag 3
  let cont := (r.buf 0).isSome || (r.buf 1).isSome || c
  (((r.setBuf 0 (if cont then some (bitSym A (xor (xor x y) c)) else none)).setFlag 3
    ((x && y) || (c && xor x y))).setFlag 0 cont)

/-- The zip specification of addition. -/
def addSpec : ZSpec A where
  step := addStep
  oz := fun r => r.buf 0
  ot := fun _ => none

/-- The register after one addition step on the heads of `bitsL X`, `bitsL Y`. -/
theorem addReg_facts (X Y : ℕ) (r : Reg A) :
    let r1 := zipReg addSpec r (bitsL A X).head? (bitsL A Y).head?
    let x := decide (X % 2 = 1)
    let y := decide (Y % 2 = 1)
    let c := r.flag 3
    let cont := decide (X ≠ 0) || decide (Y ≠ 0) || c
    r1.flag 0 = cont ∧ r1.flag 3 = ((x && y) || (c && xor x y)) ∧
      r1.buf 0 = (if cont then some (bitSym A (xor (xor x y) c)) else none) ∧
      (∀ i : Fin 8, i ≠ 0 → i ≠ 3 → r1.flag i = r.flag i) ∧ r1.q = r.q ∧ r1.rd = r.rd := by
  intro r1 x y c cont
  have h1 := head_bitsL (A := A) X
  have h2 := head_bitsL (A := A) Y
  have h3 := isSome_head_bitsL (A := A) X
  have h4 := isSome_head_bitsL (A := A) Y
  simp only [r1, zipReg, addSpec, addStep, Reg.setBuf, Reg.setFlag]
  refine ⟨?_, ?_, ?_, ?_, trivial, trivial⟩
  · simp [h1, h2, h3, h4, cont, c]
  · simp [h1, h2, h3, h4, c, x, y]
  · simp [h1, h2, h3, h4, c, x, y, cont]
  · intro i hi0 hi3
    simp [Function.update_of_ne hi0, Function.update_of_ne hi3]

theorem size_half (X : ℕ) : X.size = (X / 2).size + (if X = 0 then 0 else 1) := by
  by_cases hX : X = 0
  · subst hX; simp
  · rw [← Nat.size_eq_bits_len, ← Nat.size_eq_bits_len, bits_eq_cons X hX]; simp [hX]

theorem digit_eq (X : ℕ) : X = 2 * (X / 2) + (decide (X % 2 = 1)).toNat := by
  by_cases h : X % 2 = 1 <;> simp [h] <;> omega

theorem add_digit (X Y : ℕ) (c : Bool) (hN : X + Y + c.toNat ≠ 0) :
    bitsL A (X + Y + c.toNat) = bitSym A (xor (xor (decide (X % 2 = 1)) (decide (Y % 2 = 1))) c) ::
      bitsL A (X / 2 + Y / 2 + ((decide (X % 2 = 1) && decide (Y % 2 = 1)) ||
        (c && xor (decide (X % 2 = 1)) (decide (Y % 2 = 1)))).toNat) := by
  rw [bitsL_cons _ hN]
  have key : decide ((X + Y + c.toNat) % 2 = 1) =
        xor (xor (decide (X % 2 = 1)) (decide (Y % 2 = 1))) c ∧
      (X + Y + c.toNat) / 2 = X / 2 + Y / 2 + ((decide (X % 2 = 1) && decide (Y % 2 = 1)) ||
        (c && xor (decide (X % 2 = 1)) (decide (Y % 2 = 1)))).toNat := by
    rcases Nat.mod_two_eq_zero_or_one X with hx | hx <;>
      rcases Nat.mod_two_eq_zero_or_one Y with hy | hy <;> cases c <;> simp [hx, hy] <;> omega
  rw [key.1, key.2]

theorem add_sem_aux (N : ℕ) : ∀ (X Y : ℕ) (r : Reg A), X + Y + (r.flag 3).toNat = N →
    ∃ res, (∀ n, res.iters ≤ n → zipSem addSpec n (bitsL A X) (bitsL A Y) r = some res) ∧
      res.xs = [] ∧ res.ys = [] ∧ res.ts = [] ∧ res.zs = bitsL A N ∧ res.r.flag 3 = false ∧
      res.r.flag 0 = false ∧ RSame (fun i => i ≠ 0 ∧ i ≠ 3) (fun _ => False) r res.r ∧
      res.iters ≤ max X.size Y.size + 2 ∧ (X = 0 → Y = 0 → res.iters ≤ 1 + (r.flag 3).toNat) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro X Y r hN
    obtain ⟨hf0, hf3, hb0, hfi, hq, hrd⟩ := addReg_facts (A := A) X Y r
    have hxs := size_half X
    have hys := size_half Y
    have hXs0 : X = 0 → (X / 2).size = 0 := fun h => by simp [h]
    have hYs0 : Y = 0 → (Y / 2).size = 0 := fun h => by simp [h]
    obtain ⟨r1, hr1⟩ : ∃ r1, r1 = zipReg addSpec r (bitsL A X).head? (bitsL A Y).head? := ⟨_, rfl⟩
    rw [← hr1] at hf0 hf3 hb0 hfi hq hrd
    have hrs : RSame (fun i : Fin 8 => i ≠ 0 ∧ i ≠ 3) (fun _ => False) r r1 :=
      ⟨fun i hi => hfi i hi.1 hi.2, fun _ h => h.elim, hq, hrd⟩
    by_cases hstop : X = 0 ∧ Y = 0 ∧ r.flag 3 = false
    · obtain ⟨rfl, rfl, hc⟩ := hstop
      have hf0' : r1.flag 0 = false := by rw [hf0]; simp [hc]
      have hz : ∀ n, 1 ≤ n → zipSem addSpec n (bitsL A 0) (bitsL A 0) r =
          some ⟨(bitsL A 0).tail, (bitsL A 0).tail, (addSpec.oz r1).toList,
            (addSpec.ot r1).toList, r1, 1⟩ := by
        intro n hn
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp only [zipSem, ← hr1, hf0', Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨(bitsL A 0).tail, (bitsL A 0).tail, (addSpec.oz r1).toList,
        (addSpec.ot r1).toList, r1, 1⟩, hz, ?_, ?_, rfl, ?_, ?_, hf0', hrs, ?_, ?_⟩
      · simp [bitsL_zero]
      · simp [bitsL_zero]
      · have : r1.buf 0 = none := by rw [hb0]; simp [hc]
        simp [addSpec, this, bitsL_zero, hc, ← hN]
      · rw [hf3]; simp [hc]
      · simp
      · intro _ _; simp
    · have hcont : r1.flag 0 = true := by
        rw [hf0]
        by_cases hx : X = 0 <;> by_cases hy : Y = 0 <;> simp_all
      have hN0 : X + Y + (r.flag 3).toNat ≠ 0 := by
        intro h; apply hstop
        cases hc : r.flag 3 <;> simp [hc] at h ⊢ <;> omega
      have hdig := add_digit (A := A) X Y (r.flag 3) hN0
      have hN' : X / 2 + Y / 2 + (r1.flag 3).toNat < N := by
        rw [hf3]
        rcases Nat.mod_two_eq_zero_or_one X with hx | hx <;>
          rcases Nat.mod_two_eq_zero_or_one Y with hy | hy <;>
          cases hc : r.flag 3 <;> simp [hx, hy, hc] at hN hN0 ⊢ <;> omega
      obtain ⟨s, hs, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9⟩ :=
        ih _ hN' (X / 2) (Y / 2) r1 rfl
      refine ⟨⟨s.xs, s.ys, (addSpec.oz r1).toList ++ s.zs, (addSpec.ot r1).toList ++ s.ts,
        s.r, s.iters + 1⟩, ?_, hs1, hs2, ?_, ?_, hs5, hs6, hrs.trans ?_, ?_, ?_⟩
      · intro n hn
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by dsimp only at hn; omega⟩
        have := hs k (by dsimp only at hn; omega)
        simp only [zipSem, ← hr1, hcont, ↓reduceIte, tail_bitsL, this, Option.map_some]
      · simp [addSpec, hs3]
      · have hcont' : (decide (X ≠ 0) || decide (Y ≠ 0) || r.flag 3) = true := hf0 ▸ hcont
        have hb0' : r1.buf 0 = some (bitSym A (xor (xor (decide (X % 2 = 1))
            (decide (Y % 2 = 1))) (r.flag 3))) := by
          rw [hb0]; simp only [hcont', ↓reduceIte]
        simp only [addSpec, hb0', Option.toList_some, List.singleton_append]
        rw [hs4, ← hN, hdig, hf3]
      · exact hs7
      · dsimp only
        by_cases hx : X = 0 <;> by_cases hy : Y = 0
        · have hc : r.flag 3 = true := by
            by_contra h; exact hstop ⟨hx, hy, by simpa using h⟩
          have h9 := hs9 (by simp [hx]) (by simp [hy])
          have hf3' : r1.flag 3 = false := by rw [hf3]; simp [hx, hy]
          simp [hf3'] at h9
          simp [hx, hy]; omega
        · have a := hXs0 hx
          have h8 := hs8
          simp only [hx, hy, ↓reduceIte] at hxs hys
          omega
        · have a := hYs0 hy
          have h8 := hs8
          simp only [hx, hy, ↓reduceIte] at hxs hys
          omega
        · have h8 := hs8
          simp only [hx, hy, ↓reduceIte] at hxs hys
          omega
      · dsimp only
        intro hx hy
        have hc : r.flag 3 = true := by
          by_contra h; exact hstop ⟨hx, hy, by simpa using h⟩
        have h9 := hs9 (by simp [hx]) (by simp [hy])
        have hf3' : r1.flag 3 = false := by rw [hf3]; simp [hx, hy]
        simp [hf3'] at h9
        simp [hc]; omega


/-! ### Subtraction -/

/-- The `n` low digits of `v`, least significant first. -/
def digs : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, v => decide (v % 2 = 1) :: digs n (v / 2)

/-- `digs` as stack cells. -/
def digsL (A : KTM) (n v : ℕ) : List (Sym A) := (digs n v).map (bitSym A)

theorem digsL_succ (n v : ℕ) :
    digsL A (n + 1) v = bitSym A (decide (v % 2 = 1)) :: digsL A n (v / 2) := rfl

theorem digs_size (X : ℕ) : digs X.size X = Nat.bits X := by
  induction X using Nat.strong_induction_on with
  | _ X ih =>
    by_cases hX : X = 0
    · subst hX; simp [digs]
    · have h := size_half X
      simp only [hX, ↓reduceIte] at h
      rw [h, digs, bits_eq_cons X hX, ih (X / 2) (by omega)]

theorem bitsL_eq_digsL (X : ℕ) : bitsL A X = digsL A X.size X := by
  simp [bitsL, digsL, digs_size]

theorem head_digsL (m x : ℕ) (hx : x < 2 ^ m) :
    isOne (A := A) (digsL A m x).head? = decide (x % 2 = 1) := by
  cases m with
  | zero => simp at hx; subst hx; simp [digsL, digs, isOne]
  | succ m => simp only [digsL_succ]; cases h : decide (x % 2 = 1) <;> simp [isOne, bitSym]

theorem isSome_head_digsL (m x : ℕ) : (digsL A m x).head?.isSome = decide (m ≠ 0) := by
  cases m <;> simp [digsL_succ, digsL, digs]

theorem tail_digsL (m x : ℕ) : (digsL A m x).tail = digsL A (m - 1) (x / 2) := by
  cases m <;> simp [digsL_succ, digsL, digs]

/-- Ripple-borrow subtraction step: borrow in `flag 3`, output bit in `buf 0`, `flag 0` =
continue (while a digit remains). -/
def subStep (r : Reg A) : Reg A :=
  let x := isOne (r.buf 0)
  let y := isOne (r.buf 1)
  let b := r.flag 3
  let cont := (r.buf 0).isSome || (r.buf 1).isSome
  (((r.setBuf 0 (if cont then some (bitSym A (xor (xor x y) b)) else none)).setFlag 3
    ((!x && y) || (!(xor x y) && b))).setFlag 0 cont)

/-- The zip specification of subtraction. -/
def subSpec : ZSpec A where
  step := subStep
  oz := fun r => r.buf 0
  ot := fun _ => none

theorem subReg_facts (m m' x y : ℕ) (hx : x < 2 ^ m) (hy : y < 2 ^ m') (r : Reg A) :
    let r1 := zipReg subSpec r (digsL A m x).head? (digsL A m' y).head?
    let xb := decide (x % 2 = 1)
    let yb := decide (y % 2 = 1)
    let b := r.flag 3
    let cont := decide (m ≠ 0) || decide (m' ≠ 0)
    r1.flag 0 = cont ∧ r1.flag 3 = ((!xb && yb) || (!(xor xb yb) && b)) ∧
      r1.buf 0 = (if cont then some (bitSym A (xor (xor xb yb) b)) else none) ∧
      (∀ i : Fin 8, i ≠ 0 → i ≠ 3 → r1.flag i = r.flag i) ∧ r1.q = r.q ∧ r1.rd = r.rd := by
  intro r1 xb yb b cont
  have h1 := head_digsL (A := A) m x hx
  have h2 := head_digsL (A := A) m' y hy
  have h3 := isSome_head_digsL (A := A) m x
  have h4 := isSome_head_digsL (A := A) m' y
  simp only [r1, zipReg, subSpec, subStep, Reg.setBuf, Reg.setFlag]
  refine ⟨?_, ?_, ?_, ?_, trivial, trivial⟩
  · simp [h1, h2, h3, h4, cont]
  · simp [h1, h2, h3, h4, xb, yb, b]
  · simp [h1, h2, h3, h4, xb, yb, cont, b]
  · intro i hi0 hi3
    simp [Function.update_of_ne hi0, Function.update_of_ne hi3]

theorem sub_arith (X' Y' P' : ℕ) (x y b : Bool) (hX : 2 * X' + x.toNat < 2 * P')
    (hY : 2 * Y' + y.toNat < 2 * P') :
    (if (2 * Y' + y.toNat) + b.toNat ≤ 2 * X' + x.toNat then
        (2 * X' + x.toNat) - (2 * Y' + y.toNat) - b.toNat
      else 2 * P' + (2 * X' + x.toNat) - (2 * Y' + y.toNat) - b.toNat) =
      2 * (if Y' + ((!x && y) || (!(xor x y) && b)).toNat ≤ X' then
        X' - Y' - ((!x && y) || (!(xor x y) && b)).toNat
        else P' + X' - Y' - ((!x && y) || (!(xor x y) && b)).toNat) +
        (xor (xor x y) b).toNat ∧
    decide (X' < Y' + ((!x && y) || (!(xor x y) && b)).toNat) =
      decide ((2 * X' + x.toNat) < (2 * Y' + y.toNat) + b.toNat) := by
  cases x <;> cases y <;> cases b <;>
    simp (config := { failIfUnchanged := false }) [Bool.toNat] at hX hY ⊢ <;>
    split_ifs <;> omega

theorem digit_mk (W : ℕ) (d : Bool) :
    decide ((2 * W + d.toNat) % 2 = 1) = d ∧ (2 * W + d.toNat) / 2 = W := by
  cases d <;> simp [Bool.toNat] <;> omega

/-- The value of the `n` low digits of `X - Y - b`, with the borrow wrapping around. -/
def subVal (n X Y b : ℕ) : ℕ := if Y + b ≤ X then X - Y - b else 2 ^ n + X - Y - b

theorem sub_sem_aux (N : ℕ) : ∀ (m m' x y : ℕ) (r : Reg A), m + m' = N → x < 2 ^ m →
    y < 2 ^ m' →
    ∃ res, (∀ n, res.iters ≤ n → zipSem subSpec n (digsL A m x) (digsL A m' y) r = some res) ∧
      res.xs = [] ∧ res.ys = [] ∧ res.ts = [] ∧
      res.zs = digsL A (max m m') (subVal (max m m') x y (r.flag 3).toNat) ∧
      res.r.flag 3 = decide (x < y + (r.flag 3).toNat) ∧
      res.r.flag 0 = false ∧ RSame (fun i => i ≠ 0 ∧ i ≠ 3) (fun _ => False) r res.r ∧
      res.iters ≤ max m m' + 1 := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro m m' x y r hN hx hy
    obtain ⟨hf0, hf3, hb0, hfi, hq, hrd⟩ := subReg_facts (A := A) m m' x y hx hy r
    obtain ⟨r1, hr1⟩ : ∃ r1, r1 = zipReg subSpec r (digsL A m x).head? (digsL A m' y).head? :=
      ⟨_, rfl⟩
    rw [← hr1] at hf0 hf3 hb0 hfi hq hrd
    have hrs : RSame (fun i : Fin 8 => i ≠ 0 ∧ i ≠ 3) (fun _ => False) r r1 :=
      ⟨fun i hi => hfi i hi.1 hi.2, fun _ h => h.elim, hq, hrd⟩
    by_cases hstop : m = 0 ∧ m' = 0
    · obtain ⟨rfl, rfl⟩ := hstop
      have hx0 : x = 0 := by simpa using hx
      have hy0 : y = 0 := by simpa using hy
      subst hx0 hy0
      have hf0' : r1.flag 0 = false := by rw [hf0]; simp
      have hz : ∀ n, 1 ≤ n → zipSem subSpec n (digsL A 0 0) (digsL A 0 0) r =
          some ⟨(digsL A 0 0).tail, (digsL A 0 0).tail, (subSpec.oz r1).toList,
            (subSpec.ot r1).toList, r1, 1⟩ := by
        intro n hn
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        simp only [zipSem, ← hr1, hf0', Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨(digsL A 0 0).tail, (digsL A 0 0).tail, (subSpec.oz r1).toList,
        (subSpec.ot r1).toList, r1, 1⟩, hz, ?_, ?_, rfl, ?_, ?_, hf0', hrs, ?_⟩
      · simp [digsL, digs]
      · simp [digsL, digs]
      · have : r1.buf 0 = none := by rw [hb0]; simp
        simp [subSpec, this, digsL, digs]
      · rw [hf3]; cases r.flag 3 <;> simp
      · simp
    · have hcont : r1.flag 0 = true := by
        rw [hf0]; by_cases hm : m = 0 <;> by_cases hm' : m' = 0 <;> simp_all
      have hmax : max (m - 1) (m' - 1) + 1 = max m m' := by omega
      have hN' : (m - 1) + (m' - 1) < N := by omega
      have hx' : x / 2 < 2 ^ (m - 1) := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hx; subst hx; simp
        · have : 2 ^ m = 2 * 2 ^ (m - 1) := by
            rw [← pow_succ']; congr 1; omega
          omega
      have hy' : y / 2 < 2 ^ (m' - 1) := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · subst h; simp at hy; subst hy; simp
        · have : 2 ^ m' = 2 * 2 ^ (m' - 1) := by
            rw [← pow_succ']; congr 1; omega
          omega
      obtain ⟨s, hs, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ :=
        ih _ hN' (m - 1) (m' - 1) (x / 2) (y / 2) r1 rfl hx' hy'
      have hcont' : (decide (m ≠ 0) || decide (m' ≠ 0)) = true := hf0 ▸ hcont
      have hb0' : r1.buf 0 = some (bitSym A (xor (xor (decide (x % 2 = 1))
          (decide (y % 2 = 1))) (r.flag 3))) := by
        rw [hb0]; simp only [hcont', ↓reduceIte]
      have hXlt : x < 2 ^ max m m' :=
        lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
      have hYlt : y < 2 ^ max m m' :=
        lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
      have hP : 2 ^ max m m' = 2 * 2 ^ max (m - 1) (m' - 1) := by
        rw [← hmax, pow_succ]; ring
      have hXd := digit_eq x
      have hYd := digit_eq y
      have key := sub_arith (x / 2) (y / 2) (2 ^ max (m - 1) (m' - 1))
        (decide (x % 2 = 1)) (decide (y % 2 = 1)) (r.flag 3) (by omega) (by omega)
      have hV : subVal (max (m - 1) (m' - 1) + 1) x y (r.flag 3).toNat =
          2 * subVal (max (m - 1) (m' - 1)) (x / 2) (y / 2) (r1.flag 3).toNat +
            (xor (xor (decide (x % 2 = 1)) (decide (y % 2 = 1))) (r.flag 3)).toNat := by
        unfold subVal
        rw [hf3, pow_succ, mul_comm (2 ^ _) 2]
        have h1 := key.1
        rw [← hXd, ← hYd] at h1
        exact h1
      refine ⟨⟨s.xs, s.ys, (subSpec.oz r1).toList ++ s.zs, (subSpec.ot r1).toList ++ s.ts,
        s.r, s.iters + 1⟩, ?_, hs1, hs2, ?_, ?_, ?_, hs6, hrs.trans hs7, ?_⟩
      · intro n hn
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by dsimp only at hn; omega⟩
        have := hs k (by dsimp only at hn; omega)
        simp only [zipSem, ← hr1, hcont, ↓reduceIte, tail_digsL, this, Option.map_some]
      · simp [subSpec, hs3]
      · simp only [subSpec, hb0', Option.toList_some, List.singleton_append, hs4]
        rw [← hmax, digsL_succ, hV, (digit_mk _ _).1, (digit_mk _ _).2]
      · rw [hs5]
        have h2 := key.2
        rw [← hXd, ← hYd, ← hf3] at h2
        exact h2
      · dsimp only; omega

/-- Subtraction of the magnitudes `X`, `Y` (normalized lists). -/
theorem sub_sem (X Y : ℕ) (r : Reg A) :
    ∃ res, (∀ n, res.iters ≤ n → zipSem subSpec n (bitsL A X) (bitsL A Y) r = some res) ∧
      res.xs = [] ∧ res.ys = [] ∧ res.ts = [] ∧
      res.zs = digsL A (max X.size Y.size) (subVal (max X.size Y.size) X Y (r.flag 3).toNat) ∧
      res.r.flag 3 = decide (X < Y + (r.flag 3).toNat) ∧
      res.r.flag 0 = false ∧ RSame (fun i => i ≠ 0 ∧ i ≠ 3) (fun _ => False) r res.r ∧
      res.iters ≤ max X.size Y.size + 1 := by
  simp only [bitsL_eq_digsL]
  exact sub_sem_aux _ _ _ _ _ r rfl (Nat.lt_size_self X) (Nat.lt_size_self Y)

end Compile

end IntegerFactorization.Model
