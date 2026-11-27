import Mathlib.Analysis.SpecialFunctions.Log.Base
import IntegerFactorization.Sec6.Leaf.Regs

/-!
# The leaf `perfPow` (PDF §2.1, perfect-power extraction) as a frame-local RAM program

Scalars `0 n, 1 b, 2 pw, 3 k, 4 h, 5 t, 6 x, 7 y, 8 p, 9 i, 10 s, 11 spare`; array `0` is the
output `[m, k]`. `b` is the bit length of `n`. For `k = 2, …, b + 1` the program finds
`x = ⌊n^{1/k}⌋` by descending over the `h = ⌈b / k⌉` bits (`t = 2^{h-1-s}`), computing each
power `y^k` by `k` multiplications; if `x^k = n` it records `[x, k]`. As `k` increases, the last
record has the largest exponent.
-/

namespace IntegerFactorization.Leaf.PerfPow

open Model

abbrev V (x : ℕ) : Expr := .var x
abbrev C (z : ℤ) : Expr := .const z

/-- `p := y^k` by `k` multiplications (loop counter `i`). -/
def powS (y : ℕ) : Stmt :=
  .seq (.assign 8 (C 1)) (forS 9 (C 0) (V 3) (.assign 8 (.mul (V 8) (V y))))

/-- One bit of the root: try `y := x + t`; keep it if `y^k ≤ n`; halve `t`. -/
def bitBody : Stmt :=
  .seq (.assign 7 (.add (V 6) (V 5)))
    (.seq (powS 7)
      (.seq (.ite (.lt (V 8) (.add (V 0) (C 1))) (.assign 6 (V 7)) .skip)
        (.assign 5 (.div (V 5) (C 2)))))

/-- The test of the exponent `k`. -/
def kBody : Stmt :=
  .seq (.assign 4 (.div (.sub (.add (V 1) (V 3)) (C 1)) (V 3)))
    (.seq (.assign 5 (C 1))
      (.seq (forS 9 (C 1) (V 4) (.assign 5 (.mul (V 5) (C 2))))
        (.seq (.assign 6 (C 0))
          (.seq (forS 10 (C 0) (V 4) bitBody)
            (.seq (powS 6)
              (.ite (.eq (V 8) (V 0))
                (.seq (.clear 0) (.seq (.push 0 (V 6)) (.push 0 (V 3)))) .skip))))))

/-- `b := bit length of n`, `pw := 2^b`. -/
def bLoop : Stmt :=
  .seq (.assign 1 (C 0)) (.seq (.assign 2 (C 1))
    (.while (.lt (V 2) (.add (V 0) (C 1)))
      (.seq (.assign 2 (.mul (V 2) (C 2))) (.assign 1 (.add (V 1) (C 1))))))

/-- The loop over the exponents. -/
def kLoop : Stmt := forS 3 (C 2) (.add (V 1) (C 2)) kBody

/-- Everything after the initialisation. -/
def restS : Stmt := .seq (.push 0 (V 0)) (.seq (.push 0 (C 1)) (.seq bLoop kLoop))

/-- The procedure. -/
def mainS : Stmt := .seq (.seq (.assign 11 (C 0)) (.clear 0)) restS

/-- The program. -/
def prog : Prog := ⟨[mainS], 0⟩

section PowSpec

variable {N Z : ℕ} {procs : List Stmt}

/-- `powS y` computes `p = (r y)^k`; `Φ0` is preserved (it does not mention registers `8, 9`). -/
theorem powS_spec {Φ0 : (ℕ → ℤ) → List ℤ → Prop}
    (hΦ0 : ∀ r A i v, (i = 8 ∨ i = 9) → Φ0 r A → Φ0 (Function.update r i v) A)
    {y k : ℕ} (hy8 : y ≠ 8) (hy9 : y ≠ 9) (hN : 10 ≤ N) (hZ : ZOk 2 Z) (hkZ : k ≤ Z)
    (hΦ : ∀ r A, Φ0 r A → 1 ≤ r y ∧ r y ^ k ≤ Z ∧ r 3 = k) :
    Spec procs (powS y) (Pr N 2 Z Φ0)
      (Pr N 2 Z fun r A => Φ0 r A ∧ r 8 = r y ^ k ∧ r 9 = k)
      (Cs N 2 Z * (3 * k + 3)) (Fb N 2 Z) := by
  have h1 : Spec procs (.assign 8 (C 1)) (Pr N 2 Z Φ0) (Pr N 2 Z fun r A => Φ0 r A ∧ r 8 = 1)
      (Cs N 2 Z) (Fb N 2 Z) := by
    apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
    intro r A hb hΦ'
    refine ⟨by have := hZ.1; simp [evalE]; omega, ?_⟩
    simp only [evalE]
    exact ⟨hΦ0 r A 8 1 (Or.inl rfl) hΦ', by simp⟩
  have h2 := specForR (procs := procs) (N := N) (Lo := 2) (Z := Z) (v := 9) (lo := C 0) (hi := V 3)
    (body := .assign 8 (.mul (V 8) (V y)))
    (P := Pr N 2 Z fun r A => Φ0 r A ∧ r 8 = 1)
    (Q := Pr N 2 Z fun r A => Φ0 r A ∧ r 8 = r y ^ k ∧ r 9 = k) 0 k
    (fun j r A => Φ0 r A ∧ r 9 = j ∧ r 8 = r y ^ j) (Tb := Cs N 2 Z) hZ (by omega)
    (by simp [Expr.SmallK]) (by simp [Expr.nodes]) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
    (Nat.zero_le _) hkZ ?_ ?_ ?_ ?_
  · refine (spec_seq h1 h2).mono (fun _ h => h) (fun _ h => h) ?_ (by simp)
    simp only [Nat.sub_zero]
    nlinarith [Nat.zero_le (Cs N 2 Z * k)]
  · rintro fr ⟨r, A, rfl, hb, hΦ', h8⟩
    refine ⟨r, A, rfl, hb, by simp [evalE], hΦ0 r A 9 0 (Or.inr rfl) hΦ', by simp, ?_⟩
    simpa using h8
  · rintro t r A hb ⟨hΦ', h9, h8⟩
    refine ⟨h9, ?_⟩
    obtain ⟨-, -, h3⟩ := hΦ r A hΦ'
    simp [evalE, getSc_enc hb.zero, h3]
  · intro t _ htk
    apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
    rintro r A hb ⟨hΦ', h9, h8⟩
    obtain ⟨hy1, hyk, -⟩ := hΦ r A hΦ'
    have hev : evalE (enc N r A) (.mul (V 8) (V y)) = r y ^ (t + 1) := by
      simp [evalE, getSc_enc hb.zero, h8, pow_succ]
    have hle : r y ^ (t + 1) ≤ Z := (pow_le_pow_right₀ hy1 htk).trans hyk
    have hpos : 0 ≤ r y ^ (t + 1) := by positivity
    rw [hev]
    refine ⟨by rw [abs_of_nonneg hpos]; exact hle, ?_⟩
    refine ⟨by simpa using h9, ?_, ?_, ?_⟩
    · exact hΦ0 _ A 9 _ (Or.inr rfl) (hΦ0 r A 8 _ (Or.inl rfl) hΦ')
    · simp
    · simp [Function.update_of_ne hy8, Function.update_of_ne hy9]
  · rintro r A hb ⟨hΦ', h9, h8⟩
    exact ⟨r, A, rfl, hb, hΦ', h8, h9⟩

end PowSpec

/-! ### The bit loop -/

/-- Registers that the bit loop and the power loops do not change. -/
def Fx (n : ℤ) (bb k hh : ℕ) (r : ℕ → ℤ) : Prop := r 0 = n ∧ r 1 = bb ∧ r 3 = k ∧ r 4 = hh

/-- Invariant of the bit loop before iteration `s`: `x ≤ ⌊n^{1/k}⌋ < x + 2^{h-s}`. -/
def BI (n : ℤ) (nn bb k hh : ℕ) (E : List ℤ → Prop) (s : ℕ) (r : ℕ → ℤ) (A : List ℤ) : Prop :=
  E A ∧ Fx n bb k hh r ∧ r 10 = s ∧ ∃ xs : ℕ, r 6 = xs ∧ xs ^ k ≤ nn ∧
    nn < (xs + 2 ^ (hh - s)) ^ k ∧ xs + 2 ^ (hh - s) ≤ 2 ^ hh ∧
    r 5 = ((2 ^ hh / 2 ^ (s + 1) : ℕ) : ℤ)

/-- After `y := x + t`. -/
def B1 (n : ℤ) (nn bb k hh : ℕ) (E : List ℤ → Prop) (s : ℕ) (r : ℕ → ℤ) (A : List ℤ) : Prop :=
  E A ∧ Fx n bb k hh r ∧ r 10 = s ∧ ∃ xs : ℕ, r 6 = xs ∧ xs ^ k ≤ nn ∧
    nn < (xs + 2 ^ (hh - s)) ^ k ∧ xs + 2 ^ (hh - s) ≤ 2 ^ hh ∧
    r 5 = ((2 ^ hh / 2 ^ (s + 1) : ℕ) : ℤ) ∧ r 7 = ((xs + 2 ^ hh / 2 ^ (s + 1) : ℕ) : ℤ)

/-- After the update of `x`. -/
def B3 (n : ℤ) (nn bb k hh : ℕ) (E : List ℤ → Prop) (s : ℕ) (r : ℕ → ℤ) (A : List ℤ) : Prop :=
  E A ∧ Fx n bb k hh r ∧ r 10 = s ∧ ∃ xs : ℕ, r 6 = xs ∧ xs ^ k ≤ nn ∧
    nn < (xs + 2 ^ (hh - (s + 1))) ^ k ∧ xs + 2 ^ (hh - (s + 1)) ≤ 2 ^ hh ∧
    r 5 = ((2 ^ hh / 2 ^ (s + 1) : ℕ) : ℤ)

theorem tt_eq {hh s : ℕ} (h : s < hh) : 2 ^ hh / 2 ^ (s + 1) = 2 ^ (hh - (s + 1)) :=
  Nat.pow_div (by omega) (by norm_num)

theorem tt_half (hh s : ℕ) : 2 ^ hh / 2 ^ (s + 1) / 2 = 2 ^ hh / 2 ^ (s + 1 + 1) := by
  rw [Nat.div_div_eq_div_mul, ← pow_succ]

theorem two_pow_four (bb : ℕ) : 2 ^ (2 * bb + 2) = 4 ^ (bb + 1) := by
  rw [show 2 * bb + 2 = 2 * (bb + 1) by ring, pow_mul]; norm_num

theorem two_bb_le (bb : ℕ) : 2 * bb + 4 ≤ 4 ^ (bb + 1) := by
  induction bb with
  | zero => norm_num
  | succ m ih => rw [pow_succ]; omega

theorem pow_hh_le {bb hh k Z : ℕ} (hZ : 4 ^ (bb + 1) ≤ Z) (hhk : hh * k ≤ 2 * bb) :
    (2 ^ hh) ^ k ≤ Z := by
  calc (2 ^ hh) ^ k = 2 ^ (hh * k) := by rw [← pow_mul]
    _ ≤ 2 ^ (2 * bb + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 4 ^ (bb + 1) := two_pow_four bb
    _ ≤ Z := hZ

section BitSteps

variable {N Z : ℕ} {procs : List Stmt} {n : ℤ} {nn bb k hh t : ℕ} {E : List ℤ → Prop}
  {s : ℕ}

theorem fx_upd {r : ℕ → ℤ} (h : Fx n bb k hh r) {i : ℕ} (h0 : i ≠ 0) (h1 : i ≠ 1) (h3 : i ≠ 3)
    (h4 : i ≠ 4) (v : ℤ) : Fx n bb k hh (Function.update r i v) := by
  obtain ⟨a, b, c, d⟩ := h
  simp [Fx, Function.update_of_ne, a, b, c, d, Ne.symm h0, Ne.symm h1, Ne.symm h3, Ne.symm h4]

theorem step1 (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hZb : 4 ^ (bb + 1) ≤ Z) (hhb : hh ≤ bb) (hs : s < hh) :
    Spec procs (.assign 7 (.add (V 6) (V 5))) (Pr N 2 Z (BI n nn bb k hh E s))
      (Pr N 2 Z (B1 n nn bb k hh E s)) (Cs N 2 Z) (Fb N 2 Z) := by
  apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
  rintro r A hb ⟨hA, hF, h10, xs, h6, hx1, hx2, hx3, h5⟩
  have hev : evalE (enc N r A) (.add (V 6) (V 5)) = ((xs + 2 ^ hh / 2 ^ (s + 1) : ℕ) : ℤ) := by
    simp [evalE, getSc_enc hb.zero, h6, h5]
  rw [hev]
  have hle : xs + 2 ^ hh / 2 ^ (s + 1) ≤ Z := by
    rw [tt_eq hs]
    have : 2 ^ (hh - (s + 1)) ≤ 2 ^ (hh - s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ hh ≤ 4 ^ (bb + 1) := by
      calc 2 ^ hh ≤ 2 ^ (2 * bb + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (bb + 1) := two_pow_four bb
    omega
  refine ⟨by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hle, hA, ?_, ?_, ?_⟩
  · exact fx_upd hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
  · simpa using h10
  · refine ⟨xs, by simpa using h6, hx1, hx2, hx3, by simpa using h5, by simp⟩

theorem two_mul_pow {hh s : ℕ} (hs : s < hh) : 2 * 2 ^ (hh - (s + 1)) = 2 ^ (hh - s) := by
  rw [← pow_succ']; congr 1; omega

theorem B1_upd {r : ℕ → ℤ} {A : List ℤ} (h : B1 n nn bb k hh E s r A) {i : ℕ}
    (hi : i = 8 ∨ i = 9) (v : ℤ) : B1 n nn bb k hh E s (Function.update r i v) A := by
  obtain ⟨hA, hF, h10, xs, h6, h1, h2, h3, h5, h7⟩ := h
  have hi5 : i ≠ 5 := by omega
  have hi6 : i ≠ 6 := by omega
  have hi7 : i ≠ 7 := by omega
  have hi10 : i ≠ 10 := by omega
  refine ⟨hA, fx_upd hF (by omega) (by omega) (by omega) (by omega) v, ?_, xs, ?_, h1, h2, h3,
    ?_, ?_⟩
  · simpa [Function.update_of_ne, Ne.symm hi10] using h10
  · simpa [Function.update_of_ne, Ne.symm hi6] using h6
  · simpa [Function.update_of_ne, Ne.symm hi5] using h5
  · simpa [Function.update_of_ne, Ne.symm hi7] using h7

theorem step2 (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hZb : 4 ^ (bb + 1) ≤ Z) (hhk : hh * k ≤ 2 * bb)
    (hs : s < hh) (hkZ : k ≤ Z) :
    Spec procs (powS 7) (Pr N 2 Z (B1 n nn bb k hh E s))
      (Pr N 2 Z fun r A => B1 n nn bb k hh E s r A ∧ r 8 = r 7 ^ k ∧ r 9 = k)
      (Cs N 2 Z * (3 * k + 3)) (Fb N 2 Z) := by
  apply powS_spec (Φ0 := B1 n nn bb k hh E s) (fun r A i v hi h => B1_upd h hi v)
    (by norm_num) (by norm_num) (by omega) hZ hkZ
  rintro r A ⟨hA, hF, h10, xs, h6, h1, h2, h3, h5, h7⟩
  have hge : 1 ≤ 2 ^ hh / 2 ^ (s + 1) := by
    rw [tt_eq hs]; exact Nat.one_le_two_pow
  have hle : xs + 2 ^ hh / 2 ^ (s + 1) ≤ 2 ^ hh := by
    have : 2 ^ (hh - (s + 1)) ≤ 2 ^ (hh - s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [tt_eq hs]; omega
  refine ⟨?_, ?_, hF.2.2.1⟩
  · rw [h7]; exact_mod_cast (by omega : 1 ≤ xs + 2 ^ hh / 2 ^ (s + 1))
  · rw [h7]
    have : (xs + 2 ^ hh / 2 ^ (s + 1)) ^ k ≤ Z :=
      (Nat.pow_le_pow_left hle k).trans (pow_hh_le hZb hhk)
    exact_mod_cast this

theorem step3 (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hnn : (nn : ℤ) = n) (hs : s < hh)
    (hZb : 4 ^ (bb + 1) ≤ Z) (hhb : hh ≤ bb) :
    Spec procs (.ite (.lt (V 8) (.add (V 0) (C 1))) (.assign 6 (V 7)) .skip)
      (Pr N 2 Z fun r A => B1 n nn bb k hh E s r A ∧ r 8 = r 7 ^ k ∧ r 9 = k)
      (Pr N 2 Z (B3 n nn bb k hh E s)) (Cs N 2 Z + Cs N 2 Z) (Fb N 2 Z) := by
  have hev : ∀ (r : ℕ → ℤ) (A : List ℤ), Bd N 2 Z r A →
      evalE (enc N r A) (.lt (V 8) (.add (V 0) (C 1))) = if r 8 < r 0 + 1 then 1 else 0 := by
    intro r A hb
    simp [evalE, getSc_enc hb.zero]
  have hv2 : 2 * 2 ^ (hh - (s + 1)) = 2 ^ (hh - s) := two_mul_pow hs
  apply specIteR hZ (by simp [Expr.SmallK]) (by simp [Expr.nodes]) (Tb := Cs N 2 Z)
  · apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
    rintro r A hb ⟨⟨⟨hA, hF, h10, xs, h6, h1, h2, h3, h5, h7⟩, h8, h9⟩, hne⟩
    rw [hev r A hb] at hne
    have hlt : r 8 < r 0 + 1 := by by_contra hh'; simp [hh'] at hne
    have hev7 : evalE (enc N r A) (V 7) = ((xs + 2 ^ hh / 2 ^ (s + 1) : ℕ) : ℤ) := by
      simp [evalE, getSc_enc hb.zero, h7]
    rw [hev7]
    have hpow : (xs + 2 ^ hh / 2 ^ (s + 1)) ^ k ≤ nn := by
      rw [h8, h7, hF.1, ← hnn] at hlt
      have : (((xs + 2 ^ hh / 2 ^ (s + 1) : ℕ) : ℤ)) ^ k < nn + 1 := by exact_mod_cast hlt
      have : (xs + 2 ^ hh / 2 ^ (s + 1)) ^ k < nn + 1 := by exact_mod_cast this
      omega
    have hbd : xs + 2 ^ hh / 2 ^ (s + 1) ≤ Z := by
      rw [tt_eq hs]
      have : 2 ^ (hh - (s + 1)) ≤ 2 ^ (hh - s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ hh ≤ 4 ^ (bb + 1) := by
        calc 2 ^ hh ≤ 2 ^ (2 * bb + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 4 ^ (bb + 1) := two_pow_four bb
      omega
    refine ⟨by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hbd, hA, ?_, ?_, ?_⟩
    · exact fx_upd hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
    · simpa using h10
    · refine ⟨xs + 2 ^ hh / 2 ^ (s + 1), by simp, hpow, ?_, ?_, ?_⟩
      · rw [tt_eq hs]
        convert h2 using 2
        omega
      · rw [tt_eq hs]; omega
      · simpa using h5
  · refine (specSkipR (N := N) (Lo := 2) (Z := Z) (procs := procs)
      (Φ := fun r A => (B1 n nn bb k hh E s r A ∧ r 8 = r 7 ^ k ∧ r 9 = k) ∧
        evalE (enc N r A) (.lt (V 8) (.add (V 0) (C 1))) = 0)).mono (fun _ h => h) ?_ le_rfl le_rfl
    rintro fr ⟨r, A, rfl, hb, ⟨⟨hA, hF, h10, xs, h6, h1, h2, h3, h5, h7⟩, h8, h9⟩, he⟩
    rw [hev r A hb] at he
    have hge : ¬ r 8 < r 0 + 1 := by intro hh'; simp [hh'] at he
    refine ⟨r, A, rfl, hb, hA, hF, h10, xs, h6, h1, ?_, ?_, h5⟩
    · rw [h8, h7, hF.1, ← hnn] at hge
      have : ¬ (xs + 2 ^ hh / 2 ^ (s + 1)) ^ k < nn + 1 := by
        intro hl; apply hge; exact_mod_cast hl
      rw [tt_eq hs] at this
      omega
    · have := two_mul_pow hs
      omega

theorem step4 (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hZb : 4 ^ (bb + 1) ≤ Z) (hhb : hh ≤ bb) :
    Spec procs (.assign 5 (.div (V 5) (C 2))) (Pr N 2 Z (B3 n nn bb k hh E s))
      (Pr N 2 Z fun r A => r 10 = s ∧
        BI n nn bb k hh E (s + 1) (Function.update r 10 ((s : ℤ) + 1)) A)
      (Cs N 2 Z) (Fb N 2 Z) := by
  apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
  rintro r A hb ⟨hA, hF, h10, xs, h6, h1, h2, h3, h5⟩
  have hev : evalE (enc N r A) (.div (V 5) (C 2)) = ((2 ^ hh / 2 ^ (s + 1 + 1) : ℕ) : ℤ) := by
    simp only [evalE, getSc_enc hb.zero, h5, Expr.nodes]
    rw [← tt_half]
    push_cast
    rfl
  rw [hev]
  have hle : 2 ^ hh / 2 ^ (s + 1 + 1) ≤ Z := by
    have h1 : 2 ^ hh / 2 ^ (s + 1 + 1) ≤ 2 ^ hh := Nat.div_le_self _ _
    have : 2 ^ hh ≤ 4 ^ (bb + 1) := by
      calc 2 ^ hh ≤ 2 ^ (2 * bb + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (bb + 1) := two_pow_four bb
    omega
  refine ⟨by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hle, by simpa using h10, hA,
    ?_, ?_, ?_⟩
  · refine fx_upd (fx_upd hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) _)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
  · simp
  · exact ⟨xs, by simpa using h6, h1, h2, h3, by simp⟩

/-- One iteration of the bit loop. -/
theorem bitBody_spec (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hnn : (nn : ℤ) = n)
    (hZb : 4 ^ (bb + 1) ≤ Z) (hhb : hh ≤ bb) (hhk : hh * k ≤ 2 * bb) (hkZ : k ≤ Z)
    (hs : s < hh) :
    Spec procs bitBody (Pr N 2 Z (BI n nn bb k hh E s))
      (Pr N 2 Z fun r A => r 10 = s ∧
        BI n nn bb k hh E (s + 1) (Function.update r 10 ((s : ℤ) + 1)) A)
      (Cs N 2 Z + (Cs N 2 Z * (3 * k + 3) + ((Cs N 2 Z + Cs N 2 Z) + Cs N 2 Z)))
      (Fb N 2 Z) :=
  specSeq (step1 hZ hN hZb hhb hs)
    (specSeq (step2 hZ hN hZb hhk hs hkZ)
      (specSeq (step3 hZ hN hnn hs hZb hhb) (step4 hZ hN hZb hhb)))

/-- After the bit loop. -/
def BO (n : ℤ) (nn bb k hh : ℕ) (E : List ℤ → Prop) (r : ℕ → ℤ) (A : List ℤ) : Prop :=
  E A ∧ Fx n bb k hh r ∧ ∃ xs : ℕ, r 6 = xs ∧ xs ^ k ≤ nn ∧ nn < (xs + 1) ^ k

theorem bitLoop_spec (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hnn : (nn : ℤ) = n)
    (hZb : 4 ^ (bb + 1) ≤ Z) (hhb : hh ≤ bb) (hhk : hh * k ≤ 2 * bb) (hk : 1 ≤ k)
    (hnh : nn < (2 ^ hh) ^ k) (hh1 : 1 ≤ hh) :
    Spec procs (forS 10 (C 0) (V 4) bitBody)
      (Pr N 2 Z fun r A => E A ∧ Fx n bb k hh r ∧ r 6 = 0 ∧
        r 5 = ((2 ^ hh / 2 ^ (0 + 1) : ℕ) : ℤ))
      (Pr N 2 Z (BO n nn bb k hh E))
      (Cs N 2 Z + ((hh - 0) * (Cs N 2 Z + ((Cs N 2 Z + (Cs N 2 Z * (3 * k + 3) +
        ((Cs N 2 Z + Cs N 2 Z) + Cs N 2 Z))) + Cs N 2 Z)) + Cs N 2 Z)) (Fb N 2 Z) := by
  have hkZ : k ≤ Z := by
    have : k ≤ hh * k := Nat.le_mul_of_pos_left k (by omega)
    have := two_bb_le bb
    omega
  refine specForR (v := 10) (lo := C 0) (hi := V 4) 0 hh (BI n nn bb k hh E) hZ (by omega)
    (by simp [Expr.SmallK]) (by simp [Expr.nodes]) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
    (Nat.zero_le _) (by have := two_bb_le bb; omega) ?_ ?_ ?_ ?_
  · rintro fr ⟨r, A, rfl, hb, hA, hF, h6, h5⟩
    refine ⟨r, A, rfl, hb, by simp [evalE], hA, fx_upd hF (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) _, by simp, 0, by simpa using h6, ?_, ?_, ?_, by simpa using h5⟩
    · simp [zero_pow (show k ≠ 0 by omega)]
    · simpa using hnh
    · simp
  · rintro t r A hb ⟨hA, hF, h10, -⟩
    exact ⟨h10, by simp [evalE, getSc_enc hb.zero, hF.2.2.2]⟩
  · intro t _ hth
    exact bitBody_spec hZ hN hnn hZb hhb hhk hkZ hth
  · rintro r A hb ⟨hA, hF, h10, xs, h6, h1, h2, h3, h5⟩
    exact ⟨r, A, rfl, hb, hA, hF, xs, h6, h1, by simpa using h2⟩

/-- The doubling loop `t := 2^{h-1}`. -/
theorem tLoop_spec (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hZb : 4 ^ (bb + 1) ≤ Z) (hhb : hh ≤ bb)
    (hh1 : 1 ≤ hh) :
    Spec procs (forS 9 (C 1) (V 4) (.assign 5 (.mul (V 5) (C 2))))
      (Pr N 2 Z fun r A => E A ∧ Fx n bb k hh r ∧ r 5 = 1)
      (Pr N 2 Z fun r A => E A ∧ Fx n bb k hh r ∧ r 5 = ((2 ^ hh / 2 ^ (0 + 1) : ℕ) : ℤ))
      (Cs N 2 Z + ((hh - 1) * (Cs N 2 Z + (Cs N 2 Z + Cs N 2 Z)) + Cs N 2 Z)) (Fb N 2 Z) := by
  have hbZ : 2 * bb + 4 ≤ Z := (two_bb_le bb).trans hZb
  refine specForR (v := 9) (lo := C 1) (hi := V 4) 1 hh
    (fun j r A => E A ∧ Fx n bb k hh r ∧ r 9 = j ∧ r 5 = 2 ^ (j - 1)) hZ (by omega)
    (by simp [Expr.SmallK]) (by simp [Expr.nodes]) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
    hh1 (by omega) ?_ ?_ ?_ ?_
  · rintro fr ⟨r, A, rfl, hb, hA, hF, h5⟩
    refine ⟨r, A, rfl, hb, by simp [evalE], hA, fx_upd hF (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) _, by simp, by simpa using h5⟩
  · rintro t r A hb ⟨hA, hF, h9, -⟩
    exact ⟨h9, by simp [evalE, getSc_enc hb.zero, hF.2.2.2]⟩
  · intro t ht1 hth
    apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
    rintro r A hb ⟨hA, hF, h9, h5⟩
    have hev : evalE (enc N r A) (.mul (V 5) (C 2)) = 2 ^ t := by
      simp only [evalE, getSc_enc hb.zero, h5]
      obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
      simp [pow_succ]
    rw [hev]
    have hle : 2 ^ t ≤ Z := by
      have : 2 ^ t ≤ 2 ^ (2 * bb + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [two_pow_four bb] at this
      omega
    refine ⟨by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hle, ?_⟩
    refine ⟨by simpa using h9, hA, fx_upd (fx_upd hF (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) _) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _, by simp, ?_⟩
    simp
  · rintro r A hb ⟨hA, hF, h9, h5⟩
    refine ⟨r, A, rfl, hb, hA, hF, ?_⟩
    obtain ⟨u, rfl⟩ : ∃ u, hh = u + 1 := ⟨hh - 1, by omega⟩
    rw [h5]; simp [pow_succ]

/-! ### One exponent -/

/-- The recorded output: `[m, kk]`, the largest exponent `kk < t` with an exact root. -/
def Ainv (n : ℤ) (nn t : ℕ) (A : List ℤ) : Prop :=
  ∃ (m : ℤ) (kk : ℕ), A = [m, kk] ∧ 1 ≤ kk ∧
    (1 ≤ n → 0 ≤ m ∧ m ^ kk = n ∧ ∀ k' a : ℕ, 2 ≤ k' → k' < t → a ^ k' = nn → k' ≤ kk)

theorem hh_facts {bb t : ℕ} (hbb : 1 ≤ bb) (ht2 : 2 ≤ t) (htb : t ≤ bb + 1) :
    1 ≤ (bb + t - 1) / t ∧ (bb + t - 1) / t ≤ bb ∧ bb ≤ (bb + t - 1) / t * t ∧
      (bb + t - 1) / t * t ≤ 2 * bb := by
  have hd := Nat.div_add_mod (bb + t - 1) t
  have hm := Nat.mod_lt (bb + t - 1) (show 0 < t by omega)
  generalize (bb + t - 1) / t = q at *
  generalize (bb + t - 1) % t = rr at *
  have hqt : q * t = t * q := Nat.mul_comm _ _
  have h2q : q * 2 ≤ q * t := Nat.mul_le_mul_left q ht2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos q with h | h
    · subst h; omega
    · exact h
  · omega
  · omega
  · omega

/-- Invariant of the exponent loop before exponent `t`. -/
def KInv (n : ℤ) (nn bb t : ℕ) (r : ℕ → ℤ) (A : List ℤ) : Prop :=
  r 0 = n ∧ r 1 = bb ∧ r 3 = t ∧ Ainv n nn t A

theorem step_h (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hZb : 4 ^ (bb + 1) ≤ Z) (hbb : 1 ≤ bb)
    (ht2 : 2 ≤ t) (htb : t ≤ bb + 1) :
    Spec procs (.assign 4 (.div (.sub (.add (V 1) (V 3)) (C 1)) (V 3)))
      (Pr N 2 Z (KInv n nn bb t))
      (Pr N 2 Z fun r A => Ainv n nn t A ∧ Fx n bb t ((bb + t - 1) / t) r) (Cs N 2 Z)
      (Fb N 2 Z) := by
  apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
  rintro r A hb ⟨h0, h1, h3, hA⟩
  have hev : evalE (enc N r A) (.div (.sub (.add (V 1) (V 3)) (C 1)) (V 3)) =
      (((bb + t - 1) / t : ℕ) : ℤ) := by
    simp only [evalE, getSc_enc hb.zero, h1, h3]
    have : (bb : ℤ) + t - 1 = ((bb + t - 1 : ℕ) : ℤ) := by omega
    rw [this, ← Int.natCast_div]
  rw [hev]
  obtain ⟨-, hhb, -, -⟩ := hh_facts hbb ht2 htb
  have : bb ≤ Z := by have := two_bb_le bb; omega
  refine ⟨by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (hhb.trans this), hA,
    ?_, ?_, ?_, ?_⟩
  · simpa using h0
  · simpa using h1
  · simpa using h3
  · simp

theorem step_t1 (hZ : ZOk 2 Z) (hN : 12 ≤ N) :
    Spec procs (.assign 5 (C 1)) (Pr N 2 Z fun r A => Ainv n nn t A ∧ Fx n bb t hh r)
      (Pr N 2 Z fun r A => Ainv n nn t A ∧ Fx n bb t hh r ∧ r 5 = 1) (Cs N 2 Z) (Fb N 2 Z) := by
  apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
  rintro r A hb ⟨hA, hF⟩
  refine ⟨by have := hZ.1; simp [evalE]; omega, hA, ?_, by simp [evalE]⟩
  exact fx_upd hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) _

theorem step_x0 (hZ : ZOk 2 Z) (hN : 12 ≤ N) :
    Spec procs (.assign 6 (C 0))
      (Pr N 2 Z fun r A => E A ∧ Fx n bb k hh r ∧ r 5 = ((2 ^ hh / 2 ^ (0 + 1) : ℕ) : ℤ))
      (Pr N 2 Z fun r A => E A ∧ Fx n bb k hh r ∧ r 6 = 0 ∧
        r 5 = ((2 ^ hh / 2 ^ (0 + 1) : ℕ) : ℤ)) (Cs N 2 Z) (Fb N 2 Z) := by
  apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
  rintro r A hb ⟨hA, hF, h5⟩
  refine ⟨by simp [evalE], hA, ?_, by simp [evalE], ?_⟩
  · exact fx_upd hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) _
  · simpa using h5

theorem root_unique {xs nn t a : ℕ} (h1 : xs ^ t ≤ nn) (h2 : nn < (xs + 1) ^ t)
    (hne : xs ^ t ≠ nn) (ha : a ^ t = nn) : False := by
  by_cases hle : a ≤ xs
  · have := Nat.pow_le_pow_left hle t
    omega
  · have := Nat.pow_le_pow_left (show xs + 1 ≤ a by omega) t
    omega

theorem step_pow (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hn1 : 1 ≤ nn) (hnb : nn < 2 ^ bb)
    (hZb : 4 ^ (bb + 1) ≤ Z) (ht2 : 2 ≤ t) (htb : t ≤ bb + 1) :
    Spec procs (powS 6) (Pr N 2 Z (BO n nn bb t hh (Ainv n nn t)))
      (Pr N 2 Z fun r A => BO n nn bb t hh (Ainv n nn t) r A ∧ r 8 = r 6 ^ t ∧ r 9 = t)
      (Cs N 2 Z * (3 * t + 3)) (Fb N 2 Z) := by
  have htZ : t ≤ Z := by have := two_bb_le bb; omega
  apply powS_spec (Φ0 := BO n nn bb t hh (Ainv n nn t)) ?_ (by norm_num) (by norm_num)
    (by omega) hZ htZ
  · rintro r A ⟨hA, hF, xs, h6, h1, h2⟩
    have hx1 : 1 ≤ xs := by
      rcases Nat.eq_zero_or_pos xs with h | h
      · subst h; simp at h2; omega
      · exact h
    have hxZ : xs ^ t ≤ Z := by
      have : 2 ^ bb ≤ 4 ^ (bb + 1) := by
        calc 2 ^ bb ≤ 2 ^ (2 * bb + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          _ = 4 ^ (bb + 1) := two_pow_four bb
      omega
    refine ⟨by rw [h6]; exact_mod_cast hx1, by rw [h6]; exact_mod_cast hxZ, hF.2.2.1⟩
  · rintro r A i v hi ⟨hA, hF, xs, h6, h1, h2⟩
    have hi6 : i ≠ 6 := by omega
    exact ⟨hA, fx_upd hF (by omega) (by omega) (by omega) (by omega) v, xs,
      by simpa [Function.update_of_ne, Ne.symm hi6] using h6, h1, h2⟩

/-- Output after testing exponent `t`. -/
def KOut (n : ℤ) (nn bb t hh : ℕ) (r : ℕ → ℤ) (A : List ℤ) : Prop :=
  Fx n bb t hh r ∧ Ainv n nn (t + 1) A

theorem step_rec (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hnn : (nn : ℤ) = n) (hn1 : 1 ≤ nn)
    (hnb : nn < 2 ^ bb) (hZb : 4 ^ (bb + 1) ≤ Z) (ht2 : 2 ≤ t) (htb : t ≤ bb + 1) :
    Spec procs
      (.ite (.eq (V 8) (V 0)) (.seq (.clear 0) (.seq (.push 0 (V 6)) (.push 0 (V 3)))) .skip)
      (Pr N 2 Z fun r A => BO n nn bb t hh (Ainv n nn t) r A ∧ r 8 = r 6 ^ t ∧ r 9 = t)
      (Pr N 2 Z (KOut n nn bb t hh)) (Cs N 2 Z + (Cs N 2 Z + (Cs N 2 Z + Cs N 2 Z)))
      (Fb N 2 Z) := by
  have hev : ∀ (r : ℕ → ℤ) (A : List ℤ), Bd N 2 Z r A →
      evalE (enc N r A) (.eq (V 8) (V 0)) = if r 8 = r 0 then 1 else 0 := by
    intro r A hb
    simp [evalE, getSc_enc hb.zero]
  have hnZ : nn ≤ Z := by
    have : 2 ^ bb ≤ 4 ^ (bb + 1) := by
      calc 2 ^ bb ≤ 2 ^ (2 * bb + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (bb + 1) := two_pow_four bb
    omega
  have htZ : t ≤ Z := by have := two_bb_le bb; omega
  apply specIteR hZ (by simp [Expr.SmallK]) (by simp [Expr.nodes]) (Tb := Cs N 2 Z + (Cs N 2 Z +
    Cs N 2 Z))
  · refine specSeq (specClearR (N := N) (Lo := 2) (Z := Z) (procs := procs)
      (Φ := fun r A => (BO n nn bb t hh (Ainv n nn t) r A ∧ r 8 = r 6 ^ t ∧ r 9 = t) ∧
        evalE (enc N r A) (.eq (V 8) (V 0)) ≠ 0)
      (Ψ := fun r A => A = [] ∧ Fx n bb t hh r ∧ ∃ xs : ℕ, r 6 = xs ∧ xs ^ t = nn) ?_)
      (specSeq (specPushR (e := V 6) (Φ := fun r A => A = [] ∧ Fx n bb t hh r ∧ ∃ xs : ℕ, r 6 = xs ∧
        xs ^ t = nn) (Ψ := fun r A => A = [r 6] ∧ Fx n bb t hh r ∧ ∃ xs : ℕ, r 6 = xs ∧
        xs ^ t = nn) hZ (by simp [Expr.SmallK]) (by simp [Expr.nodes]) ?_)
        (specPushR (e := V 3) (Ψ := KOut n nn bb t hh) hZ (by simp [Expr.SmallK])
        (by simp [Expr.nodes]) ?_))
    · rintro r A hb ⟨⟨⟨hA, hF, xs, h6, h1, h2⟩, h8, h9⟩, hne⟩
      rw [hev r A hb] at hne
      have hq : r 8 = r 0 := by by_contra hh'; simp [hh'] at hne
      refine ⟨rfl, hF, xs, h6, ?_⟩
      rw [h8, h6, hF.1, ← hnn] at hq
      exact_mod_cast hq
    · rintro r A hb ⟨hA, hF, xs, h6, h1⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [evalE, getSc_enc hb.zero, h6]
        rcases Nat.eq_zero_or_pos xs with h | h
        · omega
        · calc xs ≤ xs ^ t := Nat.le_self_pow (by omega) xs
            _ = nn := h1
            _ ≤ Z := hnZ
      · simp [hA]
      · exact ⟨by simp [evalE, getSc_enc hb.zero, hA], hF, xs, h6, h1⟩
    · rintro r A hb ⟨hA, hF, xs, h6, h1⟩
      refine ⟨?_, ?_, ?_⟩
      · simp [evalE, getSc_enc hb.zero, hF.2.2.1]
        exact htZ
      · simp [hA]
      · refine ⟨hF, ⟨xs, t, ?_, by omega, ?_⟩⟩
        · simp [evalE, getSc_enc hb.zero, hA, h6, hF.2.2.1]
        · intro _
          refine ⟨by positivity, ?_, ?_⟩
          · rw [← hnn]; exact_mod_cast h1
          · intro k' a _ hk' ha; omega
  · refine (specSkipR (N := N) (Lo := 2) (Z := Z) (procs := procs)
      (Φ := fun r A => (BO n nn bb t hh (Ainv n nn t) r A ∧ r 8 = r 6 ^ t ∧ r 9 = t) ∧
        evalE (enc N r A) (.eq (V 8) (V 0)) = 0)).mono (fun _ h => h) ?_ (by omega) le_rfl
    rintro fr ⟨r, A, rfl, hb, ⟨⟨hA, hF, xs, h6, h1, h2⟩, h8, h9⟩, he⟩
    rw [hev r A hb] at he
    have hq : r 8 ≠ r 0 := by intro hh'; simp [hh'] at he
    have hne : xs ^ t ≠ nn := by
      intro h; apply hq
      rw [h8, h6, hF.1, ← hnn]; exact_mod_cast h
    obtain ⟨m, kk, hAm, hkk, hm⟩ := hA
    refine ⟨r, A, rfl, hb, hF, m, kk, hAm, hkk, fun hn => ⟨(hm hn).1, (hm hn).2.1, ?_⟩⟩
    intro k' a hk2 hk' ha
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hl | he'
    · exact (hm hn).2.2 k' a hk2 hl ha
    · subst he'; exact (root_unique h1 h2 hne ha).elim

/-- The test of one exponent `t ∈ [2, b + 1]`. -/
theorem kBody_spec (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hnn : (nn : ℤ) = n) (hn1 : 1 ≤ nn)
    (hnb : nn < 2 ^ bb) (hZb : 4 ^ (bb + 1) ≤ Z) (ht2 : 2 ≤ t) (htb : t ≤ bb + 1) :
    Spec procs kBody (Pr N 2 Z (KInv n nn bb t))
      (Pr N 2 Z fun r A => r 3 = t ∧
        KInv n nn bb (t + 1) (Function.update r 3 ((t : ℤ) + 1)) A)
      (Cs N 2 Z * (40 * bb + 40)) (Fb N 2 Z) := by
  have hbb : 1 ≤ bb := by
    rcases Nat.eq_zero_or_pos bb with h | h
    · subst h; omega
    · exact h
  obtain ⟨hh1, hhb, hbh, hhk⟩ := hh_facts hbb ht2 htb
  have hnh : nn < (2 ^ ((bb + t - 1) / t)) ^ t := by
    calc nn < 2 ^ bb := hnb
      _ ≤ 2 ^ ((bb + t - 1) / t * t) := Nat.pow_le_pow_right (by norm_num) hbh
      _ = _ := by rw [pow_mul]
  have hall := specSeq (step_h (procs := procs) (n := n) (nn := nn) hZ hN hZb hbb ht2 htb)
    (specSeq (step_t1 (procs := procs) (n := n) (nn := nn) (hh := (bb + t - 1) / t) hZ hN)
    (specSeq (tLoop_spec (procs := procs) (n := n) (k := t) (E := Ainv n nn t) hZ hN hZb hhb hh1)
    (specSeq (step_x0 (procs := procs) (n := n) (E := Ainv n nn t) hZ hN)
    (specSeq (bitLoop_spec (procs := procs) (n := n) (nn := nn) (E := Ainv n nn t) hZ hN hnn hZb
      hhb hhk (by omega) hnh hh1)
    (specSeq (step_pow hZ hN hn1 hnb hZb ht2 htb) (step_rec hZ hN hnn hn1 hnb hZb ht2 htb))))))
  refine (hall.mono (fun _ h => h) ?_ ?_ le_rfl)
  · rintro fr ⟨r, A, rfl, hb, hF, hA⟩
    exact ⟨r, A, rfl, hb, hF.2.2.1, hF.1, hF.2.1, by simp, hA⟩
  · have e1 := Nat.mul_le_mul_left (Cs N 2 Z) hhb
    have e2 := Nat.mul_le_mul_left (Cs N 2 Z) hhk
    have e3 := Nat.mul_le_mul_left (Cs N 2 Z) htb
    generalize (bb + t - 1) / t = q at *
    generalize Cs N 2 Z = X at *
    have e4 : (q - 1) * (X + (X + X)) ≤ q * (X + (X + X)) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    simp only [Nat.sub_zero]
    nlinarith [e1, e2, e3, e4]

/-! ### The bit length -/

theorem lt_two_pow_size (n : ℤ) : n < 2 ^ Nat.size n.toNat := by
  have h := Nat.lt_size_self n.toNat
  have h2 : (n.toNat : ℤ) < 2 ^ Nat.size n.toNat := by exact_mod_cast h
  have h3 : n ≤ (n.toNat : ℤ) := Int.self_le_toNat n
  linarith

/-- The loop computing `b` and `2^b`: `Φ j` means `j` iterations remain. -/
def BL (n : ℤ) (bb : ℕ) (j : ℕ) (r : ℕ → ℤ) (A : List ℤ) : Prop :=
  r 0 = n ∧ A = [n, 1] ∧ j ≤ bb ∧ r 1 = ((bb - j : ℕ) : ℤ) ∧ r 2 = 2 ^ (bb - j)

theorem bLoop_spec (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hZb : 4 ^ (bb + 1) ≤ Z)
    (hbb : bb = Nat.size n.toNat) :
    Spec procs bLoop (Pr N 2 Z fun r A => r 0 = n ∧ A = [n, 1])
      (Pr N 2 Z fun r A => r 0 = n ∧ r 1 = bb ∧ A = [n, 1])
      (Cs N 2 Z + (Cs N 2 Z + (bb * (Cs N 2 Z + (Cs N 2 Z + Cs N 2 Z)) + Cs N 2 Z)))
      (Fb N 2 Z) := by
  have hbZ : 2 * bb + 4 ≤ Z := (two_bb_le bb).trans hZb
  have hpow : ∀ j, 2 ^ (bb - j) ≤ Z := by
    intro j
    have : 2 ^ (bb - j) ≤ 2 ^ (2 * bb + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [two_pow_four bb] at this
    omega
  have hnb := lt_two_pow_size n
  rw [← hbb] at hnb
  have hlt : ∀ j, j ≤ bb → j ≠ 0 → (2 : ℤ) ^ (bb - j) < n + 1 := by
    intro j hj hj0
    have h1 : bb - j < Nat.size n.toNat := by omega
    have h2 := Nat.lt_size.1 h1
    have h3 : ((2 ^ (bb - j) : ℕ) : ℤ) ≤ (n.toNat : ℤ) := by exact_mod_cast h2
    have h4 : (n.toNat : ℤ) ≤ n ∨ n.toNat = 0 := by
      rcases le_or_gt 0 n with h | h
      · left; exact (Int.toNat_of_nonneg h).le
      · right; omega
    rcases h4 with h4 | h4
    · push_cast at h3; linarith
    · rw [h4] at h2
      have := Nat.one_le_two_pow (n := bb - j)
      omega
  have h1 : Spec procs (.assign 1 (C 0)) (Pr N 2 Z fun r A => r 0 = n ∧ A = [n, 1])
      (Pr N 2 Z fun r A => r 0 = n ∧ A = [n, 1] ∧ r 1 = 0) (Cs N 2 Z) (Fb N 2 Z) := by
    apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
    rintro r A hb ⟨h0, hA⟩
    exact ⟨by simp [evalE], by simpa using h0, hA, by simp [evalE]⟩
  have h2 : Spec procs (.assign 2 (C 1)) (Pr N 2 Z fun r A => r 0 = n ∧ A = [n, 1] ∧ r 1 = 0)
      (Pr N 2 Z (BL n bb bb)) (Cs N 2 Z) (Fb N 2 Z) := by
    apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
    rintro r A hb ⟨h0, hA, h1⟩
    refine ⟨by have := hZ.1; simp [evalE]; omega, ?_, hA, le_rfl, ?_, ?_⟩
    · simpa using h0
    · simpa using h1
    · simp [evalE]
  have h3 := specWhileR (procs := procs) (N := N) (Lo := 2) (Z := Z)
    (c := .lt (V 2) (.add (V 0) (C 1)))
    (body := .seq (.assign 2 (.mul (V 2) (C 2))) (.assign 1 (.add (V 1) (C 1))))
    (BL n bb) (fun fr => ∃ r A, fr = enc N r A ∧ Bd N 2 Z r A ∧ r 0 = n ∧ r 1 = bb ∧ A = [n, 1])
    (Tb := Cs N 2 Z + Cs N 2 Z) hZ (by simp [Expr.SmallK]) (by simp [Expr.nodes]) ?_ ?_ ?_ bb
  · refine (spec_seq h1 (spec_seq h2 h3)).mono (fun _ h => h) ?_ ?_ (by simp)
    · rintro fr ⟨r, A, rfl, hb, h0, h1, hA⟩
      exact ⟨r, A, rfl, hb, h0, h1, hA⟩
    · exact le_rfl
  · rintro r A hb ⟨h0, hA, hj, h1, h2⟩
    have hc : evalE (enc N r A) (.lt (V 2) (.add (V 0) (C 1))) =
        if r 2 < r 0 + 1 then 1 else 0 := by simp [evalE, getSc_enc hb.zero]
    have hn' : ¬ (r 2 < r 0 + 1) := by
      rw [h0, h2]
      simp only [Nat.sub_zero, not_lt]
      exact Int.add_one_le_iff.2 hnb
    rw [hc, ite_eq_right hn']
  · rintro k r A hb ⟨h0, hA, hj, h1, h2⟩ he
    have hc : evalE (enc N r A) (.lt (V 2) (.add (V 0) (C 1))) =
        if r 2 < r 0 + 1 then 1 else 0 := by simp [evalE, getSc_enc hb.zero]
    have hk : k = 0 := by
      by_contra hk
      have := hlt k hj hk
      rw [hc, h0, h2, ite_eq_left this] at he
      exact one_ne_zero he
    subst hk
    exact ⟨r, A, rfl, hb, h0, by simpa using h1, hA⟩
  · intro k
    have ha : Spec procs (.assign 2 (.mul (V 2) (C 2)))
        (Pr N 2 Z fun r A => BL n bb (k + 1) r A ∧
          evalE (enc N r A) (.lt (V 2) (.add (V 0) (C 1))) ≠ 0)
        (Pr N 2 Z fun r A => r 0 = n ∧ A = [n, 1] ∧ k + 1 ≤ bb ∧ r 1 = ((bb - (k + 1) : ℕ) : ℤ) ∧
          r 2 = 2 ^ (bb - k)) (Cs N 2 Z) (Fb N 2 Z) := by
      apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
      rintro r A hb ⟨⟨h0, hA, hj, h1, h2⟩, -⟩
      have hev : evalE (enc N r A) (.mul (V 2) (C 2)) = 2 ^ (bb - k) := by
        simp only [evalE, getSc_enc hb.zero, h2]
        rw [show bb - k = (bb - (k + 1)) + 1 by omega, pow_succ]
      rw [hev]
      refine ⟨by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hpow k, ?_, hA, hj, ?_, ?_⟩
      · simpa using h0
      · simpa using h1
      · simp
    have hb2 : Spec procs (.assign 1 (.add (V 1) (C 1)))
        (Pr N 2 Z fun r A => r 0 = n ∧ A = [n, 1] ∧ k + 1 ≤ bb ∧
          r 1 = ((bb - (k + 1) : ℕ) : ℤ) ∧ r 2 = 2 ^ (bb - k))
        (Pr N 2 Z (BL n bb k)) (Cs N 2 Z) (Fb N 2 Z) := by
      apply specAR hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes])
      rintro r A hb ⟨h0, hA, hj, h1, h2⟩
      have hev : evalE (enc N r A) (.add (V 1) (C 1)) = ((bb - k : ℕ) : ℤ) := by
        simp only [evalE, getSc_enc hb.zero, h1]
        push_cast [Nat.cast_sub (show k + 1 ≤ bb from hj), Nat.cast_sub (show k ≤ bb by omega)]
        ring
      rw [hev]
      have : bb - k ≤ Z := by omega
      refine ⟨by rw [abs_of_nonneg (by positivity)]; exact_mod_cast this, ?_, hA, by omega, by simp,
        ?_⟩
      · simpa using h0
      · simpa using h2
    exact spec_seq ha hb2 |>.mono (fun _ h => h) (fun _ h => h) le_rfl (by simp)

/-- The loop over the exponents `2 ≤ t ≤ b + 1`. -/
theorem kLoop_spec (hZ : ZOk 2 Z) (hN : 12 ≤ N) (hZb : 4 ^ (bb + 1) ≤ Z)
    (hbb : bb = Nat.size n.toNat) :
    Spec procs kLoop (Pr N 2 Z fun r A => r 0 = n ∧ r 1 = bb ∧ A = [n, 1])
      (fun fr => Ainv n n.toNat (bb + 2) (fr.getAr 0))
      (Cs N 2 Z + ((bb + 2 - 2) * (Cs N 2 Z + (Cs N 2 Z * (40 * bb + 40) + Cs N 2 Z)) +
        Cs N 2 Z)) (Fb N 2 Z) := by
  have hbZ : 2 * bb + 4 ≤ Z := (two_bb_le bb).trans hZb
  refine specForR (v := 3) (lo := C 2) (hi := .add (V 1) (C 2)) 2 (bb + 2) (KInv n n.toNat bb)
    hZ (by omega) (by simp [Expr.SmallK]) (by simp [Expr.nodes]) (by simp [Expr.SmallK])
    (by simp [Expr.nodes]) (by omega) (by omega) ?_ ?_ ?_ ?_
  · rintro fr ⟨r, A, rfl, hb, h0, h1, hA⟩
    refine ⟨r, A, rfl, hb, by simp [evalE], by simpa using h0, by simpa using h1, by simp, ?_⟩
    refine ⟨n, 1, hA, le_rfl, fun h1 => ⟨by omega, pow_one _, ?_⟩⟩
    intro k' a hk2 hk'; omega
  · rintro t r A hb ⟨h0, h1, h3, hA⟩
    refine ⟨h3, ?_⟩
    simp [evalE, getSc_enc hb.zero, h1]
  · intro t ht2 htb
    have hbb1 : 1 ≤ bb := by omega
    have hn0 : 0 < n.toNat := by
      have := Nat.size_pos.1 (by omega : 0 < Nat.size n.toNat)
      exact this
    have hnn : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hnb : n.toNat < 2 ^ bb := by rw [hbb]; exact Nat.lt_size_self _
    exact kBody_spec hZ hN hnn hn0 hnb hZb ht2 (by omega)
  · rintro r A hb ⟨h0, h1, h3, hA⟩
    show Ainv n n.toNat (bb + 2) ((enc N r A).getAr 0)
    rw [getAr_enc]; simpa using hA

/-! ### Initialisation from the input frame -/

/-- The registers of the input frame `⟨x, []⟩`, with register `11` cleared. -/
def r0 (x : List ℤ) (i : ℕ) : ℤ := if i = 11 then 0 else x.getD i 0

theorem sc_init (x : List ℤ) {N : ℕ} (hN : N = max 12 x.length) :
    setPad x 11 0 0 = (List.range N).map (r0 x) := by
  apply List.ext_getElem
  · simp [length_setPad, hN, max_comm]
  · intro j h1 h2
    have h3 := getD_setPad x 11 0 0 j
    rw [List.getElem?_eq_getElem h1] at h3
    simp only [Option.getD_some] at h3
    rw [h3]
    simp only [List.getElem_map, List.getElem_range, r0, List.getD_eq_getElem?_getD]

theorem bd_init (x : List ℤ) {N Z : ℕ} (hN : N = max 12 x.length) (hxZ : ∀ z ∈ x, |z| ≤ Z) :
    Bd N 2 Z (r0 x) [] where
  zero := by
    intro i hi
    have : x.length ≤ i := by omega
    have hne : i ≠ 11 := by omega
    simp only [r0, ite_eq_right hne]
    exact List.getD_eq_default _ _ this
  sb := by
    intro i
    simp only [r0]
    split_ifs
    · simp
    · by_cases hi : i < x.length
      · rw [List.getD_eq_getElem _ _ hi]; exact hxZ _ (List.getElem_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; simp
  Al := by simp
  Ab := by simp

theorem size_sc_le {N Z : ℕ} (fr : Frame) (har : fr.ar = []) (hsl : fr.sc.length ≤ N)
    (hsb : ∀ z ∈ fr.sc, |z| ≤ Z) : fr.size ≤ Fb N 2 Z := by
  have h := Frame.listSize_le fr.sc (Nat.size Z) (fun z hz => bitlen_le_size' (hsb z hz))
  unfold Frame.size Fb
  rw [har]
  simp only [List.map_nil, List.sum_nil, Nat.add_zero]
  calc Frame.listSize fr.sc ≤ fr.sc.length * (Nat.size Z + 1) + 1 := h
    _ ≤ (N + 2 + 2) * (Nat.size Z + 1) := by nlinarith

theorem init_spec (x : List ℤ) {N Z : ℕ} (hN : N = max 12 x.length) (hxZ : ∀ z ∈ x, |z| ≤ Z) :
    Spec procs (.seq (.assign 11 (C 0)) (.clear 0)) (fun fr => fr = ⟨x, []⟩)
      (Pr N 2 Z fun r A => r 0 = x.getD 0 0 ∧ A = []) (Cs N 2 Z + Cs N 2 Z) (Fb N 2 Z) := by
  have hb := bd_init x hN hxZ
  have hsc := sc_init x hN
  have hf1 : (⟨x, []⟩ : Frame).setSc 11 0 = ⟨(List.range N).map (r0 x), []⟩ := by
    simp [Frame.setSc, hsc]
  have hsz1 : ((⟨x, []⟩ : Frame).setSc 11 0).size ≤ Fb N 2 Z := by
    rw [hf1]
    apply size_sc_le _ rfl (by simp [hN])
    intro z hz
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz
    exact hb.sb i
  have h1 : Spec procs (.assign 11 (C 0)) (fun fr => fr = ⟨x, []⟩)
      (fun fr => fr = ⟨(List.range N).map (r0 x), []⟩) (Cs N 2 Z) (Fb N 2 Z) := by
    apply spec_assign
    rintro fr rfl
    have hs0 : (⟨x, []⟩ : Frame).size ≤ Fb N 2 Z := by
      apply size_sc_le _ rfl (by simp [hN])
      exact hxZ
    refine ⟨by simpa [evalE] using hf1, ?_, hs0, by simpa [evalE] using hsz1⟩
    have : costE (⟨x, []⟩ : Frame) (C 0) = 1 := by simp [costE, bitlen]
    rw [this]
    unfold Cs
    omega
  have h2 : Spec procs (.clear 0) (fun fr => fr = ⟨(List.range N).map (r0 x), []⟩)
      (Pr N 2 Z fun r A => r 0 = x.getD 0 0 ∧ A = []) (Cs N 2 Z) (Fb N 2 Z) := by
    apply spec_clear
    rintro fr rfl
    have hs0 : (⟨(List.range N).map (r0 x), []⟩ : Frame).size ≤ Fb N 2 Z := by
      rw [← hf1]; exact hsz1
    refine ⟨⟨r0 x, [], by simp [Frame.setAr, setPad, enc], hb, by simp [r0], rfl⟩, ?_, hs0, ?_⟩
    · unfold Cs; omega
    · have : (⟨(List.range N).map (r0 x), []⟩ : Frame).setAr 0 [] = enc N (r0 x) [] := by
        simp [Frame.setAr, setPad, enc]
      rw [this]; exact hb.reg.size_le
  have := spec_seq h1 h2
  rwa [max_self] at this

theorem main_spec (x : List ℤ) {N Z bb : ℕ} (hN : N = max 12 x.length)
    (hxZ : ∀ z ∈ x, |z| ≤ Z) (hZb : 4 ^ (bb + 1) ≤ Z)
    (hbb : bb = Nat.size (x.getD 0 0).toNat) :
    Spec procs mainS (fun fr => fr = ⟨x, []⟩)
      (fun fr => Ainv (x.getD 0 0) (x.getD 0 0).toNat (bb + 2) (fr.getAr 0))
      (Cs N 2 Z * (100 * (bb + 1) ^ 2)) (Fb N 2 Z) := by
  have hZ : ZOk 2 Z := by
    have := two_bb_le bb
    exact ⟨by omega, by omega⟩
  have hN12 : 12 ≤ N := by omega
  have hp1 : Spec procs (.push 0 (V 0))
      (Pr N 2 Z fun r A => r 0 = x.getD 0 0 ∧ A = [])
      (Pr N 2 Z fun r A => r 0 = x.getD 0 0 ∧ A = [x.getD 0 0]) (Cs N 2 Z) (Fb N 2 Z) := by
    apply specPushR hZ (by simp [Expr.SmallK]) (by simp [Expr.nodes])
    rintro r A hb ⟨h0, hA⟩
    have : evalE (enc N r A) (V 0) = x.getD 0 0 := by simp [evalE, getSc_enc hb.zero, h0]
    rw [this]
    refine ⟨by rw [← h0]; exact hb.sb 0, by simp [hA], h0, by simp [hA]⟩
  have hp2 : Spec procs (.push 0 (C 1))
      (Pr N 2 Z fun r A => r 0 = x.getD 0 0 ∧ A = [x.getD 0 0])
      (Pr N 2 Z fun r A => r 0 = x.getD 0 0 ∧ A = [x.getD 0 0, 1]) (Cs N 2 Z) (Fb N 2 Z) := by
    apply specPushR hZ (by simp [Expr.SmallK]) (by simp [Expr.nodes])
    rintro r A hb ⟨h0, hA⟩
    refine ⟨by have := hZ.1; simp [evalE]; omega, by simp [hA], h0, by simp [hA, evalE]⟩
  have hb := bLoop_spec (procs := procs) (n := x.getD 0 0) hZ hN12 hZb hbb
  have hk := kLoop_spec (procs := procs) (n := x.getD 0 0) hZ hN12 hZb hbb
  have hall := spec_seq (init_spec (procs := procs) x hN hxZ)
    (spec_seq hp1 (spec_seq hp2 (spec_seq hb hk)))
  simp only [max_self] at hall
  refine hall.mono (fun _ h => h) (fun _ h => h) ?_ le_rfl
  generalize Cs N 2 Z = X
  simp only [Nat.add_sub_cancel]
  nlinarith [Nat.zero_le (X * bb), Nat.zero_le (X * bb * bb), Nat.zero_le X]

end BitSteps

/-! ### The final statement -/

section Final

open Real

theorem size_four_pow (bb : ℕ) : Nat.size (4 ^ (bb + 1)) = 2 * bb + 3 := by
  rw [← two_pow_four bb, Nat.size_pow]

theorem wordW_four_pow (bb : ℕ) : wordW (4 ^ (bb + 1)) ≤ 64 * (2 * bb + 3) + 1 := by
  unfold wordW
  have h1 : 4 ^ (bb + 1) + 1 ≤ 2 ^ (2 * bb + 3) := by
    rw [← two_pow_four bb]
    have : 2 ^ (2 * bb + 3) = 2 * 2 ^ (2 * bb + 2) := by rw [pow_succ]; ring
    have := Nat.one_le_two_pow (n := 2 * bb + 2)
    omega
  have h2 : (4 ^ (bb + 1) + 1) ^ 64 ≤ 2 ^ (64 * (2 * bb + 3)) := by
    calc (4 ^ (bb + 1) + 1) ^ 64 ≤ (2 ^ (2 * bb + 3)) ^ 64 := Nat.pow_le_pow_left h1 64
      _ = _ := by rw [← pow_mul, mul_comm]
  exact Nat.size_le.2 (h2.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))

theorem Cs_four_pow (bb : ℕ) : Cs 12 2 (4 ^ (bb + 1)) ≤ 10 ^ 8 * (bb + 1) ^ 2 := by
  have h1 := wordW_four_pow bb
  unfold Cs Fb
  rw [size_four_pow]
  set W := wordW (4 ^ (bb + 1))
  have hq : (W + 1) ^ 2 ≤ (200 * (bb + 1)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith [Nat.zero_le bb]

theorem Fb_four_pow (bb : ℕ) : Fb 12 2 (4 ^ (bb + 1)) = 32 * bb + 64 := by
  unfold Fb; rw [size_four_pow]; ring

theorem halts_of_runFr {p : Prog} {fr : Frame} {ω : ℕ → Bool} {r : Result}
    (h : p.runFr fr ω = some r) : p.HaltsFr fr ω := by
  by_contra hh
  simp [Prog.runFr, hh] at h

theorem prog_halts (x : List ℤ) (ω : ℕ → Bool) : prog.HaltsFr ⟨x, []⟩ ω := by
  have hxZ : ∀ z ∈ x, |z| ≤ ((4 ^ (Nat.size (x.getD 0 0).toNat + 1) +
      (x.map Int.natAbs).sum : ℕ) : ℤ) := by
    intro z hz
    have h1 : z.natAbs ≤ (x.map Int.natAbs).sum :=
      List.le_sum_of_mem (List.mem_map.2 ⟨z, hz, rfl⟩)
    have h2 : |z| = (z.natAbs : ℤ) := Int.abs_eq_natAbs z
    have h1' : (z.natAbs : ℤ) ≤ (((x.map Int.natAbs).sum : ℕ) : ℤ) := by exact_mod_cast h1
    rw [h2, Nat.cast_add]
    have := Int.natCast_nonneg (4 ^ (Nat.size (x.getD 0 0).toNat + 1))
    linarith
  have hspec := main_spec (procs := prog.procs) x (N := max 12 x.length)
    (Z := 4 ^ (Nat.size (x.getD 0 0).toNat + 1) + (x.map Int.natAbs).sum) rfl hxZ
    (Nat.le_add_right _ _) rfl
  obtain ⟨r, hr, -⟩ := LG.spec_runFr (p := prog) (P := fun fr => fr = ⟨x, []⟩) hspec rfl ω
  exact halts_of_runFr hr

/-- From the invariant to the statement of `perfPow_spec`. -/
theorem ainv_final {n bb : ℕ} (hn : 2 ≤ n) (hnb : n < 2 ^ bb) {A : List ℤ}
    (h : Ainv (n : ℤ) n (bb + 2) A) :
    ∃ m k : ℕ, m ^ k = n ∧ (∀ a b : ℕ, 2 ≤ b → a ^ b ≠ m) ∧ A = [(m : ℤ), (k : ℤ)] := by
  obtain ⟨m, kk, hA, hkk, hm⟩ := h
  obtain ⟨hm0, hmk, hmax⟩ := hm (by omega)
  obtain ⟨mm, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  have hmk' : mm ^ kk = n := by exact_mod_cast hmk
  refine ⟨mm, kk, hmk', ?_, by simpa using hA⟩
  intro a b hb hab
  have hmm2 : 2 ≤ mm := by
    by_contra hlt
    have : mm ≤ 1 := by omega
    have := Nat.pow_le_pow_left this kk
    rw [one_pow] at this
    omega
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have : a ≤ 1 := by omega
    have := Nat.pow_le_pow_left this b
    rw [one_pow] at this
    have : 1 ≤ b := by omega
    have : a ^ b ≤ 1 := by
      rcases Nat.lt_or_ge a 1 with h0 | h0
      · have : a = 0 := by omega
        subst this; simp; omega
      · have : a = 1 := by omega
        subst this; simp
    omega
  have hakb : a ^ (b * kk) = n := by rw [pow_mul, hab, hmk']
  have hlt : b * kk < bb + 2 := by
    by_contra hge
    have h1 : 2 ^ (b * kk) ≤ a ^ (b * kk) := Nat.pow_le_pow_left ha2 _
    have h2 : 2 ^ bb ≤ 2 ^ (b * kk) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have := hmax (b * kk) a (by nlinarith) hlt hakb
  nlinarith

theorem size_facts {n : ℕ} (hn : 2 ≤ n) :
    ((Nat.size n : ℕ) : ℝ) ≤ Real.logb 2 n + 1 ∧ 1 ≤ Real.logb 2 n := by
  have hb : 2 ≤ Nat.size n := by
    have : 1 < Nat.size n := Nat.lt_size.2 (by simpa using hn)
    omega
  have h1 : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.1 (by omega)
  have h2 : (((Nat.size n - 1 : ℕ)) : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_natCast]
    exact_mod_cast h1
  have h3 : (((Nat.size n - 1 : ℕ)) : ℝ) = (Nat.size n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [h3] at h2
  have : (2 : ℝ) ≤ (Nat.size n : ℝ) := by exact_mod_cast hb
  exact ⟨by linarith, by linarith⟩

theorem ainv_unique {n bb : ℕ} (hn : 2 ≤ n) (hnb : n < 2 ^ bb) {A A' : List ℤ}
    (h : Ainv (n : ℤ) n (bb + 2) A) (h' : Ainv (n : ℤ) n (bb + 2) A') : A = A' := by
  obtain ⟨m, kk, hA, hkk, hm⟩ := h
  obtain ⟨m', kk', hA', hkk', hm'⟩ := h'
  obtain ⟨hm0, hmk, hmax⟩ := hm (by omega)
  obtain ⟨hm0', hmk', hmax'⟩ := hm' (by omega)
  obtain ⟨mm, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
  obtain ⟨mm', rfl⟩ := Int.eq_ofNat_of_zero_le hm0'
  have e1 : mm ^ kk = n := by exact_mod_cast hmk
  have e2 : mm' ^ kk' = n := by exact_mod_cast hmk'
  have two_le : ∀ {a j : ℕ}, 1 ≤ j → a ^ j = n → 2 ≤ a := by
    intro a j hj ha
    by_contra hlt
    have : a ≤ 1 := by omega
    have := Nat.pow_le_pow_left this j
    rw [one_pow] at this
    omega
  have lt_bb : ∀ {a j : ℕ}, 2 ≤ a → a ^ j = n → j < bb + 2 := by
    intro a j ha haj
    by_contra hge
    have h1 : 2 ^ j ≤ a ^ j := Nat.pow_le_pow_left ha _
    have h2 : 2 ^ bb ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hle1 : kk ≤ kk' := by
    by_cases h2 : 2 ≤ kk
    · exact hmax' kk mm h2 (lt_bb (two_le hkk e1) e1) e1
    · omega
  have hle2 : kk' ≤ kk := by
    by_cases h2 : 2 ≤ kk'
    · exact hmax kk' mm' h2 (lt_bb (two_le hkk' e2) e2) e2
    · omega
  have hk : kk = kk' := le_antisymm hle1 hle2
  subst hk
  have hmm : mm = mm' := Nat.pow_left_injective (by omega) (e1.trans e2.symm)
  subst hmm
  rw [hA, hA']

theorem perfPow_main : ∃ K : ℝ, ∀ n : ℕ, 2 ≤ n → ∃ m k : ℕ, m ^ k = n ∧
    (∀ a b : ℕ, 2 ≤ b → a ^ b ≠ m) ∧ ∀ ω : ℕ → Bool, ∃ r, prog.runFr ⟨[(n : ℤ)], []⟩ ω = some r ∧
      r.out = [(m : ℤ), (k : ℤ)] ∧ (r.time : ℝ) ≤ K * (Real.logb 2 n) ^ 4 + K ∧
      (r.space : ℝ) ≤ K * Real.logb 2 n + K := by
  refine ⟨10 ^ 12, fun n hn => ?_⟩
  set bb := Nat.size n with hbbdef
  have hnb : n < 2 ^ bb := Nat.lt_size_self n
  have hxZ : ∀ z ∈ [(n : ℤ)], |z| ≤ ((4 ^ (bb + 1) : ℕ) : ℤ) := by
    intro z hz
    rw [List.mem_singleton] at hz
    subst hz
    have h1 : 2 ^ bb ≤ 4 ^ (bb + 1) := by
      calc 2 ^ bb ≤ 2 ^ (2 * bb + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 4 ^ (bb + 1) := two_pow_four bb
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (hnb.le.trans h1)
  have hspec := main_spec (procs := prog.procs) [(n : ℤ)] (N := 12) (Z := 4 ^ (bb + 1))
    (bb := bb) (by simp) hxZ le_rfl (by simp [hbbdef])
  have key : ∀ ω : ℕ → Bool, ∃ r, prog.runFr ⟨[(n : ℤ)], []⟩ ω = some r ∧
      ∃ A, r.out = A ∧ Ainv (n : ℤ) n (bb + 2) A ∧
        r.time ≤ 10 ^ 10 * (bb + 1) ^ 4 ∧ r.space ≤ 32 * bb + 64 := by
    intro ω
    obtain ⟨r, hr, fr', hout, hq, ht, hs⟩ :=
      LG.spec_runFr (p := prog) (P := fun fr => fr = ⟨[(n : ℤ)], []⟩) hspec rfl ω
    refine ⟨r, hr, fr'.getAr 0, hout, by simpa using hq, ?_, ?_⟩
    · refine ht.trans ?_
      calc Cs 12 2 (4 ^ (bb + 1)) * (100 * (bb + 1) ^ 2) ≤ 10 ^ 8 * (bb + 1) ^ 2 *
          (100 * (bb + 1) ^ 2) := Nat.mul_le_mul_right _ (Cs_four_pow bb)
        _ = 10 ^ 10 * (bb + 1) ^ 4 := by ring
    · rw [Fb_four_pow] at hs; exact hs
  obtain ⟨r0, hr0, A0, ho0, hA0, -, -⟩ := key (fun _ => false)
  obtain ⟨m, k, hmk, hpp, hA0e⟩ := ainv_final hn hnb hA0
  refine ⟨m, k, hmk, hpp, fun ω => ?_⟩
  obtain ⟨r, hr, A, ho, hA, hT, hS⟩ := key ω
  have hAe : A = A0 := ainv_unique hn hnb hA hA0
  obtain ⟨hf1, hf2⟩ := size_facts hn
  refine ⟨r, hr, by rw [ho, hAe, hA0e], ?_, ?_⟩
  · have h1 : (r.time : ℝ) ≤ 10 ^ 10 * ((bb : ℝ) + 1) ^ 4 := by exact_mod_cast hT
    have h2 : ((bb : ℝ) + 1) ≤ 3 * Real.logb 2 n := by linarith
    have h3 : ((bb : ℝ) + 1) ^ 4 ≤ (3 * Real.logb 2 n) ^ 4 :=
      pow_le_pow_left₀ (by positivity) h2 4
    have h4 : (0 : ℝ) ≤ Real.logb 2 n ^ 4 := by positivity
    nlinarith
  · have h1 : (r.space : ℝ) ≤ 32 * (bb : ℝ) + 64 := by exact_mod_cast hS
    nlinarith

end Final

end IntegerFactorization.Leaf.PerfPow
