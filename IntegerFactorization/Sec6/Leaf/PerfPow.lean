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
def mainS : Stmt := .seq (.assign 11 (C 0)) (.seq (.clear 0) restS)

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

variable {N Z : ℕ} {procs : List Stmt} {n : ℤ} {nn bb k hh : ℕ} {E : List ℤ → Prop} {s : ℕ}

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
    (1 ≤ n → m ^ kk = n ∧ ∀ k' a : ℕ, 2 ≤ k' → k' < t → a ^ k' = nn → k' ≤ kk)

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

end BitSteps

end IntegerFactorization.Leaf.PerfPow
