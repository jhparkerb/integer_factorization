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

end IntegerFactorization.Leaf.PerfPow
