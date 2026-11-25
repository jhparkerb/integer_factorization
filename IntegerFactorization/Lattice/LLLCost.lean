import IntegerFactorization.Lattice.LLLMain

/-!
# The integral LLL algorithm as a program (T0.4b, part 9): polynomial cost bounds

With `S = n + m + size(B0) + 2`:

* `Fb_le`: the space bound is at most `256 S⁴`;
* `Tlll_le`: the time bound is at most `2^36 S^12`.

(The paper quotes `O(n⁶ (log B₀)³)` bit operations for a Turing machine; here every statement is
also charged the frame size, and the table is recomputed in every step, which costs a few more
powers of `S`. Only polynomiality in `S` is used later.)
-/

namespace IntegerFactorization.LLL

open Model

/-! ### Powers of two -/

theorem le_two_pow_size (a : ℕ) : a ≤ 2 ^ Nat.size a := (Nat.lt_size_self a).le

theorem size_le_of_le_two_pow {a e : ℕ} (h : a < 2 ^ e) : Nat.size a ≤ e := Nat.size_le.2 h

theorem add_one_le_two_pow {x e : ℕ} (h : x ≤ 2 ^ e) : x + 1 ≤ 2 ^ (e + 1) := by
  rw [pow_succ]; have : 1 ≤ 2 ^ e := Nat.one_le_two_pow; omega

theorem mul_le_two_pow {a c x y : ℕ} (ha : a ≤ 2 ^ x) (hc : c ≤ 2 ^ y) : a * c ≤ 2 ^ (x + y) := by
  rw [pow_add]; exact Nat.mul_le_mul ha hc

theorem le_two_pow_mono {a x y : ℕ} (ha : a ≤ 2 ^ x) (hxy : x ≤ y) : a ≤ 2 ^ y :=
  ha.trans (Nat.pow_le_pow_right (by norm_num) hxy)

theorem add_le_two_pow {a c x : ℕ} (ha : a ≤ 2 ^ x) (hc : c ≤ 2 ^ x) : a + c ≤ 2 ^ (x + 1) := by
  rw [pow_succ]; omega

/-- `ZL n m B0 < 2^(10 S²)`. -/
theorem ZL_lt (n m B0 : ℕ) :
    ZL n m B0 < 2 ^ (10 * (n + m + Nat.size B0 + 2) ^ 2) := by
  set b := Nat.size B0
  have hB0 : B0 ≤ 2 ^ b := le_two_pow_size B0
  have hn : n ≤ 2 ^ n := (Nat.lt_two_pow_self).le
  have hm : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hp : ∀ k, B0 ^ k ≤ 2 ^ (b * k) := fun k => by
    rw [pow_mul]; exact Nat.pow_le_pow_left hB0 k
  have h1 : n * B0 ^ (n + 1) + 1 ≤ 2 ^ (n + b * (n + 1) + 1) :=
    add_one_le_two_pow (mul_le_two_pow hn (hp _))
  have h2 : 2 ^ n * (n * B0 ^ (n + 1) + 1) ≤ 2 ^ (n + (n + b * (n + 1) + 1)) :=
    mul_le_two_pow le_rfl h1
  have h3 : (2 ^ n * (n * B0 ^ (n + 1) + 1)) ^ 2 ≤
      2 ^ (n + (n + b * (n + 1) + 1) + (n + (n + b * (n + 1) + 1))) := by
    rw [sq]; exact mul_le_two_pow h2 h2
  have h4 : 1 + n * (2 ^ n * (n * B0 ^ (n + 1) + 1)) ^ 2 ≤
      2 ^ (n + (n + (n + b * (n + 1) + 1) + (n + (n + b * (n + 1) + 1))) + 1) := by
    rw [add_comm 1]; exact add_one_le_two_pow (mul_le_two_pow hn h3)
  have h5 : XbN n B0 + 1 ≤
      2 ^ (b + (n + (n + (n + b * (n + 1) + 1) + (n + (n + b * (n + 1) + 1))) + 1) + 1) :=
    add_one_le_two_pow (mul_le_two_pow hB0 h4)
  set E1 := b + (n + (n + (n + b * (n + 1) + 1) + (n + (n + b * (n + 1) + 1))) + 1) + 1
  have h6 : 2 * B0 ^ n * (XbN n B0 + 1) * (m + 1) ≤ 2 ^ (1 + b * n + E1 + m) :=
    mul_le_two_pow (mul_le_two_pow (mul_le_two_pow (by norm_num) (hp n)) h5) hm
  set E := 1 + b * n + E1 + m
  have h7 : n * m + n * n + 4 ≤ 2 ^ E := by
    have a1 : n * m ≤ 2 ^ (n + m) := mul_le_two_pow hn (by omega)
    have a2 : n * n ≤ 2 ^ (n + n) := mul_le_two_pow hn hn
    have a3 : 4 ≤ 2 ^ 2 := by norm_num
    have : n * m + n * n ≤ 2 ^ (n + m + n + 1) :=
      add_le_two_pow (le_two_pow_mono a1 (by omega)) (le_two_pow_mono a2 (by omega))
    have := add_le_two_pow (le_two_pow_mono this (le_max_left (n + m + n + 1) 2))
      (le_two_pow_mono a3 (le_max_right (n + m + n + 1) 2))
    exact le_two_pow_mono this (by simp only [E, E1]; omega)
  have hE : E + 1 ≤ 10 * (n + m + b + 2) ^ 2 := by
    simp only [E, E1]; ring_nf; nlinarith
  unfold ZL
  calc _ ≤ 2 ^ E + 2 ^ E := by omega
    _ = 2 ^ (E + 1) := by rw [pow_succ]; ring
    _ < 2 ^ (E + 1) * 2 := by have : 0 < 2 ^ (E + 1) := by positivity
                              omega
    _ = 2 ^ (E + 2) := by rw [pow_succ, pow_succ, pow_succ]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by
        simp only [E, E1] at hE ⊢; nlinarith)

/-! ### Counting statements -/

theorem Tbody_le (n m Z : ℕ) :
    Tbody n m Z ≤ (3 * n ^ 2 * m + 4 * n ^ 3 + 20 * n ^ 2 + 15 * n + 8 * m + 17) * Cs n m Z := by
  unfold Tbody Tgs Tgi Tent Tip Tlv TfindS Tfi Tsv Tbr Tred TfindLS TlkS Tsw
  simp only [Nat.sub_zero]
  set C := Cs n m Z
  have : (n - 1) * (C + ((C + C + (C + (C + C))) + C)) ≤ n * (7 * C) := by
    have : n - 1 ≤ n := Nat.sub_le _ _
    calc _ ≤ n * (C + ((C + C + (C + (C + C))) + C)) := Nat.mul_le_mul_right _ this
      _ = n * (7 * C) := by ring
  nlinarith

theorem Tbody_le' {n m Z S : ℕ} (hS : n + m + 2 ≤ S) : Tbody n m Z ≤ 24 * S ^ 3 * Cs n m Z := by
  refine (Tbody_le n m Z).trans (Nat.mul_le_mul_right _ ?_)
  have hn : n ≤ S := by omega
  have hm : m ≤ S := by omega
  have h2 : 2 ≤ S := by omega
  have : n ^ 2 * m ≤ S ^ 3 := by
    calc n ^ 2 * m ≤ S ^ 2 * S := Nat.mul_le_mul (Nat.pow_le_pow_left hn 2) hm
      _ = S ^ 3 := by ring
  have : n ^ 3 ≤ S ^ 3 := Nat.pow_le_pow_left hn 3
  have : n ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left hn 2
  have : 2 * S ^ 2 ≤ S ^ 3 := by rw [pow_succ]; nlinarith
  have : 4 * S ≤ S ^ 3 := by
    have : 4 ≤ S ^ 2 := by nlinarith
    rw [pow_succ]; nlinarith
  have : 8 ≤ S ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ S ^ 3 := Nat.pow_le_pow_left h2 3
  nlinarith

theorem size_pow_le (a k : ℕ) : Nat.size (a ^ k) ≤ k * Nat.size a + 1 := by
  apply Nat.size_le.2
  calc a ^ k ≤ (2 ^ Nat.size a) ^ k := Nat.pow_le_pow_left (le_two_pow_size a) k
    _ = 2 ^ (k * Nat.size a) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ (k * Nat.size a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

theorem Kit_le {n B0 S : ℕ} (hS : n + Nat.size B0 + 2 ≤ S) : Kit n B0 ≤ 9 * S ^ 5 := by
  unfold Kit stepBound
  have h1 := size_pow_le B0 (n * n)
  have hn : n ≤ S := by omega
  have hb : Nat.size B0 ≤ S := by omega
  have h2 : 2 ≤ S := by omega
  have e1 : Nat.size (B0 ^ (n * n)) ≤ 2 * S ^ 3 := by
    have : n * n * Nat.size B0 ≤ S ^ 3 := by
      calc n * n * Nat.size B0 ≤ S * S * S := Nat.mul_le_mul (Nat.mul_le_mul hn hn) hb
        _ = S ^ 3 := by ring
    have : 1 ≤ S ^ 3 := Nat.one_le_pow _ _ (by omega)
    omega
  have e2 : n * (n + 1) + 2 ≤ S ^ 2 := by
    have : n + 2 ≤ S := by omega
    nlinarith
  calc 4 * Nat.size (B0 ^ (n * n)) * (n * (n + 1) + 2) + 1 ≤ 4 * (2 * S ^ 3) * S ^ 2 + 1 := by
        gcongr
    _ ≤ 9 * S ^ 5 := by
        have : 1 ≤ S ^ 5 := Nat.one_le_pow _ _ (by omega)
        nlinarith

/-! ### Word size, frame size and statement cost -/

theorem size_ZL_le (n m B0 : ℕ) : Nat.size (ZL n m B0) ≤ 10 * (n + m + Nat.size B0 + 2) ^ 2 :=
  Nat.size_le.2 (ZL_lt n m B0)

theorem wordW_ZL_le (n m B0 : ℕ) :
    wordW (ZL n m B0) ≤ 640 * (n + m + Nat.size B0 + 2) ^ 2 + 1 := by
  unfold wordW
  apply Nat.size_le.2
  set E := 10 * (n + m + Nat.size B0 + 2) ^ 2
  have h1 : ZL n m B0 + 1 ≤ 2 ^ E := ZL_lt n m B0
  calc (ZL n m B0 + 1) ^ 64 ≤ (2 ^ E) ^ 64 := Nat.pow_le_pow_left h1 64
    _ = 2 ^ (64 * E) := by rw [← pow_mul, mul_comm]
    _ < 2 ^ (640 * (n + m + Nat.size B0 + 2) ^ 2 + 1) :=
        Nat.pow_lt_pow_right (by norm_num) (by simp only [E]; omega)

/-- **Space bound.** -/
theorem Fb_le (n m B0 : ℕ) :
    Fb n m (ZL n m B0) ≤ 256 * (n + m + Nat.size B0 + 2) ^ 4 := by
  have h := size_ZL_le n m B0
  set S := n + m + Nat.size B0 + 2
  unfold Fb
  have hn : n ≤ S := by omega
  have hm : m ≤ S := by omega
  have h2 : 2 ≤ S := by omega
  have a1 : 17 + n * m + n * n + 3 ≤ 7 * S ^ 2 := by nlinarith
  have a2 : Nat.size (ZL n m B0) + 1 ≤ 11 * S ^ 2 := by nlinarith
  calc _ ≤ 7 * S ^ 2 * (11 * S ^ 2) := Nat.mul_le_mul a1 a2
    _ ≤ _ := by ring_nf; omega

theorem Cs_le (n m B0 : ℕ) :
    Cs n m (ZL n m B0) ≤ 2 ^ 26 * (n + m + Nat.size B0 + 2) ^ 4 := by
  have hW := wordW_ZL_le n m B0
  have hF := Fb_le n m B0
  set S := n + m + Nat.size B0 + 2
  have h2 : 2 ≤ S := by omega
  have hW' : (wordW (ZL n m B0) + 1) ^ 2 ≤ 641 ^ 2 * S ^ 4 := by
    have : wordW (ZL n m B0) + 1 ≤ 641 * S ^ 2 := by nlinarith
    calc _ ≤ (641 * S ^ 2) ^ 2 := Nat.pow_le_pow_left this 2
      _ = _ := by ring
  have : 1 ≤ S ^ 4 := Nat.one_le_pow _ _ (by omega)
  unfold Cs
  nlinarith

/-- **Time bound.** -/
theorem Tlll_le (n m B0 : ℕ) :
    Tlll n m B0 ≤ 2 ^ 34 * (n + m + Nat.size B0 + 2) ^ 12 := by
  have hC := Cs_le n m B0
  set S := n + m + Nat.size B0 + 2
  have hB := Tbody_le' (Z := ZL n m B0) (show n + m + 2 ≤ S by omega)
  have hK := Kit_le (show n + Nat.size B0 + 2 ≤ S by omega)
  have h2 : 2 ≤ S := by omega
  set C := Cs n m (ZL n m B0)
  unfold Tlll
  have e1 : Kit n B0 * (C + Tbody n m (ZL n m B0)) ≤ 9 * S ^ 5 * (25 * S ^ 3 * C) := by
    apply Nat.mul_le_mul hK
    have : C ≤ S ^ 3 * C := Nat.le_mul_of_pos_left _ (by positivity)
    nlinarith
  have e2 : 4 * C ≤ 4 * S ^ 8 * C := by
    have : 1 ≤ S ^ 8 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc _ ≤ 229 * S ^ 8 * C := by nlinarith
    _ ≤ 229 * S ^ 8 * (2 ^ 26 * S ^ 4) := Nat.mul_le_mul_left _ hC
    _ ≤ _ := by ring_nf; omega

end IntegerFactorization.LLL
