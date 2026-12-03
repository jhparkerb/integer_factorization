import IntegerFactorization.Sec6.ZPolyInt
import IntegerFactorization.Sec5.Lemma52Bounds
import IntegerFactorization.StatedStepCosts

/-!
# Lemma 5.2 as a computation (PDF pp. 43–44)

The algorithm of the proof of Lemma 5.2 (PDF pp. 43–44) as a deterministic `Comp`, built from
the §2.1 integer primitives (PDF p. 7) and the one step whose cost the paper states:

1. **`Γ̃(X) mod f̃`** (`Γlist`), charged within the paper's cost (p. 44: "compute `Γ̃(X)`
   sequentially in `ℤ[X]/(f̃_ι)` … Each linear-factor update multiplies `O(d)` coefficients of
   `O(B_bit)` bits by `O(ln N + d ln M)`-bit integers, taking total time `O(d³ B²_bit)` and space
   `O(d² B_bit)`"), the field `gammaTilde` of `StatedStepCosts`: time `≤ C d³ B²`, space `≤ C d² B`.
2. **`B_bit`** (`bbitC`; paper silent on computing it): `Q = (2dM)^{4d³}(2N)^{M_fac}(2M)^{dM_fac}`
   by §2.1 multiplications (square-and-multiply, `powSqC`), then `B_bit = ⌈log₂ Q⌉`, the bit
   length of `Q − 1` (one §2.1 subtraction; the bit length is read, not charged).
3. **Initialization in `𝔽_{3^d}`** (`initC`; p. 43: "`α₀ := Γ̃ mod (3, h₀)` … Check
   `α₀^{(3^d−1)/2} = 1` in `𝔽_{3^d}^×` (else output `NOT_SQUARE`). … `β₀ := α₀^{(3^d+1)/4}` …
   `γ₀ := (2β₀)^{3^d−2}`"), with the `𝔽₃[X]` routines of `FlPolyComp` (`flRedC`, `flPowModC`,
   `flMulC`) and `3^d` by `powC`; the test `= 1` is not charged.
4. **`K`** (`kC`; p. 43: "Let `K ∈ ℕ` be minimal with `3^{2^K} > 2^{B_bit+2}`"): `3, 3², 3⁴, …` by
   §2.1 squarings until the (uncharged) comparison holds. The run keeps the table
   `[3^{2^0}, …, 3^{2^K}]` of these powers (`pow3Table K`) and reads every modulus of steps 5–7
   from it; no step computes a power of `3` outside a charge.
5. **The residues of `f̃` and `Γ̃ mod f̃` mod `3^{2^k}`, `k = K, …, 0`** (`chainC`; paper silent
   on how `mod (3^{2^k}, f̃_ι)` is computed): reduced once mod `3^{2^K}`, then each from the next
   (§2.1 divisions).
6. **The Newton loop** (`newtonC`; p. 43: "iterate for `k = 0, …, K−1`:
   `γ_{k+1} := γ_k(2 − 2β_kγ_k) mod (3^{2^k}, f̃_ι)`,
   `β_{k+1} := (β_k + (Γ_K − β_k²)γ_{k+1}) mod (3^{2^{k+1}}, f̃_ι)`"), an overwrite loop of passes
   built from the routines mod `(3ⁿ, f̃)` of `ZPolyComp`.
7. **The final test** (`finalC`; p. 44: "Let `β̂(X)` be the balanced representative of `β_K` …
   test `|b̂_j| ≤ 2^{B_bit}` and `β̂(X)² ≡ Γ̃(X) (mod f̃_ι)`, returning `β̂(X)` if true and
   `NOT_SQUARE` otherwise"): `β̂` (`balListC`), `β̂²` and its remainder by `f̃` over `ℤ`
   (`zMulZC`, `zRemZC`); the comparisons are not charged.

`NOT_SQUARE` is `none`.
-/

namespace IntegerFactorization

open Polynomial FlPoly ZPoly
open scoped _root_.IntegerFactorization.Comp

namespace Comp

/-- One pass, then the rest of an overwrite loop. -/
theorem DetB.iterate_cons' {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} {x : γ} {xs : List γ}
    {s s' v : σ} {t₁ t₂ sp S : ℕ} (h1 : DetB (step x s) s' t₁ sp)
    (hS : Sized.bits s + sp ≤ S) (h2 : DetB (Comp.iterate step xs s') v t₂ S) :
    DetB (Comp.iterate step (x :: xs) s) v (t₁ + t₂) S := by
  refine ⟨fun ω => ?_, fun ω => ?_, fun ω => ?_⟩
  · rw [out_iterate_cons, h1.out, Option.bind_some, h2.out]
  · rw [time_iterate_cons]
    obtain ⟨q, hq, hqt, -⟩ := h1.eq_some (evens ω)
    rw [hq]
    simp only [Option.elim_some]
    calc q.time + (Comp.iterate step xs s').time (odds ω) ≤ (t₁ : ℕ∞) + (t₂ : ℕ∞) :=
          add_le_add hqt (h2.time _)
      _ = ((t₁ + t₂ : ℕ) : ℕ∞) := by push_cast; rfl
  · rw [space_iterate_cons]
    obtain ⟨q, hq, -, hqs⟩ := h1.eq_some (evens ω)
    rw [hq]
    simp only [Option.elim_some]
    refine max_le ?_ (h2.space _)
    calc (Sized.bits s : ℕ∞) + q.space ≤ (Sized.bits s : ℕ∞) + (sp : ℕ∞) := add_le_add le_rfl hqs
      _ = ((Sized.bits s + sp : ℕ) : ℕ∞) := by push_cast; rfl
      _ ≤ (S : ℕ∞) := by exact_mod_cast hS

/-- The overwrite loop over `x, x+1, …, x+n−1` with deterministic passes, a per-pass time `T y`,
and an invariant `I y` before the pass on `y`. -/
theorem DetB.iterate_range_T {σ : Type} [Sized σ]
    {step : ℕ → σ → Comp σ} (g : ℕ → σ → σ) (I : ℕ → σ → Prop) (T : ℕ → ℕ) (S : ℕ)
    (h : ∀ y s, I y s → I (y + 1) (g y s) ∧
      ∃ sp, DetB (step y s) (g y s) (T y) sp ∧ Sized.bits s + sp ≤ S) :
    ∀ (n x : ℕ) (s : σ), I x s →
      I (x + n) ((List.range' x n).foldl (fun s y => g y s) s) ∧
      DetB (Comp.iterate step (List.range' x n) s) ((List.range' x n).foldl (fun s y => g y s) s)
        ((List.range' x n).map T).sum S
  | 0, x, s, hs => ⟨by simpa using hs, (detB_pure s).mono (by simp) (Nat.zero_le _)⟩
  | n + 1, x, s, hs => by
    obtain ⟨hI, sp, hd, hS⟩ := h x s hs
    obtain ⟨ih1, ih2⟩ := DetB.iterate_range_T g I T S h n (x + 1) (g x s) hI
    rw [List.range'_succ]
    refine ⟨by simpa [show x + (n + 1) = x + 1 + n by omega] using ih1, ?_⟩
    simpa using DetB.iterate_cons' hd hS ih2

theorem DetB.of_eq {α : Type} {c : Comp α} {v w : α} {t s : ℕ} (h : DetB c v t s) (e : v = w) :
    DetB c w t s := e ▸ h

end Comp

namespace HenselSqrt

theorem fits_three_pow (k : ℕ) : Fits (2 ^ (k + 1)) ((3 : ℤ) ^ 2 ^ k) := by
  unfold Fits
  rw [Int.natAbs_pow]
  simp only [Int.reduceAbs]
  have h1 : (3 : ℕ) ^ 2 ^ k < 4 ^ 2 ^ k :=
    Nat.pow_lt_pow_left (by norm_num) (pow_ne_zero _ two_ne_zero)
  have h2 : (4 : ℕ) ^ 2 ^ k = 2 ^ 2 ^ (k + 1) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ, mul_comm]
  omega

/-- The table `[3^{2^0}, …, 3^{2^K}]` of the moduli of Lemma 5.2 (PDF p. 43), the value `kC`
computes and the run holds. -/
def pow3Table (K : ℕ) : List ℤ := (List.range (K + 1)).map fun j => (3 : ℤ) ^ 2 ^ j

theorem pow3Table_succ (K : ℕ) : pow3Table (K + 1) = pow3Table K ++ [3 ^ 2 ^ (K + 1)] := by
  rw [pow3Table, List.range_succ, List.map_append]; rfl

theorem getD_pow3Table {K j : ℕ} (h : j ≤ K) : (pow3Table K).getD j 0 = 3 ^ 2 ^ j := by
  rw [pow3Table, List.getD_eq_getElem _ _ (by simp; omega)]; simp

theorem getLastD_pow3Table (K : ℕ) : (pow3Table K).getLastD 0 = 3 ^ 2 ^ K := by
  cases K with
  | zero => rfl
  | succ K => rw [pow3Table_succ, List.getLastD_eq_getLast?, List.getLast?_concat]; rfl

/-- The bits of the table: `≤ 2^{K+2} + K`. -/
theorem bits_pow3Table : ∀ K, Sized.bits (pow3Table K) ≤ 2 ^ (K + 2) + K
  | 0 => by decide
  | K + 1 => by
    have ih := bits_pow3Table K
    have hb := bits_le_of_fits (fits_three_pow (K + 1))
    have e : Sized.bits (pow3Table (K + 1)) =
        Sized.bits (pow3Table K) + Sized.bits ((3 : ℤ) ^ 2 ^ (K + 1)) := by
      rw [pow3Table_succ]
      show ((pow3Table K ++ _).map Sized.bits).sum + 1 = ((pow3Table K).map Sized.bits).sum + 1 + _
      simp; ring
    have e2 : 2 ^ (K + 1 + 2) = 2 * 2 ^ (K + 2) := by ring
    have e3 : 2 ^ (K + 1 + 1) = 2 ^ (K + 2) := rfl
    omega

end HenselSqrt

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-! ### Square-and-multiply over `ℤ` -/

/-- One pass of square-and-multiply for the exponent prefix `m`: from `x^{⌊m/2⌋}`, square (§2.1
`mul`) and, for odd `m`, multiply by `x`; the pass for `m = 0` does nothing (the prefix is the loop
counter, not charged). -/
noncomputable def powSqPass (x : ℤ) (m : ℕ) (acc : ℤ) : Comp ℤ :=
  if m = 0 then Comp.pure acc else
    (prim.mul acc acc).run >>=ᶜ fun a2 => if m % 2 = 0 then Comp.pure a2 else (prim.mul a2 x).run

/-- **`xᵉ`** by square-and-multiply: an overwrite loop over the prefixes of `e` (`powExps`). -/
noncomputable def powSqC (x : ℤ) (e : ℕ) : Comp ℤ :=
  Comp.iterate (prim.powSqPass x) (powExps e (e + 1)) 1

/-! ### `B_bit` -/

/-- **`B_bit`** (PDF p. 43: "`B_bit := ⌈4d³ log₂(2dM) + M_fac(log₂(2N) + d log₂(2M))⌉`"; paper
silent on computing it): `Q = (2dM)^{4d³}(2N)^{M_fac}(2M)^{d M_fac}` by §2.1 multiplications
(`(2N)^{M_fac} = 1` when `M_fac = 0`, a test not charged), then the bit length of `Q − 1` (one §2.1
subtraction; reading the bit length is not charged). -/
noncomputable def bbitC (d M N m : ℕ) : Comp ℕ :=
  (prim.mul 2 d).run >>=ᶜ fun d2 => (prim.mul d2 M).run >>=ᶜ fun X =>
  (prim.mul 4 d).run >>=ᶜ fun e1 => (prim.mul e1 d).run >>=ᶜ fun e2 =>
  (prim.mul e2 d).run >>=ᶜ fun e3 => prim.powSqC X e3.toNat >>=ᶜ fun A =>
  (if m = 0 then Comp.pure 1 else (prim.mul 2 N).run >>=ᶜ fun N2 => prim.powSqC N2 m) >>=ᶜ
  fun Bn => (prim.mul 2 M).run >>=ᶜ fun M2 => (prim.mul d m).run >>=ᶜ fun dm =>
  prim.powSqC M2 dm.toNat >>=ᶜ fun Cm => (prim.mul A Bn).run >>=ᶜ fun AB =>
  (prim.mul AB Cm).run >>=ᶜ fun Q => prim.subC Q 1 >>=ᶜ fun Q1 => Comp.pure Q1.natAbs.size

/-! ### Initialization in `𝔽_{3^d}` -/

/-- **Initialization in `𝔽_{3^d}^×`** (PDF p. 43) on the stored `f̃` (`fl`: its `d` lower
coefficients) and `Γ̃ mod f̃` (`Γl`): `h₀ = f̃ mod 3`, `α₀ = Γ̃ mod (3, h₀)`, the Euler check, and
`(β₀, γ₀)`; `none` is `NOT_SQUARE`. -/
noncomputable def initC (fl Γl : List ℤ) (d : ℕ) : Comp (Option (List ℤ × List ℤ)) :=
  prim.flRedC 3 (fl ++ [1]) >>=ᶜ fun h0 => prim.flRedC 3 Γl >>=ᶜ fun α0 =>
  prim.powC 3 d >>=ᶜ fun q => prim.subC q 1 >>=ᶜ fun q1 =>
  (prim.divmod q1 2 two_ne_zero).run >>=ᶜ fun e1 =>
  prim.flPowModC 3 α0 e1.1.toNat h0 >>=ᶜ fun t =>
  if t = [1] then
    (prim.add q 1).run >>=ᶜ fun q2 => (prim.divmod q2 4 four_ne_zero).run >>=ᶜ fun e2 =>
    prim.flPowModC 3 α0 e2.1.toNat h0 >>=ᶜ fun β0 => prim.flMulC 3 [2] β0 >>=ᶜ fun b2 =>
    prim.subC q 2 >>=ᶜ fun e3 => prim.flPowModC 3 b2 e3.toNat h0 >>=ᶜ fun γ0 =>
    Comp.pure (some (β0, γ0))
  else Comp.pure none

/-! ### `K` -/

/-- One pass of the search for `K`, on the table `[3^{2^0}, …, 3^{2^k}]` and `k`: while
`P = 3^{2^k} ≤ 2^{B+2}` (its last entry; comparison not charged), square `P` (§2.1 `mul`), append
the square to the table and count (the counter is not charged). -/
noncomputable def kPass (B : ℕ) (_ : ℕ) (s : List ℤ × ℕ) : Comp (List ℤ × ℕ) :=
  if 2 ^ (B + 2) < s.1.getLastD 0 then Comp.pure s else
    (prim.mul (s.1.getLastD 0) (s.1.getLastD 0)).run >>=ᶜ fun P => Comp.pure (s.1 ++ [P], s.2 + 1)

/-- **`K`, minimal with `3^{2^K} > 2^{B+2}`** (PDF p. 43): an overwrite loop of `B + 2` passes
(`K ≤ B + 2`, so the bound is never reached). Returns the table `[3^{2^0}, …, 3^{2^K}]` of the
moduli of the later steps (`pow3Table K`), and `K`. -/
noncomputable def kC (B : ℕ) : Comp (List ℤ × ℕ) :=
  Comp.iterate (prim.kPass B) (List.range (B + 2)) ([3], 0)

/-! ### The residues mod `3^{2^k}` -/

/-- One pass of the chain: from the table whose first entry is `(f̃, Γ̃ mod f̃) mod 3^{2^{k+1}}`,
prepend the entry mod `3^{2^k}` (coefficientwise §2.1 divisions; the modulus is the entry `k` of
the table `pw` of `kC`). -/
noncomputable def chainPass (pw : List ℤ) (k : ℕ) (tbl : List (List ℤ × List ℤ)) :
    Comp (List (List ℤ × List ℤ)) :=
  prim.zRedC (pw.getD k 0) (tbl.headD ([], [])).1 >>=ᶜ fun f0 =>
  prim.zRedC (pw.getD k 0) (tbl.headD ([], [])).2 >>=ᶜ fun g0 => Comp.pure ((f0, g0) :: tbl)

/-- **The table `(f̃ mod 3^{2^k}, (Γ̃ mod f̃) mod 3^{2^k})`, `k = 0, …, K`**: reduce mod
`3^{2^K}`, then an overwrite loop over `k = K−1, …, 0` (the moduli read from the table `pw` of
`kC`). -/
noncomputable def chainC (pw : List ℤ) (K : ℕ) (fl Γl : List ℤ) : Comp (List (List ℤ × List ℤ)) :=
  prim.zRedC (pw.getD K 0) fl >>=ᶜ fun fK => prim.zRedC (pw.getD K 0) Γl >>=ᶜ fun gK =>
  Comp.iterate (prim.chainPass pw) (List.range K).reverse [(fK, gK)]

/-! ### The Newton loop -/

/-- **One Newton pass `k`** (PDF p. 43) on `(β_k, γ_k)`:
`γ_{k+1} := γ_k(2 − 2β_kγ_k) mod (3^{2^k}, f̃)`,
`β_{k+1} := (β_k + (Γ_K − β_k²)γ_{k+1}) mod (3^{2^{k+1}}, f̃)`, with the table entries `k`
and `k + 1` for `f̃` and `Γ_K`, and the entries `k` and `k + 1` of the table `pw` of `kC` for the
moduli `3^{2^k}` and `3^{2^{k+1}}`. -/
noncomputable def newtonPassC (pw : List ℤ) (tbl : List (List ℤ × List ℤ)) (k : ℕ)
    (s : List ℤ × List ℤ) : Comp (List ℤ × List ℤ) :=
  prim.zMulC (pw.getD k 0) s.1 s.2 >>=ᶜ fun t1 => prim.zLinC (pw.getD k 0) 2 [2] t1 >>=ᶜ fun t2 =>
  prim.zMulC (pw.getD k 0) s.2 t2 >>=ᶜ fun t3 =>
  prim.zRemC (pw.getD k 0) (tbl.getD k ([], [])).1 t3 >>=ᶜ fun γ' =>
  prim.zMulC (pw.getD (k + 1) 0) s.1 s.1 >>=ᶜ fun u1 =>
  prim.zLinC (pw.getD (k + 1) 0) 1 (tbl.getD (k + 1) ([], [])).2 u1 >>=ᶜ fun u2 =>
  prim.zMulC (pw.getD (k + 1) 0) u2 γ' >>=ᶜ fun u3 =>
  prim.zLinC (pw.getD (k + 1) 0) (-1) s.1 u3 >>=ᶜ fun u4 =>
  prim.zRemC (pw.getD (k + 1) 0) (tbl.getD (k + 1) ([], [])).1 u4 >>=ᶜ fun β' =>
  Comp.pure (β', γ')

/-- **The Newton loop** for `k = 0, …, K−1` (an overwrite loop). -/
noncomputable def newtonC (pw : List ℤ) (tbl : List (List ℤ × List ℤ)) (K : ℕ)
    (s0 : List ℤ × List ℤ) : Comp (List ℤ × List ℤ) :=
  Comp.iterate (prim.newtonPassC pw tbl) (List.range K) s0

/-! ### The final test -/

/-- **The final test** (PDF p. 44) on `β_K` (residue mod `P = 3^N`, `N = 2^K`, the last entry of
the table of `kC`): `β̂`, `β̂² mod f̃` over `ℤ`, and the (uncharged) tests `β̂² ≡ Γ̃ (mod f̃)` and
`|b̂_j| ≤ 2^B`. -/
noncomputable def finalC (P : ℤ) (B : ℕ) (fl Γl βK : List ℤ) : Comp (Option ℤ[X]) :=
  prim.balListC P βK >>=ᶜ fun βh => prim.zMulZC βh βh >>=ᶜ fun sq =>
  prim.zRemZC fl sq >>=ᶜ fun r =>
  Comp.pure (if pad r Γl.length = Γl ∧ ∀ a ∈ βh, |a| ≤ 2 ^ B then some (toPolyR ℤ βh) else none)

end Primitives

/-! ### The inputs -/

namespace FormField

variable (F : FormField)

/-- The stored `f̃`: its `d` lower coefficients (it is monic of degree `d`). -/
noncomputable def flist : List ℤ := (List.range F.d).map F.ftil.coeff

/-- The stored `Γ̃(X) mod f̃`: its `d` coefficients. -/
noncomputable def Γlist {m : ℕ} (ab : Fin m → ℤ × ℤ) : List ℤ :=
  (List.range F.d).map (F.Γpoly ab %ₘ F.ftil).coeff

end FormField

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-- **The algorithm of Lemma 5.2** (PDF pp. 43–44) on the form field `F` (it reads `f̃_ι`), `N`,
`M` and the `M_fac = m` pairs `ab`: steps 1–7 of the file docstring. `none` is `NOT_SQUARE`. -/
noncomputable def sqrtC [sc : StatedStepCosts prim.C] (F : FormField) (N M m : ℕ)
    (ab : Fin m → ℤ × ℤ) : Comp (Option ℤ[X]) :=
  Comp.charge (sc.gammaTilde F.d (FormField.Bbit F.d M N m)).time
    (sc.gammaTilde F.d (FormField.Bbit F.d M N m)).space (F.Γlist ab) >>=ᶜ fun Γl =>
  prim.bbitC F.d M N m >>=ᶜ fun B =>
  prim.initC F.flist Γl F.d >>=ᶜ fun o =>
  match o with
  | none => Comp.pure none
  | some s0 =>
    prim.kC B >>=ᶜ fun PK => prim.chainC PK.1 PK.2 F.flist Γl >>=ᶜ fun tbl =>
    prim.newtonC PK.1 tbl PK.2 s0 >>=ᶜ fun s => prim.finalC (PK.1.getD PK.2 0) B F.flist Γl s.1

/-! ### Cost of square-and-multiply -/

theorem one_le_ilg (a : ℤ) : 1 ≤ ilg a := le_max_left _ _

theorem fits_pow_ilg (x : ℤ) {k m : ℕ} (hk : k ≤ m) (hm : 1 ≤ m) : Fits (m * ilg x) (x ^ k) := by
  unfold Fits
  have hb : x.natAbs < 2 ^ ilg x :=
    lt_of_lt_of_le (Nat.lt_size_self x.natAbs) (Nat.pow_le_pow_right (by norm_num)
        (le_max_right _ _))
  rw [Int.natAbs_pow]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [pow_zero]
    exact Nat.one_lt_two_pow (Nat.mul_ne_zero (by omega) (by have := one_le_ilg x; omega))
  · calc x.natAbs ^ k < (2 ^ ilg x) ^ k := Nat.pow_lt_pow_left hb (by omega)
      _ = 2 ^ (k * ilg x) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (m * ilg x) := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ hk)

/-- The time of one square-and-multiply pass on the prefix `m`. -/
def powSqT (b m : ℕ) : ℕ := if m = 0 then 0 else 2 * (prim.C * (m * b) ^ 2)

theorem detB_powSqPass (x : ℤ) (m : ℕ) :
    DetB (prim.powSqPass x m (x ^ (m / 2))) (x ^ m) (prim.powSqT (ilg x) m)
      (m * ilg x + 1 + prim.C * (m * ilg x)) := by
  unfold powSqPass powSqT
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, Nat.zero_div, pow_zero]
    exact (detB_pure _).mono le_rfl (Nat.zero_le _)
  · simp only [hm, ↓reduceIte]
    have hm1 : 1 ≤ m := by omega
    have hE : 1 ≤ m * ilg x := Nat.mul_pos hm1 (one_le_ilg x)
    have f1 := fits_pow_ilg x (k := m / 2) (Nat.div_le_self _ _) hm1
    have h1 := prim.detB_prim2 hE f1 f1 (prim.mul (x ^ (m / 2)) (x ^ (m / 2)))
    have e2 : x ^ (m / 2) * x ^ (m / 2) = x ^ (2 * (m / 2)) := by rw [← pow_add]; ring_nf
    have f2 : Fits (m * ilg x) (x ^ (m / 2) * x ^ (m / 2)) := by
      rw [e2]; exact fits_pow_ilg x (by omega) hm1
    have hb2 := bits_le_of_fits f2
    by_cases hev : m % 2 = 0
    · simp only [hev, ↓reduceIte]
      refine ((h1.bind (detB_pure _)).of_eq ?_).mono (by omega) ?_
      · rw [e2]; congr 1; omega
      · exact max_le (by omega) (by omega)
    · simp only [hev, ↓reduceIte]
      have fx : Fits (m * ilg x) x := by simpa using fits_pow_ilg x (k := 1) hm1 hm1
      have h2 := prim.detB_prim2 hE f2 fx (prim.mul (x ^ (m / 2) * x ^ (m / 2)) x)
      refine ((h1.bind h2).of_eq ?_).mono (by omega) ?_
      · rw [e2, ← pow_succ]; congr 1; omega
      · exact max_le (by omega) (by omega)

theorem powExps_sum_sq (e : ℕ) : ∀ k, ((powExps e k).map (· ^ 2)).sum =
    ∑ i ∈ Finset.range k, (e / 2 ^ i) ^ 2
  | 0 => by simp [powExps]
  | k + 1 => by
    rw [powExps_succ, List.map_cons, List.sum_cons, powExps_sum_sq e k, Finset.sum_range_succ,
      add_comm]

theorem sum_sq_div_pow : ∀ (k e : ℕ), ∑ i ∈ Finset.range k, (e / 2 ^ i) ^ 2 ≤ 2 * e ^ 2
  | 0, e => by simp
  | k + 1, e => by
    rw [Finset.sum_range_succ']
    have e1 : ∑ i ∈ Finset.range k, (e / 2 ^ (i + 1)) ^ 2 =
        ∑ i ∈ Finset.range k, (e / 2 / 2 ^ i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.div_div_eq_div_mul, ← pow_succ']
    rw [e1]
    have h := sum_sq_div_pow k (e / 2)
    have h2 : (e / 2) * 2 ≤ e := Nat.div_mul_le_self e 2
    have h3 : ((e / 2) * 2) ^ 2 ≤ e ^ 2 := Nat.pow_le_pow_left h2 2
    simp only [pow_zero, Nat.div_one]
    nlinarith

theorem sum_map_le {γ : Type} (f g : γ → ℕ) : ∀ l : List γ, (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_rfl
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (sum_map_le f g l fun y hy => h y (by simp [hy]))

theorem sum_powSqT_le (b e k : ℕ) :
    ((powExps e k).map (prim.powSqT b)).sum ≤ 4 * prim.C * (e * b) ^ 2 := by
  have h1 : ((powExps e k).map (prim.powSqT b)).sum ≤
      ((powExps e k).map fun m => 2 * prim.C * b ^ 2 * m ^ 2).sum :=
    sum_map_le _ _ _ fun m _ => by
      unfold powSqT; split_ifs
      · exact Nat.zero_le _
      · ring_nf; exact le_rfl
  rw [List.sum_map_mul_left] at h1
  have h2 : ((powExps e k).map (· ^ 2)).sum ≤ 2 * e ^ 2 := by
    rw [powExps_sum_sq]; exact sum_sq_div_pow k e
  calc ((powExps e k).map (prim.powSqT b)).sum ≤ 2 * prim.C * b ^ 2 *
        ((powExps e k).map (· ^ 2)).sum := h1
    _ ≤ 2 * prim.C * b ^ 2 * (2 * e ^ 2) := Nat.mul_le_mul_left _ h2
    _ = 4 * prim.C * (e * b) ^ 2 := by ring

theorem detB_powSq_loop (x : ℤ) (e : ℕ) : ∀ (k : ℕ) (acc : ℤ), acc = x ^ (e / 2 ^ k) → k ≤ e + 1 →
    DetB (Comp.iterate (prim.powSqPass x) (powExps e k) acc) (x ^ e)
      ((powExps e k).map (prim.powSqT (ilg x))).sum
      (2 * ((e + 1) * ilg x + 1) + prim.C * ((e + 1) * ilg x))
  | 0, acc, h, _ => by
    simp only [pow_zero, Nat.div_one] at h
    subst h
    exact (detB_pure _).mono (by simp [powExps]) (Nat.zero_le _)
  | k + 1, acc, h, hk => by
    rw [powExps_succ]
    have hm : e / 2 ^ (k + 1) = e / 2 ^ k / 2 := by rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [hm] at h
    subst h
    have hp := prim.detB_powSqPass x (e / 2 ^ k)
    have hle : e / 2 ^ k ≤ e + 1 := (Nat.div_le_self _ _).trans (by omega)
    have hb := bits_le_of_fits (fits_pow_ilg x (k := e / 2 ^ k / 2) (m := e + 1)
      ((Nat.div_le_self _ _).trans hle) (by omega))
    have h3 : (e / 2 ^ k) * ilg x ≤ (e + 1) * ilg x := Nat.mul_le_mul_right _ hle
    have h4 : prim.C * ((e / 2 ^ k) * ilg x) ≤ prim.C * ((e + 1) * ilg x) :=
      Nat.mul_le_mul_left _ h3
    refine (DetB.iterate_cons' hp ?_ (detB_powSq_loop x e k _ rfl (by omega))).mono
      (by simp) le_rfl
    omega

/-- **`xᵉ` by square-and-multiply**: time `≤ 4C (e · ilg x)²`. -/
theorem detB_powSqC (x : ℤ) (e : ℕ) :
    DetB (prim.powSqC x e) (x ^ e) (4 * prim.C * (e * ilg x) ^ 2)
      (2 * ((e + 1) * ilg x + 1) + prim.C * ((e + 1) * ilg x)) := by
  have h0 : e / 2 ^ (e + 1) = 0 := Nat.div_eq_of_lt ((Nat.lt_two_pow_self).trans
    (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  exact (prim.detB_powSq_loop x e (e + 1) 1 (by rw [h0, pow_zero]) le_rfl).mono
    (prim.sum_powSqT_le _ _ _) le_rfl

/-- `e · ilg x ≤ 2B` when `2 ≤ x` and `xᵉ ≤ 2^B`. -/
theorem e_mul_ilg_le {x : ℤ} {e B : ℕ} (hx : 2 ≤ x) (h : x.natAbs ^ e ≤ 2 ^ B) :
    e * ilg x ≤ 2 * B := by
  have hs : ilg x = x.natAbs.size := by
    unfold ilg lg
    have : 1 ≤ x.natAbs.size := Nat.size_pos.2 (by omega)
    omega
  set s := x.natAbs.size
  have hs2 : 2 ≤ s := by
    have : 1 < s := Nat.lt_size.2 (by simp; omega)
    omega
  have h1 : 2 ^ (s - 1) ≤ x.natAbs := Nat.lt_size.1 (by omega)
  have h2 : 2 ^ ((s - 1) * e) ≤ 2 ^ B := by
    rw [pow_mul]; exact (Nat.pow_le_pow_left h1 e).trans h
  have h3 : (s - 1) * e ≤ B := (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  rw [hs]
  have : s * e ≤ 2 * ((s - 1) * e) := by
    have := Nat.mul_le_mul_right e (show s ≤ 2 * (s - 1) by omega)
    linarith
  nlinarith

/-- **Square-and-multiply with `2 ≤ x < 2^E`, `xᵉ ≤ 2^E`**: time `≤ 16 C E²`. -/
theorem detB_powSqC_le {x : ℤ} {e E : ℕ} (hx : 2 ≤ x) (hxE : x.natAbs < 2 ^ E)
    (h : x.natAbs ^ e ≤ 2 ^ E) (hE : 1 ≤ E) :
    DetB (prim.powSqC x e) (x ^ e) (16 * (prim.C * E ^ 2)) (6 * E + 2 + 3 * (prim.C * E)) := by
  have h1 := e_mul_ilg_le hx h
  have h2 : ilg x ≤ E := LapCost.ilg_le_of_lt hE hxE
  have h3 : (e + 1) * ilg x ≤ 3 * E := by nlinarith
  refine (prim.detB_powSqC x e).mono ?_ ?_
  · have : (e * ilg x) ^ 2 ≤ (2 * E) ^ 2 := Nat.pow_le_pow_left h1 2
    have := Nat.mul_le_mul_left (4 * prim.C) this
    nlinarith
  · have := Nat.mul_le_mul_left prim.C h3
    nlinarith

theorem natAbs_cast_le {a Q : ℕ} (h : a ≤ Q) : ((a : ℤ)).natAbs ≤ Q := by
  rw [Int.natAbs_natCast]; exact h

/-- **`B_bit` as computed** (`bbitC`): time `≤ 60 C (B+1)²`, space `≤ 40(B+2) + 4C(B+1)`. -/
theorem detB_bbitC {d M N m : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) (hN : m = 0 ∨ 1 ≤ N) :
    DetB (prim.bbitC d M N m) (FormField.Bbit d M N m)
      (60 * (prim.C * (FormField.Bbit d M N m + 1) ^ 2))
      (40 * (FormField.Bbit d M N m + 2) + 4 * (prim.C * (FormField.Bbit d M N m + 1))) := by
  set B := FormField.Bbit d M N m with hBdef
  set Q := HenselSqrt.Qv d M N m with hQdef
  have hBQ : B = Nat.clog 2 Q := HenselSqrt.Bbit_eq_clog (by omega) hM hN
  have hQ1 : 1 ≤ Q := HenselSqrt.Qv_pos (by omega) hM hN
  have hQB : Q ≤ 2 ^ B := hBQ ▸ HenselSqrt.le_two_pow_clog Q
  set E := B + 1 with hEdef
  have hE : 1 ≤ E := by omega
  have hQE : Q < 2 ^ E := lt_of_le_of_lt hQB (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hQE' : Q ≤ 2 ^ E := hQE.le
  -- the sizes, all `≤ Q`
  have hAQ := HenselSqrt.A_le_Qv (N := N) (m := m) hN (by omega : 1 ≤ d) hM
  have hBnQ := HenselSqrt.Bn_le_Qv (d := d) (M := M) (N := N) (m := m) (by omega) hM
  have hCmQ := HenselSqrt.Cm_le_Qv (d := d) (M := M) (N := N) (m := m) hN (by omega) hM
  obtain ⟨hX2, hXM, hdX, h2dX⟩ := HenselSqrt.X_ge (d := d) (by omega) hM
  have hXA : 2 * d * M ≤ (2 * d * M) ^ (4 * d ^ 3) :=
    Nat.le_self_pow (by positivity) _
  have he3A : 4 * d ^ 3 ≤ (2 * d * M) ^ (4 * d ^ 3) := HenselSqrt.le_pow_self_of_two_le hX2 _
  have hd3 : d ≤ 4 * d ^ 3 := by have := Nat.le_self_pow (show 3 ≠ 0 by norm_num) d; omega
  have h4d : 4 * d ≤ 4 * d ^ 3 := by nlinarith [Nat.le_self_pow (show 3 ≠ 0 by norm_num) d]
  have h4dd : 4 * d * d ≤ 4 * d ^ 3 := by nlinarith
  have hCm1 : 1 ≤ (2 * M) ^ (d * m) := Nat.one_le_pow _ _ (by omega)
  have hBn1 : 1 ≤ (2 * N) ^ m := by
    rcases hN with h0 | h0
    · simp [h0]
    · exact Nat.one_le_pow _ _ (by omega)
  have hA1 : 1 ≤ (2 * d * M) ^ (4 * d ^ 3) := Nat.one_le_pow _ _ (by omega)
  have hABQ : (2 * d * M) ^ (4 * d ^ 3) * (2 * N) ^ m ≤ Q := by
    rw [hQdef, HenselSqrt.Qv]; exact Nat.le_mul_of_pos_right _ hCm1
  have hdm : d * m ≤ (2 * M) ^ (d * m) := HenselSqrt.le_pow_self_of_two_le (by omega) _
  have hmdm : m ≤ d * m := Nat.le_mul_of_pos_left _ (by omega)
  have h2M : 2 * M ≤ 2 * d * M := hXM
  -- the steps
  have s1 := prim.detB_prim2_of_natAbs_le (a := 2) (b := d) hE hQE (by simp; omega) (by simp; omega)
    (prim.mul 2 d)
  have s2 := prim.detB_prim2_of_natAbs_le (a := 2 * d) (b := M) hE hQE
    (by simp [Int.natAbs_mul]; omega) (by simp; omega) (prim.mul (2 * d) M)
  have s3 := prim.detB_prim2_of_natAbs_le (a := 4) (b := d) hE hQE (by simp; omega) (by simp; omega)
    (prim.mul 4 d)
  have s4 := prim.detB_prim2_of_natAbs_le (a := 4 * d) (b := d) hE hQE
      (by simp [Int.natAbs_mul]; omega)
    (by simp; omega) (prim.mul (4 * d) d)
  have s5 := prim.detB_prim2_of_natAbs_le (a := 4 * d * d) (b := d) hE hQE
    (by simp [Int.natAbs_mul]; omega) (by simp; omega) (prim.mul (4 * d * d) d)
  have he3 : (4 * (d : ℤ) * d * d).toNat = 4 * d ^ 3 := by
    rw [show (4 * (d : ℤ) * d * d) = ((4 * d ^ 3 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hXabs : (2 * (d : ℤ) * M).natAbs = 2 * d * M := by simp [Int.natAbs_mul]
  have s6 := prim.detB_powSqC_le (x := 2 * d * M) (e := (4 * (d : ℤ) * d * d).toNat)
    (by push_cast; nlinarith) (by rw [hXabs]; omega) (by rw [hXabs, he3]; omega) hE
  have s7 : DetB (if m = 0 then Comp.pure 1 else (prim.mul 2 N).run >>=ᶜ fun N2 => prim.powSqC N2 m)
      ((2 * (N : ℤ)) ^ m) (17 * (prim.C * E ^ 2)) (8 * E + 3 + 3 * (prim.C * E)) := by
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte, pow_zero]
      exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    · simp only [hm, ↓reduceIte]
      have hN1 : 1 ≤ N := by omega
      have hNQ : 2 * N ≤ Q := (Nat.le_self_pow hm _).trans hBnQ
      have hNabs : (2 * (N : ℤ)).natAbs = 2 * N := by simp [Int.natAbs_mul]
      have t1 := prim.detB_prim2_of_natAbs_le (a := 2) (b := N) hE hQE (by simp; omega)
          (by simp; omega)
        (prim.mul 2 N)
      have t2 := prim.detB_powSqC_le (x := 2 * N) (e := m) (by push_cast; omega)
        (by rw [hNabs]; omega) (by rw [hNabs]; omega) hE
      have hb := bits_le_of_fits (fits_of_le hQE (by rw [hNabs]; exact hNQ))
      exact (t1.bind t2).mono (by nlinarith) (max_le (by nlinarith) (by omega))
  have s8 := prim.detB_prim2_of_natAbs_le (a := 2) (b := M) hE hQE (by simp; omega) (by simp; omega)
    (prim.mul 2 M)
  have s9 := prim.detB_prim2_of_natAbs_le (a := d) (b := m) hE hQE (by simp; omega) (by simp; omega)
    (prim.mul d m)
  have hdmt : ((d : ℤ) * m).toNat = d * m := by
    rw [show ((d : ℤ) * m) = ((d * m : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hMabs : (2 * (M : ℤ)).natAbs = 2 * M := by simp [Int.natAbs_mul]
  have s10 := prim.detB_powSqC_le (x := 2 * M) (e := ((d : ℤ) * m).toNat)
    (by push_cast; omega) (by rw [hMabs]; omega) (by rw [hMabs, hdmt]; omega) hE
  set A : ℤ := (2 * d * M) ^ (4 * (d : ℤ) * d * d).toNat with hAdef
  set Bn : ℤ := (2 * (N : ℤ)) ^ m with hBndef
  set Cm : ℤ := (2 * (M : ℤ)) ^ ((d : ℤ) * m).toNat with hCmdef
  have hAv : A = (((2 * d * M) ^ (4 * d ^ 3) : ℕ) : ℤ) := by rw [hAdef, he3]; push_cast; ring
  have hBnv : Bn = (((2 * N) ^ m : ℕ) : ℤ) := by rw [hBndef]; push_cast; ring
  have hCmv : Cm = (((2 * M) ^ (d * m) : ℕ) : ℤ) := by rw [hCmdef, hdmt]; push_cast; ring
  have hQv : A * Bn * Cm = (Q : ℤ) := by rw [hAv, hBnv, hCmv, hQdef, HenselSqrt.Qv]; push_cast; ring
  have s11 := prim.detB_prim2_of_natAbs_le (a := A) (b := Bn) hE hQE
    (by rw [hAv]; exact natAbs_cast_le hAQ) (by rw [hBnv]; exact natAbs_cast_le hBnQ)
    (prim.mul A Bn)
  have s12 := prim.detB_prim2_of_natAbs_le (a := A * Bn) (b := Cm) hE hQE
    (by rw [hAv, hBnv]; push_cast; exact natAbs_cast_le (by exact_mod_cast hABQ))
    (by rw [hCmv]; exact natAbs_cast_le hCmQ) (prim.mul (A * Bn) Cm)
  have s13 : DetB (prim.subC (A * Bn * Cm) 1) (A * Bn * Cm - 1) (prim.C * E ^ 2) (prim.C * E) :=
    (prim.detB_prim2_of_natAbs_le (a := A * Bn * Cm) (b := -1) hE hQE
        (by rw [hQv]; exact natAbs_cast_le le_rfl)
      (by simp; omega) (prim.add (A * Bn * Cm) (-1))).of_out (prim.out_subC _ 1)
  have hval : (A * Bn * Cm - 1).natAbs.size = B := by
    rw [hQv, hBQ, ← HenselSqrt.size_pred_eq_clog hQ1]
    congr 1; omega
  -- bits of the held values
  have b1 := bits_le_of_fits (E := E) (a := 2 * d) (fits_of_le hQE
      (by simp [Int.natAbs_mul]; omega))
  have b2 := bits_le_of_fits (E := E) (a := 2 * d * M) (fits_of_le hQE (by rw [hXabs]; omega))
  have b3 := bits_le_of_fits (E := E) (a := 4 * d) (fits_of_le hQE
      (by simp [Int.natAbs_mul]; omega))
  have b4 := bits_le_of_fits (E := E) (a := 4 * d * d)
    (fits_of_le hQE (by simp [Int.natAbs_mul]; omega))
  have h4ddd : 4 * d * d * d = 4 * d ^ 3 := by ring
  have b5 := bits_le_of_fits (E := E) (a := 4 * d * d * d)
    (fits_of_le hQE (by simp [Int.natAbs_mul]; omega))
  have b6 := bits_le_of_fits (E := E) (a := A) (fits_of_le hQE
      (by rw [hAv]; exact natAbs_cast_le hAQ))
  have b7 := bits_le_of_fits (E := E) (a := Bn) (fits_of_le hQE
      (by rw [hBnv]; exact natAbs_cast_le hBnQ))
  have b8 := bits_le_of_fits (E := E) (a := 2 * M) (fits_of_le hQE (by rw [hMabs]; omega))
  have b9 := bits_le_of_fits (E := E) (a := d * m) (fits_of_le hQE
      (by simp [Int.natAbs_mul]; omega))
  have b10 := bits_le_of_fits (E := E) (a := Cm) (fits_of_le hQE
      (by rw [hCmv]; exact natAbs_cast_le hCmQ))
  have b11 := bits_le_of_fits (E := E) (a := A * Bn)
    (fits_of_le hQE (by rw [hAv, hBnv]; push_cast; exact natAbs_cast_le (by exact_mod_cast hABQ)))
  have b12 := bits_le_of_fits (E := E) (a := A * Bn * Cm)
    (fits_of_le hQE (by rw [hQv]; exact natAbs_cast_le le_rfl))
  have b13 := bits_le_of_fits (E := E) (a := A * Bn * Cm - 1)
    (fits_of_le hQE (by rw [hQv]; omega))
  clear_value A Bn Cm E Q B
  have key : ∃ T S, DetB (prim.bbitC d M N m) ((A * Bn * Cm - 1).natAbs.size) T S ∧
      T ≤ 60 * (prim.C * E ^ 2) ∧ S ≤ 40 * (B + 2) + 4 * (prim.C * E) := by
    apply Exists.intro; apply Exists.intro
    refine ⟨?hd, ?hT, ?hS⟩
    case hd =>
      unfold bbitC
      apply s1.bind; apply s2.bind; apply s3.bind; apply s4.bind
      apply s5.bind; apply s6.bind; apply s7.bind; apply s8.bind
      apply s9.bind; apply s10.bind; apply s11.bind; apply s12.bind
      apply s13.bind
      exact detB_pure _
    case hT =>
      generalize prim.C * E ^ 2 = u
      clear * -
      omega
    case hS =>
      simp only [add_zero]
      generalize prim.C * E = w at *
      clear * - b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 hEdef
      omega
  obtain ⟨T, S, hd, hT, hS⟩ := key
  exact (hd.of_eq hval).mono hT hS

/-! ### Cost of the initialization in `𝔽_{3^d}` -/

theorem _root_.IntegerFactorization.Comp.Bnd.detB_of_post_eq {α : Type} {c : Comp α} {t s : ℕ}
    {v : α}
    {P : α → Prop} (h : c.Bnd t s (fun x => x = v ∧ P x)) : DetB c v t s :=
  ⟨fun ω => by
    obtain ⟨x, k, h1, ⟨rfl, -⟩, -, -⟩ := h ω
    simp [Comp.out, h1], h.time_le, h.space_le⟩

theorem _root_.IntegerFactorization.Comp.Bnd.detB {α : Type} {c : Comp α} {t s : ℕ} {v : α}
    {P : α → Prop} (h : c.Bnd t s P) (hv : c.DetVal v) : DetB c v t s ∧ P v := by
  have h2 := h.det hv
  refine ⟨h2.detB_of_post_eq, ?_⟩
  obtain ⟨x, k, h1, ⟨rfl, hP⟩, -, -⟩ := h2 (fun _ => false)
  exact hP

theorem lg_three : lg 3 = 2 := by
  have h1 : Nat.size 3 ≤ 2 := Nat.size_le.2 (by norm_num)
  have h2 : 1 < Nat.size 3 := Nat.lt_size.2 (by norm_num)
  unfold lg; omega

theorem rep_two : rep 3 (2 : (ZMod 3)[X]) = [2] := by
  have hg : Good 3 [2] := ⟨by simp [Red], fun _ => by simp⟩
  rw [eq_rep hg]
  congr 1
  simp [toPolyR]
  rfl

/-- The value of `initC`: `NOT_SQUARE` (`none`) or `(β₀, γ₀)` stored. -/
noncomputable def initV (fl Γl : List ℤ) (d : ℕ) : Option (List ℤ × List ℤ) :=
  if ((toPolyR ℤ Γl).map (Int.castRingHom (ZMod 3))) ^ ((3 ^ d - 1) / 2) %
      (toPolyR ℤ (fl ++ [1])).map (Int.castRingHom (ZMod 3)) = 1 then
    some (rep 3 (((toPolyR ℤ Γl).map (Int.castRingHom (ZMod 3))) ^ ((3 ^ d + 1) / 4) %
        (toPolyR ℤ (fl ++ [1])).map (Int.castRingHom (ZMod 3))),
      rep 3 ((2 * (((toPolyR ℤ Γl).map (Int.castRingHom (ZMod 3))) ^ ((3 ^ d + 1) / 4) %
        (toPolyR ℤ (fl ++ [1])).map (Int.castRingHom (ZMod 3)))) ^ (3 ^ d - 2) %
          (toPolyR ℤ (fl ++ [1])).map (Int.castRingHom (ZMod 3))))
  else none

theorem toPolyR_fl_monic (fl : List ℤ) : (toPolyR ℤ (fl ++ [1])).Monic := by
  rw [ZPoly.toPolyR_append_single, Int.cast_one, map_one, one_mul, add_comm]
  exact monic_X_pow_add (degree_toPolyR_lt fl)

/-- **The initialization in `𝔽_{3^d}`** (`d ≥ 1`, `fl` and `Γl` of `d` entries of `≤ A` bits). -/
theorem detB_initC {fl Γl : List ℤ} {d A : ℕ} (hd : 1 ≤ d) (hfl : fl.length = d)
    (hΓ : Γl.length = d) (hA2 : 2 ≤ A) (hfA : ∀ a ∈ fl, ilg a ≤ A) (hΓA : ∀ a ∈ Γl, ilg a ≤ A) :
    DetB (prim.initC fl Γl d) (initV fl Γl d)
      (2 * ((d + 1) * (prim.C * A ^ 2)) + 700 * ((d + 1) ^ 3 * prim.uT 3))
      (100 * ((d + 1) * prim.uS 3) + prim.C * A) := by
  set n := d + 1 with hn
  have hn1 : 1 ≤ n := by omega
  set h := (toPolyR ℤ (fl ++ [1])).map (Int.castRingHom (ZMod 3)) with hhdef
  set α := (toPolyR ℤ Γl).map (Int.castRingHom (ZMod 3)) with hαdef
  have hh0 : h ≠ 0 := ((toPolyR_fl_monic fl).map _).ne_zero
  have hC1 := prim.one_le_C
  have hkap : prim.kap 3 = 4 * prim.C := by unfold kap; rw [lg_three]; ring
  have huS : prim.uS 3 = 4 * prim.C ^ 2 := by unfold uS; rw [hkap]; ring
  have huT : prim.uT 3 = 16 * prim.C ^ 3 := by unfold uT; rw [hkap]; ring
  have hCw : prim.C ≤ prim.uS 3 := by
    rw [huS]; have := Nat.le_self_pow (n := 2) (by norm_num) prim.C; omega
  have hCu : prim.C ≤ prim.uT 3 := by
    rw [huT]; have := Nat.le_self_pow (n := 3) (by norm_num) prim.C; omega
  have hw1 : 1 ≤ prim.uS 3 := by omega
  -- `h₀` and `α₀`
  obtain ⟨r1, hR1⟩ := (prim.bnd_flRedC (p := 3) (l := fl ++ [1]) (n := n) (A := A)
    (by simp; omega) (by
      intro a ha; rcases List.mem_append.1 ha with ha | ha
      · exact hfA a ha
      · simp at ha; subst ha; simp [ilg, lg]; omega) (by rw [lg_three]; exact hA2)).detB
    (prim.detVal_flRedC (fl ++ [1]))
  obtain ⟨r2, hR2⟩ := (prim.bnd_flRedC (p := 3) (l := Γl) (n := n) (A := A)
    (by omega) hΓA (by rw [lg_three]; exact hA2)).detB (prim.detVal_flRedC Γl)
  change DetB _ (rep 3 h) _ _ at r1
  change RL 3 n (rep 3 h) at hR1
  change DetB _ (rep 3 α) _ _ at r2
  change RL 3 n (rep 3 α) at hR2
  -- `q = 3^d` and the exponents
  have h3d0 : (3 : ℕ) ^ d < 2 ^ (2 * d) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left (by norm_num) (by omega)
  have h3d : 2 * (3 : ℕ) ^ d < 2 ^ (2 * d + 1) := by rw [pow_succ]; omega
  have h3d1 : 3 ≤ 3 ^ d := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hE : 1 ≤ 2 * d + 1 := by omega
  have hq : ((3 : ℤ) ^ d) = ((3 ^ d : ℕ) : ℤ) := by push_cast; rfl
  have r3 := prim.detB_powC 3 d hE (by simp; omega) (fun j hj => by
    rw [Int.natAbs_pow]; simp only [Int.reduceAbs]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) hj) (by omega))
  have hlt : 2 * (3 : ℕ) ^ d < 2 ^ (2 * d + 1) := h3d
  have r4 := (prim.detB_prim2_of_natAbs_le (a := 3 ^ d) (b := -1) hE hlt
      (by rw [hq, Int.natAbs_natCast]; omega)
    (by simp; omega) (prim.add (3 ^ d) (-1))).of_out (prim.out_subC _ 1)
  have r5 := prim.detB_prim2_of_natAbs_le (a := 3 ^ d - 1) (b := 2) hE hlt (by rw [hq]; omega)
    (by simp; omega) (prim.divmod (3 ^ d - 1) 2 two_ne_zero)
  have he1 : (((3 : ℤ) ^ d - 1) / 2).toNat = (3 ^ d - 1) / 2 := by rw [hq]; omega
  have he2 : (((3 : ℤ) ^ d + 1) / 4).toNat = (3 ^ d + 1) / 4 := by rw [hq]; omega
  have he3 : ((3 : ℤ) ^ d - 2).toNat = 3 ^ d - 2 := by rw [hq]; omega
  have hlg : ∀ e ≤ 3 ^ d, lg e ≤ 2 * d := fun e he =>
    max_le (by omega) (Nat.size_le.2 (lt_of_le_of_lt he h3d0))
  -- normalized units
  set u := prim.uT 3 with hu
  set w := prim.uS 3 with hw
  have hnY : n ≤ n * w := Nat.le_mul_of_pos_right _ hw1
  have hCn : prim.C * n ≤ n * w := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hCw
  have hdn : d ≤ n := by omega
  have hn23 : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn1 (by norm_num)
  have hd2 : d ^ 2 ≤ n ^ 3 := (Nat.pow_le_pow_left hdn 2).trans hn23
  have hd3 : d ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hdn 3
  have hX : prim.C * (2 * d + 1) ^ 2 ≤ 4 * (n ^ 3 * u) := by
    have : (2 * d + 1) ^ 2 ≤ 4 * n ^ 3 := by
      have : (2 * d + 1) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [mul_pow] at this; omega
    calc prim.C * (2 * d + 1) ^ 2 ≤ u * (4 * n ^ 3) := Nat.mul_le_mul hCu this
      _ = 4 * (n ^ 3 * u) := by ring
  have hX' : d * (prim.C * (2 * d + 1) ^ 2) ≤ 4 * (n ^ 3 * u) := by
    have : d * (2 * d + 1) ^ 2 ≤ 4 * n ^ 3 := by
      have h1 : (2 * d + 1) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 := Nat.mul_le_mul hdn h1
      have e : n * (2 * n) ^ 2 = 4 * n ^ 3 := by ring
      omega
    calc d * (prim.C * (2 * d + 1) ^ 2) = prim.C * (d * (2 * d + 1) ^ 2) := by ring
      _ ≤ u * (4 * n ^ 3) := Nat.mul_le_mul hCu this
      _ = 4 * (n ^ 3 * u) := by ring
  have hS2 : prim.C * (2 * d + 1) ≤ 2 * (n * w) := by
    have h1 := Nat.mul_le_mul hCw (show 2 * d + 1 ≤ 2 * n by omega)
    have e : w * (2 * n) = 2 * (n * w) := by ring
    omega
  have hpow : ∀ e ≤ 3 ^ d, 106 * n ^ 2 * lg e * u ≤ 212 * (n ^ 3 * u) := fun e he => by
    have h1 : lg e ≤ 2 * n := (hlg e he).trans (by omega)
    have h2 := Nat.mul_le_mul_left (106 * n ^ 2) h1
    have h3 := Nat.mul_le_mul_right u h2
    calc 106 * n ^ 2 * lg e * u ≤ 106 * n ^ 2 * (2 * n) * u := h3
      _ = 212 * (n ^ 3 * u) := by ring
  have hR1s : (n + 2) * w + prim.C * A ≤ 3 * (n * w) + prim.C * A := by
    have : 2 * w ≤ 2 * (n * w) := by clear * - hn1; nlinarith
    have e : (n + 2) * w = n * w + 2 * w := by ring
    omega
  have hbr : ∀ P : (ZMod 3)[X], (rep 3 P).length ≤ n → Sized.bits (rep 3 P) ≤ 2 * (n * w) :=
    fun P hP => (prim.bits_rep_le P hP).trans (by
      have : (n + 1) * w ≤ 2 * (n * w) := by clear * - hn1; nlinarith
      exact this)
  have hbi : ∀ a : ℤ, a.natAbs ≤ 2 * 3 ^ d → Sized.bits a ≤ 2 * (n * w) := fun a ha => by
    have := bits_le_of_fits (fits_of_le h3d ha); omega
  have hlrh : (rep 3 h).length ≤ n := hR1.2
  have hlra : (rep 3 α).length ≤ n := hR2.2
  have hmod : ∀ P : (ZMod 3)[X], (rep 3 (P % h)).length ≤ d := fun P => by
    have := length_rep_mod_lt P hh0; omega
  have r6 : DetB (prim.flPowModC 3 (rep 3 α) (((3 : ℤ) ^ d - 1) / 2).toNat (rep 3 h))
      (rep 3 (α ^ ((3 ^ d - 1) / 2) % h)) (212 * (n ^ 3 * u)) (42 * (n * w)) :=
    ((prim.bnd_flPowModC (p := 3) hn1 α h hh0 hlra hlrh
        (((3 : ℤ) ^ d - 1) / 2).toNat).detB_of_post_eq.of_eq
        (by rw [he1])).mono
      (hpow (((3 : ℤ) ^ d - 1) / 2).toNat (by rw [he1]; omega)) (by ring_nf; exact le_rfl)
  have hV : initV fl Γl d = if α ^ ((3 ^ d - 1) / 2) % h = 1 then
      some (rep 3 (α ^ ((3 ^ d + 1) / 4) % h),
        rep 3 ((2 * (α ^ ((3 ^ d + 1) / 4) % h)) ^ (3 ^ d - 2) % h)) else none := rfl
  -- bits of the held values
  have bq := hbi ((3 : ℤ) ^ d) (by rw [hq]; simp)
  have bq1 := hbi ((3 : ℤ) ^ d - 1) (by rw [hq]; omega)
  have be1 : Sized.bits (((3 : ℤ) ^ d - 1) / 2, ((3 : ℤ) ^ d - 1) % 2) ≤ 4 * (n * w) := by
    change Sized.bits (((3 : ℤ) ^ d - 1) / 2) + Sized.bits (((3 : ℤ) ^ d - 1) % 2) ≤ _
    have := hbi ((((3 : ℤ) ^ d - 1) / 2)) (by rw [hq]; omega)
    have := hbi ((((3 : ℤ) ^ d - 1) % 2)) (by rw [hq]; omega)
    omega
  have bh := hbr h hlrh
  have bα := hbr α hlra
  have bt := hbr (α ^ ((3 ^ d - 1) / 2) % h) (by have := hmod (α ^ ((3 ^ d - 1) / 2)); omega)
  have r1' := r1.mono le_rfl hR1s
  have r2' := r2.mono le_rfl hR1s
  have r3' := r3.mono hX' (by omega : 2 * d + 1 + 1 + prim.C * (2 * d + 1) ≤ 4 * (n * w))
  have r4' := r4.mono hX hS2
  have r5' := r5.mono hX hS2
  by_cases htest : α ^ ((3 ^ d - 1) / 2) % h = 1
  · have htest' : rep 3 (α ^ ((3 ^ d - 1) / 2) % h) = [1] := by rw [htest, rep_one]
    rw [hV, if_pos htest]
    set β0 := α ^ ((3 ^ d + 1) / 4) % h with hβ0
    have r7 := (prim.detB_prim2_of_natAbs_le (a := 3 ^ d) (b := 1) hE hlt
        (by rw [hq, Int.natAbs_natCast]; omega)
      (by simp; omega) (prim.add (3 ^ d) 1)).mono hX hS2
    have r8 := (prim.detB_prim2_of_natAbs_le (a := 3 ^ d + 1) (b := 4) hE hlt (by rw [hq]; omega)
      (by simp; omega) (prim.divmod (3 ^ d + 1) 4 four_ne_zero)).mono hX hS2
    have r9 : DetB (prim.flPowModC 3 (rep 3 α) (((3 : ℤ) ^ d + 1) / 4).toNat (rep 3 h))
        (rep 3 β0) (212 * (n ^ 3 * u)) (42 * (n * w)) :=
      ((prim.bnd_flPowModC (p := 3) hn1 α h hh0 hlra hlrh
        (((3 : ℤ) ^ d + 1) / 4).toNat).detB_of_post_eq.of_eq (by rw [he2])).mono
        (hpow (((3 : ℤ) ^ d + 1) / 4).toNat (by rw [he2]; omega)) (by ring_nf; exact le_rfl)
    have hlb : (rep 3 β0).length ≤ d := hmod _
    have hm10 := prim.detVal_flMulC (p := 3) 2 β0
    rw [rep_two] at hm10
    obtain ⟨r10, hl10⟩ := (prim.bnd_flMulC (p := 3) (a := [2]) (b := rep 3 β0) (n := n)
      (by simp [Red]) (good_rep β0).1 ⟨by simp; omega, by omega⟩).detB hm10
    have a1 : n ^ 2 * u ≤ n ^ 3 * u := Nat.mul_le_mul_right _ hn23
    have a2 : n * u ≤ n ^ 3 * u := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) n)
    have a3 : w ≤ n * w := Nat.le_mul_of_pos_left _ hn1
    have r10' := r10.mono (by
        have e : n * ((6 * n + 2) * u) = 6 * (n ^ 2 * u) + 2 * (n * u) := by ring
        omega : n * ((6 * n + 2) * u) ≤ 8 * (n ^ 3 * u))
      (by have e : (5 * n + 6) * w = 5 * (n * w) + 6 * w := by ring
          omega : (5 * n + 6) * w ≤ 11 * (n * w))
    have r11 := ((prim.detB_prim2_of_natAbs_le (a := 3 ^ d) (b := -2) hE hlt
        (by rw [hq, Int.natAbs_natCast]; omega)
      (by simp; omega) (prim.add (3 ^ d) (-2))).of_out (prim.out_subC _ 2)).mono hX hS2
    have hl2b : (rep 3 (2 * β0)).length ≤ n := by
      have := hl10.2; simp at this; omega
    have r12 : DetB (prim.flPowModC 3 (rep 3 (2 * β0)) ((3 : ℤ) ^ d - 2).toNat (rep 3 h))
        (rep 3 ((2 * β0) ^ (3 ^ d - 2) % h)) (212 * (n ^ 3 * u)) (42 * (n * w)) :=
      ((prim.bnd_flPowModC (p := 3) hn1 (2 * β0) h hh0 hl2b hlrh
        ((3 : ℤ) ^ d - 2).toNat).detB_of_post_eq.of_eq
        (by rw [he3])).mono (hpow ((3 : ℤ) ^ d - 2).toNat (by rw [he3]; omega))
            (by ring_nf; exact le_rfl)
    have bq2 := hbi ((3 : ℤ) ^ d + 1) (by rw [hq]; omega)
    have be2 : Sized.bits (((3 : ℤ) ^ d + 1) / 4, ((3 : ℤ) ^ d + 1) % 4) ≤ 4 * (n * w) := by
      change Sized.bits (((3 : ℤ) ^ d + 1) / 4) + Sized.bits (((3 : ℤ) ^ d + 1) % 4) ≤ _
      have := hbi ((((3 : ℤ) ^ d + 1) / 4)) (by rw [hq]; omega)
      have := hbi ((((3 : ℤ) ^ d + 1) % 4)) (by rw [hq]; omega)
      omega
    have bβ := hbr β0 (by omega)
    have b2β := hbr (2 * β0) hl2b
    have bq3 := hbi ((3 : ℤ) ^ d - 2) (by rw [hq]; omega)
    have bγ := hbr ((2 * β0) ^ (3 ^ d - 2) % h) (by have := hmod ((2 * β0) ^ (3 ^ d - 2)); omega)
    have key : ∃ T S, DetB (prim.initC fl Γl d)
        (some (rep 3 β0, rep 3 ((2 * β0) ^ (3 ^ d - 2) % h))) T S ∧
        T ≤ 2 * (n * (prim.C * A ^ 2)) + 700 * (n ^ 3 * u) ∧
        S ≤ 100 * (n * w) + prim.C * A := by
      apply Exists.intro; apply Exists.intro
      refine ⟨?hd, ?hT, ?hS⟩
      case hd =>
        unfold initC
        apply r1'.bind; apply r2'.bind; apply r3'.bind; apply r4'.bind; apply r5'.bind
        apply r6.bind
        rw [if_pos htest']
        apply r7.bind; apply r8.bind; apply r9.bind; apply r10'.bind; apply r11.bind
        apply r12.bind
        exact detB_pure _
      case hT =>
        generalize n * (prim.C * A ^ 2) = a at *
        generalize n ^ 3 * u = b at *
        clear * -
        omega
      case hS =>
        simp only [add_zero]
        generalize n * w = y at *
        generalize prim.C * A = c at *
        clear * - bq bq1 be1 bh bα bt bq2 be2 bβ b2β bq3 bγ
        omega
    obtain ⟨T, S, hd', hT, hS⟩ := key
    exact hd'.mono hT hS
  · have htest' : rep 3 (α ^ ((3 ^ d - 1) / 2) % h) ≠ [1] := by
      rw [← rep_one (p := 3)]; exact fun e => htest (rep_inj e)
    rw [hV, if_neg htest]
    have key : ∃ T S, DetB (prim.initC fl Γl d) none T S ∧
        T ≤ 2 * (n * (prim.C * A ^ 2)) + 700 * (n ^ 3 * u) ∧
        S ≤ 100 * (n * w) + prim.C * A := by
      apply Exists.intro; apply Exists.intro
      refine ⟨?hd, ?hT, ?hS⟩
      case hd =>
        unfold initC
        apply r1'.bind; apply r2'.bind; apply r3'.bind; apply r4'.bind; apply r5'.bind
        apply r6.bind
        rw [if_neg htest']
        exact detB_pure _
      case hT =>
        generalize n * (prim.C * A ^ 2) = a at *
        generalize n ^ 3 * u = b at *
        clear * -
        omega
      case hS =>
        simp only [add_zero]
        generalize n * w = y at *
        generalize prim.C * A = c at *
        clear * - bq bq1 be1 bh bα bt
        omega
    obtain ⟨T, S, hd', hT, hS⟩ := key
    exact hd'.mono hT hS

/-! ### Cost of the search for `K` -/

theorem sum_range_four_pow (K : ℕ) : ∀ n : ℕ,
    3 * ((List.range' 0 n).map fun y => if y < K then 4 ^ (y + 1) else 0).sum + 4 ≤
      4 * 4 ^ min n K
  | 0 => by simp
  | n + 1 => by
    have ih := sum_range_four_pow K n
    rw [List.range'_concat, List.map_append, List.sum_append]
    simp only [zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_mul]
    by_cases hn : n < K
    · have e1 : min (n + 1) K = n + 1 := by omega
      have e2 : min n K = n := by omega
      rw [e2] at ih
      rw [if_pos hn, e1, pow_succ 4 n]
      omega
    · have e1 : min (n + 1) K = K := by omega
      have e2 : min n K = K := by omega
      rw [e2] at ih
      rw [if_neg hn, e1]
      omega

/-- **The search for `K`** (PDF p. 43): returns the table `[3^{2^0}, …, 3^{2^K}]` and `K`, time
`≤ 8C(B+2)²`. -/
theorem detB_kC (B : ℕ) :
    DetB (prim.kC B) (HenselSqrt.pow3Table (HenselSqrt.Kf B), HenselSqrt.Kf B)
      (8 * (prim.C * (B + 2) ^ 2)) (20 * (B + 3) + 2 * (prim.C * (B + 2))) := by
  set K := HenselSqrt.Kf B with hK
  have hKB : K ≤ B + 2 := HenselSqrt.Kf_le B
  have h2K : 2 ^ K ≤ 2 * B + 4 := HenselSqrt.two_pow_Kf_le B
  have hfit := HenselSqrt.fits_three_pow
  have hbits : ∀ k, k ≤ K → Sized.bits (HenselSqrt.pow3Table k, k) ≤ 9 * B + 18 + (B + 3) := by
    intro k hk
    change Sized.bits (HenselSqrt.pow3Table k) + Sized.bits k ≤ _
    have b1 := HenselSqrt.bits_pow3Table k
    have b2 : Sized.bits k ≤ k + 1 := by
      show k.size + 1 ≤ k + 1
      have := Nat.size_le.2 (Nat.lt_two_pow_self (n := k)); omega
    have h4 : 2 ^ (k + 2) ≤ 4 * 2 ^ K := by
      rw [show 2 ^ (k + 2) = 4 * 2 ^ k by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk)
    omega
  have hit := DetB.iterate_range_T (step := prim.kPass B)
    (fun _ s => if 2 ^ (B + 2) < s.1.getLastD 0 then s else
      (s.1 ++ [s.1.getLastD 0 * s.1.getLastD 0], s.2 + 1))
    (fun y s => s = (HenselSqrt.pow3Table (min y K), min y K))
    (fun y => prim.C * if y < K then 4 ^ (y + 1) else 0)
    (20 * (B + 3) + 2 * (prim.C * (B + 2)))
    (fun y s hs => by
      subst hs
      simp only [HenselSqrt.getLastD_pow3Table]
      by_cases hy : y < K
      · have hnd : ¬ (2 : ℤ) ^ (B + 2) < (3 : ℤ) ^ 2 ^ min y K := by
          rw [show min y K = y by omega]
          exact_mod_cast HenselSqrt.Kf_min B hy
        simp only [hnd, ↓reduceIte, if_pos hy]
        have hyK : 2 ^ (y + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hy
        unfold kPass
        simp only [HenselSqrt.getLastD_pow3Table]
        rw [if_neg hnd]
        refine ⟨?_, prim.C * 2 ^ (y + 1) + (2 ^ (y + 2) + 1), ?_, ?_⟩
        · rw [show min y K = y by omega, show min (y + 1) K = y + 1 by omega,
            HenselSqrt.pow3Table_succ, ← pow_two, ← pow_mul, pow_succ]
        · rw [show min y K = y by omega]
          have hl : (HenselSqrt.pow3Table y).getLastD 0 = 3 ^ 2 ^ y :=
            HenselSqrt.getLastD_pow3Table y
          have hf : Fits (2 ^ (y + 1)) ((HenselSqrt.pow3Table y).getLastD 0) := hl ▸ hfit y
          have h1 := prim.detB_prim2 (Nat.one_le_two_pow) hf hf
            (prim.mul ((HenselSqrt.pow3Table y).getLastD 0) ((HenselSqrt.pow3Table y).getLastD 0))
          have hb : Sized.bits ((3 : ℤ) ^ 2 ^ y * (3 : ℤ) ^ 2 ^ y) ≤ 2 ^ (y + 2) + 1 := by
            have := hfit (y + 1)
            rw [← pow_two, ← pow_mul, show 2 ^ y * 2 = 2 ^ (y + 1) by ring]
            exact bits_le_of_fits this
          refine ((h1.bind (f := fun P => Comp.pure (HenselSqrt.pow3Table y ++ [P], y + 1))
            (detB_pure _)).of_eq (by rw [hl])).mono ?_ ?_
          · rw [show (2 : ℕ) ^ (y + 1) = 2 ^ (y + 1) from rfl, ← pow_mul, mul_comm (y + 1) 2,
              pow_mul]; norm_num
          · simp only [add_zero]; rw [hl]; omega
        · have b := hbits (min y K) (by omega)
          have h4 : 2 ^ (y + 2) = 2 * 2 ^ (y + 1) := by ring
          have h5 := Nat.mul_le_mul_left prim.C (hyK.trans h2K)
          have e : prim.C * (2 * B + 4) = 2 * (prim.C * (B + 2)) := by ring
          omega
      · have hd : (2 : ℤ) ^ (B + 2) < (3 : ℤ) ^ 2 ^ min y K := by
          rw [show min y K = K by omega]
          exact_mod_cast HenselSqrt.Kf_spec B
        simp only [hd, ↓reduceIte, if_neg hy]
        unfold kPass
        simp only [HenselSqrt.getLastD_pow3Table]
        rw [if_pos hd]
        refine ⟨by rw [show min y K = K by omega, show min (y + 1) K = K by omega], 0,
          (detB_pure _).mono le_rfl le_rfl, ?_⟩
        have b := hbits (min y K) (by omega)
        omega)
    (B + 2) 0 ([3], 0) (by rfl)
  obtain ⟨hI, hd⟩ := hit
  rw [show min (0 + (B + 2)) K = K by omega] at hI
  rw [hI, ← List.range_eq_range'] at hd
  unfold kC
  refine hd.mono ?_ le_rfl
  rw [List.sum_map_mul_left]
  have h1 := sum_range_four_pow K (B + 2)
  rw [← List.range_eq_range', show min (B + 2) K = K by omega] at h1
  have h2 : 4 ^ K ≤ 4 * (B + 2) ^ 2 := by
    rw [show (4 : ℕ) ^ K = (2 ^ K) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    calc (2 ^ K) ^ 2 ≤ (2 * B + 4) ^ 2 := Nat.pow_le_pow_left h2K 2
      _ = 4 * (B + 2) ^ 2 := by ring
  have h3 : ((List.range (B + 2)).map fun y => if y < K then 4 ^ (y + 1) else 0).sum ≤
      8 * (B + 2) ^ 2 := by omega
  calc prim.C * ((List.range (B + 2)).map fun y => if y < K then 4 ^ (y + 1) else 0).sum
      ≤ prim.C * (8 * (B + 2) ^ 2) := Nat.mul_le_mul_left _ h3
    _ = 8 * (prim.C * (B + 2) ^ 2) := by ring

end Primitives

end IntegerFactorization
