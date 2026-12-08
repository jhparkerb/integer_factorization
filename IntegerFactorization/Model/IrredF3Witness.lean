module

public import IntegerFactorization.Model.SamplerWitness
public import IntegerFactorization.IrredCount

@[expose] public section

/-!
# A witness for the sampler `irredF3` of `Primitives`

`Witness.irredC Ci d T` samples a monic irreducible polynomial of degree `d` over `𝔽₃`
(§2.1, PDF p. 8). It is built from `coin` (inside `bitsDraw`), `capLoop`, `bind`, `pure` and one
`charge`, and never reads the coin sequence directly. `irredWitness Ci C hC` meets the field
`Primitives.irredF3` as declared, for every `C ≥ 6 Ci + 12`.

* **Raw attempt** (`irredRaw`): draw `M = ⌈log₂ 3ᵈ⌉` fair bits as `u < 2ᴹ`; if `u ≥ 3ᵈ`, reject.
  Otherwise read `u` in base 3 as `h = Xᵈ + ∑_{i<d} uᵢ Xⁱ` (`decode`, a bijection from
  `[0, 3ᵈ)` onto the monic polynomials of degree `d`), test `h` for irreducibility, and accept
  `h` iff it is irreducible. The decoding and the test are one `charge` of time `Ci d⁴` and space
  `Ci d²`. Each irreducible `h` is accepted with probability `2⁻ᴹ`, so a raw attempt accepts
  with probability `≥ 1/(4d)` (`exists_many_irreducible`, `3ᵈ ≤ 2d·|IrredF3 d|`, and
  `2ᴹ < 2·3ᵈ`).
* **Proposal** (`irredProp`): up to 3 raw attempts (`capLoop 3`); an inner timeout is a
  rejected proposal. A proposal succeeds with probability `1 − (1 − a)³ ≥ 1/(2d)`, `a ≥ 1/(4d)`
  the raw acceptance probability.
* **Sampler** (`irredC`): up to `T` proposals. It fails with probability
  `≤ (1 − 1/(2d))ᵀ`, its law given success is uniform on `IrredF3 d` (`Comp.capLoop_law`), its
  expected time is `≤ 3(M + Ci d⁴) · 2d ≤ (6 Ci + 12) d⁵`, and its space is
  `≤ (2d + 5) + (2d + 4) + (M + 2 + Ci d²) ≤ (Ci + 4) d²`.

**The proposal is up to 3 raw attempts, where the paper's is one**
(`docs/DEVIATIONS.md` (irredf3-draws)).
The paper draws `h₀` "uniformly from the `3ᵈ` monic degree-`d` polynomials" and counts
`≥ 3ᵈ/(2d)` irreducibles, "so each proposal succeeds with probability `≥ 1/(2d)`" (PDF p. 8).
From fair coins, a draw uniform on `3ᵈ` values that halts on every coin sequence must fail with
positive probability (`3ᵈ` is not a power of 2), and a proposal built on one such draw then
succeeds with probability `< |IrredF3 d|/3ᵈ`, which the count `3ᵈ ≤ 2d |IrredF3 d|` does not
place above `1/(2d)`. Three raw attempts restore the field's per-proposal bound `1/(2d)` and cost
a factor 3 in the constant.

**The charge `Ci d⁴` time, `Ci d²` space for decoding and testing.** The paper's test is
`X^{3ᵈ} ≡ X (mod h₀)` and `gcd(X^{3^{d/ℓ}} − X, h₀) = 1` for every prime `ℓ ∣ d`, priced only
inside the sampler's total "expected `O(d⁵)` bit operations and deterministic `O(d²)` space"
(PDF p. 8), with `O(d)` expected proposals. The standard bound for testing: V. Shoup,
*A Computational Introduction to Number Theory and Algebra*, 2nd ed., §20.1, Theorem 20.1:
Algorithm IPT decides irreducibility of a monic `f ∈ F[X]` of degree `ℓ` with `O(ℓ³ len(q))`
operations in `F = 𝔽_q`, here `O(d³)` operations in `𝔽₃`, each `O(1)` bit operations (checked in
version 2 of the book, shoup.net). Theorem 20.1 states no space bound; the algorithm holds `f`,
`h` and the operands of one gcd, `O(d)` elements of `𝔽₃`. Reading `u` (`M ≤ 2d` bits) in base 3
is `d` divisions by 3, `O(d²)` bit operations. Shoup's model is a RAM, and the bound is cited as
the standard value for it. `Ci d⁴` and `Ci d²` are each a factor `≥ d` above these bounds. The
constant Ci is a parameter of the witness.
-/

namespace IntegerFactorization

open Polynomial MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Witness

open _root_.IntegerFactorization.Comp

/-! ### Base-3 decoding -/

/-- `u` read in base 3 as the monic `Xᵈ + ∑_{i<d} uᵢ Xⁱ`, `uᵢ = ⌊u/3ⁱ⌋ mod 3`. -/
noncomputable def decode (d u : ℕ) : (ZMod 3)[X] :=
  X ^ d + ∑ i ∈ Finset.range d, Polynomial.C ((u / 3 ^ i % 3 : ℕ) : ZMod 3) * X ^ i

theorem coeff_decode (d u j : ℕ) :
    (decode d u).coeff j =
      if j < d then ((u / 3 ^ j % 3 : ℕ) : ZMod 3) else if j = d then 1 else 0 := by
  classical
  simp only [decode, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq (Finset.range d) j fun i => ((u / 3 ^ i % 3 : ℕ) : ZMod 3)]
  simp only [Finset.mem_range]
  split_ifs <;> first | omega | simp

theorem decode_monic (d u : ℕ) : (decode d u).Monic ∧ (decode d u).natDegree = d := by
  have hle : (decode d u).natDegree ≤ d :=
    natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
      rw [coeff_decode, ite_eq_right (by omega), ite_eq_right (by omega)]
  have hd : (decode d u).coeff d = 1 := by
    rw [coeff_decode, ite_eq_right (by omega), ite_eq_left rfl]
  have hnd := natDegree_eq_of_le_of_coeff_ne_zero hle (by rw [hd]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hnd, hd], hnd⟩

/-- The base-3 code of a polynomial's coefficients below degree `d`. -/
noncomputable def encode (d : ℕ) (h : (ZMod 3)[X]) : ℕ :=
  (finFunctionFinEquiv (fun i : Fin d => (⟨(h.coeff i).val, ZMod.val_lt _⟩ : Fin 3)) : ℕ)

theorem encode_lt (d : ℕ) (h : (ZMod 3)[X]) : encode d h < 3 ^ d := Fin.is_lt _

theorem digit_encode (d : ℕ) (h : (ZMod 3)[X]) {j : ℕ} (hj : j < d) :
    encode d h / 3 ^ j % 3 = (h.coeff j).val := by
  have := finFunctionFinEquiv_symm_apply_val
    (finFunctionFinEquiv (fun i : Fin d => (⟨(h.coeff i).val, ZMod.val_lt _⟩ : Fin 3)))
    ⟨j, hj⟩
  rw [Equiv.symm_apply_apply] at this
  exact this.symm

theorem decode_encode {d : ℕ} {h : (ZMod 3)[X]} (hm : h.Monic) (hd : h.natDegree = d) :
    decode d (encode d h) = h := by
  ext j
  rw [coeff_decode]
  split_ifs with h1 h2
  · rw [digit_encode d h h1, ZMod.natCast_zmod_val]
  · subst h2; rw [← hd]; exact hm.coeff_natDegree.symm
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem decode_inj {d u v : ℕ} (hu : u < 3 ^ d) (hv : v < 3 ^ d)
    (h : decode d u = decode d v) : u = v := by
  have hdig : ∀ j < d, u / 3 ^ j % 3 = v / 3 ^ j % 3 := by
    intro j hj
    have := congrArg (·.coeff j) h
    simp only [coeff_decode, ite_eq_left hj] at this
    have := (ZMod.natCast_eq_natCast_iff' _ _ 3).1 this
    simpa [Nat.mod_mod] using this
  have hf : finFunctionFinEquiv.symm (⟨u, hu⟩ : Fin (3 ^ d)) =
      finFunctionFinEquiv.symm (⟨v, hv⟩ : Fin (3 ^ d)) := by
    funext i
    apply Fin.ext
    rw [finFunctionFinEquiv_symm_apply_val, finFunctionFinEquiv_symm_apply_val]
    exact hdig i i.2
  exact Fin.mk.inj_iff.1 (finFunctionFinEquiv.symm.injective hf)

/-- The monic irreducibles of degree `d` as a finite set: decodings of `u < 3ᵈ`. -/
noncomputable def irredSet (d : ℕ) : Finset (ZMod 3)[X] := by
  classical
  exact ((Finset.range (3 ^ d)).image (decode d)).filter (· ∈ IrredF3 d)

theorem mem_irredSet {d : ℕ} {h : (ZMod 3)[X]} : h ∈ irredSet d ↔ h ∈ IrredF3 d := by
  classical
  simp only [irredSet, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  refine ⟨fun h' => h'.2, fun h' => ⟨⟨encode d h, encode_lt d h, decode_encode h'.1 h'.2.2⟩, h'⟩⟩

theorem card_irredSet (d : ℕ) : Nat.card (IrredF3 d) = (irredSet d).card := by
  have : (irredSet d : Set (ZMod 3)[X]) = IrredF3 d := Set.ext fun _ => mem_irredSet
  rw [← this, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-! ### The raw attempt -/

/-- The number of fair bits of a raw attempt, `⌈log₂ 3ᵈ⌉`. -/
noncomputable def rawBits (d : ℕ) : ℕ := Nat.clog 2 (3 ^ d)

open Classical in
/-- The value of a raw attempt on `u`: accept `decode d u` iff `u < 3ᵈ` and it is irreducible. -/
noncomputable def rawOut (d u : ℕ) : Option (Option (ZMod 3)[X]) :=
  if u < 3 ^ d ∧ Irreducible (decode d u) then some (some (decode d u)) else some none

open Classical in
/-- **One raw attempt**: `M` fair bits as `u`; if `u < 3ᵈ`, decode and test, charged
`Ci d⁴` time and `Ci d²` space, and accept iff irreducible; else reject. -/
noncomputable def irredRaw (Ci d : ℕ) : Comp (Option (Option (ZMod 3)[X])) :=
  bitsDraw (rawBits d) >>=ᶜ fun u =>
    if u < 3 ^ d then
      charge (Ci * d ^ 4 : ℕ) (Ci * d ^ 2 : ℕ)
        (if Irreducible (decode d u) then some (some (decode d u)) else some none)
    else pure (some none)

theorem meas_irredRaw (Ci d : ℕ) : (irredRaw Ci d).Meas :=
  meas_bind (meas_bitsDraw _) fun u => by
    by_cases h : u < 3 ^ d
    · simp only [h, ite_true]; exact meas_charge _ _ _
    · simp only [h, ite_false]; exact meas_pure _

theorem out_irredRaw (Ci d : ℕ) (ω : ℕ → Bool) :
    (irredRaw Ci d).out ω =
      (bitsDraw (rawBits d) >>=ᶜ fun u => pure (rawOut d u)).out ω := by
  classical
  rw [irredRaw, out_bind, out_bind]
  congr 1; funext u
  unfold rawOut
  by_cases h : u < 3 ^ d
  · by_cases hi : Irreducible (decode d u) <;> simp [h, hi, out, charge, Comp.pure]
  · simp [h, out, Comp.pure]

theorem outProb_irredRaw (Ci d : ℕ) (Q : Option (Option (ZMod 3)[X]) → Prop) :
    (irredRaw Ci d).outProb Q = (bitsDraw (rawBits d)).outProb fun u => Q (rawOut d u) := by
  rw [← outProb_bind_pure (meas_bitsDraw _)]
  simp only [outProb, out_irredRaw]

theorem irredRaw_supp (Ci d : ℕ) (ω : ℕ → Bool) :
    ∃ v, (irredRaw Ci d).out ω = some v ∧
      (v = some none ∨ ∃ a ∈ irredSet d, v = some (some a)) := by
  classical
  obtain ⟨⟨u, k⟩, hu⟩ := Option.isSome_iff_exists.1 (returns_bitsDraw (rawBits d) (evens ω))
  refine ⟨rawOut d u, ?_, ?_⟩
  · rw [out_irredRaw, out_bind]; simp [out, hu, Comp.pure]
  · unfold rawOut
    split_ifs with h
    · exact Or.inr ⟨decode d u, mem_irredSet.2
        ⟨(decode_monic d u).1, h.2, (decode_monic d u).2⟩, rfl⟩
    · exact Or.inl rfl

theorem irredRaw_none (Ci d : ℕ) : (irredRaw Ci d).outProb (· = none) = 0 := by
  rw [outProb_irredRaw]
  have : (fun u => rawOut d u = none) = fun _ => False := by
    funext u; unfold rawOut; split_ifs <;> simp
  rw [this]; simp [outProb]

theorem le_pow_rawBits (d : ℕ) : 3 ^ d ≤ 2 ^ rawBits d := Nat.le_pow_clog (by norm_num) _

theorem irredRaw_acc (Ci d : ℕ) {h : (ZMod 3)[X]} (hh : h ∈ irredSet d) :
    (irredRaw Ci d).outProb (· = some (some h)) = 2⁻¹ ^ rawBits d := by
  classical
  obtain ⟨hm, hirr, hd⟩ := mem_irredSet.1 hh
  rw [outProb_irredRaw]
  have : (fun u => rawOut d u = some (some h)) = (· = encode d h) := by
    funext u
    unfold rawOut
    apply propext
    constructor
    · intro hu
      split_ifs at hu with h1
      · have := Option.some.inj (Option.some.inj hu)
        exact decode_inj h1.1 (encode_lt d h) (by rw [this, decode_encode hm hd])
      · cases hu
    · rintro rfl
      rw [ite_eq_left ⟨encode_lt d h, by rw [decode_encode hm hd]; exact hirr⟩, decode_encode hm hd]
  rw [this, bitsDraw_law, ite_eq_left ((encode_lt d h).trans_le (le_pow_rawBits d))]

/-- A raw attempt rejects with probability `r`, `r + |IrredF3 d| 2⁻ᴹ = 1`. -/
theorem irredRaw_sum (Ci d : ℕ) :
    (irredRaw Ci d).outProb (· = some none) + (irredSet d).card * 2⁻¹ ^ rawBits d = 1 := by
  classical
  have := outProb_reject_add_sum (meas_irredRaw Ci d) (irredSet d) (irredRaw_supp Ci d)
  rwa [Finset.sum_congr rfl fun h hh => irredRaw_acc Ci d hh, Finset.sum_const,
    nsmul_eq_mul] at this

/-- A raw attempt accepts with probability `≥ 1/(4d)`: `2ᴹ < 2·3ᵈ ≤ 4d |IrredF3 d|`. -/
theorem inv_four_le_acc {d : ℕ} (hd : 2 ≤ d) :
    ((4 * d : ℕ) : ℝ≥0∞)⁻¹ ≤ (irredSet d).card * 2⁻¹ ^ rawBits d := by
  classical
  obtain ⟨S, hS, hcard⟩ := exists_many_irreducible d hd
  have hsub : S ⊆ irredSet d := fun f hf => mem_irredSet.2 (hS f hf)
  have hSc := Finset.card_le_card hsub
  have hM : 2 ^ rawBits d ≤ 2 * 3 ^ d := by
    have h3 : 1 < 3 ^ d := Nat.one_lt_pow (by omega) (by norm_num)
    have := Nat.pow_pred_clog_lt_self 2 h3
    have hpos : 0 < rawBits d := Nat.clog_pos (by norm_num) h3
    unfold rawBits at hpos ⊢
    obtain ⟨n, hn⟩ : ∃ n, Nat.clog 2 (3 ^ d) = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hn, Nat.pred_succ] at this
    rw [hn, pow_succ]; omega
  have hN : 2 ^ rawBits d ≤ 4 * d * (irredSet d).card := by nlinarith
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl (by simp)) (Or.inl (by simp))]
  have h4 : ((4 * d : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : 4 * d ≠ 0)
  calc ((4 * d : ℕ) : ℝ≥0∞)⁻¹ * 2 ^ rawBits d
      ≤ ((4 * d : ℕ) : ℝ≥0∞)⁻¹ * ((4 * d : ℕ) * (irredSet d).card : ℕ) := by
        gcongr; exact_mod_cast hN
    _ = (irredSet d).card := by
        push_cast
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast h4)
          (ENNReal.mul_ne_top (by simp) (by simp)), one_mul]

/-- `1 − (1 − a)³ ≥ 1/(2d)` for `a ≥ 1/(4d)`: three raw attempts accept with probability
`≥ 1/(2d)`. -/
theorem inv_two_le_three {d : ℕ} (hd : 1 ≤ d) {r a : ℝ≥0∞} (h : r + a = 1)
    (ha : ((4 * d : ℕ) : ℝ≥0∞)⁻¹ ≤ a) :
    ((2 * d : ℕ) : ℝ≥0∞)⁻¹ ≤ a * ∑ k ∈ Finset.range 3, r ^ k := by
  have hr1 : r ≤ 1 := le_self_add.trans h.le
  have ha1 : a ≤ 1 := le_add_self.trans h.le
  have hrt : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hr1
  have hat : a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top ha1
  have hsum : r.toReal + a.toReal = 1 := by
    rw [← ENNReal.toReal_add hrt hat, h, ENNReal.toReal_one]
  have hx : (4 * (d : ℝ))⁻¹ ≤ a.toReal := by
    have := (ENNReal.toReal_le_toReal (by simp; omega) hat).2 ha
    simpa using this
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hS : (a * ∑ k ∈ Finset.range 3, r ^ k) ≠ ⊤ := by
    refine ENNReal.mul_ne_top hat ?_
    simp [Finset.sum_range_succ, ENNReal.pow_ne_top hrt, hrt]
  rw [← ENNReal.toReal_le_toReal (by simp; omega) hS]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hrt⟩)
      (ENNReal.pow_ne_top hrt), ENNReal.toReal_add ENNReal.one_ne_top hrt, ENNReal.toReal_one,
    ENNReal.toReal_pow, ENNReal.toReal_inv, Nat.cast_mul, Nat.cast_ofNat, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  set x : ℝ := (4 * (d : ℝ))⁻¹
  have hx0 : 0 < x := by positivity
  have hx4 : x ≤ 1 / 4 := by
    simp only [x]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; linarith
  have h2x : (2 * (d : ℝ))⁻¹ = 2 * x := by
    simp only [x]; field_simp; ring
  rw [h2x]
  have hr' : r.toReal = 1 - a.toReal := by linarith
  rw [hr']
  have ha0 : a.toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := r)]
  nlinarith [mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hx), mul_nonneg hx0.le hx0.le,
    mul_nonneg (sub_nonneg.2 hx) hx0.le]

/-! ### Proposal and sampler -/

/-- **One proposal**: up to 3 raw attempts; an inner timeout is a rejection. -/
noncomputable def irredProp (Ci d : ℕ) : Comp (Option (Option (ZMod 3)[X])) :=
  capLoop 3 (irredRaw Ci d) >>=ᶜ fun o => pure (some o)

/-- **The capped sampler**: up to `T` proposals. -/
noncomputable def irredC (Ci d T : ℕ) : Comp (Option (ZMod 3)[X]) := capLoop T (irredProp Ci d)

theorem meas_irredProp (Ci d : ℕ) : (irredProp Ci d).Meas :=
  meas_bind (meas_capLoop (meas_irredRaw Ci d) 3) fun _ => meas_pure _

theorem irredProp_none (Ci d : ℕ) : (irredProp Ci d).outProb (· = none) = 0 := by
  rw [irredProp, outProb_bind_pure (meas_capLoop (meas_irredRaw Ci d) 3)]
  simp [outProb]

theorem irredProp_acc (Ci d : ℕ) {h : (ZMod 3)[X]} (hh : h ∈ irredSet d) :
    (irredProp Ci d).outProb (· = some (some h)) =
      2⁻¹ ^ rawBits d * ∑ k ∈ Finset.range 3,
        (irredRaw Ci d).outProb (· = some none) ^ k := by
  rw [irredProp, outProb_bind_pure (meas_capLoop (meas_irredRaw Ci d) 3)]
  simp only [Option.some.injEq]
  rw [capLoop_some 3 (meas_irredRaw Ci d), irredRaw_acc Ci d hh]

theorem irredProp_rej (Ci d : ℕ) :
    (irredProp Ci d).outProb (· = some none) = (irredRaw Ci d).outProb (· = some none) ^ 3 := by
  rw [irredProp, outProb_bind_pure (meas_capLoop (meas_irredRaw Ci d) 3)]
  simp only [Option.some.injEq]
  rw [capLoop_none 3 (meas_irredRaw Ci d), irredRaw_none, zero_mul, zero_add]

/-- A proposal rejects with probability `R = r³`, and `R + |IrredF3 d| p = 1`, `p` the
probability of accepting a given irreducible. -/
theorem irredProp_sum (Ci d : ℕ) :
    (irredRaw Ci d).outProb (· = some none) ^ 3 + (irredSet d).card *
      (2⁻¹ ^ rawBits d * ∑ k ∈ Finset.range 3, (irredRaw Ci d).outProb (· = some none) ^ k) =
      1 := by
  rw [← mul_assoc]; exact pow_add_mul_geom (irredRaw_sum Ci d) 3

/-- One raw attempt: expected time `≤ M + Ci d⁴`, space `≤ M + 1 + Ci d² + 1`, result in
`≤ 2d + 4` bits. -/
theorem ebnd_irredRaw (Ci d : ℕ) :
    (irredRaw Ci d).EBnd ((rawBits d : ℝ≥0∞) + (Ci * d ^ 4 : ℕ)) (rawBits d + 2 + Ci * d ^ 2)
      (fun o => Sized.bits o ≤ 2 * d + 4) := by
  classical
  set M := rawBits d
  have hb : (bitsDraw M).EBnd (M : ℝ≥0∞) (M + 2) (fun u => u < 2 ^ M) := by
    refine ⟨meas_bitsDraw M, by simpa using expTime_le_of_time_le (time_bitsDraw_le M),
      fun ω => ?_⟩
    obtain ⟨⟨u, k⟩, hu⟩ := Option.isSome_iff_exists.1 (returns_bitsDraw M ω)
    refine ⟨u, k, hu, bitsDraw_lt M ω u (by simp [out, hu]), ?_⟩
    have := space_bitsDraw_le M ω
    simpa [space, hu] using this
  have hout : ∀ u, Sized.bits (if Irreducible (decode d u) then some (some (decode d u))
      else (some none : Option (Option (ZMod 3)[X]))) ≤ 2 * d + 4 := by
    intro u
    split_ifs
    · show 1 + (1 + 2 * ((decode d u).natDegree + 1)) ≤ 2 * d + 4
      rw [(decode_monic d u).2]; omega
    · show 1 + (1 + 0) ≤ 2 * d + 4; omega
  have := hb.bind (f := fun u => if u < 3 ^ d then
      charge (Ci * d ^ 4 : ℕ) (Ci * d ^ 2 : ℕ)
        (if Irreducible (decode d u) then some (some (decode d u)) else some none)
    else pure (some none)) (fun u => by
      by_cases h : u < 3 ^ d
      · simp only [h, ite_true]; exact meas_charge _ _ _
      · simp only [h, ite_false]; exact meas_pure _)
    (b := M + 1) (e₂ := (Ci * d ^ 4 : ℕ)) (s₂ := Ci * d ^ 2)
    (R := fun o => Sized.bits o ≤ 2 * d + 4) fun u hu => ⟨LapCost.bits_nat_le hu, by
      by_cases h : u < 3 ^ d
      · simp only [h, ite_true]
        refine ⟨meas_charge _ _ _, ?_, fun ω => ⟨_, _, rfl, hout u, by simp⟩⟩
        exact (expTime_le_of_time_le (t := ((Ci * d ^ 4 : ℕ) : ℕ∞)) fun ω => le_rfl).trans_eq
          (by simp)
      · simp only [h, ite_false]
        exact (ebnd_pure (by show 1 + (1 + 0) ≤ 2 * d + 4; omega)).mono (by simp)
          (Nat.zero_le _) fun _ h => h⟩
  exact this.mono le_rfl (by omega) fun _ h => h

theorem rawBits_le (d : ℕ) : rawBits d ≤ 2 * d :=
  Nat.clog_le_of_le_pow (by rw [pow_mul]; exact Nat.pow_le_pow_left (by norm_num) d)

open Classical in
/-- A raw attempt accepts only a monic irreducible of degree `d` (it accepts `decode d u` only
when its test finds it irreducible), on every coin sequence. -/
theorem irredRaw_support (Ci d : ℕ) :
    (irredRaw Ci d).AllOut fun o => ∀ a, o = some (some a) → a ∈ IrredF3 d := by
  refine allOut_bind_any fun u => ?_
  have key : ∀ a, (if Irreducible (decode d u) then some (some (decode d u)) else
      (some none : Option (Option (ZMod 3)[X]))) = some (some a) → a ∈ IrredF3 d := by
    intro a ha
    by_cases h2 : Irreducible (decode d u)
    · rw [ite_eq_left h2] at ha
      cases ha
      exact ⟨(decode_monic d u).1, h2, (decode_monic d u).2⟩
    · rw [ite_eq_right h2] at ha
      cases ha
  by_cases h1 : u < 3 ^ d
  · rw [ite_eq_left h1]
    intro ω v hv a ha
    simp only [out, charge, Option.map_some, Option.some.injEq] at hv
    subst hv
    exact key a ha
  · rw [ite_eq_right h1]
    exact allOut_pure fun a ha => by cases ha

/-- A proposal accepts only a monic irreducible of degree `d`, on every coin sequence. -/
theorem irredProp_support (Ci d : ℕ) :
    (irredProp Ci d).AllOut fun o => ∀ a, o = some (some a) → a ∈ IrredF3 d :=
  allOut_bind (allOut_capLoop (irredRaw_support Ci d) 3) fun _o ho =>
    allOut_pure fun a ha => ho a (Option.some.inj ha)

/-- **The capped sampler returns only monic irreducibles of degree `d`**, on every coin
sequence (the support clause of the field `Primitives.irredF3`). -/
theorem irredC_support (Ci d T : ℕ) :
    ∀ ω h, (irredC Ci d T).out ω = some (some h) → h ∈ IrredF3 d :=
  fun ω h hh => allOut_capLoop (irredProp_support Ci d) T ω _ hh h rfl

/-- **The capped sampler meets the field `Primitives.irredF3`** for every `C ≥ 6 Ci + 12`. -/
theorem irredC_spec (Ci C : ℕ) (hC : 6 * Ci + 12 ≤ C) (d T : ℕ) (hd : 3 ≤ d) :
    SamplerSpec (irredC Ci d T) ((C * d ^ 5 : ℕ) : ℝ≥0∞) (C * d ^ 2) ∧
      failProb (irredC Ci d T) ≤ (1 - (2 * d : ℝ≥0∞)⁻¹) ^ T ∧
      (∀ h ∈ IrredF3 d, sampleProb (irredC Ci d T) h =
        (1 - failProb (irredC Ci d T)) / Nat.card (IrredF3 d)) ∧
      ∀ ω h, (irredC Ci d T).out ω = some (some h) → h ∈ IrredF3 d := by
  unfold irredC
  set r := (irredRaw Ci d).outProb (· = some none)
  set p := 2⁻¹ ^ rawBits d * ∑ k ∈ Finset.range 3, r ^ k
  have hlaw := capLoop_law T (meas_irredProp Ci d) (irredSet d) (irredProp_none Ci d)
    (fun h hh => irredProp_acc Ci d hh) (irredProp_rej Ci d) (irredProp_sum Ci d)
  -- each proposal accepts with probability `≥ 1/(2d)`
  have hA : ((2 * d : ℕ) : ℝ≥0∞)⁻¹ ≤ (irredSet d).card * p := by
    have := inv_two_le_three (by omega) (irredRaw_sum Ci d) (inv_four_le_acc (by omega))
    rwa [mul_assoc] at this
  have h2d : ((2 * d : ℕ) : ℝ≥0∞) = 2 * d := by push_cast; rfl
  refine ⟨?_, ?_, fun h hh => ?_, irredC_support Ci d T⟩
  · have hS : ∑ k ∈ Finset.range T, (r ^ 3) ^ k ≤ ((2 * d : ℕ) : ℝ≥0∞) := by
      have := geom_le_inv (irredProp_sum Ci d) hA T
      rwa [inv_inv] at this
    have h3 : ∑ k ∈ Finset.range 3, r ^ k ≤ 3 := by
      have hr1 : r ≤ 1 := le_self_add.trans (irredRaw_sum Ci d).le
      calc ∑ k ∈ Finset.range 3, r ^ k ≤ ∑ _k ∈ Finset.range 3, (1 : ℝ≥0∞) :=
            Finset.sum_le_sum fun k _ => pow_le_one₀ zero_le hr1
        _ = 3 := by simp
    have hinner := ebnd_capLoop 3 (ebnd_irredRaw Ci d) (by omega : 2 ≤ 2 * d + 4)
    have hprop : (irredProp Ci d).EBnd
        ((((rawBits d : ℝ≥0∞) + (Ci * d ^ 4 : ℕ)) * ∑ k ∈ Finset.range 3, r ^ k) + 0)
        (max (2 * d + 4 + (rawBits d + 2 + Ci * d ^ 2)) (2 * d + 4 + 0))
        (fun o => Sized.bits o ≤ 2 * d + 5) :=
      hinner.bind (f := fun o => pure (some o)) (fun _ => meas_pure _)
      (b := 2 * d + 4) (e₂ := 0) (s₂ := 0)
      (R := fun o : Option (Option (ZMod 3)[X]) => Sized.bits o ≤ 2 * d + 5)
      fun o ho => ⟨ho, ebnd_pure (by show 1 + Sized.bits o ≤ 2 * d + 5; omega)⟩
    have he := ebnd_capLoop T hprop (by omega : 2 ≤ 2 * d + 5)
    rw [irredProp_rej Ci d] at he
    have hM := rawBits_le d
    have hd5 : d ^ 2 ≤ d ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
    refine ⟨he.1, he.2.1.trans ?_, fun ω => ?_⟩
    · calc (((rawBits d : ℝ≥0∞) + (Ci * d ^ 4 : ℕ)) * ∑ k ∈ Finset.range 3, r ^ k + 0) *
            ∑ k ∈ Finset.range T, (r ^ 3) ^ k
          ≤ ((((2 * d : ℕ) : ℝ≥0∞) + (Ci * d ^ 4 : ℕ)) * 3 + 0) * ((2 * d : ℕ) : ℝ≥0∞) := by
            gcongr
        _ = ((6 * Ci * d ^ 5 + 12 * d ^ 2 : ℕ) : ℝ≥0∞) := by push_cast; ring
        _ ≤ ((C * d ^ 5 : ℕ) : ℝ≥0∞) := by
            exact_mod_cast (by nlinarith : 6 * Ci * d ^ 5 + 12 * d ^ 2 ≤ C * d ^ 5)
    · obtain ⟨x, k, h1, h2, h3⟩ := he.2.2 ω
      have hd2 : 6 * d + 11 ≤ 4 * d ^ 2 := by nlinarith
      refine ⟨x, by simp [out, h1], h2.trans (by nlinarith), ?_⟩
      simp only [space, h1, Option.elim_some]
      refine h3.trans (Nat.cast_le.2 ?_)
      have : max (2 * d + 4 + (rawBits d + 2 + Ci * d ^ 2)) (2 * d + 4 + 0) =
          2 * d + 4 + (rawBits d + 2 + Ci * d ^ 2) := max_eq_left (by omega)
      rw [this]
      nlinarith
  · rw [hlaw.1, ← pow_mul]
    have hR : r ^ 3 ≤ 1 - (2 * d : ℝ≥0∞)⁻¹ := by
      rw [← h2d, ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
        (le_add_self.trans (irredProp_sum Ci d).le)) (irredProp_sum Ci d)]
      exact tsub_le_tsub_left hA 1
    rw [pow_mul]
    exact pow_le_pow_left₀ zero_le hR T
  · rw [card_irredSet]
    exact hlaw.2 h (mem_irredSet.2 hh)

/-- The field `Primitives.irredF3` for the constant `C ≥ 6 Ci + 12`, with the decoding and
irreducibility test charged `Ci d⁴` time and `Ci d²` space. -/
noncomputable def irredWitness (Ci C : ℕ) (hC : 6 * Ci + 12 ≤ C) (d T : ℕ) (hd : 3 ≤ d)
    (_ : Odd d) :
    {c : Comp (Option (Polynomial (ZMod 3))) //
      SamplerSpec c ((C * d ^ 5 : ℕ) : ℝ≥0∞) (C * d ^ 2) ∧
      failProb c ≤ (1 - (2 * d : ℝ≥0∞)⁻¹) ^ T ∧
      (∀ h ∈ IrredF3 d, sampleProb c h = (1 - failProb c) / Nat.card (IrredF3 d)) ∧
      ∀ ω h, c.out ω = some (some h) → h ∈ IrredF3 d} :=
  ⟨irredC Ci d T, irredC_spec Ci C hC d T hd⟩

end Witness

end IntegerFactorization
