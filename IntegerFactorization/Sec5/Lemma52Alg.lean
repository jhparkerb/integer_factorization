module

public import IntegerFactorization.Sec5.Lemma52Root
public import IntegerFactorization.Lemma52

@[expose] public section

/-!
# Lemma 5.2, the algorithm's value (PDF pp. 43–44)

The algorithm of the proof of Lemma 5.2 as a plain function `sqrtV f Γ B` of the monic `f = f̃`,
`Γ = Γ̃(X)` and `B = B_bit`, with its value proved (`sqrtV_some`, `sqrtV_of_root`):

* "*Initialization in `𝔽_{3^d}^×` and quadratic lifting.* … `α₀ := Γ̃ mod (3, h₀)` … Check
  `α₀^{(3^d−1)/2} = 1` in `𝔽_{3^d}^×` (else output `NOT_SQUARE`). Since `d` is odd, `4 | (3^d+1)`,
  so `β₀ := α₀^{(3^d+1)/4}` … obeys `β₀² = α₀`, and `γ₀ := (2β₀)^{3^d−2}` … obeys
  `γ₀(2β₀) ≡ 1 (mod 3, f̃_ι)`." (p. 43)
* "Let `K ∈ ℕ` be minimal with `3^{2^K} > 2^{B_bit+2}`, compute `Γ_K(X) := Γ̃ mod (3^{2^K}, f̃_ι)`,
  and iterate for `k = 0, …, K−1`: `γ_{k+1} := γ_k(2 − 2β_kγ_k) mod (3^{2^k}, f̃_ι)`,
  `β_{k+1} := (β_k + (Γ_K − β_k²)γ_{k+1}) mod (3^{2^{k+1}}, f̃_ι)`." (p. 43)
* "Let `β̂(X) = ∑ b̂_j X^j` be the balanced representative of `β_K` with `|b̂_j| ≤ (3^{2^K}−1)/2`. …
  Finally, compute `Γ̃(X)` … and test `|b̂_j| ≤ 2^{B_bit}` and `β̂(X)² ≡ Γ̃(X) (mod f̃_ι)`,
  returning
  `β̂(X)` if true and `NOT_SQUARE` otherwise." (p. 44)

`𝔽_{3^d}` is `𝔽₃[X]/(h₀)`, `h₀ = f̃ mod 3`; a residue `mod (3^n, f̃)` is the remainder by the
monic `f̃` with coefficients reduced into `[0, 3^n)`.
-/

namespace IntegerFactorization

namespace HenselSqrt

open Polynomial Ideal

/-! ### Coefficientwise maps -/

/-- Apply `g` (with `g 0 = 0`) to every coefficient. -/
noncomputable def mapCoeff (g : ℤ → ℤ) (_hg : g 0 = 0) (P : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C (g (P.coeff i)) * X ^ i

@[simp] theorem coeff_mapCoeff (g : ℤ → ℤ) (hg : g 0 = 0) (P : ℤ[X]) (j : ℕ) :
    (mapCoeff g hg P).coeff j = g (P.coeff j) := by
  simp only [mapCoeff, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by simp at h; omega), hg]

theorem degree_mapCoeff_lt (g : ℤ → ℤ) (hg : g 0 = 0) {P : ℤ[X]} {n : ℕ} (h : P.degree < n) :
    (mapCoeff g hg P).degree < n := by
  rw [degree_lt_iff_coeff_zero] at h ⊢
  intro j hj; rw [coeff_mapCoeff, h j hj, hg]

/-- Coefficients reduced into `[0, 3^n)`. -/
noncomputable def coeffMod (n : ℕ) (P : ℤ[X]) : ℤ[X] :=
  mapCoeff (fun a => a % 3 ^ n) (by simp) P

/-- Coefficients divided by `3^n` (the quotients of `coeffMod`). -/
noncomputable def coeffDiv (n : ℕ) (P : ℤ[X]) : ℤ[X] :=
  mapCoeff (fun a => a / 3 ^ n) (by simp) P

theorem coeffMod_add_coeffDiv (n : ℕ) (P : ℤ[X]) : coeffMod n P + C (3 ^ n) * coeffDiv n P = P := by
  ext j
  simp only [coeffMod, coeffDiv, coeff_add, coeff_C_mul, coeff_mapCoeff]
  rw [Int.emod_def]; ring

/-- The balanced representative: `a ↦ a − 3^n` when `2a > 3^n`. -/
noncomputable def coeffBal (n : ℕ) (P : ℤ[X]) : ℤ[X] :=
  mapCoeff (fun a => if 3 ^ n < 2 * a then a - 3 ^ n else a) (by simp) P

/-- `coeffBal` changes each coefficient by `0` or `−3^n`. -/
theorem coeffBal_sub (n : ℕ) (P : ℤ[X]) :
    P - coeffBal n P = C (3 ^ n) * mapCoeff (fun a => if 3 ^ n < 2 * a then 1 else 0) (by simp) P :=
        by
  ext j; simp only [coeffBal, coeff_sub, coeff_mapCoeff, coeff_C_mul]; split_ifs <;> ring

theorem coeffBal_bound (n : ℕ) {P : ℤ[X]} (hP : ∀ j, 0 ≤ P.coeff j ∧ P.coeff j < 3 ^ n) (j : ℕ) :
    2 * |(coeffBal n P).coeff j| < 3 ^ n := by
  obtain ⟨h0, h1⟩ := hP j
  have hodd : (3 : ℤ) ^ n % 2 = 1 := by
    exact Int.odd_iff.1 (Odd.pow ⟨1, by norm_num⟩)
  simp only [coeffBal, coeff_mapCoeff]
  split_ifs with h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_nonneg h0]; omega

theorem coeffMod_bound (n : ℕ) (P : ℤ[X]) (j : ℕ) :
    0 ≤ (coeffMod n P).coeff j ∧ (coeffMod n P).coeff j < 3 ^ n := by
  simp only [coeffMod, coeff_mapCoeff]
  exact ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩

/-- Coefficients `0, 1, 2` of a polynomial over `𝔽₃`, as an integer polynomial. -/
noncomputable def liftZ (P : (ZMod 3)[X]) : ℤ[X] :=
  ∑ i ∈ Finset.range (P.natDegree + 1), C ((P.coeff i).val : ℤ) * X ^ i

theorem map_liftZ (P : (ZMod 3)[X]) : (liftZ P).map (Int.castRingHom (ZMod 3)) = P := by
  ext j
  simp only [liftZ, coeff_map, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by simp at h; omega)]; simp

/-! ### The ring `A = ℤ[X]/(f)` and the ideal `(3)` -/

variable (f : ℤ[X])

/-- `(3) ⊆ ℤ[X]/(f)`. -/
noncomputable abbrev I3 : Ideal (AdjoinRoot f) := Ideal.span {(3 : AdjoinRoot f)}

/-- Residue `mod (3^n, f)`: remainder by `f`, coefficients in `[0, 3^n)`. -/
noncomputable def red (n : ℕ) (P : ℤ[X]) : ℤ[X] := coeffMod n (P %ₘ f)

variable {f}

theorem mk_modByMonic (_hf : f.Monic) (P : ℤ[X]) :
    AdjoinRoot.mk f (P %ₘ f) = AdjoinRoot.mk f P := by
  rw [AdjoinRoot.mk_eq_mk]
  exact ⟨-(P /ₘ f), by linear_combination modByMonic_add_div P f⟩

theorem mem_pow_of_C (n : ℕ) (Q : ℤ[X]) :
    AdjoinRoot.mk f (C (3 ^ n) * Q) ∈ I3 f ^ n := by
  have e : AdjoinRoot.mk f (C ((3 : ℤ) ^ n)) = (3 : AdjoinRoot f) ^ n := by
    simp [map_ofNat]
  rw [Ideal.span_singleton_pow, map_mul, e]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem red_sub_mem (hf : f.Monic) (n : ℕ) (P : ℤ[X]) :
    AdjoinRoot.mk f (red f n P) - AdjoinRoot.mk f P ∈ I3 f ^ n := by
  have h := coeffMod_add_coeffDiv n (P %ₘ f)
  have h2 : red f n P = P %ₘ f - C (3 ^ n) * coeffDiv n (P %ₘ f) := by
    rw [red]; linear_combination h
  have : AdjoinRoot.mk f (red f n P) - AdjoinRoot.mk f P =
      -AdjoinRoot.mk f (C (3 ^ n) * coeffDiv n (P %ₘ f)) := by
    rw [h2, map_sub, mk_modByMonic hf P]; ring
  rw [this]; exact neg_mem (mem_pow_of_C n _)

theorem degree_red_lt (hf : f.Monic) (n : ℕ) (P : ℤ[X]) :
    (red f n P).degree < f.natDegree := by
  have h := degree_modByMonic_lt P hf
  rw [degree_eq_natDegree hf.ne_zero] at h
  exact degree_mapCoeff_lt (fun a => a % 3 ^ n) (by simp) h

/-- One reduced Newton pass, abstractly: the step of `newton_step` followed by perturbations of
`γ'` by `I^m` and of `β'` by `I^{2m}` (the reductions `mod (3^{2^k}, f̃)`, `mod (3^{2^{k+1}}, f̃)`)
keeps the invariants. -/
theorem newton_red_step {R : Type*} [CommRing R] (I : Ideal R) (G b g γr βr : R) (m n : ℕ)
    (hmn : m ≤ 2 * n) (ih1 : b ^ 2 - G ∈ I ^ m) (ih2 : 1 - 2 * b * g ∈ I ^ n)
    (he : γr - g * (2 - 2 * b * g) ∈ I ^ m) (he2 : βr - (b + (G - b ^ 2) * γr) ∈ I ^ (2 * m)) :
    βr ^ 2 - G ∈ I ^ (2 * m) ∧ 1 - 2 * βr * γr ∈ I ^ m := by
  obtain ⟨n1, n2⟩ := newton_step I G b g m n hmn ih1 ih2
  set γ' := g * (2 - 2 * b * g)
  set β' := b + (G - b ^ 2) * γ'
  set e := γr - γ'
  set ε := βr - β'
  have hGb : G - b ^ 2 ∈ I ^ m := by rw [← neg_sub]; exact neg_mem ih1
  have hε : ε ∈ I ^ (2 * m) := by
    have : ε = (βr - (b + (G - b ^ 2) * γr)) + (G - b ^ 2) * e := by simp only [ε, e, β']; ring
    rw [this, two_mul, pow_add]
    exact add_mem (by rw [← pow_add, ← two_mul]; exact he2) (Ideal.mul_mem_mul hGb he)
  have hsub : I ^ (2 * m) ≤ I ^ m := Ideal.pow_le_pow_right (by omega)
  constructor
  · have e1 : βr ^ 2 - G = (β' ^ 2 - G) + ε * (2 * β' + ε) := by simp only [ε]; ring
    rw [e1]; exact add_mem n1 (Ideal.mul_mem_right _ _ hε)
  · have e1 : 1 - 2 * βr * γr = (1 - 2 * β' * γ') - 2 * β' * e - ε * (2 * (γ' + e)) := by
      simp only [ε, e]; ring
    rw [e1]
    exact sub_mem (sub_mem n2 (Ideal.mul_mem_left _ _ he)) (Ideal.mul_mem_right _ _ (hsub hε))

/-! ### The Newton loop on residues (PDF p. 43) -/

/-- One pass `k` (PDF p. 43): `γ_{k+1} := γ_k(2 − 2β_kγ_k) mod (3^{2^k}, f̃)`,
`β_{k+1} := (β_k + (Γ_K − β_k²)γ_{k+1}) mod (3^{2^{k+1}}, f̃)`; the state is `(β_k, γ_k)`. -/
noncomputable def newtonStep (f ΓK : ℤ[X]) (k : ℕ) (s : ℤ[X] × ℤ[X]) : ℤ[X] × ℤ[X] :=
  (red f (2 ^ (k + 1)) (s.1 + (ΓK - s.1 ^ 2) * red f (2 ^ k) (s.2 * (2 - 2 * s.1 * s.2))),
    red f (2 ^ k) (s.2 * (2 - 2 * s.1 * s.2)))

/-- The iterates `(β_k, γ_k)`, `k = 0, 1, …`. -/
noncomputable def newtonLoop (f ΓK : ℤ[X]) (s0 : ℤ[X] × ℤ[X]) : ℕ → ℤ[X] × ℤ[X]
  | 0 => s0
  | k + 1 => newtonStep f ΓK k (newtonLoop f ΓK s0 k)

/-- **The induction of p. 43**: "`β_k² ≡ Γ_K (mod 3^{2^k}, f̃_ι)` and
`2β_kγ_k ≡ 1 (mod 3^{2^{max(0,k−1)}}, f̃_ι)`", for the reduced iterates. -/
theorem newtonLoop_inv (hf : f.Monic) (ΓK : ℤ[X]) (s0 : ℤ[X] × ℤ[X])
    (h1 : AdjoinRoot.mk f s0.1 ^ 2 - AdjoinRoot.mk f ΓK ∈ I3 f)
    (h2 : 1 - 2 * AdjoinRoot.mk f s0.1 * AdjoinRoot.mk f s0.2 ∈ I3 f) : ∀ k : ℕ,
    AdjoinRoot.mk f (newtonLoop f ΓK s0 k).1 ^ 2 - AdjoinRoot.mk f ΓK ∈ I3 f ^ (2 ^ k) ∧
      1 - 2 * AdjoinRoot.mk f (newtonLoop f ΓK s0 k).1 * AdjoinRoot.mk f (newtonLoop f ΓK s0 k).2 ∈
        I3 f ^ (2 ^ (k - 1))
  | 0 => by simpa using ⟨h1, h2⟩
  | k + 1 => by
    obtain ⟨ih1, ih2⟩ := newtonLoop_inv hf ΓK s0 h1 h2 k
    have hmn : 2 ^ k ≤ 2 * 2 ^ (k - 1) := by
      rcases k with _ | k
      · simp
      · simp [pow_succ]; omega
    set s := newtonLoop f ΓK s0 k
    have he := red_sub_mem hf (2 ^ k) (s.2 * (2 - 2 * s.1 * s.2))
    have he2 := red_sub_mem hf (2 ^ (k + 1))
      (s.1 + (ΓK - s.1 ^ 2) * red f (2 ^ k) (s.2 * (2 - 2 * s.1 * s.2)))
    simp only [map_add, map_mul, map_sub, map_pow, map_ofNat] at he he2
    rw [pow_succ, mul_comm _ 2] at he2
    have := newton_red_step (I3 f) _ _ _ _ _ _ _ hmn ih1 ih2 he he2
    rw [show 2 * 2 ^ k = 2 ^ (k + 1) by ring] at this
    simpa [newtonLoop, newtonStep] using this

/-! ### `𝔽_{3^d} = 𝔽₃[X]/(h₀)` and the reduction `ℤ[X]/(f) → 𝔽_{3^d}` -/

/-- `h₀ = f mod 3`. -/
noncomputable abbrev h0 (f : ℤ[X]) : (ZMod 3)[X] := f.map (Int.castRingHom (ZMod 3))

/-- Reduction mod `3`: `ℤ[X]/(f) → 𝔽₃[X]/(h₀)`. -/
noncomputable def phi (f : ℤ[X]) : AdjoinRoot f →+* AdjoinRoot (h0 f) :=
  AdjoinRoot.lift ((AdjoinRoot.of (h0 f)).comp (Int.castRingHom (ZMod 3))) (AdjoinRoot.root (h0 f))
    (by rw [← eval₂_map]; exact AdjoinRoot.eval₂_root (h0 f))

theorem phi_mk (P : ℤ[X]) :
    phi f (AdjoinRoot.mk f P) = AdjoinRoot.mk (h0 f) (P.map (Int.castRingHom (ZMod 3))) := by
  rw [phi, AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.aeval_eq, aeval_def,
    AdjoinRoot.algebraMap_eq]

theorem phi_three : phi f 3 = 0 := by
  rw [map_ofNat]
  have : (3 : AdjoinRoot (h0 f)) = AdjoinRoot.of (h0 f) (3 : ZMod 3) := (map_ofNat _ 3).symm
  rw [this, show (3 : ZMod 3) = 0 from rfl, map_zero]

theorem phi_eq_zero_of_mem {x : AdjoinRoot f} (hx : x ∈ I3 f) : phi f x = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
  rw [map_mul, phi_three, mul_zero]

theorem mem_of_phi_eq_zero (P : ℤ[X]) (h : phi f (AdjoinRoot.mk f P) = 0) :
    AdjoinRoot.mk f P ∈ I3 f := by
  rw [phi_mk, AdjoinRoot.mk_eq_zero] at h
  obtain ⟨Q, hQ⟩ := h
  set R := P - f * liftZ Q
  have hR : R.map (Int.castRingHom (ZMod 3)) = 0 := by
    simp only [R, Polynomial.map_sub, Polynomial.map_mul, map_liftZ, hQ, sub_self]
  have hm : coeffMod 1 R = 0 := by
    ext j
    have := congrArg (fun p => p.coeff j) hR
    simp only [coeff_map, eq_intCast, coeff_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    simp only [coeffMod, coeff_mapCoeff, coeff_zero, pow_one]
    exact Int.emod_eq_zero_of_dvd (by exact_mod_cast this)
  have hRe := coeffMod_add_coeffDiv 1 R
  rw [hm, zero_add] at hRe
  have : AdjoinRoot.mk f P = AdjoinRoot.mk f (C (3 ^ 1) * coeffDiv 1 R) := by
    rw [hRe, AdjoinRoot.mk_eq_mk]
    exact ⟨liftZ Q, by simp [R]⟩
  rw [this]
  simpa using mem_pow_of_C (f := f) 1 (coeffDiv 1 R)

theorem phi_liftZ (P : (ZMod 3)[X]) :
    phi f (AdjoinRoot.mk f (liftZ P)) = AdjoinRoot.mk (h0 f) P := by
  rw [phi_mk, map_liftZ]

theorem mk_mod (h : (ZMod 3)[X]) (p : (ZMod 3)[X]) :
    AdjoinRoot.mk h (p % h) = AdjoinRoot.mk h p := by
  rw [AdjoinRoot.mk_eq_mk, EuclideanDomain.mod_eq_sub_mul_div]
  exact ⟨-(p / h), by ring⟩

/-! ### The algorithm -/

theorem exists_K (B : ℕ) : ∃ K : ℕ, 2 ^ (B + 2) < 3 ^ 2 ^ K :=
  ⟨B + 2, lt_of_lt_of_le (Nat.pow_lt_pow_left (by norm_num) (by omega))
    (Nat.pow_le_pow_right (by norm_num) (Nat.lt_two_pow_self).le)⟩

open Classical in
/-- **The algorithm of Lemma 5.2** (PDF pp. 43–44), as a function of `f = f̃`, `Γ = Γ̃(X)` and
`B = B_bit`: `NOT_SQUARE` is `none`. -/
noncomputable def sqrtV (f Γ : ℤ[X]) (B : ℕ) : Option ℤ[X] :=
  let α0 := Γ.map (Int.castRingHom (ZMod 3)) % h0 f
  let q := 3 ^ f.natDegree
  if α0 ^ ((q - 1) / 2) % h0 f = 1 then
    let β0 := α0 ^ ((q + 1) / 4) % h0 f
    let γ0 := (2 * β0) ^ (q - 2) % h0 f
    let K := Nat.find (exists_K B)
    let s := newtonLoop f (red f (2 ^ K) Γ) (liftZ β0, liftZ γ0) K
    let βh := coeffBal (2 ^ K) s.1
    if (βh ^ 2 - Γ) %ₘ f = 0 ∧ ∀ j, |βh.coeff j| ≤ 2 ^ B then some βh else none
  else none

theorem K_pos (B : ℕ) : 1 ≤ Nat.find (exists_K B) := by
  by_contra h
  have h0 : Nat.find (exists_K B) = 0 := by omega
  have := Nat.find_spec (exists_K B)
  rw [h0] at this
  have : 4 ≤ 2 ^ (B + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (B + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  simp at *; omega

/-- **The output, when there is one** (PDF p. 44: "returning `β̂(X)` if true"): `f ∣ β̂² − Γ`,
`deg β̂ < deg f`, `|b̂_j| ≤ 2^B`. -/
theorem sqrtV_some (hf : f.Monic) {Γ : ℤ[X]} {B : ℕ} {βh : ℤ[X]} (h : sqrtV f Γ B = some βh) :
    f ∣ βh ^ 2 - Γ ∧ βh.degree < f.natDegree ∧ ∀ j, |βh.coeff j| ≤ 2 ^ B := by
  unfold sqrtV at h
  simp only at h
  split_ifs at h with h1 h2
  cases h
  refine ⟨(modByMonic_eq_zero_iff_dvd hf).1 h2.1, ?_, h2.2⟩
  obtain ⟨K', hK'⟩ : ∃ K', Nat.find (exists_K B) = K' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos
    (K_pos B)).symm⟩
  rw [hK']
  simp only [newtonLoop, newtonStep]
  exact degree_mapCoeff_lt _ _ (degree_red_lt hf _ _)

/-- `𝔽₃[X]/(h₀)` has `3^d` elements (`h₀` monic of degree `d`). -/
theorem card_h0 (hf : f.Monic) [Fact (Irreducible (h0 f))] [Fintype (AdjoinRoot (h0 f))] :
    Fintype.card (AdjoinRoot (h0 f)) = 3 ^ f.natDegree := by
  have hm : (h0 f).Monic := hf.map _
  rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card,
    (AdjoinRoot.powerBasis hm.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hf.natDegree_map]

theorem three_pow_odd_mod_four {d : ℕ} (hd : Odd d) : 3 ^ d % 4 = 3 := by
  obtain ⟨k, rfl⟩ := hd
  rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num

/-- **The algorithm finds every root** (PDF pp. 43–44): if `β ∈ ℤ[X]` with `deg β < d`,
`|b_j| ≤ 2^B` has `β² ≡ Γ (mod f)`, and `Γ ≢ 0 (mod 3, f)`, the algorithm returns some `β̂` (by
`sqrtV_some` a root with the same bounds; in fact `β̂ = ±β`). This is the proof's
"Initialization", the induction, and "Uniqueness, exact certification": the check
`α₀^{(3^d−1)/2} = 1` passes, `β₀² = α₀`, `γ₀(2β₀) ≡ 1`, `β_K² ≡ Γ (mod 3^{2^K}, f̃)`,
`β ≡ ±β̂ (mod 3^{2^K})`, and `|b_j|, |b̂_j| < 3^{2^K}/2` forces `β = ±β̂`. -/
theorem sqrtV_of_root (hf : f.Monic) (hirr : Irreducible (h0 f)) (hodd : Odd f.natDegree)
    {Γ : ℤ[X]} {B : ℕ}
    (hΓ0 : AdjoinRoot.mk (h0 f) (Γ.map (Int.castRingHom (ZMod 3))) ≠ 0)
    {β : ℤ[X]} (hβd : β.degree < f.natDegree) (hβb : ∀ j, |β.coeff j| ≤ 2 ^ B)
    (hβ : f ∣ β ^ 2 - Γ) : ∃ βh, sqrtV f Γ B = some βh := by
  have : Fact (Irreducible (h0 f)) := ⟨hirr⟩
  have hm : (h0 f).Monic := hf.map _
  have : Module.Finite (ZMod 3) (AdjoinRoot (h0 f)) := hm.finite_adjoinRoot
  have : Finite (AdjoinRoot (h0 f)) := Module.finite_of_finite (ZMod 3)
  let : Fintype (AdjoinRoot (h0 f)) := Fintype.ofFinite _
  set q := 3 ^ f.natDegree with hq
  have hcard : Fintype.card (AdjoinRoot (h0 f)) = q := card_h0 hf
  have hq4 : q % 4 = 3 := three_pow_odd_mod_four hodd
  have hq3 : 3 ≤ q := by
    have : 1 ≤ f.natDegree := hodd.pos
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ q := Nat.pow_le_pow_right (by norm_num) this
  set mk0 := AdjoinRoot.mk (h0 f)
  set α0 := Γ.map (Int.castRingHom (ZMod 3)) % h0 f
  set a0 := mk0 α0
  have ha0 : a0 = phi f (AdjoinRoot.mk f Γ) := by rw [phi_mk]; exact mk_mod _ _
  -- `a₀ = b²` with `b` the image of the root `β`
  set b := phi f (AdjoinRoot.mk f β)
  have hb2 : b ^ 2 = a0 := by
    rw [ha0, ← map_pow, ← map_pow]
    congr 1
    rw [AdjoinRoot.mk_eq_mk]; exact hβ
  have ha00 : a0 ≠ 0 := by rw [ha0, phi_mk]; exact hΓ0
  have hb0 : b ≠ 0 := by rintro h; rw [h] at hb2; exact ha00 (by rw [← hb2]; ring)
  -- the Euler check passes
  have hhalf : a0 ^ ((q - 1) / 2) = 1 := by
    rw [← hb2, ← pow_mul, show 2 * ((q - 1) / 2) = q - 1 by omega, ← hcard]
    exact FiniteField.pow_card_sub_one_eq_one b hb0
  have hdeg0 : 0 < (h0 f).degree := by
    rw [degree_eq_natDegree hm.ne_zero, hf.natDegree_map]; exact_mod_cast hodd.pos
  have htest : α0 ^ ((q - 1) / 2) % h0 f = 1 := by
    have h1 : mk0 (α0 ^ ((q - 1) / 2) % h0 f - 1) = 0 := by
      rw [map_sub, mk_mod, map_pow, hhalf, map_one, sub_self]
    rw [AdjoinRoot.mk_eq_zero] at h1
    have h2 : (α0 ^ ((q - 1) / 2) % h0 f - 1).degree < (h0 f).degree := by
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_mod_lt _ hm.ne_zero) ?_)
      rwa [degree_one]
    exact sub_eq_zero.1 (eq_zero_of_dvd_of_degree_lt h1 h2)
  -- `β₀² = α₀`, `γ₀ (2β₀) = 1` in `𝔽_{3^d}`
  set β0 := α0 ^ ((q + 1) / 4) % h0 f
  set γ0 := (2 * β0) ^ (q - 2) % h0 f
  have hβ0 : mk0 β0 ^ 2 = a0 := by
    rw [mk_mod, map_pow, ← pow_mul, show (q + 1) / 4 * 2 = (q - 1) / 2 + 1 by omega, pow_succ,
      hhalf, one_mul]
  have h2 : (2 : AdjoinRoot (h0 f)) ≠ 0 := by
    have : (2 : AdjoinRoot (h0 f)) = algebraMap (ZMod 3) _ 2 := (map_ofNat _ 2).symm
    rw [this]; exact (map_ne_zero_iff _ (algebraMap (ZMod 3) _).injective).2 (by decide)
  have h2β : mk0 (2 * β0) ≠ 0 := by
    rw [map_mul, map_ofNat]
    refine mul_ne_zero h2 ?_
    rintro h; rw [h] at hβ0; exact ha00 (by rw [← hβ0]; ring)
  have hγ0 : mk0 γ0 * mk0 (2 * β0) = 1 := by
    rw [mk_mod, map_pow, ← pow_succ, show q - 2 + 1 = q - 1 by omega, ← hcard]
    exact FiniteField.pow_card_sub_one_eq_one _ h2β
  -- the loop
  set K := Nat.find (exists_K B)
  have hK := Nat.find_spec (exists_K B)
  obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (K_pos B)).symm⟩
  set ΓK := red f (2 ^ K) Γ
  have hΓK := red_sub_mem hf (2 ^ K) Γ
  have hIK : I3 f ^ (2 ^ K) ≤ I3 f := Ideal.pow_le_self (by positivity)
  have hphiK : phi f (AdjoinRoot.mk f ΓK) = a0 := by
    rw [ha0, ← sub_eq_zero, ← map_sub]; exact phi_eq_zero_of_mem (hIK hΓK)
  have hs1 : AdjoinRoot.mk f (liftZ β0) ^ 2 - AdjoinRoot.mk f ΓK ∈ I3 f := by
    have e : AdjoinRoot.mk f (liftZ β0) ^ 2 - AdjoinRoot.mk f ΓK =
        AdjoinRoot.mk f (liftZ β0 ^ 2 - ΓK) := by rw [map_sub, map_pow]
    rw [e]; apply mem_of_phi_eq_zero
    simp only [map_sub, map_pow, phi_liftZ, hphiK]
    exact sub_eq_zero.2 hβ0
  have hs2 : 1 - 2 * AdjoinRoot.mk f (liftZ β0) * AdjoinRoot.mk f (liftZ γ0) ∈ I3 f := by
    have e : 1 - 2 * AdjoinRoot.mk f (liftZ β0) * AdjoinRoot.mk f (liftZ γ0) =
        AdjoinRoot.mk f (1 - 2 * liftZ β0 * liftZ γ0) := by
      rw [map_sub, map_mul, map_mul, map_one, map_ofNat]
    rw [e]; apply mem_of_phi_eq_zero
    simp only [map_sub, map_mul, map_one, map_ofNat, phi_liftZ]
    rw [map_mul, map_ofNat] at hγ0
    linear_combination (-1 : AdjoinRoot (h0 f)) * hγ0
  obtain ⟨i1, i2⟩ := newtonLoop_inv hf ΓK (liftZ β0, liftZ γ0) hs1 hs2 K
  set s := newtonLoop f ΓK (liftZ β0, liftZ γ0) K
  set βh := coeffBal (2 ^ K) s.1
  -- `s.1` is a residue `mod (3^{2^K}, f)`
  obtain ⟨P, hP⟩ : ∃ P, s.1 = red f (2 ^ K) P := by
    have e : s = newtonLoop f ΓK (liftZ β0, liftZ γ0) (K' + 1) := by
      show newtonLoop f ΓK (liftZ β0, liftZ γ0) K = _; rw [hK']
    rw [e, hK']; exact ⟨_, rfl⟩
  have hcoef : ∀ j, 0 ≤ s.1.coeff j ∧ s.1.coeff j < 3 ^ 2 ^ K := by
    intro j; rw [hP]; exact coeffMod_bound _ _ j
  have hβhd : βh.degree < f.natDegree := by
    simp only [βh, coeffBal]; rw [hP]; exact degree_mapCoeff_lt _ _ (degree_red_lt hf _ _)
  -- `β̂ ≡ β_K (mod 3^{2^K})`
  have hbal : AdjoinRoot.mk f βh - AdjoinRoot.mk f s.1 ∈ I3 f ^ (2 ^ K) := by
    rw [← map_sub, ← neg_sub, map_neg, coeffBal_sub]; exact neg_mem (mem_pow_of_C _ _)
  have hβhsq : AdjoinRoot.mk f βh ^ 2 - AdjoinRoot.mk f Γ ∈ I3 f ^ (2 ^ K) := by
    set u := AdjoinRoot.mk f βh - AdjoinRoot.mk f s.1
    have : AdjoinRoot.mk f βh ^ 2 - AdjoinRoot.mk f Γ =
        (AdjoinRoot.mk f s.1 ^ 2 - AdjoinRoot.mk f ΓK) + u * (2 * AdjoinRoot.mk f s.1 + u) -
          (AdjoinRoot.mk f Γ - AdjoinRoot.mk f ΓK) := by simp only [u]; ring
    rw [this]
    refine sub_mem (add_mem i1 (Ideal.mul_mem_right _ _ hbal)) ?_
    rw [← neg_sub]; exact neg_mem hΓK
  have hmax := span_three_isMaximal f hirr
  have h2βh : 2 * AdjoinRoot.mk f βh ∉ Ideal.span {(3 : AdjoinRoot f)} := by
    intro h
    have hK1 : I3 f ^ (2 ^ (K - 1)) ≤ I3 f := Ideal.pow_le_self (by positivity)
    have h3 : 2 * AdjoinRoot.mk f s.1 ∈ I3 f := by
      have : 2 * AdjoinRoot.mk f s.1 =
          2 * AdjoinRoot.mk f βh - 2 * (AdjoinRoot.mk f βh - AdjoinRoot.mk f s.1) := by ring
      rw [this]; exact sub_mem h (Ideal.mul_mem_left _ _ (hIK hbal))
    have h1 : (1 : AdjoinRoot f) ∈ I3 f := by
      have : (1 : AdjoinRoot f) = (1 - 2 * AdjoinRoot.mk f s.1 * AdjoinRoot.mk f s.2) +
          2 * AdjoinRoot.mk f s.1 * AdjoinRoot.mk f s.2 := by ring
      rw [this]; exact add_mem (hK1 i2) (Ideal.mul_mem_right _ _ h3)
    exact hmax.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  -- uniqueness: `β = ±β̂`
  have hfdeg : f.degree = f.natDegree := degree_eq_natDegree hf.ne_zero
  have hbound : ∀ j, 2 * |β.coeff j| < 3 ^ 2 ^ K := by
    intro j
    have h1 := hβb j
    have h3 : ((2 : ℤ) ^ (B + 2)) < 3 ^ 2 ^ K := by exact_mod_cast hK
    have h4 : (2 : ℤ) * 2 ^ B < 2 ^ (B + 2) := by
      rw [pow_add]; nlinarith [pow_pos (two_pos (α := ℤ)) B]
    linarith
  have htrue : AdjoinRoot.mk f β ^ 2 = AdjoinRoot.mk f Γ := by
    rw [← map_pow, AdjoinRoot.mk_eq_mk]; exact hβ
  have hpm := eq_or_eq_neg_of_three_adic_sqrt f hf hirr (AdjoinRoot.mk f Γ) β βh (hfdeg ▸ hβd)
      (hfdeg ▸ hβhd) K
    hbound (coeffBal_bound _ hcoef) htrue hβhsq h2βh
  have hsq : βh ^ 2 = β ^ 2 := by rcases hpm with h | h <;> rw [h]; ring
  have hcoefβh : ∀ j, |βh.coeff j| ≤ 2 ^ B := by
    intro j; rcases hpm with h | h
    · rw [← h]; exact hβb j
    · have := hβb j; rw [h, coeff_neg, abs_neg] at this; exact this
  refine ⟨βh, ?_⟩
  unfold sqrtV
  simp only
  have hc1 : (βh ^ 2 - Γ) %ₘ f = 0 := (modByMonic_eq_zero_iff_dvd hf).2 (by rw [hsq]; exact hβ)
  rw [ite_eq_left_of_eq_true _ _ (eq_true htest),
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hc1, hcoefβh⟩)]

end HenselSqrt

/-! ### The form field (PDF p. 43: `f̃_ι`, `Γ̃`, `B_bit`) -/

namespace FormField

open HenselSqrt Polynomial NumberField

variable (F : FormField)

theorem natDegree_ftil : F.ftil.natDegree = F.d := natDegree_eq_of_degree_eq_some F.ftil_degree

/-- `f̃ ∣ P` iff `P(θ) = 0` (`f̃` is the minimal polynomial of `θ`). -/
theorem ftil_dvd_iff (hF : F.Hyp) (P : ℤ[X]) : F.ftil ∣ P ↔ (aeval F.θ P : 𝓞 F.K) = 0 := by
  have hmin : minpoly ℤ F.θ = F.ftil := hF.2.2.2.2.2
  constructor
  · rintro ⟨Q, rfl⟩; rw [map_mul, ← hmin, minpoly.aeval, zero_mul]
  · intro h; rw [← hmin]; exact minpoly.isIntegrallyClosed_dvd (IsIntegral.of_finite ℤ F.θ) h

/-- `3 ∤ c_d` when `f̃ mod 3` is irreducible: otherwise `f̃ ≡ X^{d−1}(X + c_{d−1}) (mod 3)`. -/
theorem three_not_dvd_cd (hF : F.Hyp) (hirr : Irreducible (h0 F.ftil)) : ¬ (3 : ℤ) ∣ F.cd := by
  intro h3
  have hd3 : 3 ≤ F.d := hF.2.2.2.1
  set c : ZMod 3 := ((F.c (F.d - 1) : ℤ) : ZMod 3)
  have hfac : h0 F.ftil = X ^ (F.d - 1) * (X + C c) := by
    ext k
    rw [coeff_map, F.ftil_coeff, mul_add, coeff_add, ← pow_succ, coeff_X_pow, coeff_X_pow_mul',
      coeff_C]
    have hcd0 : ((F.cd : ℤ) : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 h3
    rcases lt_trichotomy k (F.d - 1) with hk | hk | hk
    · have : k < F.d := by omega
      have hpow : F.d - 1 - k ≠ 0 := by omega
      simp only [show k ≠ F.d by omega, ↓reduceIte, this, eq_intCast, Int.cast_mul, Int.cast_pow,
        hcd0, zero_pow hpow, mul_zero, show ¬ (k = F.d - 1 + 1) by omega, show ¬ (F.d - 1 ≤ k) by
          omega, add_zero]
    · subst hk
      simp [show F.d - 1 ≠ F.d by omega, show F.d - 1 < F.d by omega, c]
    · rcases eq_or_ne k F.d with rfl | hkd
      · simp [show F.d - 1 + 1 = F.d by omega, show F.d - 1 ≤ F.d by omega,
          show F.d - (F.d - 1) = 1 by omega]
      · have : ¬ k < F.d := by omega
        simp [hkd, this, show ¬ (k = F.d - 1 + 1) by omega, show F.d - 1 ≤ k by omega,
          show k - (F.d - 1) ≠ 0 by omega]
  rw [hfac] at hirr
  rcases hirr.isUnit_or_isUnit rfl with h | h
  · have := (isUnit_iff_degree_eq_zero.1 h)
    rw [degree_X_pow] at this
    have : F.d - 1 = 0 := by exact_mod_cast this
    omega
  · have := isUnit_iff_degree_eq_zero.1 h
    rw [degree_X_add_C] at this
    exact absurd this (by decide)

/-- `Γ̃ ≢ 0 (mod 3, f̃)` (PDF p. 43: "`h₀′(θ̄_ι) ≠ 0`, and `c_{ι,d}a_ν − b_νθ̄_ι ≠ 0` for all
`ν`"). -/
theorem Γpoly_ne_zero_mod3 (hF : F.Hyp) (hirr : Irreducible (h0 F.ftil)) {m : ℕ}
    (ab : Fin m → ℤ × ℤ) (hab : ∀ ν, Int.gcd (ab ν).1 (ab ν).2 = 1) :
    AdjoinRoot.mk (h0 F.ftil) ((F.Γpoly ab).map (Int.castRingHom (ZMod 3))) ≠ 0 := by
  have : Fact (Irreducible (h0 F.ftil)) := ⟨hirr⟩
  have hd3 : 3 ≤ F.d := hF.2.2.2.1
  have hdeg : (h0 F.ftil).natDegree = F.d := by
    rw [F.ftil_monic.natDegree_map, F.natDegree_ftil]
  unfold Γpoly
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod, map_mul, map_pow, map_prod]
  refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun ν _ => ?_)
  · -- `h₀′(θ̄) ≠ 0`: `h₀` is separable
    rw [← derivative_map, Ne, AdjoinRoot.mk_eq_zero]
    intro hdv
    have hsep := PerfectField.separable_of_irreducible hirr
    exact hirr.not_isUnit (hsep.isUnit_of_dvd' (dvd_refl _) hdv)
  · -- `c_d a − b θ̄ ≠ 0`
    rw [Ne, AdjoinRoot.mk_eq_zero]
    intro hdv
    set u : ZMod 3 := ((F.cd * (ab ν).1 : ℤ) : ZMod 3)
    set w : ZMod 3 := (((ab ν).2 : ℤ) : ZMod 3)
    have hpoly : (C (F.cd * (ab ν).1) - C (ab ν).2 * X : ℤ[X]).map (Int.castRingHom (ZMod 3)) =
        C u - C w * X := by simp [u, w]
    rw [hpoly] at hdv
    have hlt : (C u - C w * X).degree < (h0 F.ftil).degree := by
      rw [degree_eq_natDegree (F.ftil_monic.map _).ne_zero, hdeg]
      refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt (lt_of_le_of_lt degree_C_le ?_) ?_)
      · exact_mod_cast (by omega : 0 < F.d)
      · exact lt_of_le_of_lt (degree_C_mul_X_le _) (by exact_mod_cast (by omega : 1 < F.d))
    have hz := eq_zero_of_dvd_of_degree_lt hdv hlt
    have hu : u = 0 := by simpa using congrArg (fun p => p.coeff 0) hz
    have hw : w = 0 := by simpa using congrArg (fun p => p.coeff 1) hz
    have hb3 : (3 : ℤ) ∣ (ab ν).2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 hw
    have hca3 : (3 : ℤ) ∣ F.cd * (ab ν).1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).1 hu
    have hp : Prime (3 : ℤ) := Int.prime_three
    rcases hp.dvd_or_dvd hca3 with h | h
    · exact F.three_not_dvd_cd hF hirr h
    · have := Int.dvd_gcd h hb3
      rw [hab ν] at this
      norm_num at this

/-- **Lemma 5.2, the algorithm's value** (PDF p. 43): for a form field with `f̃ mod 3`
irreducible and primitive pairs `(a_ν, b_ν) ∈ [1, N]²`, the algorithm `sqrtV` run on `f̃`,
`Γ̃(X)` and `B_bit` returns `none` exactly when `Γ̃` is not a square in `K`, and otherwise some
`β̂` with `deg β̂ < d`, `|b̂_j| ≤ 2^{B_bit}` and `β̂(θ)² = Γ̃`. -/
theorem sqrtV_spec (hF : F.Hyp) (N M : ℕ) (hM : 1 ≤ M)
    (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ))
    (hirr : Irreducible (F.ftil.map (Int.castRingHom (ZMod 3)))) (m : ℕ) (ab : Fin m → ℤ × ℤ)
    (hab : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N ∧
      Int.gcd (ab ν).1 (ab ν).2 = 1) :
    (sqrtV F.ftil (F.Γpoly ab) (Bbit F.d M N m) = none ↔ ¬ ∃ y : F.K, y ^ 2 = F.Γtil ab) ∧
      ((∃ y : F.K, y ^ 2 = F.Γtil ab) →
        ∃ β : ℤ[X], sqrtV F.ftil (F.Γpoly ab) (Bbit F.d M N m) = some β ∧ β.degree < F.d ∧
          (∀ j, |β.coeff j| ≤ 2 ^ Bbit F.d M N m) ∧
          ((aeval F.θ β : 𝓞 F.K) : F.K) ^ 2 = F.Γtil ab) := by
  have hmon := F.ftil_monic
  have hnd := F.natDegree_ftil
  -- an output is a square root
  have hsome : ∀ β, sqrtV F.ftil (F.Γpoly ab) (Bbit F.d M N m) = some β →
      β.degree < F.d ∧ (∀ j, |β.coeff j| ≤ 2 ^ Bbit F.d M N m) ∧
        ((aeval F.θ β : 𝓞 F.K) : F.K) ^ 2 = F.Γtil ab := by
    intro β h
    obtain ⟨hdv, hd, hb⟩ := sqrtV_some hmon h
    refine ⟨hnd ▸ hd, hb, ?_⟩
    rw [F.ftil_dvd_iff hF, map_sub, map_pow, sub_eq_zero] at hdv
    rw [← F.aeval_Γpoly, ← hdv]; push_cast; rfl
  have hroot : (∃ y : F.K, y ^ 2 = F.Γtil ab) → ∃ β,
      sqrtV F.ftil (F.Γpoly ab) (Bbit F.d M N m) = some β := by
    intro hsq
    obtain ⟨β, hβd, hβb, hβ⟩ := F.exists_small_root hF N M hM hc m ab hab hsq
    refine sqrtV_of_root hmon hirr (hnd ▸ hF.2.2.1)
      (F.Γpoly_ne_zero_mod3 hF hirr ab fun ν => (hab ν).2.2.2.2) (hnd ▸ hβd) hβb ?_
    rw [F.ftil_dvd_iff hF, map_sub, map_pow, sub_eq_zero]
    apply RingOfIntegers.coe_injective
    rw [← F.aeval_Γpoly] at hβ
    push_cast; exact hβ
  refine ⟨⟨fun h hsq => ?_, fun h => ?_⟩, fun hsq => ?_⟩
  · obtain ⟨β, hβ⟩ := hroot hsq; rw [hβ] at h; cases h
  · rcases hv : sqrtV F.ftil (F.Γpoly ab) (Bbit F.d M N m) with _ | β
    · rfl
    · exact absurd ⟨_, (hsome β hv).2.2⟩ h
  · obtain ⟨β, hβ⟩ := hroot hsq
    exact ⟨β, hβ, hsome β hβ⟩

end FormField

end IntegerFactorization
