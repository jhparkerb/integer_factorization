import IntegerFactorization.Sec3.Weight
import IntegerFactorization.Sec3.Brun
import IntegerFactorization.Asymp.PrimeCount
import IntegerFactorization.Sec3.HybridLargeSieve

/-!
# Lemma 3.5(2)–(4) — exceptional conductors, main-term density, and the Siegel-free short-interval
AP asymptotic for `w̃_{y₁,u₀}` (`paper.txt:1353–1936`) — items L3.5(2), L3.5(3), L3.5(4a), L3.5(4b)
-/

namespace IntegerFactorization

open Real

namespace Params

variable (P : Params)

/-- `ln ln N`. -/
noncomputable def llN : ℝ := log (log P.N)

/-- `(y₁, u₀)` is admissible (Lemma 3.5). -/
def Admissible (y₁ u₀ : ℕ) : Prop :=
  (P.B : ℝ) ^ (0.99 : ℝ) ≤ y₁ ∧ y₁ ≤ P.Q0 ∧ max 10 (Ups P.N / 30) ≤ u₀ ∧ u₀ ≤ P.ucap ∧
    4 * (u₀ : ℝ) ≤ 0.96 * Ups P.N ∧ (8 * u₀ * log y₁) ^ u₀ ≤ L13 P.N 0.25

end Params

/-- `x₁ = y₁^{u₀}`. -/
def x1 (y₁ u₀ : ℕ) : ℕ := y₁ ^ u₀

/-- `Q_AP(y₁,u₀) = ⌊x₁^{1/2} y₁^{−1/16}⌋`. -/
noncomputable def QAP (y₁ u₀ : ℕ) : ℕ :=
  ⌊(x1 y₁ u₀ : ℝ) ^ ((1 : ℝ) / 2) * (y₁ : ℝ) ^ (-(1 : ℝ) / 16)⌋₊

/-- `Z_P(y₁) = ∑_{p ∈ P(y₁)} 1/p`. -/
noncomputable def ZP (y₁ : ℕ) : ℝ := ∑ p ∈ dyadicPrimes y₁, (1 : ℝ) / p

/-- `P_{y₁}(χ, it) = ∑_{p ∈ P(y₁)} χ(p) p^{−it}`. -/
noncomputable def Pchi (y₁ : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ r) (t : ℝ) : ℂ :=
  ∑ p ∈ dyadicPrimes y₁, χ (p : ZMod r) * (p : ℂ) ^ (-(Complex.I * t))

open Classical in
/-- `X_heavy(y₁)`: primitive `χ*` of conductor `r ∈ [2, y₁^{3/5}]` with
`sup_{|t| ≤ T_Mel} |P_{y₁}(χ*, it)| > (ln N)^{−20} |P(y₁)|`. -/
noncomputable def Xheavy (N : ℝ) (y₁ : ℕ) : Finset (Σ r : ℕ, DirichletCharacter ℂ r) :=
  (Finset.Icc 2 ⌊(y₁ : ℝ) ^ ((3 : ℝ) / 5)⌋₊).sigma fun r =>
    (primChars r).filter fun χ => ∃ t ∈ Set.Icc (-TMel N) (TMel N),
      (log N) ^ (-(20 : ℝ)) * (dyadicPrimes y₁).card < ‖Pchi y₁ χ t‖

open Classical in
/-- `F_bad(y₁,u₀)`: conductors `r ∈ (y₁^{3/5}, Q_AP]` with some primitive `χ*` and `|t| ≤ T_Mel`
such that `|C₁(χ*, it)| = |P_{y₁}(χ*, it)|^{u₀} > θ_ls |P(y₁)|^{u₀}`. -/
noncomputable def Fbad (N : ℝ) (y₁ u₀ : ℕ) : Finset ℕ :=
  (Finset.Ioc ⌊(y₁ : ℝ) ^ ((3 : ℝ) / 5)⌋₊ (QAP y₁ u₀)).filter fun r =>
    ∃ χ ∈ primChars r, ∃ t ∈ Set.Icc (-TMel N) (TMel N),
      θls N * ((dyadicPrimes y₁).card : ℝ) ^ u₀ < ‖Pchi y₁ χ t‖ ^ u₀

/-- The prime tuples `(p₁, …, p_{4u₀−1}) ∈ P(y₁)^{4u₀−1}`. -/
def primeTuples (y₁ u₀ : ℕ) : Finset (Fin (4 * u₀ - 1) → ℕ) :=
  Fintype.piFinset fun _ => dyadicPrimes y₁

open Classical in
/-- The main-term density `ν(X₀; y₁, u₀)`. -/
noncomputable def nu (X₀ : ℝ) (y₁ u₀ : ℕ) : ℝ :=
  1 / (4 * u₀).factorial * ∑ p ∈ primeTuples y₁ u₀,
    if X₀ / y₁ ≤ (∏ i, p i : ℕ) ∧ ((∏ i, p i : ℕ) : ℝ) ≤ 2 * X₀ / y₁ then
      1 / ((∏ i, p i : ℕ) : ℝ) else 0

/-- The window-averaged density `ν̄(X₀, H; y₁, u₀)`. -/
noncomputable def nubar (X₀ H : ℝ) (y₁ u₀ : ℕ) : ℝ :=
  1 / ((4 * u₀).factorial * H) * ∑ p ∈ primeTuples y₁ u₀,
    max 0 (min (X₀ + H) (y₁ * (∏ i, p i : ℕ)) - max X₀ (y₁ * (∏ i, p i : ℕ) / 2)) /
      ((∏ i, p i : ℕ) : ℝ)

/-- `(2R+1)^{−1} ∑_{|t| ≤ R} w̃(z₀ + m_AP t)`. -/
noncomputable def avgW (y₁ u₀ z₀ mAP R : ℕ) : ℝ :=
  1 / (2 * R + 1 : ℝ) * ∑ t ∈ Finset.Icc (-(R : ℤ)) R, (wt y₁ u₀ (z₀ + mAP * t) : ℝ)

/-! ### Shared helpers for Lemma 3.5(2)–(3) (UNCHECKED: never compiled) -/

/-- Facts about an admissible pair `(y₁, u₀)` for large `N`: `y₁ ≥ exp Λ_{1/3}(N) ≥ 2^100`,
`u₀ ≥ 10`, `u₀ ≤ ln N`. -/
theorem Params.Admissible.facts {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y u : ℕ}
    (hA : P.Admissible y u) :
    Real.exp (Lambda13 (P.N : ℝ)) ≤ y ∧ (2 : ℝ) ^ 100 ≤ y ∧ (10 : ℝ) ≤ u ∧
      (u : ℝ) ≤ log (P.N : ℝ) := by
  unfold Params.Admissible at hA
  obtain ⟨hB, -, hu10, -, h4u, -⟩ := hA
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  have hl := hL.lam
  have hBr : (0 : ℝ) < (P.B : ℝ) ^ (0.99 : ℝ) := rpow_pos_of_pos hB0 _
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le hBr hB
  have hlogy : 0.99 * log (P.B : ℝ) ≤ log (y : ℝ) := by
    have := Real.log_le_log hBr hB
    rwa [Real.log_rpow hB0] at this
  have hexp : Real.exp (Lambda13 (P.N : ℝ)) ≤ y :=
    (Real.le_log_iff_exp_le hy0).1 (by linarith)
  have h2 : (2 : ℝ) ^ 100 ≤ Real.exp 100 := by
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, ← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  refine ⟨hexp, h2.trans ((Real.exp_le_exp.2 (by linarith)).trans hexp),
    le_trans (le_max_left _ _) hu10, ?_⟩
  have hlogN : Real.exp 1 ≤ log (P.N : ℝ) :=
    le_trans (by linarith [Real.exp_one_lt_d9]) hL.logN
  have hU := Ups_le_log hlogN
  linarith [hL.logN]

/-- `‖P_{y₁}(χ, it)‖ ≤ |P(y₁)|`. -/
theorem Pchi_norm_le (y : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ r) (t : ℝ) :
    ‖Pchi y χ t‖ ≤ ((dyadicPrimes y).card : ℝ) := by
  unfold Pchi
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hp0 : 0 < p := (Weight.mem_primes.1 hp).1.pos
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos hp0]
  have h1 : (-(Complex.I * (t : ℂ))).re = 0 := by simp
  rw [h1, Real.rpow_zero, mul_one, Nat.cast_one]
  exact χ.norm_le_one _

/-- Chebyshev: a lower bound on every term bounds the cardinality. -/
theorem cheb_count {ι : Type*} (S : Finset ι) (v : ι → ℝ) (c : ℝ) (h : ∀ i ∈ S, c ≤ v i) :
    (S.card : ℝ) * c ≤ ∑ i ∈ S, v i := by
  have := Finset.card_nsmul_le_sum S v c h
  simpa [nsmul_eq_mul] using this

theorem mem_Xheavy {N : ℝ} {y : ℕ} {x : Σ r : ℕ, DirichletCharacter ℂ r} :
    x ∈ Xheavy N y ↔ x.1 ∈ Finset.Icc 2 ⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ ∧ x.2 ∈ primChars x.1 ∧
      ∃ t ∈ Set.Icc (-TMel N) (TMel N),
        (log N) ^ (-(20 : ℝ)) * (dyadicPrimes y).card < ‖Pchi y x.2 t‖ := by
  unfold Xheavy
  rw [Finset.mem_sigma, Finset.mem_filter]

theorem TMel_nonneg (N : ℝ) : 0 ≤ TMel N := by
  unfold TMel L13; exact (Real.exp_pos _).le

theorem sSup_pow_nonneg (T : ℝ) (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t) :
    0 ≤ sSup (f '' Set.Icc (-T) T) :=
  Real.sSup_nonneg (by rintro _ ⟨t, -, rfl⟩; exact hf t)

/-! ### Moment bounds for `X_heavy` and `F_bad` from Lemma 3.2 (UNCHECKED) -/

/-- `17 Λ_{1/3}(N) ≤ ln y₁` for an admissible pair (`y₁ ≥ B^{0.99}`, `ln B ≥ 18Λ − 20`). -/
theorem Params.Admissible.log_ge {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y u : ℕ}
    (hA : P.Admissible y u) : 17 * Lambda13 (P.N : ℝ) ≤ log (y : ℝ) := by
  unfold Params.Admissible at hA
  obtain ⟨hB, -⟩ := hA
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  have hl := hL.lam
  have hBr : (0 : ℝ) < (P.B : ℝ) ^ (0.99 : ℝ) := rpow_pos_of_pos hB0 _
  have := Real.log_le_log hBr hB
  rw [Real.log_rpow hB0] at this
  linarith

/-- `5 u₀ ln y₁ ≤ ln N` for an admissible pair (as in `lemma_3_5_3_Lbound`). -/
theorem Params.Admissible.five_u_log_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y u : ℕ}
    (hA : P.Admissible y u) : 5 * (u : ℝ) * log (y : ℝ) ≤ log (P.N : ℝ) := by
  have hA' := hA
  unfold Params.Admissible at hA'
  obtain ⟨-, hyQ, hu10, -, h4u, -⟩ := hA'
  obtain ⟨hexp, h2y, -⟩ := Params.Admissible.facts hP hL hA
  have hU : (10 : ℝ) ^ 6 ≤ Ups (P.N : ℝ) := hL.U
  have hy1 : (1 : ℝ) < y := lt_of_lt_of_le (by norm_num) h2y
  have hylog : 0 < log (y : ℝ) := Real.log_pos hy1
  have hyQ' : (y : ℝ) ≤ P.Q0 := by exact_mod_cast hyQ
  obtain ⟨hr1, -, hr40, -, -, -, hup⟩ := Params.logQ0_bounds hP (by linarith) hL.pow
  have hlogy : log (y : ℝ) ≤ log (P.Q0 : ℝ) := Real.log_le_log (by linarith) hyQ'
  have e1 : (3 * Ups (P.N : ℝ) - 3) * log (y : ℝ) ≤ 2 * (P.r0 : ℝ) * log (y : ℝ) :=
    mul_le_mul_of_nonneg_right hr1 hylog.le
  have e2 : 2 * (P.r0 : ℝ) * log (y : ℝ) ≤ 2 * (P.r0 : ℝ) * log (P.Q0 : ℝ) :=
    mul_le_mul_of_nonneg_left hlogy (by positivity)
  have hu : (10 : ℝ) ≤ u := le_trans (le_max_left _ _) hu10
  have h5u : 5 * (u : ℝ) ≤ 3 * Ups (P.N : ℝ) - 3 := by linarith
  have e3 : 5 * (u : ℝ) * log (y : ℝ) ≤ (3 * Ups (P.N : ℝ) - 3) * log (y : ℝ) :=
    mul_le_mul_of_nonneg_right h5u hylog.le
  linarith

/-- `π(y) − π(y/2) ≥ y/(3 ln y)` gives `|P(y)| ≥ y/(3 ln y)` eventually. -/
theorem dyadic_card_ge (hPNT : PNTWithError) :
    ∃ y₀ : ℝ, ∀ y : ℕ, y₀ ≤ y → (y : ℝ) / (3 * log y) ≤ ((dyadicPrimes y).card : ℝ) := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (primeCounting_half_ge hPNT)
  refine ⟨max x₀ 4, fun y hy => ?_⟩
  have hx := hx₀ (y : ℝ) (le_trans (le_max_left _ _) hy)
  have hf1 : ⌊(y : ℝ)⌋₊ = y := Nat.floor_natCast y
  have hf2 : ⌊(y : ℝ) / 2⌋₊ = y / 2 := by
    rw [show ((y : ℝ) / 2) = (y : ℝ) / ((2 : ℕ) : ℝ) by norm_num, Nat.floor_div_nat,
      Nat.floor_natCast]
  rw [hf1, hf2] at hx
  have hcard : (dyadicPrimes y).card = Nat.primeCounting y - Nat.primeCounting (y / 2) := by
    unfold dyadicPrimes dyadicInts
    exact card_Ioc_filter_prime (Nat.div_le_self _ _)
  have hmono : Nat.primeCounting (y / 2) ≤ Nat.primeCounting y :=
    Nat.monotone_primeCounting (Nat.div_le_self _ _)
  rw [hcard, Nat.cast_sub hmono]
  exact hx

/-- Number of `u`-tuples of dyadic primes with product `n`. -/
def tupCount (y u n : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin u => dyadicPrimes y).filter (fun v => ∏ i, v i = n)).card

theorem tupCount_le (y u n : ℕ) : tupCount y u n ≤ u.factorial := by
  unfold tupCount
  set S := (Fintype.piFinset fun _ : Fin u => dyadicPrimes y).filter (fun v => ∏ i, v i = n)
    with hS
  rcases S.eq_empty_or_nonempty with he | ⟨v0, hv0⟩
  · rw [he]; simp
  have hperm : ∀ v ∈ S, List.ofFn v ∈ n.primeFactorsList.permutations := by
    intro v hv
    rw [hS, Finset.mem_filter, Fintype.mem_piFinset] at hv
    rw [List.mem_permutations]
    apply Nat.primeFactorsList_unique
    · rw [List.prod_ofFn]; exact hv.2
    · intro p hp
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
      exact (Weight.mem_primes.1 (hv.1 i)).1
  have hinj : Set.InjOn (fun v : Fin u → ℕ => List.ofFn v) (S : Set (Fin u → ℕ)) :=
    fun v _ w _ h => List.ofFn_injective h
  have hlen : n.primeFactorsList.length = u := by
    have := (List.mem_permutations.1 (hperm v0 hv0)).length_eq
    rw [List.length_ofFn] at this
    exact this.symm
  calc S.card ≤ (n.primeFactorsList.permutations.toFinset).card :=
        Finset.card_le_card_of_injOn (fun v => List.ofFn v)
          (fun v hv => by simpa using hperm v hv) hinj
    _ ≤ n.primeFactorsList.permutations.length := List.toFinset_card_le _
    _ = u.factorial := by rw [List.length_permutations, hlen]

theorem prod_mem_Icc (y u : ℕ) (v : Fin u → ℕ) (hv : v ∈ Fintype.piFinset fun _ : Fin u =>
    dyadicPrimes y) : (∏ i, v i) ∈ Finset.Icc 1 (y ^ u) := by
  rw [Fintype.mem_piFinset] at hv
  rw [Finset.mem_Icc]
  refine ⟨Finset.prod_pos fun i _ => (Weight.mem_primes.1 (hv i)).1.pos, ?_⟩
  calc ∏ i, v i ≤ ∏ _i : Fin u, y :=
        Finset.prod_le_prod (fun i _ => Nat.zero_le _)
          (fun i _ => (Weight.mem_primes.1 (hv i)).2.2)
    _ = y ^ u := by simp

theorem tupCount_sum (y u : ℕ) :
    ∑ n ∈ Finset.Icc 1 (y ^ u), tupCount y u n = (dyadicPrimes y).card ^ u := by
  unfold tupCount
  rw [← Finset.card_eq_sum_card_fiberwise
    (f := fun v : Fin u → ℕ => ∏ i, v i) (t := Finset.Icc 1 (y ^ u))
    (fun v hv => prod_mem_Icc y u v hv)]
  rw [Fintype.card_piFinset]
  simp

theorem tup_sq_sum (y u : ℕ) :
    ∑ n ∈ Finset.Icc 1 (y ^ u), ‖(tupCount y u n : ℂ)‖ ^ 2 ≤
      (u.factorial : ℝ) * ((dyadicPrimes y).card : ℝ) ^ u := by
  have h1 : ∀ n, ‖(tupCount y u n : ℂ)‖ ^ 2 ≤ (u.factorial : ℝ) * (tupCount y u n : ℝ) := by
    intro n
    rw [Complex.norm_natCast, sq]
    have : (tupCount y u n : ℝ) ≤ u.factorial := by exact_mod_cast tupCount_le y u n
    have h0 : (0 : ℝ) ≤ tupCount y u n := Nat.cast_nonneg _
    nlinarith
  calc ∑ n ∈ Finset.Icc 1 (y ^ u), ‖(tupCount y u n : ℂ)‖ ^ 2
      ≤ ∑ n ∈ Finset.Icc 1 (y ^ u), (u.factorial : ℝ) * (tupCount y u n : ℝ) :=
        Finset.sum_le_sum fun n _ => h1 n
    _ = (u.factorial : ℝ) * ((∑ n ∈ Finset.Icc 1 (y ^ u), tupCount y u n : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
    _ = (u.factorial : ℝ) * ((dyadicPrimes y).card : ℝ) ^ u := by
        rw [tupCount_sum]; push_cast; ring

theorem natCast_prod_cpow {ι : Type*} (s : Finset ι) (f : ι → ℕ) (z : ℂ) :
    ((∏ i ∈ s, f i : ℕ) : ℂ) ^ z = ∏ i ∈ s, ((f i : ℕ) : ℂ) ^ z := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow, ih]

/-- `P_{y}(χ, it)^u = ∑_{n ≤ y^u} c(n) χ(n) n^{-it}` with `c(n) = tupCount y u n`. -/
theorem Pchi_pow (y u : ℕ) {r : ℕ} (χ : DirichletCharacter ℂ r) (t : ℝ) :
    Pchi y χ t ^ u = hybridSum (y ^ u) (fun n => (tupCount y u n : ℂ)) χ t := by
  classical
  have h1 : Pchi y χ t ^ u = ∑ v ∈ Fintype.piFinset (fun _ : Fin u => dyadicPrimes y),
      χ ((∏ i, v i : ℕ) : ZMod r) * ((∏ i, v i : ℕ) : ℂ) ^ (-(Complex.I * t)) := by
    have : Pchi y χ t ^ u = ∏ _i : Fin u, Pchi y χ t := by simp
    rw [this]
    unfold Pchi
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [natCast_prod_cpow, Nat.cast_prod, map_prod, ← Finset.prod_mul_distrib]
  rw [h1]
  unfold hybridSum
  rw [← Finset.sum_fiberwise_of_maps_to'
    (g := fun v : Fin u → ℕ => ∏ i, v i) (t := Finset.Icc 1 (y ^ u))
    (fun v hv => prod_mem_Icc y u v hv)
    (fun n : ℕ => χ (n : ZMod r) * (n : ℂ) ^ (-(Complex.I * t)))]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Finset.sum_const, nsmul_eq_mul, tupCount]
  ring

/-- `Q² (T+1) ≤ y^e` when `Q ≤ y^a`, `T = e^Λ`, `ln y ≥ 17Λ`, `17 b ≥ 2`, `2a + b ≤ e`. -/
theorem QT_le {y Q T Λ : ℝ} (hy : 1 ≤ y) (hQ0 : 0 ≤ Q) {a b e : ℝ} (hQ : Q ≤ y ^ a)
    (hb : 0 ≤ b) (hΛ : 2 ≤ Λ) (hT : T = exp Λ) (hlog : 17 * Λ ≤ log y) (hb17 : 2 ≤ 17 * b)
    (habc : 2 * a + b ≤ e) : Q ^ 2 * (T + 1) ≤ y ^ e := by
  have hy0 : 0 < y := by linarith
  have hT1 : T + 1 ≤ y ^ b := by
    rw [Real.rpow_def_of_pos hy0]
    have h1 : 2 * Λ ≤ log y * b := by
      nlinarith [mul_le_mul_of_nonneg_right hlog hb, mul_le_mul_of_nonneg_left hb17 (by linarith : 0 ≤ Λ)]
    have h2 : exp (2 * Λ) ≤ exp (log y * b) := exp_le_exp.2 h1
    have h3 : exp (2 * Λ) = exp Λ * exp Λ := by rw [← exp_add]; ring_nf
    have h4 : Λ + 1 ≤ exp Λ := add_one_le_exp Λ
    rw [hT]
    nlinarith
  have hQ2 : Q ^ 2 ≤ y ^ (2 * a) := by
    have : (y ^ a) ^ 2 = y ^ (2 * a) := by
      rw [← Real.rpow_natCast (y ^ a) 2, ← Real.rpow_mul hy0.le]
      congr 1; push_cast; ring
    rw [← this]
    exact pow_le_pow_left₀ hQ0 hQ 2
  have hTpos : 0 ≤ T + 1 := by rw [hT]; have := exp_pos Λ; linarith
  calc Q ^ 2 * (T + 1) ≤ y ^ (2 * a) * y ^ b :=
        mul_le_mul hQ2 hT1 hTpos (Real.rpow_nonneg hy0.le _)
    _ = y ^ (2 * a + b) := (Real.rpow_add hy0 _ _).symm
    _ ≤ y ^ e := Real.rpow_le_rpow_of_exponent_le hy habc

/-- General second-moment bound from Lemma 3.2 (`paper.txt:1479–1507`). -/
theorem moment_general (hLS : LargeSieve) (y u Q : ℕ) (T : ℝ) (hQ : 1 ≤ Q) (hX : 2 ≤ y ^ u)
    (hT : 3 ≤ T) :
    ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r,
        sSup ((fun t => ‖Pchi y χ t‖ ^ (2 * u)) '' Set.Icc (-T) T) ≤
      120 * log (exp 1 * ((y ^ u : ℕ) : ℝ)) * (((y ^ u : ℕ) : ℝ) + (Q : ℝ) ^ 2 * (T + 1)) *
        ((u.factorial : ℝ) * ((dyadicPrimes y).card : ℝ) ^ u) := by
  have h := lemma_3_2 hLS Q (y ^ u) T (fun n => (tupCount y u n : ℂ)) hQ hX hT
  have hfun : ∀ (r : ℕ) (χ : DirichletCharacter ℂ r),
      (fun t => ‖hybridSum (y ^ u) (fun n => (tupCount y u n : ℂ)) χ t‖ ^ 2) =
        fun t => ‖Pchi y χ t‖ ^ (2 * u) := by
    intro r χ; funext t
    rw [← Pchi_pow, norm_pow, ← pow_mul, mul_comm u 2]
  have hX1 : (1 : ℝ) ≤ ((y ^ u : ℕ) : ℝ) := by
    exact_mod_cast (le_trans (by norm_num : 1 ≤ 2) hX)
  have hlog0 : 0 ≤ log (exp 1 * ((y ^ u : ℕ) : ℝ)) :=
    Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ), hX1])
  have hB0 : 0 ≤ ((y ^ u : ℕ) : ℝ) + (Q : ℝ) ^ 2 * (T + 1) := by
    have : (0 : ℝ) ≤ (Q : ℝ) ^ 2 * (T + 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  calc ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r,
        sSup ((fun t => ‖Pchi y χ t‖ ^ (2 * u)) '' Set.Icc (-T) T)
      = ∑ r ∈ Finset.Icc 1 Q, ∑ χ ∈ primChars r,
        sSup ((fun t => ‖hybridSum (y ^ u) (fun n => (tupCount y u n : ℂ)) χ t‖ ^ 2) ''
          Set.Icc (-T) T) :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun χ _ => by rw [hfun r χ]
    _ ≤ _ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left (tup_sq_sum y u)
        (mul_nonneg (mul_nonneg (by norm_num) hlog0) hB0)

/-- Setup shared by the two moment leaves: `y₁ ≥ 2`, `T ≥ 3`, `ln y₁ ≥ 1`, and `y/(3 ln y) ≤ |P|`
eventually. -/
theorem moment_setup {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y u : ℕ}
    (hA : P.Admissible y u) :
    (2 : ℝ) ≤ Lambda13 (P.N : ℝ) ∧ 3 ≤ TMel (P.N : ℝ) ∧ TMel (P.N : ℝ) = exp (Lambda13 (P.N : ℝ)) ∧
      (2 : ℝ) ^ 100 ≤ y := by
  obtain ⟨-, h2y, -⟩ := Params.Admissible.facts hP hL hA
  have hl := hL.lam
  have hT : TMel (P.N : ℝ) = exp (Lambda13 (P.N : ℝ)) := by
    unfold TMel L13; rw [one_mul]
  refine ⟨by linarith, ?_, hT, h2y⟩
  rw [hT]
  have := add_one_le_exp (Lambda13 (P.N : ℝ))
  linarith

theorem xheavy_moment (hLS : LargeSieve) (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ →
      ∑ r ∈ Finset.Icc 1 ⌊(y₁ : ℝ) ^ ((3 : ℝ) / 5)⌋₊, ∑ χ ∈ primChars r,
          sSup ((fun t => ‖Pchi y₁ χ t‖ ^ 4) '' Set.Icc (-TMel P.N) (TMel P.N)) ≤
        20000 * (log y₁) ^ 3 * ((dyadicPrimes y₁).card : ℝ) ^ 4 := by
  obtain ⟨y₀, hy₀⟩ := dyadic_card_ge hPNT
  refine (EvParams.of_eventually
    (Φ := fun P => LargeN P.N ∧ log (max y₀ 1) ≤ Lambda13 (P.N : ℝ)) (by
      filter_upwards [eventually_LargeN, eventually_Lambda13_ge (log (max y₀ 1))]
        with N hL hΛ P hPN _
      subst hPN; exact ⟨hL, hΛ⟩)).mono ?_
  rintro P hP ⟨hL, hΛ⟩ y u hA
  obtain ⟨hexp, -, -⟩ := Params.Admissible.facts hP hL hA
  obtain ⟨hΛ2, hT3, hT, h2y⟩ := moment_setup hP hL hA
  have h17 := Params.Admissible.log_ge hP hL hA
  have hy1 : (1 : ℝ) ≤ y := le_trans (by norm_num) h2y
  have hy0 : (0 : ℝ) < y := by linarith
  have hL1 : 1 ≤ log (y : ℝ) := by linarith
  have hy₀y : y₀ ≤ (y : ℝ) := by
    have hm : (0 : ℝ) < max y₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc y₀ ≤ max y₀ 1 := le_max_left _ _
      _ = exp (log (max y₀ 1)) := (exp_log hm).symm
      _ ≤ exp (Lambda13 (P.N : ℝ)) := exp_le_exp.2 hΛ
      _ ≤ y := hexp
  have hPc := hy₀ y hy₀y
  set Pc : ℝ := ((dyadicPrimes y).card : ℝ) with hPcdef
  have hLpos : 0 < log (y : ℝ) := by linarith
  have hy2 : (2 : ℕ) ≤ y := by
    have : (2 : ℝ) ≤ y := by linarith [h2y, (by norm_num : (2 : ℝ) ≤ 2 ^ 100)]
    exact_mod_cast this
  have hX : 2 ≤ y ^ 2 := le_trans hy2 (Nat.le_self_pow (by norm_num) y)
  have hQ1 : 1 ≤ ⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ :=
    Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hy1 (by norm_num))
  have hmom := moment_general hLS y 2 ⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ (TMel P.N) hQ1 hX hT3
  have e22 : 2 * 2 = 4 := rfl
  rw [e22] at hmom
  refine hmom.trans ?_
  -- numerical bound
  have hQle : ((⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ : ℕ) : ℝ) ≤ (y : ℝ) ^ ((3 : ℝ) / 5) :=
    Nat.floor_le (Real.rpow_nonneg hy0.le _)
  have hQT : ((⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ : ℕ) : ℝ) ^ 2 * (TMel P.N + 1) ≤ (y : ℝ) ^ 2 := by
    have := QT_le (Q := ((⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ : ℕ) : ℝ)) (T := TMel P.N)
      (Λ := Lambda13 (P.N : ℝ)) hy1 (Nat.cast_nonneg _) hQle (by norm_num : (0 : ℝ) ≤ 4 / 5)
      hΛ2 hT h17 (by norm_num) (e := 2) (by norm_num)
    rw [Real.rpow_two] at this
    exact this
  have hcast : ((y ^ 2 : ℕ) : ℝ) = (y : ℝ) ^ 2 := by push_cast; ring
  rw [hcast]
  have hA3 : log (exp 1 * (y : ℝ) ^ 2) ≤ 3 * (log (y : ℝ)) := by
    rw [Real.log_mul (exp_pos 1).ne' (pow_pos hy0 _).ne', Real.log_exp, Real.log_pow]
    push_cast; linarith
  have hB : (y : ℝ) ^ 2 + ((⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ : ℕ) : ℝ) ^ 2 * (TMel P.N + 1) ≤
      2 * (y : ℝ) ^ 2 := by linarith
  have hB0 : 0 ≤ (y : ℝ) ^ 2 + ((⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ : ℕ) : ℝ) ^ 2 * (TMel P.N + 1) := by
    have : (0 : ℝ) ≤ ((⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ : ℕ) : ℝ) ^ 2 * (TMel P.N + 1) :=
      mul_nonneg (by positivity) (by linarith)
    positivity
  have hlog0 : 0 ≤ log (exp 1 * (y : ℝ) ^ 2) :=
    Real.log_nonneg (by nlinarith [Real.add_one_le_exp (1 : ℝ)])
  have hyPc : (y : ℝ) ≤ 3 * (log (y : ℝ)) * Pc := by
    rw [div_le_iff₀ (by linarith : 0 < 3 * (log (y : ℝ)))] at hPc; linarith
  have hy2' : (y : ℝ) ^ 2 ≤ 9 * (log (y : ℝ)) ^ 2 * Pc ^ 2 := by
    have := pow_le_pow_left₀ hy0.le hyPc 2
    nlinarith
  have hPc0 : 0 ≤ Pc := by rw [hPcdef]; positivity
  have h1 : 120 * log (exp 1 * (y : ℝ) ^ 2) *
      ((y : ℝ) ^ 2 + ((⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ : ℕ) : ℝ) ^ 2 * (TMel P.N + 1)) ≤
      120 * (3 * (log (y : ℝ))) * (2 * (y : ℝ) ^ 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hA3 (by norm_num)) hB hB0 (by linarith)
  have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num [Nat.factorial]
  rw [hfac]
  calc 120 * log (exp 1 * (y : ℝ) ^ 2) *
        ((y : ℝ) ^ 2 + ((⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ : ℕ) : ℝ) ^ 2 * (TMel P.N + 1)) *
        (2 * Pc ^ 2)
      ≤ 120 * (3 * (log (y : ℝ))) * (2 * (y : ℝ) ^ 2) * (2 * Pc ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1440 * (log (y : ℝ)) * (y : ℝ) ^ 2 * Pc ^ 2 := by ring
    _ ≤ 1440 * (log (y : ℝ)) * (9 * (log (y : ℝ)) ^ 2 * Pc ^ 2) * Pc ^ 2 := by
        have : 0 ≤ 1440 * (log (y : ℝ)) * Pc ^ 2 := by positivity
        nlinarith
    _ ≤ 20000 * (log (y : ℝ)) ^ 3 * Pc ^ 4 := by
        have : 0 ≤ (log (y : ℝ)) ^ 3 * Pc ^ 4 := by positivity
        nlinarith

theorem fbad_moment (hLS : LargeSieve) (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ →
      ∑ r ∈ Finset.Icc 1 (QAP y₁ u₀), ∑ χ ∈ primChars r,
          sSup ((fun t => ‖Pchi y₁ χ t‖ ^ (2 * u₀)) '' Set.Icc (-TMel P.N) (TMel P.N)) ≤
        240 * log P.N * (3 * u₀ * log y₁) ^ u₀ * ((dyadicPrimes y₁).card : ℝ) ^ (2 * u₀) := by
  obtain ⟨y₀, hy₀⟩ := dyadic_card_ge hPNT
  refine (EvParams.of_eventually
    (Φ := fun P => LargeN P.N ∧ log (max y₀ 1) ≤ Lambda13 (P.N : ℝ)) (by
      filter_upwards [eventually_LargeN, eventually_Lambda13_ge (log (max y₀ 1))]
        with N hL hΛ P hPN _
      subst hPN; exact ⟨hL, hΛ⟩)).mono ?_
  rintro P hP ⟨hL, hΛ⟩ y u hA
  obtain ⟨hexp, -, hu10, -⟩ := Params.Admissible.facts hP hL hA
  obtain ⟨hΛ2, hT3, hT, h2y⟩ := moment_setup hP hL hA
  have h17 := Params.Admissible.log_ge hP hL hA
  have h5u := Params.Admissible.five_u_log_le hP hL hA
  have hy1 : (1 : ℝ) ≤ y := le_trans (by norm_num) h2y
  have hy0 : (0 : ℝ) < y := by linarith
  have hL1 : 1 ≤ log (y : ℝ) := by linarith
  have hy₀y : y₀ ≤ (y : ℝ) := by
    have hm : (0 : ℝ) < max y₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc y₀ ≤ max y₀ 1 := le_max_left _ _
      _ = exp (log (max y₀ 1)) := (exp_log hm).symm
      _ ≤ exp (Lambda13 (P.N : ℝ)) := exp_le_exp.2 hΛ
      _ ≤ y := hexp
  have hPc := hy₀ y hy₀y
  set Pc : ℝ := ((dyadicPrimes y).card : ℝ) with hPcdef
  have hLpos : 0 < log (y : ℝ) := by linarith
  have hu10' : (10 : ℝ) ≤ u := hu10
  have hu1 : 10 ≤ u := by exact_mod_cast hu10'
  have hx1 : x1 y u = y ^ u := rfl
  have hy2 : (2 : ℕ) ≤ y := by
    have : (2 : ℝ) ≤ y := by linarith [h2y, (by norm_num : (2 : ℝ) ≤ 2 ^ 100)]
    exact_mod_cast this
  have hX : 2 ≤ y ^ u := le_trans hy2 (Nat.le_self_pow (by omega) y)
  -- `Q_AP ≤ y^{u/2 − 1/16}` and `Q_AP ≥ 1`
  have hQeq : (QAP y u : ℝ) ≤ (y : ℝ) ^ ((u : ℝ) / 2 - 1 / 16) := by
    unfold QAP
    refine (Nat.floor_le (by positivity)).trans (le_of_eq ?_)
    rw [hx1]
    have : (((y ^ u : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) = (y : ℝ) ^ ((u : ℝ) / 2) := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; congr 1; ring
    rw [this, ← Real.rpow_add hy0]
    congr 1; ring
  have hQ1 : 1 ≤ QAP y u := by
    unfold QAP
    refine Nat.le_floor ?_
    rw [Nat.cast_one, hx1]
    have : (((y ^ u : ℕ) : ℝ)) ^ ((1 : ℝ) / 2) = (y : ℝ) ^ ((u : ℝ) / 2) := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_mul hy0.le]; congr 1; ring
    rw [this, ← Real.rpow_add hy0]
    exact Real.one_le_rpow hy1 (by linarith)
  have hmom := moment_general hLS y u (QAP y u) (TMel P.N) hQ1 hX hT3
  refine hmom.trans ?_
  have hQT : (QAP y u : ℝ) ^ 2 * (TMel P.N + 1) ≤ (y : ℝ) ^ u := by
    have := QT_le (Q := (QAP y u : ℝ)) (T := TMel P.N) (Λ := Lambda13 (P.N : ℝ)) hy1
      (Nat.cast_nonneg _) hQeq (by norm_num : (0 : ℝ) ≤ 1 / 8) hΛ2 hT h17 (by norm_num)
      (e := (u : ℝ)) (by linarith)
    rwa [Real.rpow_natCast] at this
  have hcast : ((y ^ u : ℕ) : ℝ) = (y : ℝ) ^ u := by push_cast; ring
  rw [hcast]
  have hyu0 : (0 : ℝ) ≤ (y : ℝ) ^ u := by positivity
  have hlogN : 1 + (u : ℝ) * (log (y : ℝ)) ≤ log (P.N : ℝ) := by linarith [hL.logN]
  have hA3 : log (exp 1 * (y : ℝ) ^ u) ≤ log (P.N : ℝ) := by
    rw [Real.log_mul (exp_pos 1).ne' (pow_pos hy0 _).ne', Real.log_exp, Real.log_pow]
    linarith
  have hB : (y : ℝ) ^ u + (QAP y u : ℝ) ^ 2 * (TMel P.N + 1) ≤ 2 * (y : ℝ) ^ u := by linarith
  have hB0 : 0 ≤ (y : ℝ) ^ u + (QAP y u : ℝ) ^ 2 * (TMel P.N + 1) := by
    have : (0 : ℝ) ≤ (QAP y u : ℝ) ^ 2 * (TMel P.N + 1) :=
      mul_nonneg (by positivity) (by linarith)
    linarith
  have hlog0 : 0 ≤ log (exp 1 * (y : ℝ) ^ u) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ (y : ℝ) ^ u := one_le_pow₀ hy1
    nlinarith [Real.add_one_le_exp (1 : ℝ)]
  have hyPc : (y : ℝ) ≤ 3 * (log (y : ℝ)) * Pc := by
    rw [div_le_iff₀ (by linarith : 0 < 3 * (log (y : ℝ)))] at hPc; linarith
  have hyu : (y : ℝ) ^ u ≤ (3 * (log (y : ℝ))) ^ u * Pc ^ u := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hy0.le hyPc u
  have hfact : (u.factorial : ℝ) ≤ (u : ℝ) ^ u := by exact_mod_cast Nat.factorial_le_pow u
  have hPc0 : 0 ≤ Pc := by rw [hPcdef]; positivity
  have hLN : 0 ≤ log (P.N : ℝ) := by linarith [hL.logN]
  have hfac0 : (0 : ℝ) ≤ (u.factorial : ℝ) * Pc ^ u := by positivity
  have hfp : (u.factorial : ℝ) * Pc ^ u ≤ (u : ℝ) ^ u * Pc ^ u :=
    mul_le_mul_of_nonneg_right hfact (pow_nonneg hPc0 u)
  have e1 : (3 * (u : ℝ) * (log (y : ℝ))) ^ u = (3 * (log (y : ℝ))) ^ u * (u : ℝ) ^ u := by
    rw [← mul_pow]; ring_nf
  have e2 : Pc ^ (2 * u) = Pc ^ u * Pc ^ u := by rw [two_mul, pow_add]
  calc 120 * log (exp 1 * (y : ℝ) ^ u) *
        ((y : ℝ) ^ u + (QAP y u : ℝ) ^ 2 * (TMel P.N + 1)) * ((u.factorial : ℝ) * Pc ^ u)
      ≤ 120 * log (P.N : ℝ) * (2 * (y : ℝ) ^ u) * ((u.factorial : ℝ) * Pc ^ u) := by
        refine mul_le_mul_of_nonneg_right ?_ hfac0
        exact mul_le_mul (mul_le_mul_of_nonneg_left hA3 (by norm_num)) hB hB0
          (by linarith)
    _ = 240 * log (P.N : ℝ) * ((y : ℝ) ^ u * ((u.factorial : ℝ) * Pc ^ u)) := by ring
    _ ≤ 240 * log (P.N : ℝ) * (((3 * (log (y : ℝ))) ^ u * Pc ^ u) * ((u : ℝ) ^ u * Pc ^ u)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact mul_le_mul hyu hfp hfac0
          (mul_nonneg (pow_nonneg (by linarith) u) (pow_nonneg hPc0 u))
    _ = 240 * log (P.N : ℝ) * (3 * (u : ℝ) * (log (y : ℝ))) ^ u * Pc ^ (2 * u) := by
        rw [e1, e2]; ring

/-- **L3.5(2)**, first half (`paper.txt` proof of (2)): `|X_heavy| ≤ (ln N)^83`, via Lemma 3.2
(`LargeSieve`) with `Q = ⌊y₁^{3/5}⌋`, `X = y₁²`, `T = T_Mel`, the fourth-moment bound
`≤ 6000 (ln y₁)³ |P(y₁)|⁴ ≤ (ln N)³ |P(y₁)|⁴` (leaf `xheavy_moment`), and Chebyshev (proved
here; UNCHECKED, never compiled). -/
theorem lemma_3_5_2_xheavy (hLS : LargeSieve) (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ((Xheavy P.N y₁).card : ℝ) ≤ (log P.N) ^ 83 := by
  refine ((xheavy_moment hLS hPNT).and (EvParams.of_eventually
    (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))).mono ?_
  rintro P hP ⟨hM, hL⟩ y u hA
  have hlog : 0 < log (P.N : ℝ) := by linarith [hL.logN]
  have hlog3 : 0 ≤ (log (P.N : ℝ)) ^ 83 := by positivity
  rcases (Xheavy P.N y).eq_empty_or_nonempty with he | hne
  · rw [he]; simpa using hlog3
  obtain ⟨x₀, hx₀⟩ := hne
  have hA' := hA
  unfold Params.Admissible at hA'
  obtain ⟨-, hyQ, -⟩ := hA'
  obtain ⟨-, h2y, -⟩ := Params.Admissible.facts hP hL hA
  have hy1 : (1 : ℝ) ≤ y := le_trans (by norm_num) h2y
  have hy : (0 : ℝ) < y := by linarith
  set Pc : ℝ := ((dyadicPrimes y).card : ℝ) with hPc
  set c : ℝ := (log (P.N : ℝ)) ^ (-(20 : ℝ)) * Pc with hc
  have hc0 : 0 ≤ c := mul_nonneg (Real.rpow_nonneg hlog.le _) (Nat.cast_nonneg _)
  -- `Pc > 0`
  have hPpos : 0 < Pc := by
    obtain ⟨-, -, t, -, ht⟩ := mem_Xheavy.1 hx₀
    have h1 := Pchi_norm_le y x₀.2 t
    have h2 : c < Pc := lt_of_lt_of_le ht h1
    by_contra hneg
    have : Pc = 0 := le_antisymm (not_lt.1 hneg) (Nat.cast_nonneg _)
    linarith
  -- Chebyshev
  set v : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun x =>
    sSup ((fun t => ‖Pchi y x.2 t‖ ^ 4) '' Set.Icc (-TMel P.N) (TMel P.N)) with hv
  have hv0 : ∀ x, 0 ≤ v x := fun x =>
    sSup_pow_nonneg _ _ (fun t => pow_nonneg (norm_nonneg _) _)
  have hterm : ∀ x ∈ Xheavy P.N y, c ^ 4 ≤ v x := by
    intro x hx
    obtain ⟨-, -, t, ht, hlt⟩ := mem_Xheavy.1 hx
    have h4 : c ^ 4 ≤ ‖Pchi y x.2 t‖ ^ 4 :=
      (pow_lt_pow_left₀ hlt hc0 (by norm_num : (4 : ℕ) ≠ 0)).le
    refine h4.trans (le_csSup ?_ ⟨t, ht, rfl⟩)
    refine ⟨Pc ^ 4, ?_⟩
    rintro _ ⟨s, -, rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (Pchi_norm_le y x.2 s) 4
  have hcheb := cheb_count (Xheavy P.N y) v (c ^ 4) hterm
  have hsum : ∑ x ∈ Xheavy P.N y, v x ≤
      ∑ r ∈ Finset.Icc 1 ⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊, ∑ χ ∈ primChars r,
        sSup ((fun t => ‖Pchi y χ t‖ ^ 4) '' Set.Icc (-TMel P.N) (TMel P.N)) := by
    unfold Xheavy
    rw [Finset.sum_sigma]
    refine le_trans (Finset.sum_le_sum fun r _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun χ _ _ => hv0 ⟨r, χ⟩)) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by norm_num) le_rfl)
      (fun r _ _ => Finset.sum_nonneg fun χ _ => hv0 ⟨r, χ⟩)
  have hfin : ((Xheavy P.N y).card : ℝ) * c ^ 4 ≤ 20000 * (log y) ^ 3 * Pc ^ 4 :=
    hcheb.trans (hsum.trans (hM y u hA))
  -- `20000 (ln y)³ ≤ (ln N)³`, using `2 r₀ ln Q₀ ≤ ln N`, `r₀ ≥ 40`
  have hyQ' : (y : ℝ) ≤ P.Q0 := by exact_mod_cast hyQ
  obtain ⟨-, -, hr40, -, hQ0, -, hup⟩ := Params.logQ0_bounds hP (by linarith [hL.U]) hL.pow
  have hly : log (y : ℝ) ≤ log (P.Q0 : ℝ) := Real.log_le_log hy hyQ'
  have hly0 : 0 ≤ log (y : ℝ) := Real.log_nonneg hy1
  have h80 : log (y : ℝ) ≤ log (P.N : ℝ) / 80 := by
    have : 80 * log (P.Q0 : ℝ) ≤ 2 * (P.r0 : ℝ) * log (P.Q0 : ℝ) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hr40) hQ0]
    linarith
  have hL3 : 20000 * (log (y : ℝ)) ^ 3 ≤ (log (P.N : ℝ)) ^ 3 := by
    have := pow_le_pow_left₀ hly0 h80 3
    have h3 : 0 ≤ (log (P.N : ℝ)) ^ 3 := by positivity
    have e : (log (P.N : ℝ) / 80) ^ 3 = (log (P.N : ℝ)) ^ 3 / 512000 := by ring
    rw [e] at this
    linarith
  -- algebra
  set K : ℝ := (log (P.N : ℝ)) ^ 20 with hK
  have hKpos : 0 < K := by positivity
  have hKne : K ≠ 0 := hKpos.ne'
  have e20 : (log (P.N : ℝ)) ^ (-(20 : ℝ)) = K⁻¹ := by
    rw [Real.rpow_neg hlog.le, hK]
    congr 1
    exact_mod_cast Real.rpow_natCast (log (P.N : ℝ)) 20
  have h1 : ((Xheavy P.N y).card : ℝ) * Pc ^ 4 =
      (((Xheavy P.N y).card : ℝ) * c ^ 4) * K ^ 4 := by
    rw [hc, e20]; field_simp
  have h2 : ((Xheavy P.N y).card : ℝ) * Pc ^ 4 ≤ (20000 * (log y) ^ 3 * K ^ 4) * Pc ^ 4 := by
    rw [h1]
    calc (((Xheavy P.N y).card : ℝ) * c ^ 4) * K ^ 4 ≤ (20000 * (log y) ^ 3 * Pc ^ 4) * K ^ 4 :=
          mul_le_mul_of_nonneg_right hfin (by positivity)
      _ = (20000 * (log y) ^ 3 * K ^ 4) * Pc ^ 4 := by ring
  have h3 := le_of_mul_le_mul_right h2 (by positivity)
  calc ((Xheavy P.N y).card : ℝ) ≤ 20000 * (log y) ^ 3 * K ^ 4 := h3
    _ ≤ (log (P.N : ℝ)) ^ 3 * K ^ 4 :=
        mul_le_mul_of_nonneg_right hL3 (by positivity)
    _ = (log (P.N : ℝ)) ^ 83 := by rw [hK]; ring

theorem mem_Fbad {N : ℝ} {y u : ℕ} {r : ℕ} :
    r ∈ Fbad N y u ↔ r ∈ Finset.Ioc ⌊(y : ℝ) ^ ((3 : ℝ) / 5)⌋₊ (QAP y u) ∧
      ∃ χ ∈ primChars r, ∃ t ∈ Set.Icc (-TMel N) (TMel N),
        θls N * ((dyadicPrimes y).card : ℝ) ^ u < ‖Pchi y χ t‖ ^ u := by
  unfold Fbad
  rw [Finset.mem_filter]

/-- **L3.5(2)**, second half (`paper.txt` proof of (2)): `|F_bad| ≤ L_N(1/3, 1.46)`, via Lemma 3.2
with `Q = Q_AP`, `X = x₁`, second moment `≤ 240 (ln N)(3u₀ ln y₁)^{u₀} |P(y₁)|^{2u₀}`
(leaf `fbad_moment`), `θ_ls⁻² = L_N(1/3,1.20)` and Chebyshev (proved here; UNCHECKED). -/
theorem lemma_3_5_2_fbad (hLS : LargeSieve) (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ((Fbad P.N y₁ u₀).card : ℝ) ≤ L13 P.N 1.46 := by
  refine ((fbad_moment hLS hPNT).and (EvParams.of_eventually
    (Φ := fun P => LargeN P.N ∧ 240 * log (P.N : ℝ) ≤ L13 P.N 0.01) (by
      filter_upwards [eventually_LargeN, polylog_le_L13 240 1 (δ := 0.01) (by norm_num)]
        with N hL h2 P hPN _
      subst hPN
      refine ⟨hL, ?_⟩
      unfold L13
      calc 240 * log (P.N : ℝ) ≤ 240 * (log (P.N : ℝ) + 1) ^ 1 := by
            rw [pow_one]; linarith
        _ ≤ _ := h2))).mono ?_
  rintro P hP ⟨hM, hL, h240⟩ y u hA
  have hlog : 0 < log (P.N : ℝ) := by linarith [hL.logN]
  have hLpos : 0 ≤ L13 P.N 1.46 := (Real.exp_pos _).le
  rcases (Fbad P.N y u).eq_empty_or_nonempty with he | hne
  · rw [he]; simpa using hLpos
  obtain ⟨r₀, hr₀⟩ := hne
  have hA' := hA
  unfold Params.Admissible at hA'
  obtain ⟨-, -, -, -, -, h8⟩ := hA'
  obtain ⟨-, h2y, hu10, -⟩ := Params.Admissible.facts hP hL hA
  have hu1 : u ≠ 0 := by
    have h10 : 10 ≤ u := by exact_mod_cast hu10
    omega
  have hy1 : 0 ≤ log (y : ℝ) := Real.log_nonneg (le_trans (by norm_num) h2y)
  set Pc : ℝ := ((dyadicPrimes y).card : ℝ) with hPc
  set θ : ℝ := θls P.N with hθ
  have hθpos : 0 < θ := by rw [hθ]; unfold θls L13; exact Real.exp_pos _
  have hPpos : 0 < Pc := by
    obtain ⟨-, χ, -, t, -, ht⟩ := mem_Fbad.1 hr₀
    have h1 : ‖Pchi y χ t‖ ^ u ≤ Pc ^ u :=
      pow_le_pow_left₀ (norm_nonneg _) (Pchi_norm_le y χ t) u
    have h2 : 0 < Pc ^ u :=
      lt_of_le_of_lt (mul_nonneg hθpos.le (pow_nonneg (Nat.cast_nonneg _) _))
        (lt_of_lt_of_le ht h1)
    by_contra hneg
    have : Pc = 0 := le_antisymm (not_lt.1 hneg) (Nat.cast_nonneg _)
    rw [this, zero_pow hu1] at h2
    exact lt_irrefl _ h2
  set w : ℕ → ℝ := fun r => ∑ χ ∈ primChars r,
    sSup ((fun t => ‖Pchi y χ t‖ ^ (2 * u)) '' Set.Icc (-TMel P.N) (TMel P.N)) with hw
  have hw0 : ∀ r, 0 ≤ w r := fun r =>
    Finset.sum_nonneg fun χ _ => sSup_pow_nonneg _ _ (fun t => pow_nonneg (norm_nonneg _) _)
  have hterm : ∀ r ∈ Fbad P.N y u, (θ * Pc ^ u) ^ 2 ≤ w r := by
    intro r hr
    obtain ⟨-, χ, hχ, t, ht, hlt⟩ := mem_Fbad.1 hr
    have h4 : (θ * Pc ^ u) ^ 2 ≤ (‖Pchi y χ t‖ ^ u) ^ 2 :=
      (pow_lt_pow_left₀ hlt (mul_pos hθpos (pow_pos hPpos u)).le (by norm_num : (2 : ℕ) ≠ 0)).le
    rw [← pow_mul, mul_comm u 2] at h4
    have h5 : ‖Pchi y χ t‖ ^ (2 * u) ≤
        sSup ((fun t => ‖Pchi y χ t‖ ^ (2 * u)) '' Set.Icc (-TMel P.N) (TMel P.N)) := by
      refine le_csSup ?_ ⟨t, ht, rfl⟩
      refine ⟨Pc ^ (2 * u), ?_⟩
      rintro _ ⟨s, -, rfl⟩
      exact pow_le_pow_left₀ (norm_nonneg _) (Pchi_norm_le y χ s) _
    refine h4.trans (h5.trans ?_)
    exact Finset.single_le_sum (f := fun χ => sSup ((fun t => ‖Pchi y χ t‖ ^ (2 * u)) ''
      Set.Icc (-TMel P.N) (TMel P.N)))
      (fun χ _ => sSup_pow_nonneg _ _ (fun t => pow_nonneg (norm_nonneg _) _)) hχ
  have hcheb := cheb_count (Fbad P.N y u) w ((θ * Pc ^ u) ^ 2) hterm
  have hsub : Fbad P.N y u ⊆ Finset.Icc 1 (QAP y u) := by
    intro r hr
    have := (mem_Fbad.1 hr).1
    rw [Finset.mem_Ioc] at this
    rw [Finset.mem_Icc]; omega
  have hsum : ∑ r ∈ Fbad P.N y u, w r ≤ 240 * log P.N * (3 * u * log y) ^ u * Pc ^ (2 * u) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun r _ _ => hw0 r)).trans (hM y u hA)
  have hfin := hcheb.trans hsum
  -- `(3 u ln y)^u ≤ (8 u ln y)^u ≤ L_N(1/3, 0.25)`
  have hpow : (3 * (u : ℝ) * log y) ^ u ≤ L13 P.N 0.25 := by
    refine le_trans (pow_le_pow_left₀ (mul_nonneg (by positivity) hy1) ?_ u) h8
    have : 0 ≤ (u : ℝ) * log y := mul_nonneg (Nat.cast_nonneg _) hy1
    nlinarith
  have hM1 : 240 * log (P.N : ℝ) * (3 * (u : ℝ) * log y) ^ u ≤ L13 P.N 0.01 * L13 P.N 0.25 :=
    mul_le_mul h240 hpow (pow_nonneg (mul_nonneg (by positivity) hy1) _) (Real.exp_pos _).le
  -- cancel `Pc^{2u}`
  have e : (θ * Pc ^ u) ^ 2 = θ ^ 2 * Pc ^ (2 * u) := by
    rw [mul_pow, ← pow_mul, mul_comm u 2]
  rw [e] at hfin
  have hcancel : ((Fbad P.N y u).card : ℝ) * θ ^ 2 ≤
      240 * log (P.N : ℝ) * (3 * (u : ℝ) * log y) ^ u := by
    refine le_of_mul_le_mul_right (c := Pc ^ (2 * u)) ?_ (by positivity)
    calc ((Fbad P.N y u).card : ℝ) * θ ^ 2 * Pc ^ (2 * u)
        = ((Fbad P.N y u).card : ℝ) * (θ ^ 2 * Pc ^ (2 * u)) := by ring
      _ ≤ _ := hfin
  have hθ2 : θ ^ 2 * L13 P.N (6 / 5) = 1 := by
    rw [hθ]; unfold θls
    rw [sq, L13_mul, L13_mul]; unfold L13; norm_num
  have hL65 : 0 ≤ L13 P.N (6 / 5) := (Real.exp_pos _).le
  calc ((Fbad P.N y u).card : ℝ) = (((Fbad P.N y u).card : ℝ) * θ ^ 2) * L13 P.N (6 / 5) := by
        rw [mul_assoc, hθ2, mul_one]
    _ ≤ (L13 P.N 0.01 * L13 P.N 0.25) * L13 P.N (6 / 5) :=
        mul_le_mul_of_nonneg_right (hcancel.trans hM1) hL65
    _ = L13 P.N 1.46 := by rw [L13_mul, L13_mul]; norm_num


/-- **L3.5(2)** `|X_heavy| ≤ (ln N)^83`, `|F_bad| ≤ L_N(1/3, 1.46)`. -/
theorem lemma_3_5_2 (hLS : LargeSieve) (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ →
      ((Xheavy P.N y₁).card : ℝ) ≤ (log P.N) ^ 83 ∧
      ((Fbad P.N y₁ u₀).card : ℝ) ≤ L13 P.N 1.46 :=
  -- UNCHECKED: `.and`/`.mono` assembly never elaborated (binder order of the `fun`).
  ((lemma_3_5_2_xheavy hLS hPNT).and (lemma_3_5_2_fbad hLS hPNT)).mono fun P _ h y₁ u₀ hA =>
    ⟨h.1 y₁ u₀ hA, h.2 y₁ u₀ hA⟩

/-- **L3.5(3)** two-sided local-limit bound `ν ≍ u₀^{-1/2} Z_P^{4u₀-1}/(4u₀)!`
(`paper.txt` "Proof of (3): local limit bounds": tent-function Fourier lower bound, Berry–Esseen
type upper bound; inputs: `PNTWithError`). -/
theorem lemma_3_5_3_sandwich (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      1 / (10 * sqrt u₀) * ZP y₁ ^ (4 * u₀ - 1) / (4 * u₀).factorial ≤ nu X₀ y₁ u₀ ∧
      nu X₀ y₁ u₀ ≤ 3 / sqrt u₀ * ZP y₁ ^ (4 * u₀ - 1) / (4 * u₀).factorial := by
  sorry

/-- **L3.5(3)** `L_N(1/3,-0.97) ≤ ½ (5 u₀ ln y₁)^{-4u₀}`. Proof: `y₁ ≤ Q₀` and
`2 r₀ ln Q₀ ≤ ln N`, `2 r₀ ≥ 3Υ − 3` give `5 u₀ ln y₁ ≤ ln N` (using `4u₀ ≤ 0.96 Υ`), hence
`(5 u₀ ln y₁)^{4u₀} ≤ (ln N)^{4u₀} = exp(4u₀ ln ln N) ≤ exp(0.96 Υ ln ln N) = exp(0.96 Λ)`,
and `exp(0.01 Λ) ≥ 2`. (The admissibility hypothesis `(8u₀ ln y₁)^{u₀} ≤ L_N(1/3,0.25)` is not
needed.) -/
theorem lemma_3_5_3_Lbound : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ →
      L13 P.N (-0.97) ≤ (1 / 2) * (5 * u₀ * log y₁) ^ (-(4 * (u₀ : ℝ))) := by
  apply EvParams.of_eventually
  filter_upwards [eventually_LargeN] with N hL P hPN hP
  subst hPN
  intro y u hA
  -- UNCHECKED: `unfold` of the `Admissible` def and the `obtain` pattern (6 conjuncts)
  unfold Params.Admissible at hA
  obtain ⟨hB, hyQ, hu10, -, h4u, -⟩ := hA
  have hU : (10 : ℝ) ^ 6 ≤ Ups (P.N : ℝ) := hL.U
  have hlogN : (10 : ℝ) ^ 4 ≤ log (P.N : ℝ) := hL.logN
  have hlam : (10 : ℝ) ^ 4 ≤ Lambda13 (P.N : ℝ) := hL.lam
  have hll0 : 0 ≤ log (log (P.N : ℝ)) := by linarith [hL.loglog]
  have hlogN0 : 0 < log (P.N : ℝ) := by linarith
  have hB2 : (1 : ℝ) < P.B := by
    have h2 : (2 : ℝ) ^ 100 ≤ P.B := by exact_mod_cast Params.B_ge hP hL
    have h1 : (1 : ℝ) < 2 ^ 100 := one_lt_pow₀ (by norm_num) (by norm_num)
    linarith
  have hy1 : (1 : ℝ) < y :=
    lt_of_lt_of_le (Real.one_lt_rpow hB2 (by norm_num)) hB
  have hylog : 0 < log (y : ℝ) := Real.log_pos hy1
  have hyQ' : (y : ℝ) ≤ P.Q0 := by exact_mod_cast hyQ
  -- UNCHECKED: `logQ0_bounds` explicit-arg order / `(by linarith)` for `40 ≤ Ups`
  obtain ⟨hr1, -, hr40, -, -, -, hup⟩ := Params.logQ0_bounds hP (by linarith) hL.pow
  have hlogy : log (y : ℝ) ≤ log (P.Q0 : ℝ) := Real.log_le_log (by linarith) hyQ'
  have e1 : (3 * Ups (P.N : ℝ) - 3) * log (y : ℝ) ≤ 2 * (P.r0 : ℝ) * log (y : ℝ) :=
    mul_le_mul_of_nonneg_right hr1 hylog.le
  have e2 : 2 * (P.r0 : ℝ) * log (y : ℝ) ≤ 2 * (P.r0 : ℝ) * log (P.Q0 : ℝ) :=
    mul_le_mul_of_nonneg_left hlogy (by positivity)
  have hu : (10 : ℝ) ≤ u := le_trans (le_max_left _ _) hu10
  have h5u : 5 * (u : ℝ) ≤ 3 * Ups (P.N : ℝ) - 3 := by linarith
  have e3 : 5 * (u : ℝ) * log (y : ℝ) ≤ (3 * Ups (P.N : ℝ) - 3) * log (y : ℝ) :=
    mul_le_mul_of_nonneg_right h5u hylog.le
  have hx : 5 * (u : ℝ) * log (y : ℝ) ≤ log (P.N : ℝ) := by linarith
  have hx0 : 0 < 5 * (u : ℝ) * log (y : ℝ) := by positivity
  have hz : (5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)) ≤ (log (P.N : ℝ)) ^ (4 * (u : ℝ)) :=
    Real.rpow_le_rpow hx0.le hx (by positivity)
  have hzpos : 0 < (5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have hΛ : Ups (P.N : ℝ) * log (log (P.N : ℝ)) = Lambda13 (P.N : ℝ) :=
    Ups_mul_loglog (by linarith)
  have hexp : (log (P.N : ℝ)) ^ (4 * (u : ℝ)) ≤ exp (0.96 * Lambda13 (P.N : ℝ)) := by
    rw [Real.rpow_def_of_pos hlogN0]
    apply Real.exp_le_exp.2
    rw [← hΛ]
    have : 4 * (u : ℝ) ≤ 0.96 * Ups (P.N : ℝ) := h4u
    -- UNCHECKED: nlinarith closes `ℓ*(4u) ≤ Υ*ℓ*0.96`-shaped goal (else use mul_comm + linarith)
    nlinarith [mul_le_mul_of_nonneg_left this hll0]
  have hb : 2 ≤ exp (0.01 * Lambda13 (P.N : ℝ)) := by
    have := Real.add_one_le_exp (0.01 * Lambda13 (P.N : ℝ))
    linarith
  have ha0 : 0 < exp (0.96 * Lambda13 (P.N : ℝ)) := Real.exp_pos _
  have hab : exp (0.97 * Lambda13 (P.N : ℝ)) =
      exp (0.96 * Lambda13 (P.N : ℝ)) * exp (0.01 * Lambda13 (P.N : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2z : 2 * (5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)) ≤
      exp (0.97 * Lambda13 (P.N : ℝ)) := by
    rw [hab]
    have h1 := mul_le_mul_of_nonneg_right hb ha0.le
    linarith
  -- UNCHECKED: final `rw`/`calc` shape after `unfold L13` and `rpow_neg`
  have hinv := inv_anti₀ (by positivity) h2z
  unfold L13
  rw [Real.rpow_neg hx0.le]
  have : exp (-0.97 * Lambda13 (P.N : ℝ)) = (exp (0.97 * Lambda13 (P.N : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [this]
  calc (exp (0.97 * Lambda13 (P.N : ℝ)))⁻¹
      ≤ (2 * (5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)))⁻¹ := hinv
    _ = 1 / 2 * ((5 * (u : ℝ) * log (y : ℝ)) ^ (4 * (u : ℝ)))⁻¹ := by
        rw [mul_inv]; ring

/-- `Z_P(y) ≥ 1/(3 ln y)` eventually: each of the `π(y) − π(y/2) ≥ y/(3 ln y)` primes of
`P(y)` (PNT, `primeCounting_half_ge`) has `1/p ≥ 1/y`. (The paper's sharper `0.68/ln y` is not
needed: `lower_arith` works with the constant `1/3`, using `u₀ ≥ 10`.) -/
theorem ZP_lower (hPNT : PNTWithError) :
    ∃ y₀ : ℝ, ∀ y : ℕ, y₀ ≤ y → 1 / (3 * log y) ≤ ZP y := by
  obtain ⟨x₀, hx₀⟩ := dyadic_card_ge hPNT
  refine ⟨max x₀ 4, fun y hy => ?_⟩
  have hy4 : (4 : ℝ) ≤ y := le_trans (le_max_right _ _) hy
  have hx := hx₀ y (le_trans (le_max_left _ _) hy)
  have hy0 : (0 : ℝ) < y := by linarith
  have hlog : 0 < log (y : ℝ) := Real.log_pos (by linarith)
  have hsum : ((dyadicPrimes y).card : ℝ) * (1 / (y : ℝ)) ≤ ZP y := by
    have := Finset.card_nsmul_le_sum (dyadicPrimes y) (fun p : ℕ => (1 : ℝ) / p) (1 / (y : ℝ))
      (fun p hp => by
        obtain ⟨hpp, -, hpy⟩ := Weight.mem_primes.1 hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        exact one_div_le_one_div_of_le hp0 (by exact_mod_cast hpy))
    simpa [nsmul_eq_mul, ZP] using this
  calc 1 / (3 * log (y : ℝ)) = ((y : ℝ) / (3 * log y)) * (1 / (y : ℝ)) := by
        field_simp
    _ ≤ ((dyadicPrimes y).card : ℝ) * (1 / (y : ℝ)) :=
        mul_le_mul_of_nonneg_right hx (by positivity)
    _ ≤ ZP y := hsum

/-- **Leaf (Stirling, `paper.txt:1590`)**: `(4u)! ≤ 6 √u (4u/e)^{4u}`
(from `n! ≤ e √n (n/e)^n`, `n = 4u`, `2e < 6`). -/
theorem factorial_four_le (u : ℕ) (hu : 1 ≤ u) :
    ((4 * u).factorial : ℝ) ≤ 6 * sqrt (u : ℝ) * (4 * (u : ℝ) / exp 1) ^ (4 * u) := by
  -- `n! ≤ e √n (n/e)^n` from `stirlingSeq` antitone (UNCHECKED)
  obtain ⟨m, hm⟩ : ∃ m, 4 * u = m + 1 := ⟨4 * u - 1, by omega⟩
  have h : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one] at h
  unfold Stirling.stirlingSeq at h
  rw [← hm] at h
  have hu0 : (0 : ℝ) < ((4 * u : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 4 * u)
  have hcast : ((4 * u : ℕ) : ℝ) = 4 * (u : ℝ) := by push_cast; ring
  rw [hcast] at h hu0
  have hs2 : 0 < sqrt (2 : ℝ) := by positivity
  have hq : 0 < sqrt (2 * (4 * (u : ℝ))) * (4 * (u : ℝ) / exp 1) ^ (4 * u) := by positivity
  rw [div_le_div_iff₀ hq hs2] at h
  have hsq : sqrt (2 * (4 * (u : ℝ))) = sqrt 2 * (2 * sqrt (u : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num)]
    have : sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [this]
  rw [hsq] at h
  have hc : 0 ≤ (4 * (u : ℝ) / exp 1) ^ (4 * u) := by positivity
  have hsu : 0 ≤ sqrt (u : ℝ) := Real.sqrt_nonneg _
  have h2 : ((4 * u).factorial : ℝ) * sqrt 2 ≤ (exp 1 * (2 * sqrt (u : ℝ)) *
      (4 * (u : ℝ) / exp 1) ^ (4 * u)) * sqrt 2 := by nlinarith [h]
  have h3 := le_of_mul_le_mul_right h2 hs2
  refine h3.trans ?_
  have he := Real.exp_one_lt_d9
  have : 0 ≤ sqrt (u : ℝ) * (4 * (u : ℝ) / exp 1) ^ (4 * u) := mul_nonneg hsu hc
  nlinarith

/-- Pure arithmetic of the lower bound: `(1/10√u) Z^{4u-1}/(4u)! ≤ ν`, `Z ≥ 1/(3L)`,
`(4u)! ≤ 6√u (4u/e)^{4u}`, `u ≥ 10`, `L ≥ 1` give `½ (5uL)^{-4u} ≤ ν`. -/
theorem lower_arith (u : ℕ) (hu : 10 ≤ u) (L Z ν : ℝ) (hL : 1 ≤ L) (hZ : 1 / (3 * L) ≤ Z)
    (hν : 1 / (10 * sqrt (u : ℝ)) * Z ^ (4 * u - 1) / ((4 * u).factorial : ℝ) ≤ ν)
    (hf : ((4 * u).factorial : ℝ) ≤ 6 * sqrt (u : ℝ) * (4 * (u : ℝ) / exp 1) ^ (4 * u)) :
    (1 / 2) * (5 * (u : ℝ) * L) ^ (-(4 * (u : ℝ))) ≤ ν := by
  have hu0 : (10 : ℝ) ≤ u := by exact_mod_cast hu
  have hupos : (0 : ℝ) < u := by linarith
  have hspos : 0 < sqrt (u : ℝ) := Real.sqrt_pos.2 hupos
  have hss : sqrt (u : ℝ) * sqrt (u : ℝ) = u := Real.mul_self_sqrt hupos.le
  have hLpos : 0 < L := by linarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 4 * u := ⟨_, rfl⟩
  rw [← hn] at hν hf
  have hn1 : n - 1 + 1 = n := by omega
  have hZ0pos : 0 < 1 / (3 * L) := by positivity
  have hZpow : (1 / (3 * L)) ^ (n - 1) ≤ Z ^ (n - 1) :=
    pow_le_pow_left₀ hZ0pos.le hZ _
  have hF : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = (4 * (u : ℝ) / exp 1) ^ n := ⟨_, rfl⟩
  rw [← hC] at hf
  have hCpos : 0 < C := by rw [hC]; positivity
  set A : ℝ := 5 * (u : ℝ) * L with hA
  have hApos : 0 < A := by rw [hA]; positivity
  set Z0 : ℝ := 1 / (3 * L) with hZ0
  -- target in terms of `A ^ n`
  have hexp : -(4 * (u : ℝ)) = -((n : ℕ) : ℝ) := by rw [hn]; push_cast; ring
  rw [hexp, Real.rpow_neg hApos.le, Real.rpow_natCast]
  -- constants
  have hκ1 : (1.1326 : ℝ) ≤ 5 / 12 * exp 1 := by linarith [Real.exp_one_gt_d9]
  have hκ4 : (1.64 : ℝ) ≤ (5 / 12 * exp 1) ^ 4 := by
    calc (1.64 : ℝ) ≤ 1.1326 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hκ1 4
  have hgrow : ∀ m : ℕ, 10 ≤ m → 10 * (m : ℝ) ≤ (1.64 : ℝ) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      push_cast
      rw [pow_succ]
      have : (10 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
  have h2n : 10 * (u : ℝ) ≤ (5 / 12 * exp 1) ^ n := by
    have : (5 / 12 * exp 1) ^ n = ((5 / 12 * exp 1) ^ 4) ^ u := by rw [← pow_mul, hn]
    rw [this]
    exact (hgrow u hu).trans (pow_le_pow_left₀ (by norm_num) hκ4 u)
  have hZA : Z0 * A = 5 / 3 * u := by
    rw [hZ0, hA]
    first | (field_simp; ring) | field_simp
  have hκ : (4 * (u : ℝ) / exp 1) * (5 / 12 * exp 1) = 5 / 3 * u := by
    first | (field_simp; ring) | field_simp
  have hpow : (5 / 3 * (u : ℝ)) ^ n = C * (5 / 12 * exp 1) ^ n := by
    rw [← hκ, mul_pow, hC]
  have hZ0le : Z0 ≤ 1 / 3 := by
    rw [hZ0]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  -- the key inequality `60 u C ≤ Z0^(n-1) * (2 A^n)`
  have hZ0n : Z0 ^ n = Z0 ^ (n - 1) * Z0 := by
    rw [← pow_succ, hn1]
  have hkey : 60 * (u : ℝ) * C ≤ Z0 ^ (n - 1) * (2 * A ^ n) := by
    have h1 : Z0 * (60 * (u : ℝ) * C) ≤ Z0 * (Z0 ^ (n - 1) * (2 * A ^ n)) := by
      have e1 : Z0 * (Z0 ^ (n - 1) * (2 * A ^ n)) = 2 * (Z0 * A) ^ n := by
        rw [mul_pow, hZ0n]; ring
      rw [e1, hZA, hpow]
      calc Z0 * (60 * (u : ℝ) * C) ≤ 1 / 3 * (60 * (u : ℝ) * C) :=
            mul_le_mul_of_nonneg_right hZ0le (by positivity)
        _ = 2 * C * (10 * (u : ℝ)) := by ring
        _ ≤ 2 * C * (5 / 12 * exp 1) ^ n :=
            mul_le_mul_of_nonneg_left h2n (by positivity)
        _ = 2 * (C * (5 / 12 * exp 1) ^ n) := by ring
    exact le_of_mul_le_mul_left h1 hZ0pos
  -- assemble
  have hs2 : 1 / (10 * sqrt (u : ℝ)) * (Z0 ^ (n - 1) / (6 * sqrt (u : ℝ) * C)) =
      Z0 ^ (n - 1) / (60 * u * C) := by
    have e : (60 * (u : ℝ) * C) = (10 * sqrt (u : ℝ)) * (6 * sqrt (u : ℝ) * C) := by
      calc 60 * (u : ℝ) * C = 60 * (sqrt (u : ℝ) * sqrt (u : ℝ)) * C := by rw [hss]
        _ = _ := by ring
    rw [e, div_mul_div_comm, one_mul]
  have step1 : (1 / 2 : ℝ) * (A ^ n)⁻¹ ≤ Z0 ^ (n - 1) / (60 * u * C) := by
    have hApn : 0 < A ^ n := pow_pos hApos n
    rw [show (1 / 2 : ℝ) * (A ^ n)⁻¹ = 1 / (2 * A ^ n) by rw [one_div, one_div, mul_inv],
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have step2 : Z0 ^ (n - 1) / (6 * sqrt (u : ℝ) * C) ≤ Z ^ (n - 1) / (n.factorial : ℝ) :=
    calc Z0 ^ (n - 1) / (6 * sqrt (u : ℝ) * C)
        ≤ Z0 ^ (n - 1) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg hZ0pos.le _) hF hf
      _ ≤ Z ^ (n - 1) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right hZpow hF.le
  calc (1 / 2 : ℝ) * (A ^ n)⁻¹ ≤ Z0 ^ (n - 1) / (60 * u * C) := step1
    _ = 1 / (10 * sqrt (u : ℝ)) * (Z0 ^ (n - 1) / (6 * sqrt (u : ℝ) * C)) := hs2.symm
    _ ≤ 1 / (10 * sqrt (u : ℝ)) * (Z ^ (n - 1) / (n.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left step2 (by positivity)
    _ = 1 / (10 * sqrt (u : ℝ)) * Z ^ (n - 1) / (n.factorial : ℝ) := by ring
    _ ≤ ν := hν

/-- **L3.5(3)** `ν ≥ ½ (5 u₀ ln y₁)^{-4u₀}` (`paper.txt` local-limit lower bound combined with
`Z_P ≥ 1/(3 ln y₁)` and `(4u₀)! ≤ 6√u₀ (4u₀/e)^{4u₀}`; the arithmetic is `lower_arith`;
UNCHECKED). -/
theorem lemma_3_5_3_lower (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      (1 / 2) * (5 * u₀ * log y₁) ^ (-(4 * (u₀ : ℝ))) ≤ nu X₀ y₁ u₀ := by
  obtain ⟨y₀, hy₀⟩ := ZP_lower hPNT
  refine ((lemma_3_5_3_sandwich hPNT).and (EvParams.of_eventually
    (Φ := fun P => LargeN P.N ∧ log (max y₀ 1) ≤ Lambda13 (P.N : ℝ)) (by
      filter_upwards [eventually_LargeN, eventually_Lambda13_ge (log (max y₀ 1))]
        with N hL hΛ P hPN _
      subst hPN; exact ⟨hL, hΛ⟩))).mono ?_
  rintro P hP ⟨hS, hL, hΛ⟩ y u hA X hX hs
  obtain ⟨hexp, h2y, hu10, -⟩ := Params.Admissible.facts hP hL hA
  have hy0 : (0 : ℝ) < y := lt_of_lt_of_le (by positivity) h2y
  have hΛy : Lambda13 (P.N : ℝ) ≤ log (y : ℝ) := (Real.le_log_iff_exp_le hy0).2 hexp
  have hLy : 1 ≤ log (y : ℝ) := by linarith [hL.lam]
  have hy₀y : y₀ ≤ (y : ℝ) := by
    have hm : (0 : ℝ) < max y₀ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    calc y₀ ≤ max y₀ 1 := le_max_left _ _
      _ = exp (log (max y₀ 1)) := (exp_log hm).symm
      _ ≤ exp (Lambda13 (P.N : ℝ)) := exp_le_exp.2 hΛ
      _ ≤ y := hexp
  have hZ := hy₀ y hy₀y
  have hu10' : 10 ≤ u := by exact_mod_cast hu10
  have hfac := factorial_four_le u (by omega)
  have hν := (hS y u hA X hX hs).1
  exact lower_arith u hu10' (log (y : ℝ)) _ _ hLy hZ hν hfac


/-- **L3.5(3)** bounds for the universal density `ν`. -/
theorem lemma_3_5_3_bounds (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      1 / (10 * sqrt u₀) * ZP y₁ ^ (4 * u₀ - 1) / (4 * u₀).factorial ≤ nu X₀ y₁ u₀ ∧
      nu X₀ y₁ u₀ ≤ 3 / sqrt u₀ * ZP y₁ ^ (4 * u₀ - 1) / (4 * u₀).factorial ∧
      L13 P.N (-0.97) ≤ (1 / 2) * (5 * u₀ * log y₁) ^ (-(4 * (u₀ : ℝ))) ∧
      (1 / 2) * (5 * u₀ * log y₁) ^ (-(4 * (u₀ : ℝ))) ≤ nu X₀ y₁ u₀ :=
  -- UNCHECKED: `.and`/`.mono` assembly never elaborated (`h.1.1`/`h.1.2`/`h.2` projections).
  (((lemma_3_5_3_sandwich hPNT).and lemma_3_5_3_Lbound).and (lemma_3_5_3_lower hPNT)).mono
    fun P _ h y₁ u₀ hA X₀ hX hs =>
      ⟨(h.1.1 y₁ u₀ hA X₀ hX hs).1, (h.1.1 y₁ u₀ hA X₀ hX hs).2, h.1.2 y₁ u₀ hA,
        h.2 y₁ u₀ hA X₀ hX hs⟩

/-! ### L3.5(3) continuity: pointwise indicator estimates, window ratios, constants -/

theorem ZP_nonneg (y : ℕ) : 0 ≤ ZP y := by
  unfold ZP; exact Finset.sum_nonneg fun p _ => by positivity

/-- `X/y ≤ s ≤ 2X/y ⟺ X ≤ y s ≤ 2X`. -/
theorem cond_iff {y : ℝ} (hy : 0 < y) (X s : ℝ) :
    (X / y ≤ s ∧ s ≤ 2 * X / y) ↔ (X ≤ y * s ∧ y * s ≤ 2 * X) := by
  rw [div_le_iff₀ hy, le_div_iff₀ hy, mul_comm s y]

/-- The window indicators for `X` and `X'` differ only when `t` lies in
`[min X X', max X X']` or `[2 min X X', 2 max X X']` (`paper.txt:1594–1600`). -/
theorem ind_diff (X X' t : ℝ) :
    |(if X' ≤ t ∧ t ≤ 2 * X' then (1 : ℝ) else 0) - (if X ≤ t ∧ t ≤ 2 * X then (1 : ℝ) else 0)| ≤
      (if min X X' ≤ t ∧ t ≤ max X X' then (1 : ℝ) else 0) +
      (if 2 * min X X' ≤ t ∧ t ≤ 2 * max X X' then (1 : ℝ) else 0) := by
  have m1 := min_le_left X X'
  have m2 := min_le_right X X'
  have M1 := le_max_left X X'
  have M2 := le_max_right X X'
  have hg0 : ∀ c : Prop, ∀ [Decidable c], 0 ≤ (if c then (1 : ℝ) else 0) := by
    intro c _; split_ifs <;> norm_num
  have hg1 : ∀ c : Prop, ∀ [Decidable c], (if c then (1 : ℝ) else 0) ≤ 1 := by
    intro c _; split_ifs <;> norm_num
  by_cases c1 : min X X' ≤ t ∧ t ≤ max X X'
  · rw [if_pos c1]
    have := hg0 (2 * min X X' ≤ t ∧ t ≤ 2 * max X X')
    have h1 := hg0 (X' ≤ t ∧ t ≤ 2 * X')
    have h2 := hg1 (X' ≤ t ∧ t ≤ 2 * X')
    have h3 := hg0 (X ≤ t ∧ t ≤ 2 * X)
    have h4 := hg1 (X ≤ t ∧ t ≤ 2 * X)
    rw [abs_le]; constructor <;> linarith
  by_cases c2 : 2 * min X X' ≤ t ∧ t ≤ 2 * max X X'
  · rw [if_pos c2]
    have := hg0 (min X X' ≤ t ∧ t ≤ max X X')
    have h1 := hg0 (X' ≤ t ∧ t ≤ 2 * X')
    have h2 := hg1 (X' ≤ t ∧ t ≤ 2 * X')
    have h3 := hg0 (X ≤ t ∧ t ≤ 2 * X)
    have h4 := hg1 (X ≤ t ∧ t ≤ 2 * X)
    rw [abs_le]; constructor <;> linarith
  rw [if_neg c1, if_neg c2, add_zero, abs_nonpos_iff, sub_eq_zero]
  by_cases a : X' ≤ t ∧ t ≤ 2 * X'
  · by_cases g : X ≤ t ∧ t ≤ 2 * X
    · rw [if_pos a, if_pos g]
    · exfalso
      obtain ⟨a1, a2⟩ := a
      rcases not_and_or.1 g with g | g
      · exact c1 ⟨by linarith, by linarith⟩
      · exact c2 ⟨by linarith, by linarith⟩
  · by_cases g : X ≤ t ∧ t ≤ 2 * X
    · exfalso
      obtain ⟨g1, g2⟩ := g
      rcases not_and_or.1 a with a | a
      · exact c1 ⟨by linarith, by linarith⟩
      · exact c2 ⟨by linarith, by linarith⟩
    · rw [if_neg a, if_neg g]

/-- Window-averaged indicator `max 0 (min (X'+H) t − max X' (t/2)) / H ∈ [0,1]` differs from the
indicator of `[X, 2X]` only when `t` lies in `[min X X', max X (X'+H)]` or its double. -/
theorem nubar_ind_diff (X X' H t : ℝ) (hH : 0 < H) :
    |max 0 (min (X' + H) t - max X' (t / 2)) / H -
        (if X ≤ t ∧ t ≤ 2 * X then (1 : ℝ) else 0)| ≤
      (if min X X' ≤ t ∧ t ≤ max X (X' + H) then (1 : ℝ) else 0) +
      (if 2 * min X X' ≤ t ∧ t ≤ 2 * max X (X' + H) then (1 : ℝ) else 0) := by
  have hf0 : 0 ≤ max 0 (min (X' + H) t - max X' (t / 2)) / H :=
    div_nonneg (le_max_left _ _) hH.le
  have hf1 : max 0 (min (X' + H) t - max X' (t / 2)) / H ≤ 1 := by
    rw [div_le_one hH]
    refine max_le hH.le ?_
    have := min_le_left (X' + H) t
    have := le_max_left X' (t / 2)
    linarith
  have hg0 : ∀ c : Prop, ∀ [Decidable c], 0 ≤ (if c then (1 : ℝ) else 0) := by
    intro c _; split_ifs <;> norm_num
  have hg1 : ∀ c : Prop, ∀ [Decidable c], (if c then (1 : ℝ) else 0) ≤ 1 := by
    intro c _; split_ifs <;> norm_num
  have g0 := hg0 (X ≤ t ∧ t ≤ 2 * X)
  have g1 := hg1 (X ≤ t ∧ t ≤ 2 * X)
  by_cases c1 : min X X' ≤ t ∧ t ≤ max X (X' + H)
  · rw [if_pos c1]
    have := hg0 (2 * min X X' ≤ t ∧ t ≤ 2 * max X (X' + H))
    rw [abs_le]; constructor <;> linarith
  by_cases c2 : 2 * min X X' ≤ t ∧ t ≤ 2 * max X (X' + H)
  · rw [if_pos c2]
    have := hg0 (min X X' ≤ t ∧ t ≤ max X (X' + H))
    rw [abs_le]; constructor <;> linarith
  rw [if_neg c1, if_neg c2, add_zero, abs_nonpos_iff, sub_eq_zero]
  by_cases g : X ≤ t ∧ t ≤ 2 * X
  · rw [if_pos g]
    obtain ⟨g1', g2'⟩ := g
    have h1 : max X (X' + H) < t := by
      by_contra hh; push_neg at hh
      exact c1 ⟨le_trans (min_le_left _ _) g1', hh⟩
    have h2 : t < 2 * min X X' := by
      by_contra hh; push_neg at hh
      exact c2 ⟨hh, by have := le_max_left X (X' + H); linarith⟩
    have h3 : X' + H ≤ t := by have := le_max_right X (X' + H); linarith
    have h4 : t / 2 ≤ X' := by have := min_le_right X X'; linarith
    rw [min_eq_left h3, max_eq_left h4]
    have : X' + H - X' = H := by ring
    rw [this, max_eq_right hH.le, div_self hH.ne']
  · rw [if_neg g]
    have hle : min (X' + H) t - max X' (t / 2) ≤ 0 := by
      rcases not_and_or.1 g with g | g
      · push_neg at g
        have h1 : t < min X X' := by
          by_contra hh; push_neg at hh
          exact c1 ⟨hh, le_trans g.le (le_max_left _ _)⟩
        have := min_le_right (X' + H) t
        have := le_max_left X' (t / 2)
        have := min_le_right X X'
        linarith
      · push_neg at g
        have h1 : 2 * max X (X' + H) < t := by
          by_contra hh; push_neg at hh
          exact c2 ⟨by have := min_le_left X X'; linarith, hh⟩
        have := min_le_left (X' + H) t
        have := le_max_right X' (t / 2)
        have := le_max_right X (X' + H)
        linarith
    rw [max_eq_left hle, zero_div]

/-- Per-tuple estimate for `ν`. -/
theorem pt_nu {y : ℝ} (hy : 0 < y) (X X' P : ℝ) (hP : 0 ≤ P) :
    |(if X' / y ≤ P ∧ P ≤ 2 * X' / y then 1 / P else 0) -
        (if X / y ≤ P ∧ P ≤ 2 * X / y then 1 / P else 0)| ≤
      (if min X X' ≤ y * P ∧ y * P ≤ max X X' then 1 / P else 0) +
      (if 2 * min X X' ≤ y * P ∧ y * P ≤ 2 * max X X' then 1 / P else 0) := by
  have key : ∀ c : Prop, ∀ [Decidable c], (if c then 1 / P else 0) = (if c then (1 : ℝ) else 0) / P := by
    intro c _; split_ifs <;> simp
  simp only [cond_iff hy, key]
  rw [← sub_div, ← add_div, abs_div, abs_of_nonneg hP]
  exact div_le_div_of_nonneg_right (ind_diff X X' (y * P)) hP

/-- Per-tuple estimate for `ν̄`. -/
theorem pt_nubar {y : ℝ} (hy : 0 < y) (X X' H P : ℝ) (hH : 0 < H) (hP : 0 ≤ P) :
    |max 0 (min (X' + H) (y * P) - max X' (y * P / 2)) / P / H -
        (if X / y ≤ P ∧ P ≤ 2 * X / y then 1 / P else 0)| ≤
      (if min X X' ≤ y * P ∧ y * P ≤ max X (X' + H) then 1 / P else 0) +
      (if 2 * min X X' ≤ y * P ∧ y * P ≤ 2 * max X (X' + H) then 1 / P else 0) := by
  have key : ∀ c : Prop, ∀ [Decidable c], (if c then 1 / P else 0) = (if c then (1 : ℝ) else 0) / P := by
    intro c _; split_ifs <;> simp
  rw [div_right_comm]
  simp only [cond_iff hy, key]
  rw [← sub_div, ← add_div, abs_div, abs_of_nonneg hP]
  exact div_le_div_of_nonneg_right (nubar_ind_diff X X' H (y * P) hH) hP

/-- Window ratios: if `|X' − X| ≤ δ X`, `0 ≤ H ≤ X δ`, `δ ≤ 1/4`, then
`0 < min X X' ≤ max X (X'+H) ≤ (1 + 4δ) min X X'`. -/
theorem window_ratio {X X' H δ : ℝ} (hX : 0 < X) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 4)
    (hX' : |X' - X| ≤ δ * X) (hH0 : 0 ≤ H) (hH : H ≤ X * δ) :
    0 < min X X' ∧ min X X' ≤ max X (X' + H) ∧ max X (X' + H) ≤ min X X' * (1 + 4 * δ) := by
  obtain ⟨hl, hu⟩ := abs_le.1 hX'
  have hmin : X * (1 - δ) ≤ min X X' :=
    le_min (by nlinarith) (by nlinarith)
  have hpos : 0 < X * (1 - δ) := by nlinarith
  have hmax : max X (X' + H) ≤ X * (1 + 2 * δ) :=
    max_le (by nlinarith) (by nlinarith)
  refine ⟨lt_of_lt_of_le hpos hmin, le_trans (min_le_left _ _) (le_max_left _ _), ?_⟩
  have h1 : X * (1 - δ) * (1 + 4 * δ) ≤ min X X' * (1 + 4 * δ) :=
    mul_le_mul_of_nonneg_right hmin (by linarith)
  have h2 : 0 ≤ X * δ * (1 - 4 * δ) :=
    mul_nonneg (mul_nonneg hX.le hδ0.le) (by linarith)
  nlinarith

/-- `Σ |w' − w| ≤ Σ g₁ + Σ g₂ ≤ 2c` turned into a bound on the normalised difference. -/
theorem cont_sum {ι : Type*} (s : Finset ι) (F : ℝ) (hF : 0 < F) (w' w g₁ g₂ : ι → ℝ)
    (h : ∀ i ∈ s, |w' i - w i| ≤ g₁ i + g₂ i) (c : ℝ)
    (h₁ : ∑ i ∈ s, g₁ i ≤ c) (h₂ : ∑ i ∈ s, g₂ i ≤ c) :
    |1 / F * ∑ i ∈ s, w' i - 1 / F * ∑ i ∈ s, w i| ≤ 2 * c / F := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (one_div_pos.2 hF)]
  have h3 : |∑ i ∈ s, (w' i - w i)| ≤ ∑ i ∈ s, (g₁ i + g₂ i) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h)
  rw [Finset.sum_add_distrib] at h3
  calc 1 / F * |∑ i ∈ s, (w' i - w i)| ≤ 1 / F * (2 * c) :=
        mul_le_mul_of_nonneg_left (by linarith) (one_div_pos.2 hF).le
    _ = 2 * c / F := by ring

/-- Constants: `δ = e^{-29(ln ln N)²} ≤ 1/4` and `600 √u₀ ≤ e^{(ln ln N)²}`. -/
theorem cont_const {P : Params} (hL : LargeN P.N) {u : ℕ} (hu1 : (1 : ℝ) ≤ u)
    (hu : (u : ℝ) ≤ log (P.N : ℝ)) :
    exp (-29 * P.llN ^ 2) ≤ 1 / 4 ∧ 600 * sqrt (u : ℝ) ≤ exp (P.llN ^ 2) := by
  have hll : 105 ≤ P.llN := hL.loglog
  have hlogpos : 0 < log (P.N : ℝ) := by linarith [hL.logN]
  constructor
  · have h4 : 4 ≤ exp (29 * P.llN ^ 2) := by
      have := Real.add_one_le_exp (29 * P.llN ^ 2)
      nlinarith
    rw [show -29 * P.llN ^ 2 = -(29 * P.llN ^ 2) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h4
  · have hsq : sqrt (u : ℝ) ≤ u :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    have hllexp : exp P.llN = log (P.N : ℝ) := Real.exp_log hlogpos
    have h600 : 600 ≤ exp (P.llN ^ 2 - P.llN) := by
      have := Real.add_one_le_exp (P.llN ^ 2 - P.llN)
      nlinarith
    have e : exp (P.llN ^ 2) = exp (P.llN ^ 2 - P.llN) * exp P.llN := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, hllexp]
    calc 600 * sqrt (u : ℝ) ≤ 600 * log (P.N : ℝ) := by nlinarith
      _ ≤ exp (P.llN ^ 2 - P.llN) * log (P.N : ℝ) :=
          mul_le_mul_of_nonneg_right h600 hlogpos.le

/-- **Leaf (Brun–Titchmarsh-type short-interval bound from PNT, `paper.txt:1598–1612`)**:
for a window `[A, B]` with `B ≤ A(1 + 4e^{-29(ln ln N)²})`, the `Q`-mass of tuples with
`y₁ ∏ pᵢ ∈ [A, B]` is `≤ 30 e^{-29(ln ln N)²}`, i.e.
`∑_{p : A ≤ y₁ P ≤ B} 1/P ≤ 30 e^{-29 (ln ln N)²} Z_P^{4u₀-1}`. (Condition on
`P′ = p₂⋯p_m`; the admissible range of `p₁` is an interval of length `≥ y₁^{4/5}` and relative size
`≪ e^{-29(ln ln N)²}`; PNT with the de la Vallée Poussin error term suffices since
`√(ln y₁) ≫ (ln ln N)²`.) -/
theorem tuple_window_mass (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ A B : ℝ, 0 < A → A ≤ B →
      B ≤ A * (1 + 4 * exp (-29 * P.llN ^ 2)) →
      ∑ p ∈ primeTuples y₁ u₀,
          (if A ≤ y₁ * ((∏ i, p i : ℕ) : ℝ) ∧ y₁ * ((∏ i, p i : ℕ) : ℝ) ≤ B then
            1 / ((∏ i, p i : ℕ) : ℝ) else 0) ≤
        30 * exp (-29 * P.llN ^ 2) * ZP y₁ ^ (4 * u₀ - 1) := by
  sorry

/-- Common setup for the two continuity statements: the constants and the window bounds. -/
theorem cont_setup {P : Params} (hP : P.Spec) (hL : LargeN P.N) {y u : ℕ}
    (hA : P.Admissible y u) :
    (0 : ℝ) < y ∧ (10 : ℝ) ≤ u ∧ exp (-29 * P.llN ^ 2) ≤ 1 / 4 ∧
      600 * sqrt (u : ℝ) * exp (-29 * P.llN ^ 2) ≤ exp (-28 * P.llN ^ 2) := by
  obtain ⟨-, h2y, hu10, hulog⟩ := Params.Admissible.facts hP hL hA
  obtain ⟨hδ4, hconst⟩ := cont_const hL (u := u) (by linarith) hulog
  refine ⟨lt_of_lt_of_le (by positivity) h2y, hu10, hδ4, ?_⟩
  have hδ' : exp (-28 * P.llN ^ 2) = exp (P.llN ^ 2) * exp (-29 * P.llN ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hδ']
  exact mul_le_mul_of_nonneg_right hconst (Real.exp_pos _).le

/-- The final numerical step: `2 (30 δ Z)/F ≤ e^{-28 ll²} · (Z/(10√u F))`. -/
theorem cont_final {u : ℕ} (hu : (10 : ℝ) ≤ u) {δ E Z F : ℝ} (hZ : 0 ≤ Z) (hF : 0 < F)
    (hkey : 600 * sqrt (u : ℝ) * δ ≤ E) :
    2 * (30 * δ * Z) / F ≤ E * (1 / (10 * sqrt (u : ℝ)) * Z / F) := by
  have hs0 : 0 < sqrt (u : ℝ) := Real.sqrt_pos.2 (by linarith)
  have e1 : 2 * (30 * δ * Z) / F = (60 * δ) * (Z / F) := by ring
  have e2 : E * (1 / (10 * sqrt (u : ℝ)) * Z / F) = (E / (10 * sqrt (u : ℝ))) * (Z / F) := by
    ring
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hZ hF.le)
  rw [le_div_iff₀ (mul_pos (by norm_num) hs0)]
  nlinarith [hkey]

/-- **L3.5(3)** continuity of `ν` (`paper.txt` ~1590–1640: shifting `X₀` by a factor
`1 ± e^{-29 (ln ln N)²}` changes the window `[X₀/y₁, 2X₀/y₁]` only on a set of relative `Q`-mass
`≪ e^{-28.5 (ln ln N)²}` by the local limit bound). Proved from the sandwich bound, the leaf
`tuple_window_mass`, and the pointwise lemma `pt_nu` (UNCHECKED). -/
theorem lemma_3_5_3_continuity_nu (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      ∀ X₀' : ℝ, |X₀' - X₀| ≤ exp (-29 * P.llN ^ 2) * X₀ →
        |nu X₀' y₁ u₀ - nu X₀ y₁ u₀| ≤ exp (-28 * P.llN ^ 2) * nu X₀ y₁ u₀ := by
  refine (((lemma_3_5_3_sandwich hPNT).and (tuple_window_mass hPNT)).and (EvParams.of_eventually
    (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))).mono ?_
  rintro P hP ⟨⟨hS, hM⟩, hL⟩ y u hA X hX hs X' hX'
  obtain ⟨hy, hu10, hδ4, hconst⟩ := cont_setup hP hL hA
  set δ := exp (-29 * P.llN ^ 2) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hF : (0 : ℝ) < ((4 * u).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hZ0 : 0 ≤ ZP y ^ (4 * u - 1) :=
    pow_nonneg (ZP_nonneg y) _
  obtain ⟨hW0, hW1, hW2⟩ := window_ratio hX hδ0 hδ4 hX' (H := 0) le_rfl (by positivity)
  simp only [add_zero] at hW1 hW2
  have hbound : |nu X' y u - nu X y u| ≤
      2 * (30 * δ * ZP y ^ (4 * u - 1)) / ((4 * u).factorial : ℝ) := by
    unfold nu
    refine cont_sum (primeTuples y u) _ hF _ _
      (fun p => if min X X' ≤ y * ((∏ i, p i : ℕ) : ℝ) ∧ y * ((∏ i, p i : ℕ) : ℝ) ≤ max X X' then
        1 / ((∏ i, p i : ℕ) : ℝ) else 0)
      (fun p => if 2 * min X X' ≤ y * ((∏ i, p i : ℕ) : ℝ) ∧
        y * ((∏ i, p i : ℕ) : ℝ) ≤ 2 * max X X' then 1 / ((∏ i, p i : ℕ) : ℝ) else 0)
      ?_ (30 * δ * ZP y ^ (4 * u - 1)) ?_ ?_
    · intro p _
      exact pt_nu hy X X' _ (Nat.cast_nonneg _)
    · exact hM y u hA _ _ hW0 hW1 hW2
    · exact hM y u hA _ _ (by linarith) (by linarith) (by nlinarith)
  calc |nu X' y u - nu X y u|
      ≤ 2 * (30 * δ * ZP y ^ (4 * u - 1)) / ((4 * u).factorial : ℝ) := hbound
    _ ≤ exp (-28 * P.llN ^ 2) * (1 / (10 * sqrt (u : ℝ)) * ZP y ^ (4 * u - 1) /
          ((4 * u).factorial : ℝ)) := cont_final hu10 hZ0 hF hconst
    _ ≤ exp (-28 * P.llN ^ 2) * nu X y u :=
        mul_le_mul_of_nonneg_left (hS y u hA X hX hs).1 (Real.exp_pos _).le

/-- **L3.5(3)** continuity of `ν̄` against `ν` (same argument; `ν̄` is an average of
window-overlap fractions of width `H' ≤ X₀ e^{-29 (ln ln N)²}`; pointwise lemma `pt_nubar`;
UNCHECKED). -/
theorem lemma_3_5_3_continuity_nubar (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      ∀ X₀' H' : ℝ, |X₀' - X₀| ≤ exp (-29 * P.llN ^ 2) * X₀ → 0 < H' →
        H' ≤ X₀ * exp (-29 * P.llN ^ 2) →
        |nubar X₀' H' y₁ u₀ - nu X₀ y₁ u₀| ≤ exp (-28 * P.llN ^ 2) * nu X₀ y₁ u₀ := by
  refine (((lemma_3_5_3_sandwich hPNT).and (tuple_window_mass hPNT)).and (EvParams.of_eventually
    (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))).mono ?_
  rintro P hP ⟨⟨hS, hM⟩, hL⟩ y u hA X hX hs X' H' hX' hH hH'
  obtain ⟨hy, hu10, hδ4, hconst⟩ := cont_setup hP hL hA
  set δ := exp (-29 * P.llN ^ 2) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  have hF : (0 : ℝ) < ((4 * u).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hZ0 : 0 ≤ ZP y ^ (4 * u - 1) :=
    pow_nonneg (ZP_nonneg y) _
  obtain ⟨hW0, hW1, hW2⟩ := window_ratio hX hδ0 hδ4 hX' hH.le hH'
  have hnubar : nubar X' H' y u = 1 / ((4 * u).factorial : ℝ) *
      ∑ p ∈ primeTuples y u,
        (max 0 (min (X' + H') (y * ((∏ i, p i : ℕ) : ℝ)) -
          max X' (y * ((∏ i, p i : ℕ) : ℝ) / 2)) / ((∏ i, p i : ℕ) : ℝ) / H') := by
    unfold nubar
    rw [← Finset.sum_div]
    push_cast
    ring
  have hbound : |nubar X' H' y u - nu X y u| ≤
      2 * (30 * δ * ZP y ^ (4 * u - 1)) / ((4 * u).factorial : ℝ) := by
    rw [hnubar]
    unfold nu
    refine cont_sum (primeTuples y u) _ hF _ _
      (fun p => if min X X' ≤ y * ((∏ i, p i : ℕ) : ℝ) ∧
        y * ((∏ i, p i : ℕ) : ℝ) ≤ max X (X' + H') then 1 / ((∏ i, p i : ℕ) : ℝ) else 0)
      (fun p => if 2 * min X X' ≤ y * ((∏ i, p i : ℕ) : ℝ) ∧
        y * ((∏ i, p i : ℕ) : ℝ) ≤ 2 * max X (X' + H') then 1 / ((∏ i, p i : ℕ) : ℝ) else 0)
      ?_ (30 * δ * ZP y ^ (4 * u - 1)) ?_ ?_
    · intro p _
      exact pt_nubar hy X X' H' _ hH (Nat.cast_nonneg _)
    · exact hM y u hA _ _ hW0 hW1 hW2
    · exact hM y u hA _ _ (by linarith) (by linarith) (by nlinarith)
  calc |nubar X' H' y u - nu X y u|
      ≤ 2 * (30 * δ * ZP y ^ (4 * u - 1)) / ((4 * u).factorial : ℝ) := hbound
    _ ≤ exp (-28 * P.llN ^ 2) * (1 / (10 * sqrt (u : ℝ)) * ZP y ^ (4 * u - 1) /
          ((4 * u).factorial : ℝ)) := cont_final hu10 hZ0 hF hconst
    _ ≤ exp (-28 * P.llN ^ 2) * nu X y u :=
        mul_le_mul_of_nonneg_left (hS y u hA X hX hs).1 (Real.exp_pos _).le


/-- **L3.5(3)** continuity of `ν` and `ν̄`. -/
theorem lemma_3_5_3_continuity (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀, P.Admissible y₁ u₀ → ∀ X₀ : ℝ, 0 < X₀ →
      |4 * u₀ * (log y₁ - κ0) - log X₀| ≤ 2 →
      ∀ X₀' H' : ℝ, |X₀' - X₀| ≤ exp (-29 * P.llN ^ 2) * X₀ → 0 < H' →
        H' ≤ X₀ * exp (-29 * P.llN ^ 2) →
        |nu X₀' y₁ u₀ - nu X₀ y₁ u₀| ≤ exp (-28 * P.llN ^ 2) * nu X₀ y₁ u₀ ∧
        |nubar X₀' H' y₁ u₀ - nu X₀ y₁ u₀| ≤ exp (-28 * P.llN ^ 2) * nu X₀ y₁ u₀ :=
  -- UNCHECKED: `.and`/`.mono` assembly never elaborated (binder order).
  ((lemma_3_5_3_continuity_nu hPNT).and (lemma_3_5_3_continuity_nubar hPNT)).mono
    fun P _ h y₁ u₀ hA X₀ hX hs X₀' H' hX' hH hH' =>
      ⟨h.1 y₁ u₀ hA X₀ hX hs X₀' hX', h.2 y₁ u₀ hA X₀ hX hs X₀' H' hX' hH hH'⟩

/-- **Leaf (Stirling + `Z_P` asymptotics, `paper.txt:1622–1640`)**: for two admissible pairs at a
common cap `Y_k` (so `ln ln y′ − ln ln y = O(1)`), with `|u₀′ − u₀| ≤ 1` and
`|4u₀′ ln y′ − 4u₀ ln y| ≤ 2Υ(N)` and `4u₀ ln y ≥ 40·0.99 ln B ≫ Υ(N)`:
`ln(Z_P(y)^{4u₀−1}/(4u₀)!) = −4u₀ ln(4u₀ ln y/(e ln 2)) + ln ln y − ½ ln(8πu₀) + O(1)`
(Stirling, `Z_P(y) = (ln 2/ln y)(1 + O(1/ln y))` from PNT), the `½ ln(u₀′/u₀)` term is `O(1)`,
and `|4u₀′ ln(4u₀′ ln y′) − 4u₀ ln(4u₀ ln y)| ≤ 3Υ/ln y = o(1)`; hence the two sandwich
bounds are within `(ln N)^5`. -/
theorem comparability_core (hPNT : PNTWithError) : EvParams fun P =>
    ∀ (k : ℕ) (y u y' u' : ℕ), 2 ≤ k → k ≤ P.J → P.Admissible y u → P.Admissible y' u' →
      (P.Y k : ℝ) ^ (1 - (1 : ℝ) / 1000) ≤ y → (y : ℝ) ≤ P.Y k →
      (P.Y k : ℝ) ^ (1 - (1 : ℝ) / 1000) ≤ y' → (y' : ℝ) ≤ P.Y k →
      |(u' : ℝ) - u| ≤ 1 → |4 * (u' : ℝ) * log y' - 4 * (u : ℝ) * log y| ≤ 2 * Ups P.N →
      3 / sqrt (u' : ℝ) * ZP y' ^ (4 * u' - 1) / ((4 * u').factorial : ℝ) ≤
        (log P.N) ^ 5 *
          (1 / (10 * sqrt (u : ℝ)) * ZP y ^ (4 * u - 1) / ((4 * u).factorial : ℝ)) := by
  sorry

open Classical in
/-- If the tuned pair is not the sentinel, the branch conditions hold and `u₀ = (u0raw).toNat`. -/
theorem tuned_fst_of_pos {P : Params} {X : ℚ} {k : ℕ} (h : 0 < (P.tuned X k).2) :
    (2 ≤ X ∧ X ≤ P.N ∧ 2 ≤ k ∧ k ≤ P.J ∧ 4 ≤ P.Y k ∧ 10 ≤ P.u0raw X k ∧
      0 ≤ P.ℓstar X k ∧ P.ℓstar X k ≤ P.Lgrid) ∧ (P.tuned X k).1 = (P.u0raw X k).toNat := by
  by_cases hc : (2 ≤ X ∧ X ≤ P.N ∧ 2 ≤ k ∧ k ≤ P.J ∧ 4 ≤ P.Y k ∧ 10 ≤ P.u0raw X k ∧
      0 ≤ P.ℓstar X k ∧ P.ℓstar X k ≤ P.Lgrid)
  · refine ⟨hc, ?_⟩
    unfold Params.tuned; rw [if_pos hc]
  · exfalso
    have : P.tuned X k = (10, 0) := by unfold Params.tuned; rw [if_neg hc]
    rw [this] at h; exact lt_irrefl _ h

/-- `|u₀' − u₀| ≤ 1` for one scale (UNCHECKED). -/
theorem tuned_u0_close_aux {P : Params} (hP : P.Spec) (hL : LargeN P.N) {k : ℕ} {X X' : ℚ}
    (hc : 2 ≤ X ∧ X ≤ P.N ∧ 2 ≤ k ∧ k ≤ P.J ∧ 4 ≤ P.Y k ∧ 10 ≤ P.u0raw X k ∧
      0 ≤ P.ℓstar X k ∧ P.ℓstar X k ≤ P.Lgrid)
    (hc' : 2 ≤ X' ∧ X' ≤ P.N ∧ 2 ≤ k ∧ k ≤ P.J ∧ 4 ≤ P.Y k ∧ 10 ≤ P.u0raw X' k ∧
      0 ≤ P.ℓstar X' k ∧ P.ℓstar X' k ≤ P.Lgrid)
    (hlog : |log (X' : ℝ) - log (X : ℝ)| ≤ Ups P.N)
    (hn : X.num ≤ (P.N : ℤ) ^ 2 ∧ X.den ≤ P.N ^ 2)
    (hn' : X'.num ≤ (P.N : ℤ) ^ 2 ∧ X'.den ≤ P.N ^ 2) :
    |((P.u0raw X' k : ℤ) : ℝ) - ((P.u0raw X k : ℤ) : ℝ)| ≤ 1 := by
  have hN1 : (1 : ℚ) ≤ P.N := by exact_mod_cast le_trans (by norm_num) hP.four_le_N
  have hXN2 : X ≤ (P.N : ℚ) ^ 2 := le_trans hc.2.1 (by nlinarith)
  have hXN2' : X' ≤ (P.N : ℚ) ^ 2 := le_trans hc'.2.1 (by nlinarith)
  obtain ⟨-, hlX⟩ := hP.lnh_spec X hc.1 hXN2 hn.1 hn.2
  obtain ⟨-, hlX'⟩ := hP.lnh_spec X' hc'.1 hXN2' hn'.1 hn'.2
  obtain ⟨hY17, -, hlY, -, -⟩ := Params.Yk_facts hP hL (k := k)
  have hη := Params.two_inv_pow_le_one P.Plog
  have hΥΛ : Ups (P.N : ℝ) ≤ Lambda13 (P.N : ℝ) := by
    have h1 : (1 : ℝ) < log (P.N : ℝ) := by linarith [hL.logN]
    have := Ups_mul_loglog h1
    have hU := hL.U
    have hll := hL.loglog
    nlinarith
  obtain ⟨hlX1, hlX2⟩ := abs_le.1 hlX
  obtain ⟨hlX1', hlX2'⟩ := abs_le.1 hlX'
  obtain ⟨hlY1, hlY2⟩ := abs_le.1 hlY
  obtain ⟨hl1, hl2⟩ := abs_le.1 hlog
  set a : ℚ := P.lnh X
  set a' : ℚ := P.lnh X'
  set dd : ℚ := 4 * (P.lnh (P.Y k) - 1 / 2) with hdd
  have hd : (Ups (P.N : ℝ) + 2 : ℝ) ≤ (dd : ℝ) := by
    rw [hdd]; push_cast
    linarith [hL.U]
  have hdpos : (0 : ℝ) < (dd : ℝ) := by linarith [hL.U]
  have hq1 : ((a' / dd : ℚ) : ℝ) ≤ ((a / dd : ℚ) : ℝ) + 1 := by
    push_cast
    rw [← sub_le_iff_le_add', ← sub_div, div_le_one hdpos]
    linarith
  have hq2 : ((a / dd : ℚ) : ℝ) ≤ ((a' / dd : ℚ) : ℝ) + 1 := by
    push_cast
    rw [← sub_le_iff_le_add', ← sub_div, div_le_one hdpos]
    linarith
  have hq1' : a' / dd ≤ a / dd + 1 := by exact_mod_cast hq1
  have hq2' : a / dd ≤ a' / dd + 1 := by exact_mod_cast hq2
  have e1 : P.u0raw X' k = ⌈a' / dd⌉ := rfl
  have e2 : P.u0raw X k = ⌈a / dd⌉ := rfl
  have c1 : ⌈a' / dd⌉ ≤ ⌈a / dd⌉ + 1 := by
    apply Int.ceil_le.2
    have := Int.le_ceil (a / dd)
    push_cast; linarith
  have c2 : ⌈a / dd⌉ ≤ ⌈a' / dd⌉ + 1 := by
    apply Int.ceil_le.2
    have := Int.le_ceil (a' / dd)
    push_cast; linarith
  rw [e1, e2, abs_le]
  have r1 : ((⌈a' / dd⌉ : ℤ) : ℝ) ≤ ((⌈a / dd⌉ : ℤ) : ℝ) + 1 := by exact_mod_cast c1
  have r2 : ((⌈a / dd⌉ : ℤ) : ℝ) ≤ ((⌈a' / dd⌉ : ℤ) : ℝ) + 1 := by exact_mod_cast c2
  constructor <;> linarith

/-- **Leaf (Definition 2.7(3))**: `u₀ = ⌈ln̂ X*/(4(ln̂ Y_k − ½))⌉` depends on `X*` only through
`ln̂ X*`; for `|ln X*′ − ln X*| ≤ Υ(N)` and `ln Y_k ≥ 17 Λ_{1/3} ≫ Υ(N)` the two ceilings differ by
at most `1`. This needs `lnh_spec` for `X*`, i.e. `2 ≤ X*`, `num, den ≤ N²`; the statement of
`lemma_3_5_3_comparability` does NOT assume the numerator/denominator bounds, and without them
`lnh X*` is unconstrained, so `|u₀′ − u₀| ≤ 1` (hence the comparability statement) cannot be
derived (see `lemma_3_5_3_comparability'`). -/
theorem tuned_u0_close : EvParams fun P =>
    ∀ (k : ℕ) (X X' : ℚ) (b b' : ℝ), 2 ≤ k → k ≤ P.J → b ≤ 0.96 → b' ≤ 0.96 →
      P.TunedGood X k b → P.TunedGood X' k b' →
      (P.B : ℝ) ^ 40 ≤ X → (X : ℝ) ≤ P.N → (P.B : ℝ) ^ 40 ≤ X' → (X' : ℝ) ≤ P.N →
      |log X' - log X| ≤ Ups P.N →
      (X.num ≤ (P.N : ℤ) ^ 2 ∧ X.den ≤ P.N ^ 2) → (X'.num ≤ (P.N : ℤ) ^ 2 ∧ X'.den ≤ P.N ^ 2) →
      |((P.tuned X' k).1 : ℝ) - ((P.tuned X k).1 : ℝ)| ≤ 1 := by
  refine (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)).mono ?_
  rintro P hP hL k X X' b b' hk2 hkJ hb hb' hG hG' hBX hXN hBX' hXN' hlog hn hn'
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  obtain ⟨-, -, -, -, hyB, -⟩ := hG
  obtain ⟨-, -, -, -, hyB', -⟩ := hG'
  have hys : 0 < (P.tuned X k).2 := by
    have : (0 : ℝ) < ((P.tuned X k).2 : ℝ) := lt_of_lt_of_le (rpow_pos_of_pos hB0 _) hyB
    exact_mod_cast this
  have hys' : 0 < (P.tuned X' k).2 := by
    have : (0 : ℝ) < ((P.tuned X' k).2 : ℝ) := lt_of_lt_of_le (rpow_pos_of_pos hB0 _) hyB'
    exact_mod_cast this
  obtain ⟨hc, hu⟩ := tuned_fst_of_pos hys
  obtain ⟨hc', hu'⟩ := tuned_fst_of_pos hys'
  have haux := tuned_u0_close_aux hP hL hc hc' hlog hn hn'
  have h0 : (0 : ℤ) ≤ P.u0raw X k := by have := hc.2.2.2.2.2.1; omega
  have h0' : (0 : ℤ) ≤ P.u0raw X' k := by have := hc'.2.2.2.2.2.1; omega
  have e : ∀ Z : ℚ, 0 ≤ P.u0raw Z k → (((P.u0raw Z k).toNat : ℕ) : ℝ) = ((P.u0raw Z k : ℤ) : ℝ) := by
    intro Z hZ
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hZ]
  rw [hu, hu', e X h0, e X' h0']
  exact haux

/-- **L3.5(3)** comparability with the (missing) numerator/denominator hypotheses on `X*`, `X*′`
(needed for `lnh_spec`); proved from the sandwich bounds and the leaves `comparability_core`,
`tuned_u0_close` (UNCHECKED). The callers (`Sec4/Lemma441.lean`, `Sec4/Lemma442.lean`) use
`X* = M w^d / q`-type rationals, for which `rat_div_num_den_le` supplies these bounds. -/
theorem lemma_3_5_3_comparability' (hPNT : PNTWithError) : EvParams fun P =>
    ∀ (k : ℕ) (X X' : ℚ) (b b' : ℝ), 2 ≤ k → k ≤ P.J → b ≤ 0.96 → b' ≤ 0.96 →
      P.TunedGood X k b → P.TunedGood X' k b' →
      (P.B : ℝ) ^ 40 ≤ X → (X : ℝ) ≤ P.N → (P.B : ℝ) ^ 40 ≤ X' → (X' : ℝ) ≤ P.N →
      |log X' - log X| ≤ Ups P.N →
      (X.num ≤ (P.N : ℤ) ^ 2 ∧ X.den ≤ P.N ^ 2) → (X'.num ≤ (P.N : ℤ) ^ 2 ∧ X'.den ≤ P.N ^ 2) →
      nu X' (P.tuned X' k).2 (P.tuned X' k).1 ≤
        (log P.N) ^ 5 * nu X (P.tuned X k).2 (P.tuned X k).1 := by
  refine ((((lemma_3_5_3_sandwich hPNT).and (comparability_core hPNT)).and tuned_u0_close).and
    (EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
      filter_upwards [eventually_LargeN] with N hL P hPN _
      subst hPN; exact hL))).mono ?_
  rintro P hP ⟨⟨⟨hS, hC⟩, hClose⟩, hL⟩ k X X' b b' hk2 hkJ hb hb' hG hG' hBX hXN hBX' hXN' hlog
    hnd hnd'
  have hU0 : 0 ≤ Ups (P.N : ℝ) := by linarith [hL.U]
  have hu1 := hClose k X X' b b' hk2 hkJ hb hb' hG hG' hBX hXN hBX' hXN' hlog hnd hnd'
  have hG96 := Params.TunedGood.mono hG hb hU0
  have hG96' := Params.TunedGood.mono hG' hb' hU0
  obtain ⟨hu10, hucap, hY1, hY2, hyB, hyQ, h4u, hX, hpow⟩ := hG96
  obtain ⟨hu10', hucap', hY1', hY2', hyB', hyQ', h4u', hX', hpow'⟩ := hG96'
  have hA : P.Admissible (P.tuned X k).2 (P.tuned X k).1 := by
    unfold Params.Admissible; exact ⟨hyB, hyQ, hu10, hucap, h4u, hpow⟩
  have hA' : P.Admissible (P.tuned X' k).2 (P.tuned X' k).1 := by
    unfold Params.Admissible; exact ⟨hyB', hyQ', hu10', hucap', h4u', hpow'⟩
  obtain ⟨hB1, -, hB0⟩ := Params.B_log hP hL
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (pow_pos hB0 40) hBX
  have hXpos' : (0 : ℝ) < X' := lt_of_lt_of_le (pow_pos hB0 40) hBX'
  have hlogN : 0 ≤ log (P.N : ℝ) := by linarith [hL.logN]
  have hκ := Params.κ0_bounds
  have hκu : |κ0 * (((P.tuned X' k).1 : ℝ) - ((P.tuned X k).1 : ℝ))| ≤ 1 := by
    rw [abs_mul, abs_of_pos (by linarith [hκ.1])]
    nlinarith [hκ.2, abs_nonneg (((P.tuned X' k).1 : ℝ) - ((P.tuned X k).1 : ℝ))]
  have hdiff : |4 * ((P.tuned X' k).1 : ℝ) * log ((P.tuned X' k).2 : ℝ) -
      4 * ((P.tuned X k).1 : ℝ) * log ((P.tuned X k).2 : ℝ)| ≤ 2 * Ups (P.N : ℝ) := by
    obtain ⟨e1, e2⟩ := abs_le.1 hX
    obtain ⟨e3, e4⟩ := abs_le.1 hX'
    obtain ⟨e5, e6⟩ := abs_le.1 hlog
    obtain ⟨e7, e8⟩ := abs_le.1 hκu
    rw [abs_le]
    constructor <;> nlinarith [hL.U]
  have hcore := hC k _ _ _ _ hk2 hkJ hA hA' hY1 hY2 hY1' hY2' hu1 hdiff
  have hs := (hS _ _ hA X hXpos (by have := abs_le.1 hX; rw [abs_le]; constructor <;> linarith)).1
  have hs' := (hS _ _ hA' X' hXpos' (by have := abs_le.1 hX'; rw [abs_le]; constructor <;> linarith)).2
  calc nu X' (P.tuned X' k).2 (P.tuned X' k).1
      ≤ 3 / sqrt ((P.tuned X' k).1 : ℝ) * ZP (P.tuned X' k).2 ^ (4 * (P.tuned X' k).1 - 1) /
          ((4 * (P.tuned X' k).1).factorial : ℝ) := hs'
    _ ≤ _ := hcore
    _ ≤ (log P.N) ^ 5 * nu X (P.tuned X k).2 (P.tuned X k).1 :=
        mul_le_mul_of_nonneg_left hs (pow_nonneg hlogN 5)


/-- **L3.5(3)** comparability of tuned densities: for a fixed cap `Y_k` and two scales
`X*, X*' ∈ [B^40, N]` in the range of Lemma 2.8(4) with `|ln X*' − ln X*| ≤ Υ(N)`,
`ν(X*'; y*', u₀')/ν(X*; y*, u₀) ≤ (ln N)^5`.

NOT PROVABLE AS STATED (flagged): `|u₀' − u₀| ≤ 1` (Definition 2.7(3)) needs `lnh_spec` for `X*`,
`X*'`, i.e. `2 ≤ X*`, `num, den ≤ N²`, which the statement does not assume; for a general rational
`X*`, `lnh X*` is unconstrained. `lemma_3_5_3_comparability'` above is the version with those
hypotheses added, proved modulo the leaves `comparability_core` and `tuned_u0_close`. -/
theorem lemma_3_5_3_comparability (hPNT : PNTWithError) : EvParams fun P =>
    ∀ (k : ℕ) (X X' : ℚ) (b b' : ℝ), 2 ≤ k → k ≤ P.J → b ≤ 0.96 → b' ≤ 0.96 →
      P.TunedGood X k b → P.TunedGood X' k b' →
      (P.B : ℝ) ^ 40 ≤ X → (X : ℝ) ≤ P.N → (P.B : ℝ) ^ 40 ≤ X' → (X' : ℝ) ≤ P.N →
      |log X' - log X| ≤ Ups P.N →
      nu X' (P.tuned X' k).2 (P.tuned X' k).1 ≤
        (log P.N) ^ 5 * nu X (P.tuned X k).2 (P.tuned X k).1 := by
  sorry

/-- Common hypotheses of Lemma 3.5(4). -/
def AP4Hyp (P : Params) (y₁ u₀ z₀ mAP : ℕ) : Prop :=
  P.Admissible y₁ u₀ ∧ (omega mAP : ℝ) ≤ 2 * log P.N ∧
    (Nat.gcd z₀ mAP : ℝ) ≤ (y₁ : ℝ) ^ ((3 : ℝ) / 10) ∧ |4 * u₀ * (log y₁ - κ0) - log z₀| ≤ 2

/- **L3.5(4)(a)** `lemma_3_5_4a` is in `Sec3/Lemma354a.lean`. -/

/-- **L3.5(4)(b)** unconditional upper bound, for every modulus. -/
theorem lemma_3_5_4b (hBT : BrunTitchmarsh) (hPNT : PNTWithError) : EvParams fun P =>
    ∀ y₁ u₀ z₀ R mAP u' : ℕ, AP4Hyp P y₁ u₀ z₀ mAP →
      1 ≤ u' → u' ≤ 2 * u₀ → 1 ≤ R →
      let H : ℝ := 2 * mAP * R
      6 * mAP * (z₀ / H) ≤ ((y₁ : ℝ) / 2) ^ (u' + 1) → H ≤ z₀ / 2 →
      avgW y₁ u₀ z₀ mAP R ≤
        20 * sqrt u₀ * (u' + 1) * (3 * (u' + 1) * log y₁) ^ u' * nu z₀ y₁ u₀ := by
  sorry

end IntegerFactorization
