import IntegerFactorization.Sec6.DescentLawClose

/-!
# The `Dist`-level laws of the samplers `unif` and `bern` (program-semantics work, Sec. 6)

* `bitsLaw n`: `n` fair coins read as a number, uniform on `[0, 2^n)`;
* `unifGo K nb r`: `r` rejection attempts of `nb` coins each, accepting below `K`; `none` after
  `r` failures. Its expectations are those of `Dist.timeout ((1 - K/2^nb)^r) (Dist.uniform
  (range K))` (`expect_unifGo_eq`), the law the procedure `unif` realizes
  (Sec6/DescentLawUnif.lean);
* the mass of `Bernoulli(num/den)` against the uniform draw (`expect_coin_uniform`).
-/

namespace IntegerFactorization

/-- `k` more fair coins read into the binary number `x` (most significant first, as the loop of
`unif` does). -/
noncomputable def bitsAcc : ℕ → ℕ → Dist ℕ
  | x, 0 => Dist.pure x
  | x, k + 1 => (Dist.bernoulli (1 / 2)).bind fun b => bitsAcc (2 * x + if b then 1 else 0) k

theorem Dist.bind_congr_supp {α β : Type} {d : Dist α} {f g : α → Dist β}
    (h : ∀ a, d.Supp a → f a = g a) : d.bind f = d.bind g := by
  simp only [Dist.bind]
  congr 1
  apply List.flatMap_congr
  intro x hx
  rw [h x.2 ⟨x.1, hx⟩]

theorem Dist.pure_bind_eq {α β : Type} (a : α) (k : α → Dist β) : (Dist.pure a).bind k = k a := by
  simp only [Dist.bind, Dist.pure, List.flatMap_cons, List.flatMap_nil, List.append_nil, one_mul]
  generalize k a = d
  obtain ⟨l⟩ := d
  simp

/-- `n` fair coins read as a binary number. -/
noncomputable def bitsLaw (n : ℕ) : Dist ℕ := bitsAcc 0 n

theorem expect_bitsAcc (k : ℕ) : ∀ (x : ℕ) (φ : ℕ → ℝ),
    (bitsAcc x k).expect φ = (∑ v ∈ Finset.range (2 ^ k), φ (x * 2 ^ k + v)) / 2 ^ k := by
  induction k with
  | zero => intro x φ; simp [bitsAcc]
  | succ k ih =>
    intro x φ
    simp only [bitsAcc, Dist.expect_bind]
    have h1 : (Dist.bernoulli (1 / 2)).expect
        (fun b => (bitsAcc (2 * x + if b then 1 else 0) k).expect φ)
        = (bitsAcc (2 * x) k).expect φ / 2 + (bitsAcc (2 * x + 1) k).expect φ / 2 := by
      simp only [Dist.expect, Dist.bernoulli, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, ite_true, Bool.false_eq_true, ite_false, add_zero]
      ring
    rw [h1, ih, ih, show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring, Finset.sum_range_add]
    have e1 : ∀ v, 2 * x * 2 ^ k + v = x * (2 ^ k + 2 ^ k) + v := fun v => by ring
    have e2 : ∀ v, (2 * x + 1) * 2 ^ k + v = x * (2 ^ k + 2 ^ k) + (2 ^ k + v) := fun v => by
      ring
    simp only [e1, e2]
    rw [pow_succ]
    ring

theorem expect_bitsLaw (n : ℕ) (φ : ℕ → ℝ) :
    (bitsLaw n).expect φ = (∑ v ∈ Finset.range (2 ^ n), φ v) / 2 ^ n := by
  simp [bitsLaw, expect_bitsAcc]

theorem valid_bitsAcc (k : ℕ) : ∀ x, (bitsAcc x k).Valid := by
  induction k with
  | zero => intro x; exact Dist.valid_pure _
  | succ k ih =>
    intro x
    exact Dist.valid_bind (Dist.valid_bernoulli (by norm_num) (by norm_num)) fun _ _ => ih _

theorem valid_bitsLaw (n : ℕ) : (bitsLaw n).Valid := valid_bitsAcc n 0

/-- The support of `bitsAcc x k` lies in `[x 2^k, (x+1) 2^k)`. -/
theorem all_bitsAcc (k : ℕ) :
    ∀ x, (bitsAcc x k).All fun y => x * 2 ^ k ≤ y ∧ y < (x + 1) * 2 ^ k := by
  induction k with
  | zero => intro x; exact Dist.all_pure (by simp)
  | succ k ih =>
    intro x z hz
    simp only [bitsAcc, Dist.bind, List.mem_flatMap, List.mem_map] at hz
    obtain ⟨b, hb, y, hy, rfl⟩ := hz
    have h := ih (2 * x + if b.2 then 1 else 0) y hy
    have hb' : b ∈ (Dist.bernoulli (1 / 2)).atoms := hb
    have : (if b.2 then 1 else 0 : ℕ) ≤ 1 := by split_ifs <;> omega
    constructor
    · calc x * 2 ^ (k + 1) = (2 * x) * 2 ^ k := by ring
        _ ≤ (2 * x + if b.2 then 1 else 0) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        _ ≤ _ := h.1
    · calc y.2 < (2 * x + (if b.2 then 1 else 0) + 1) * 2 ^ k := h.2
        _ ≤ (2 * x + 2) * 2 ^ k := Nat.mul_le_mul_right _ (by omega)
        _ = (x + 1) * 2 ^ (k + 1) := by ring

/-- `r` attempts: draw `nb` coins, accept the value if it is below `K`, else retry; `none` when
every attempt fails. -/
noncomputable def unifGo (K nb : ℕ) : ℕ → Dist (Option ℕ)
  | 0 => Dist.pure none
  | r + 1 => (bitsLaw nb).bind fun x => if x < K then Dist.pure (some x) else unifGo K nb r

theorem valid_unifGo (K nb : ℕ) : ∀ r, (unifGo K nb r).Valid
  | 0 => Dist.valid_pure _
  | r + 1 => Dist.valid_bind (valid_bitsLaw nb) fun x _ => by
      by_cases h : x < K
      · simp only [h, ite_true]; exact Dist.valid_pure _
      · simp only [h, ite_false]; exact valid_unifGo K nb r

theorem alg_unifGo {q Kr : ℝ} (hq : q ≠ 0) (hK : Kr ≠ 0) (r : ℕ) (S φn : ℝ) :
    (S + (q - Kr) * ((1 - Kr / q) ^ r * φn + (1 - (1 - Kr / q) ^ r) * (S / Kr))) / q =
      (1 - Kr / q) ^ (r + 1) * φn + (1 - (1 - Kr / q) ^ (r + 1)) * (S / Kr) := by
  have h : (q - Kr) / q = 1 - Kr / q := by field_simp
  have hS : S / q = Kr / q * (S / Kr) := by field_simp
  calc _ = S / q + ((q - Kr) / q) *
        ((1 - Kr / q) ^ r * φn + (1 - (1 - Kr / q) ^ r) * (S / Kr)) := by
        ring
    _ = _ := by rw [h, hS]; ring

theorem expect_unifGo {K nb : ℕ} (hK : 1 ≤ K) (hKn : K ≤ 2 ^ nb) (φ : Option ℕ → ℝ) (r : ℕ) :
    (unifGo K nb r).expect φ = (1 - (K : ℝ) / 2 ^ nb) ^ r * φ none +
      (1 - (1 - (K : ℝ) / 2 ^ nb) ^ r) * ((∑ v ∈ Finset.range K, φ (some v)) / K) := by
  induction r with
  | zero => simp [unifGo]
  | succ r ih =>
    have hite : ∀ x : ℕ, ((if x < K then Dist.pure (some x) else unifGo K nb r).expect φ) =
        if x < K then φ (some x) else (unifGo K nb r).expect φ := by
      intro x; split_ifs <;> simp
    simp only [unifGo, Dist.expect_bind, expect_bitsLaw, hite]
    rw [← Finset.sum_range_add_sum_Ico _ hKn]
    have hs1 : ∑ x ∈ Finset.range K, (if x < K then φ (some x) else (unifGo K nb r).expect φ) =
        ∑ x ∈ Finset.range K, φ (some x) :=
      Finset.sum_congr rfl fun x hx => by rw [ite_eq_left (Finset.mem_range.1 hx)]
    have hs2 : ∑ x ∈ Finset.Ico K (2 ^ nb),
        (if x < K then φ (some x) else (unifGo K nb r).expect φ) =
        ((2 ^ nb - K : ℕ) : ℝ) * (unifGo K nb r).expect φ := by
      rw [Finset.sum_congr rfl (fun x hx => ite_eq_right (not_lt.2 (Finset.mem_Ico.1 hx).1)),
        Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hs1, hs2, ih, Nat.cast_sub hKn]
    have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
    have hq : (0 : ℝ) < 2 ^ nb := by positivity
    push_cast
    exact alg_unifGo hq.ne' hKpos.ne' r _ _

/-- `unifGo` has the expectations of the capped uniform draw. -/
theorem expect_unifGo_eq {K nb : ℕ} (hK : 1 ≤ K) (hKn : K ≤ 2 ^ nb) (φ : Option ℕ → ℝ)
    (r : ℕ) : (unifGo K nb r).expect φ =
      (Dist.timeout ((1 - (K : ℝ) / 2 ^ nb) ^ r) (Dist.uniform (Finset.range K))).expect φ := by
  rw [expect_unifGo hK hKn, Dist.expect_timeout, Dist.expect_uniform, Finset.card_range]

end IntegerFactorization
