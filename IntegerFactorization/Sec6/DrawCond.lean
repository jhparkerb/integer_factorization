module

public import IntegerFactorization.Dixon

@[expose] public section

/-!
# §6 Step 3: the draws in `{1, …, N−1}` conditioned on their unit pattern

Step 3 of Definition 6.1 (PDF p. 45, `paper.txt:3727-3730`) draws `z_m ∼ Unif({1, …, N−1})`,
returns `gcd(z_m, N)` if it exceeds `1`, and otherwise stores `z_m ∈ G_N`. Lemma 5.3 is stated
for `z_m ∼ Unif(G_N)`. The proof of Theorem 1.1, Step 3 (PDF p. 47, `paper.txt:3893-3898`),
passes from one to the other by conditioning on the unit-indicator vector
`u := (1_{gcd(z_m, N) = 1})_{m=1}^{M_cap}`, with `m₀ := min({m ≤ M_cap : u_m = 0} ∪ {M_cap + 1})`:
"conditioned on `u`, the residues `z₁, …, z_{m₀−1}` are exact i.i.d. samples from `Unif(G_N)`".
That statement is `Phase.cond_units_prefix`.

A draw `z_m ∈ {1, …, N−1}` is represented by `k ∈ Fin (N − 1)` with `z_m = k + 1` (as in
`Phase.Blind.zval`), so `Unif({1, …, N−1})` is `uniformOn univ` on `Fin (N − 1)`. Indices are
`0`-based: `prefixLen u`, the index of the first non-unit (or `M`), is the paper's `m₀ − 1`, the
length of `z₁, …, z_{m₀−1}`. The trial coins `ω′` of Steps 3–4 are a separate argument of the
phase, drawn independently of the `z_m`; the law of the `z_m` given `ω′` is the law below.
-/

namespace IntegerFactorization

namespace Phase

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {N M : ℕ}

/-- The residue mod `N` of the draw `k + 1 ∈ {1, …, N−1}`. -/
def zres (k : Fin (N - 1)) : ZMod N := (((k : ℕ) + 1 : ℕ) : ZMod N)

/-- The unit-indicator vector `u_m = 1_{gcd(z_m, N) = 1}` of the draws `z_m = k_m + 1`. -/
def unitPattern (z : Fin M → Fin (N - 1)) : Fin M → Bool :=
  fun m => decide (Nat.gcd ((z m : ℕ) + 1) N = 1)

/-- The `0`-based index of the first `m` with `u_m = 0`, or `M` if there is none: the paper's
`m₀ − 1`, the length of the prefix `z₁, …, z_{m₀−1}`. -/
def prefixLen (u : Fin M → Bool) : ℕ :=
  Nat.find (⟨M, Or.inl rfl⟩ : ∃ j, j = M ∨ ∃ h : j < M, u ⟨j, h⟩ = false)

theorem prefixLen_le (u : Fin M → Bool) : prefixLen u ≤ M :=
  Nat.find_min' _ (Or.inl rfl)

theorem eq_true_of_lt_prefixLen {u : Fin M → Bool} (j : Fin M) (h : (j : ℕ) < prefixLen u) :
    u j = true := by
  have := Nat.find_min (⟨M, Or.inl rfl⟩ : ∃ j, j = M ∨ ∃ h : j < M, u ⟨j, h⟩ = false) h
  by_contra hj
  exact this (Or.inr ⟨j.2, by simpa using hj⟩)

theorem eq_false_at_prefixLen {u : Fin M → Bool} (h : prefixLen u < M) :
    u ⟨prefixLen u, h⟩ = false := by
  rcases Nat.find_spec (⟨M, Or.inl rfl⟩ : ∃ j, j = M ∨ ∃ h : j < M, u ⟨j, h⟩ = false) with
    h' | ⟨_, h'⟩
  · exact absurd h' (by unfold prefixLen at h; omega)
  · exact h'

open Classical in
/-- A residue as a unit (`1` if it is not one). -/
noncomputable def unitOf (x : ZMod N) : (ZMod N)ˣ := if h : IsUnit x then h.unit else 1

theorem coe_unitOf {x : ZMod N} (h : IsUnit x) : (unitOf x : ZMod N) = x := by
  simp [unitOf, h]

/-- The residues `z₁, …, z_{m₀−1}` (the draws before the first non-unit) as elements of `G_N`. -/
noncomputable def unitPrefix (u : Fin M → Bool) (z : Fin M → Fin (N - 1)) :
    Fin (prefixLen u) → (ZMod N)ˣ :=
  fun i => unitOf (zres (z (Fin.castLE (prefixLen_le u) i)))

theorem isUnit_zres_iff (hN : 1 < N) (k : Fin (N - 1)) :
    IsUnit (zres k) ↔ Nat.gcd ((k : ℕ) + 1) N = 1 := by
  have : NeZero N := ⟨by omega⟩
  exact ZMod.isUnit_iff_coprime _ _

/-- The draw `k ∈ Fin (N − 1)` with `k + 1 ≡ t`. -/
def codeU (hN : 1 < N) (t : (ZMod N)ˣ) : Fin (N - 1) :=
  ⟨(t : ZMod N).val - 1, by have : NeZero N := ⟨by omega⟩; have := ZMod.val_lt (t : ZMod N); omega⟩

theorem zres_codeU (hN : 1 < N) (t : (ZMod N)ˣ) : zres (codeU hN t) = t := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.2 (by omega)
  have h0 : (t : ZMod N).val ≠ 0 := by rw [Ne, ZMod.val_eq_zero]; exact t.ne_zero
  simp only [zres, codeU]
  rw [show (t : ZMod N).val - 1 + 1 = (t : ZMod N).val by omega, ZMod.natCast_zmod_val]

theorem codeU_zres (hN : 1 < N) (k : Fin (N - 1)) (h : IsUnit (zres k)) :
    codeU hN (unitOf (zres k)) = k := by
  have : NeZero N := ⟨by omega⟩
  ext
  simp only [codeU]
  rw [coe_unitOf h, zres, ZMod.val_natCast, Nat.mod_eq_of_lt (by have := k.2; omega)]
  omega

open Classical in
/-- The draws `k` with `k + 1` a unit correspond to `G_N`: exactly one has `unitOf (k + 1) = t`. -/
theorem card_unitCodes_eq_one (hN : 1 < N) (t : (ZMod N)ˣ) :
    (univ.filter fun k : Fin (N - 1) => IsUnit (zres k) ∧ unitOf (zres k) = t).card = 1 := by
  rw [card_eq_one]
  refine ⟨codeU hN t, ?_⟩
  ext k
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨hu, rfl⟩; exact (codeU_zres hN k hu).symm
  · rintro rfl
    have := zres_codeU hN t
    refine ⟨by rw [this]; exact t.isUnit, ?_⟩
    ext; rw [coe_unitOf (by rw [this]; exact t.isUnit), this]

open Classical in
theorem card_unitCodes (hN : 1 < N) [NeZero N] :
    (univ.filter fun k : Fin (N - 1) => IsUnit (zres k)).card = Fintype.card (ZMod N)ˣ := by
  rw [← card_univ]
  refine card_nbij' (fun k => unitOf (zres k)) (codeU hN) (fun _ _ => mem_coe.2 (mem_univ _))
    (fun t _ => ?_) (fun k hk => ?_) (fun t _ => ?_)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and]
    rw [zres_codeU]; exact t.isUnit
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hk
    exact codeU_zres hN k hk
  · ext; rw [coe_unitOf (by rw [zres_codeU]; exact t.isUnit), zres_codeU]

/-- `∏_{j < M} (c if j < L else 1) = c^L` for `L ≤ M`. -/
theorem prod_ite_lt_eq_pow {α : Type*} [CommMonoid α] {L : ℕ} (hLM : L ≤ M) (c : α) :
    ∏ j : Fin M, (if (j : ℕ) < L then c else 1) = c ^ L := by
  rw [prod_ite, prod_const_one, mul_one, prod_const]
  congr 1
  have : (univ.filter fun j : Fin M => (j : ℕ) < L) = univ.map (Fin.castLEEmb hLM) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map, Fin.castLEEmb_apply]
    constructor
    · intro h; exact ⟨⟨j, h⟩, by ext; simp⟩
    · rintro ⟨i, rfl⟩; simp
  rw [this, card_map, card_univ, Fintype.card_fin]

/-- **The conditioning of Step 3** (proof of Theorem 1.1, Step 3, PDF p. 47,
`paper.txt:3893-3898`). Let `z₁, …, z_M` be drawn independently from `Unif({1, …, N−1})`, let
`u := (1_{gcd(z_m, N) = 1})_m` be their unit-indicator vector and `m₀` the first index with
`u_{m₀} = 0` (`M + 1` if none). Conditioned on `u` (any value `u` takes), the residues
`z₁, …, z_{m₀−1}` are exact i.i.d. samples from `Unif(G_N)`: the law of `(z₁, …, z_{m₀−1})`
under the draws conditioned on the event `unitPattern z = u` is the product of `m₀ − 1` copies
of `Unif(G_N)`. -/
theorem cond_units_prefix (hN : 1 < N) (u : Fin M → Bool)
    (hu : ∃ z : Fin M → Fin (N - 1), unitPattern z = u) :
    ((Measure.pi fun _ : Fin M => uniformOn (Set.univ : Set (Fin (N - 1))))[|
        {z | unitPattern z = u}]).map (unitPrefix u) =
      Measure.pi fun _ : Fin (prefixLen u) => uniformOn (Set.univ : Set (ZMod N)ˣ) := by
  classical
  have : NeZero N := ⟨by omega⟩
  set L := prefixLen u with hL
  have hLM : L ≤ M := prefixLen_le u
  -- the event `unitPattern z = u` is the product of the per-coordinate events `b j`
  set b : Fin M → Finset (Fin (N - 1)) :=
    fun j => univ.filter fun k => decide (Nat.gcd ((k : ℕ) + 1) N = 1) = u j with hb
  set F := Fintype.piFinset b with hF
  have hsetF : {z : Fin M → Fin (N - 1) | unitPattern z = u} = (F : Set (Fin M → Fin (N - 1))) := by
    ext z; simp [hF, hb, unitPattern, funext_iff]
  refine (Measure.ext_iff_singleton.2 fun t => ?_)
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton t)]
  -- the right side: `|G_N|^{-L}`
  have hR : (Measure.pi fun _ : Fin L => uniformOn (Set.univ : Set (ZMod N)ˣ)) {t} =
      ((Fintype.card (ZMod N)ˣ : ℝ≥0∞) ^ L)⁻¹ := by
    rw [← Set.univ_pi_singleton, Measure.pi_pi]
    simp only [uniformOn_univ, Measure.count_singleton, prod_const, card_univ, Fintype.card_fin]
    rw [one_div, ENNReal.inv_pow]
  rw [hR]
  -- the left side, in counts
  set S := univ.filter fun z : Fin M → Fin (N - 1) => unitPrefix u z = t with hS
  have hsetS : unitPrefix u ⁻¹' {t} = (S : Set (Fin M → Fin (N - 1))) := by
    ext z; simp [hS]
  rw [hsetF, hsetS, pi_uniformOn_cond]
  set a : Fin M → Finset (Fin (N - 1)) := fun j =>
    if h : (j : ℕ) < L then (b j).filter fun k => unitOf (zres k) = t ⟨j, h⟩ else b j with ha
  have hFS : F ∩ S = Fintype.piFinset a := by
    ext z
    simp only [hF, hS, ha, mem_inter, Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hz, hzt⟩ j
      split_ifs with h
      · refine mem_filter.2 ⟨hz j, ?_⟩
        rw [← hzt]; rfl
      · exact hz j
    · intro hz
      refine ⟨fun j => ?_, funext fun i => ?_⟩
      · have := hz j; split_ifs at this
        · exact (mem_filter.1 this).1
        · exact this
      · have := hz (Fin.castLE hLM i)
        simp only [Fin.val_castLE, show (i : ℕ) < L from i.2, ↓reduceDIte] at this
        have h2 := (mem_filter.1 this).2
        exact h2
  -- per coordinate: `|b j| = |G_N|^{[j < L]} |a j|`
  have hcoord : ∀ j : Fin M,
      (b j).card = (if (j : ℕ) < L then Fintype.card (ZMod N)ˣ else 1) * (a j).card := by
    intro j
    by_cases h : (j : ℕ) < L
    · have hu' : u j = true := eq_true_of_lt_prefixLen j h
      have hbj : b j = univ.filter fun k : Fin (N - 1) => IsUnit (zres k) := by
        ext k; simp [hb, hu', isUnit_zres_iff hN]
      have haj : a j = univ.filter fun k : Fin (N - 1) =>
          IsUnit (zres k) ∧ unitOf (zres k) = t ⟨j, h⟩ := by
        simp only [ha, h, ↓reduceDIte, hbj, filter_filter]
      have h1 : (a j).card = 1 := by rw [haj]; convert card_unitCodes_eq_one hN (t ⟨j, h⟩)
      rw [h1, mul_one, hbj]
      simp only [h, ↓reduceIte]
      convert card_unitCodes hN
    · simp [ha, h]
  have hFcard : F.card = Fintype.card (ZMod N)ˣ ^ L * (F ∩ S).card := by
    rw [hF, hFS, Fintype.card_piFinset, Fintype.card_piFinset, ← prod_ite_lt_eq_pow hLM,
      ← prod_mul_distrib]
    exact prod_congr rfl fun j _ => hcoord j
  have hFpos : 0 < F.card := by
    obtain ⟨z, hz⟩ := hu
    exact card_pos.2 ⟨z, by rw [← mem_coe, ← hsetF]; exact hz⟩
  have hFS0 : (F ∩ S).card ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hFcard; omega
  rw [hFcard]
  push_cast
  rw [← one_mul (((F ∩ S).card : ℕ) : ℝ≥0∞), ← mul_assoc, mul_one,
    ENNReal.mul_div_mul_right _ _ (by exact_mod_cast hFS0) (ENNReal.natCast_ne_top _), one_div]

/-- `cond_units_prefix` in counts: for any set `X` of prefixes, the draws with unit pattern `u`
whose prefix lies in `X`, times `|G_N|^{m₀−1}`, are `|X|` times the draws with unit pattern
`u`. -/
theorem card_unitPrefix_mem (hN : 1 < N) (u : Fin M → Bool)
    (hu : ∃ z : Fin M → Fin (N - 1), unitPattern z = u)
    (X : Finset (Fin (prefixLen u) → (ZMod N)ˣ)) [NeZero N] :
    (univ.filter fun z : Fin M → Fin (N - 1) => unitPattern z = u ∧ unitPrefix u z ∈ X).card *
        Fintype.card (ZMod N)ˣ ^ prefixLen u =
      X.card * (univ.filter fun z : Fin M → Fin (N - 1) => unitPattern z = u).card := by
  classical
  have e := congrArg (fun μ => μ (X : Set (Fin (prefixLen u) → (ZMod N)ˣ)))
    (cond_units_prefix hN u hu)
  rw [Measure.map_apply (measurable_of_countable _) X.measurableSet] at e
  set F := univ.filter fun z : Fin M → Fin (N - 1) => unitPattern z = u with hF
  set S := univ.filter fun z : Fin M → Fin (N - 1) => unitPrefix u z ∈ X with hS
  have hsetF : {z : Fin M → Fin (N - 1) | unitPattern z = u} = (F : Set (Fin M → Fin (N - 1))) := by
    ext z; simp [hF]
  have hsetS : unitPrefix u ⁻¹' (X : Set (Fin (prefixLen u) → (ZMod N)ˣ)) =
      (S : Set (Fin M → Fin (N - 1))) := by
    ext z; simp [hS]
  rw [hsetF, hsetS, pi_uniformOn_cond, ← cond_univ (μ := Measure.pi fun _ : Fin (prefixLen u) =>
      uniformOn (Set.univ : Set (ZMod N)ˣ)),
    ← (coe_univ (α := Fin (prefixLen u) → (ZMod N)ˣ)), pi_uniformOn_cond, univ_inter,
    card_univ, Fintype.card_fun, Fintype.card_fin] at e
  have hFS : F ∩ S = univ.filter fun z : Fin M → Fin (N - 1) =>
      unitPattern z = u ∧ unitPrefix u z ∈ X := by
    ext z; simp [hF, hS]
  rw [hFS] at e
  have hF0 : (F.card : ℝ≥0∞) ≠ 0 := by
    obtain ⟨z, hz⟩ := hu
    exact_mod_cast (card_pos.2 ⟨z, by simp [hF, hz]⟩).ne'
  have hG0 : ((Fintype.card (ZMod N)ˣ ^ prefixLen u : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (pow_pos Fintype.card_pos _).ne'
  rw [ENNReal.div_eq_div_iff hG0 (ENNReal.natCast_ne_top _) hF0 (ENNReal.natCast_ne_top _)] at e
  have e' : ((Fintype.card (ZMod N)ˣ ^ prefixLen u *
      (univ.filter fun z : Fin M → Fin (N - 1) => unitPattern z = u ∧ unitPrefix u z ∈ X).card :
        ℕ) : ℝ≥0∞) = ((F.card * X.card : ℕ) : ℝ≥0∞) := by
    rw [Nat.cast_mul, Nat.cast_mul]; exact e
  have := Nat.cast_injective (R := ℝ≥0∞) e'
  rw [mul_comm, this, mul_comm]

end Phase

end IntegerFactorization
