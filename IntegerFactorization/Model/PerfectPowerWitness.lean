module

public import IntegerFactorization.PrimSteps

@[expose] public section

/-!
# `perfectPower` derived from the core primitives `mul`, `add` and `divmod`

`DetPrimitives.perfectPower` (the perfect-power check, §2.1) is a field of `DetPrimitives`, and
the witness `detPrimitives` realizes it by a `Classical.choice` oracle. This file shows that the
field is not an independent assumption: `DetPrimitives.perfectPowerC` computes a value meeting the
field's spec from `mul`, `add` and `divmod` only (comparisons, `min` and the loop counters
themselves are free control; the binary-search midpoint `(lo+hi)/2` is a charged `add` then a
charged `divmod _ 2`), and `DetPrimitives.detB_perfectPowerC` proves its cost,
`O((lg n)⁵)` time and `O(lg n)` space. The field's time `O((lg n)⁴)` is tighter by one factor
`lg n`; the derivation does not reach it (see the theorem).

* `powClampC k N b` is `min (bᵏ) (N + 1)` by `k` multiplications, each followed by the free clamp
  at `N + 1`; every operand and product stays below `(N + 1)²`, so a multiplication costs
  `O((lg N)²)` and the space is `O(lg N)`, whatever `k` is.
* `krootC k N` is the binary search (as `csqrtC`) for the `r` with `(r - 1)ᵏ < N ≤ rᵏ`, testing
  `N ≤ midᵏ` by the clamped power.
* `isKthPowerC k N` returns `r` when `rᵏ = N` (the only candidate), else `none`.
* `perfectPowerC n` runs `isKthPowerC` over `k = 2, …, lg n` and keeps the first hit.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

namespace PerfectPower

/-! ### Pure values -/

/-- `bᵏ` clamped at `N + 1`. -/
def powClampV (k N : ℕ) (b : ℤ) : ℤ := min (b ^ k) ((N : ℤ) + 1)

/-- One pass of the clamped power: `acc ← min (acc · b) (N + 1)`. -/
def powClampG (N : ℕ) (b : ℤ) (_ : Unit) (acc : ℤ) : ℤ := min (acc * b) ((N : ℤ) + 1)

theorem min_mul_clamp {N : ℕ} {b : ℤ} (hb : 0 ≤ b) (j : ℕ) :
    min (min (b ^ j) ((N : ℤ) + 1) * b) ((N : ℤ) + 1) = min (b ^ (j + 1)) ((N : ℤ) + 1) := by
  have hN : (0 : ℤ) ≤ N := Int.natCast_nonneg N
  rcases hb.eq_or_lt with h0 | hpos
  · subst h0
    rcases j with _ | j
    · simp
    · simp
  · have hb1 : 1 ≤ b := hpos
    rcases le_total (b ^ j) ((N : ℤ) + 1) with h | h
    · rw [min_eq_left h, pow_succ]
    · rw [min_eq_right h]
      have h1 : (N : ℤ) + 1 ≤ ((N : ℤ) + 1) * b := by nlinarith
      have h2 : b ^ j ≤ b ^ (j + 1) := by
        rw [pow_succ]; nlinarith [pow_nonneg hb j]
      rw [min_eq_right h1, min_eq_right (h.trans h2)]

theorem powClampV_foldl (N : ℕ) {b : ℤ} (hb : 0 ≤ b) :
    ∀ (n j : ℕ) (acc : ℤ), acc = powClampV j N b →
      (List.replicate n ()).foldl (fun s x => powClampG N b x s) acc = powClampV (j + n) N b
  | 0, j, acc, h => h
  | n + 1, j, acc, h => by
    rw [List.replicate_succ, List.foldl_cons]
    have := powClampV_foldl N hb n (j + 1) (powClampG N b () acc) (by
      rw [h]; exact min_mul_clamp hb j)
    rwa [Nat.add_right_comm] at this

theorem powClampV_bounds (k N : ℕ) {b : ℤ} (hb : 0 ≤ b) :
    0 ≤ powClampV k N b ∧ powClampV k N b ≤ (N : ℤ) + 1 :=
  ⟨le_min (pow_nonneg hb k) (by positivity), min_le_right _ _⟩

/-- The clamped power compares with `N` as the power does. -/
theorem le_powClampV_iff (k N : ℕ) (b : ℤ) : (N : ℤ) ≤ powClampV k N b ↔ (N : ℤ) ≤ b ^ k := by
  unfold powClampV
  rw [le_min_iff]
  constructor
  · exact fun h => h.1
  · exact fun h => ⟨h, by omega⟩

/-- The clamped power equals `N` exactly when the power does. -/
theorem powClampV_eq_iff (k N : ℕ) (b : ℤ) : powClampV k N b = (N : ℤ) ↔ b ^ k = (N : ℤ) := by
  unfold powClampV
  generalize b ^ k = x
  omega

/-- `⌈ᵏ√N⌉` by `f` bisection steps on the bracket `(lo, hi)` (kept once `hi ≤ lo + 1`). -/
def krootStep (k N : ℕ) (s : ℤ × ℤ) : ℤ × ℤ :=
  if s.2 ≤ s.1 + 1 then s else
    if (N : ℤ) ≤ ((s.1 + s.2) / 2) ^ k then (s.1, (s.1 + s.2) / 2)
    else ((s.1 + s.2) / 2, s.2)

/-- The root bracket after `f` bisection steps from `(lo, hi)`: its upper end. -/
def krootR (k N f : ℕ) (lo hi : ℤ) : ℤ :=
  ((List.replicate f ()).foldl (fun s _ => krootStep k N s) (lo, hi)).2

/-- The bisection invariant after `j` of `L` steps. -/
def KInv (k N L j : ℕ) (s : ℤ × ℤ) : Prop :=
  0 ≤ s.1 ∧ s.1 < s.2 ∧ s.1 ^ k < (N : ℤ) ∧ (N : ℤ) ≤ s.2 ^ k ∧ s.2 ≤ (N : ℤ) ∧
    s.2 - s.1 ≤ 2 ^ (L - j)

theorem kInv_step {k N L j : ℕ} (hj : j < L) {s : ℤ × ℤ} (h : KInv k N L j s) :
    KInv k N L (j + 1) (krootStep k N s) := by
  obtain ⟨lo, hi⟩ := s
  obtain ⟨h0, hlt, hlo, hhi, hN, hw⟩ := h
  simp only at h0 hlt hlo hhi hN hw
  have hp : (2 : ℤ) ^ (L - j) = 2 * 2 ^ (L - (j + 1)) := by
    rw [← pow_succ']; congr 1; omega
  have hp1 : (1 : ℤ) ≤ 2 ^ (L - (j + 1)) := one_le_pow₀ (by norm_num)
  unfold krootStep
  simp only
  split_ifs with h1 h2
  · exact ⟨h0, hlt, hlo, hhi, hN, by omega⟩
  · exact ⟨h0, by omega, hlo, h2, by omega, by omega⟩
  · exact ⟨by omega, by omega, lt_of_not_ge h2, hhi, hN, by omega⟩

theorem kInv_foldl {k N L : ℕ} :
    ∀ (n j : ℕ) (s : ℤ × ℤ), j + n ≤ L → KInv k N L j s →
      KInv k N L (j + n) ((List.replicate n ()).foldl (fun s _ => krootStep k N s) s)
  | 0, j, s, _, h => h
  | n + 1, j, s, hn, h => by
    rw [List.replicate_succ, List.foldl_cons]
    have := kInv_foldl n (j + 1) (krootStep k N s) (by omega) (kInv_step (by omega) h)
    rwa [Nat.add_right_comm] at this

/-- The initial bracket `(0, N)` of the search. -/
theorem kInv_init {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) :
    KInv k N (lg N) 0 (0, (N : ℤ)) := by
  refine ⟨le_rfl, by show (0 : ℤ) < N; omega, ?_, ?_, le_rfl, ?_⟩
  · show (0 : ℤ) ^ k < N
    rw [zero_pow (by omega)]; omega
  · show (N : ℤ) ≤ (N : ℤ) ^ k
    exact le_self_pow₀ (by omega) (by omega)
  · show (N : ℤ) - 0 ≤ 2 ^ (lg N - 0)
    have h1 : N < 2 ^ N.size := Nat.lt_size_self N
    have h2 : 2 ^ N.size ≤ 2 ^ lg N := Nat.pow_le_pow_right (by norm_num) (le_max_right 1 _)
    have : N ≤ 2 ^ lg N := by omega
    rw [Nat.sub_zero, sub_zero]
    exact_mod_cast this

/-- At the end of the search `r = hi` is the least integer with `N ≤ rᵏ`: `1 ≤ r ≤ N`,
`(r - 1)ᵏ < N ≤ rᵏ`. -/
theorem krootR_spec {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) :
    1 ≤ krootR k N (lg N) 0 N ∧ krootR k N (lg N) 0 N ≤ N ∧
      (krootR k N (lg N) 0 N - 1) ^ k < N ∧ (N : ℤ) ≤ krootR k N (lg N) 0 N ^ k := by
  have h := kInv_foldl (k := k) (N := N) (L := lg N) (lg N) 0 (0, (N : ℤ)) (by omega)
    (kInv_init hk hN)
  rw [zero_add] at h
  obtain ⟨h0, hlt, hlo, hhi, hN', hw⟩ := h
  have hw' : ((List.replicate (lg N) ()).foldl (fun s _ => krootStep k N s) (0, (N : ℤ))).2 -
      ((List.replicate (lg N) ()).foldl (fun s _ => krootStep k N s) (0, (N : ℤ))).1 ≤ 1 := by
    simpa using hw
  unfold krootR
  set s := (List.replicate (lg N) ()).foldl (fun s _ => krootStep k N s) (0, (N : ℤ))
  have e : s.2 - 1 = s.1 := by omega
  refine ⟨by omega, hN', ?_, hhi⟩
  rw [e]; exact hlo

/-- `lg N ≥ 2` for `N ≥ 2`. -/
theorem two_le_lg {N : ℕ} (hN : 2 ≤ N) : 2 ≤ lg N := by
  have : 1 < N.size := Nat.lt_size.mpr (by simpa using hN)
  exact le_trans this (le_max_right _ _)

theorem bits_le_of_natAbs_le {x : ℤ} {m : ℕ} (h : x.natAbs ≤ m) : Sized.bits x ≤ 2 * lg m := by
  show x.natAbs.size + 1 ≤ _
  have := (Nat.size_le_size h).trans (le_max_right 1 m.size)
  have := one_le_lg m
  unfold lg at *
  omega

theorem ilg_le_of_natAbs_le {x : ℤ} {m : ℕ} (h : x.natAbs ≤ m) : ilg x ≤ lg m := lg_mono h

/-- `lg ((N + 1)²) ≤ 4 lg N` for `N ≥ 2`. -/
theorem lg_succ_sq_le {N : ℕ} (hN : 2 ≤ N) : lg ((N + 1) ^ 2) ≤ 4 * lg N := by
  have h1 : (N + 1) ^ 2 ≤ (N ^ 2) ^ 2 := by
    have : N + 1 ≤ N ^ 2 := by nlinarith
    exact Nat.pow_le_pow_left this 2
  calc lg ((N + 1) ^ 2) ≤ lg ((N ^ 2) ^ 2) := lg_mono h1
    _ ≤ 2 * lg (N ^ 2) := lg_sq_le _
    _ ≤ 2 * (2 * lg N) := Nat.mul_le_mul_left _ (lg_sq_le N)
    _ = 4 * lg N := by ring

/-- The pure value of the exactness test at `k` (`isKthPowerC`): `some r` when the least `r` with
`N ≤ rᵏ` has `rᵏ = N`, else `none`. -/
def isKthV (k N : ℕ) : Option ℤ :=
  if krootR k N (lg N) 0 N ^ k = (N : ℤ) then some (krootR k N (lg N) 0 N) else none

/-- `isKthV` is exact: `some r` is a root with `0 ≤ r ≤ N`; `none` means that no `m ≥ 0` has
`mᵏ = N`. (If `m ^ k = N` then `m` is the least `r` with `N ≤ rᵏ`: `(r - 1)ᵏ < N = mᵏ` gives
`r ≤ m`, and `N ≤ rᵏ` gives `m ≤ r`.) -/
theorem isKthV_spec {k N : ℕ} (hk : 1 ≤ k) (hN : 2 ≤ N) :
    (∀ r, isKthV k N = some r → 0 ≤ r ∧ r ≤ N ∧ r ^ k = (N : ℤ)) ∧
      (isKthV k N = none → ∀ m : ℤ, 0 ≤ m → m ^ k ≠ (N : ℤ)) := by
  obtain ⟨hr1, hrN, hlo, hhi⟩ := krootR_spec (k := k) hk hN
  set r := krootR k N (lg N) 0 N with hr
  have hk0 : k ≠ 0 := by omega
  constructor
  · intro r' h
    unfold isKthV at h
    split_ifs at h with he
    · obtain rfl := Option.some.inj h
      exact ⟨by omega, hrN, he⟩
  · intro h m hm hmk
    unfold isKthV at h
    split_ifs at h with he
    have h1 : m ≤ r := by
      by_contra hc
      have : r ^ k < m ^ k := pow_lt_pow_left₀ (by omega) (by omega) hk0
      omega
    have h2 : r ≤ m := by
      by_contra hc
      have : m ^ k ≤ (r - 1) ^ k := pow_le_pow_left₀ hm (by omega) k
      omega
    have : m = r := le_antisymm h1 h2
    apply he
    rw [← hr, ← this]
    exact hmk

theorem bits_isKthV_le (k N : ℕ) (hk : 1 ≤ k) (hN : 2 ≤ N) :
    Sized.bits (isKthV k N) ≤ 1 + 2 * lg N := by
  rcases h : isKthV k N with _ | r
  · show 1 + 0 ≤ _
    omega
  · obtain ⟨h0, hrN, -⟩ := (isKthV_spec hk hN).1 r h
    have := bits_le_of_natAbs_le (x := r) (m := N) (by omega)
    show 1 + Sized.bits r ≤ _
    omega

/-! ### (d) The outer loop over `k` -/

/-- One pass of the outer loop on `k`: keep a found pair, else try `k`. -/
def ppStepV (n k : ℕ) (s : Option (ℕ × ℕ)) : Option (ℕ × ℕ) :=
  match s with
  | some _ => s
  | none => (isKthV k n).map fun r => (r.toNat, k)

/-- The outer-loop invariant before the pass on `y`: no `k ∈ [2, y)` has a `k`-th root of `n`
(while nothing is found), and a found pair is a perfect-power witness of bounded size. -/
def PPInv (n L y : ℕ) (s : Option (ℕ × ℕ)) : Prop :=
  2 ≤ y ∧ (s = none → ∀ k m : ℕ, 2 ≤ k → k < y → m ^ k ≠ n) ∧
    ∀ m k, s = some (m, k) → 2 ≤ k ∧ m ^ k = n ∧ m ≤ n ∧ k ≤ L

theorem ppInv_step {n y : ℕ} (hn : 2 ≤ n) (hy : y ≤ lg n) {s : Option (ℕ × ℕ)}
    (h : PPInv n (lg n) y s) : PPInv n (lg n) (y + 1) (ppStepV n y s) := by
  obtain ⟨hy2, h1, h2⟩ := h
  rcases s with _ | p
  · unfold ppStepV
    rcases hK : isKthV y n with _ | r
    · have hs := (isKthV_spec (k := y) (N := n) (by omega) hn).2 hK
      refine ⟨by omega, fun _ k m hk2 hk3 => ?_, by simp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk3 with hlt | rfl
      · exact h1 rfl k m hk2 hlt
      · intro hm
        exact hs (m : ℤ) (by positivity) (by exact_mod_cast hm)
    · obtain ⟨h0, hrn, hrk⟩ := (isKthV_spec (k := y) (N := n) (by omega) hn).1 r hK
      have hm : (r.toNat : ℤ) = r := Int.toNat_of_nonneg h0
      have hpk : r.toNat ^ y = n := by
        have : ((r.toNat ^ y : ℕ) : ℤ) = (n : ℤ) := by push_cast; rw [hm]; exact hrk
        exact_mod_cast this
      refine ⟨by omega, by simp, ?_⟩
      intro m k hmk
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmk
      obtain ⟨rfl, rfl⟩ := hmk
      exact ⟨hy2, hpk, hpk ▸ Nat.le_self_pow (by omega) _, hy⟩
  · exact ⟨by omega, fun h => by simp [ppStepV] at h, h2⟩

theorem ppInv_foldl {n : ℕ} (hn : 2 ≤ n) :
    ∀ (m y : ℕ) (s : Option (ℕ × ℕ)), y + m ≤ lg n + 1 → PPInv n (lg n) y s →
      PPInv n (lg n) (y + m) ((List.range' y m).foldl (fun s y => ppStepV n y s) s)
  | 0, y, s, _, h => h
  | m + 1, y, s, hm, h => by
    rw [List.range'_succ, List.foldl_cons]
    have := ppInv_foldl hn m (y + 1) (ppStepV n y s) (by omega) (ppInv_step hn (by omega) h)
    rwa [Nat.add_right_comm] at this

/-- A perfect power `mᵏ = n` (`k ≥ 2`, `n ≥ 2`) has `k ≤ lg n`. -/
theorem le_lg_of_pow_eq {m k n : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (h : m ^ k = n) : k ≤ lg n := by
  have hm : 2 ≤ m := by
    rcases m with _ | _ | m
    · rw [zero_pow (by omega)] at h; omega
    · rw [zero_add, one_pow] at h; omega
    · omega
  have h2 : 2 ^ k ≤ n := h ▸ Nat.pow_le_pow_left hm k
  have : k < n.size := Nat.lt_size.mpr h2
  exact (le_max_right 1 _).trans' this.le

end PerfectPower

namespace DetPrimitives

open PerfectPower

variable (prim : DetPrimitives)

/-- Every `O(·)` of §2.1 has constant `C ≥ 2`: `mul 1 1` must fit its result (`2` bits) in
`C · max (ilg 1) (ilg 1) = C` cells. (Restated in the modpow derivation's file too; each
derivation stays self-contained.) -/
theorem pp_two_le_C : 2 ≤ prim.C := by
  have h := (prim.mul 1 1).fits
  simpa [Sized.bits, ilg, lg] using h

/-! ### (a) The clamped power -/

/-- One pass of the clamped power: `acc ← min (acc · b) (N + 1)`; the product is a `mul`, the
clamp is free. -/
noncomputable def powClampStep (N : ℕ) (b : ℤ) (_ : Unit) (acc : ℤ) : Comp ℤ :=
  (prim.mul acc b).run >>=ᶜ fun p => Comp.pure (min p ((N : ℤ) + 1))

/-- `min (bᵏ) (N + 1)` by `k` passes from `1`, built from `mul` only. -/
noncomputable def powClampC (k N : ℕ) (b : ℤ) : Comp ℤ :=
  Comp.iterate (prim.powClampStep N b) (List.replicate k ()) 1

theorem detB_powClampStep (N : ℕ) {b acc : ℤ} (hb0 : 0 ≤ b) (hbN : b ≤ N) (ha0 : 0 ≤ acc)
    (haN : acc ≤ (N : ℤ) + 1) :
    Comp.DetB (prim.powClampStep N b () acc) (powClampG N b () acc)
      (prim.C * lg ((N + 1) ^ 2) ^ 2) (prim.C * lg ((N + 1) ^ 2)) := by
  have hsq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hacc : ilg acc ≤ lg ((N + 1) ^ 2) := ilg_le_of_natAbs_le (by omega)
  have hb : ilg b ≤ lg ((N + 1) ^ 2) := ilg_le_of_natAbs_le (by omega)
  have hmax : max (ilg acc) (ilg b) ≤ lg ((N + 1) ^ 2) := max_le hacc hb
  have h1 := (prim.mul acc b).detB
  have hf := (prim.mul acc b).fits
  have hT : prim.C * ilg acc * ilg b ≤ prim.C * lg ((N + 1) ^ 2) ^ 2 := by
    calc prim.C * ilg acc * ilg b ≤ prim.C * lg ((N + 1) ^ 2) * lg ((N + 1) ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hacc) hb
      _ = _ := by ring
  have hS : prim.C * max (ilg acc) (ilg b) ≤ prim.C * lg ((N + 1) ^ 2) :=
    Nat.mul_le_mul_left _ hmax
  exact h1.bind_le (f := fun p => Comp.pure (min p ((N : ℤ) + 1))) (Comp.detB_pure _)
    (by simpa using hT) (max_le hS (by simpa using hf.trans hS))

/-- **The clamped power**: `min (bᵏ) (N + 1)` for `0 ≤ b ≤ N`, in time `≤ 16 k C (lg N)²` and
space `≤ 8 C lg N`, for every `k`. -/
theorem detB_powClampC (k N : ℕ) (hN : 2 ≤ N) {b : ℤ} (hb0 : 0 ≤ b) (hbN : b ≤ N) :
    Comp.DetB (prim.powClampC k N b) (powClampV k N b)
      (16 * k * prim.C * lg N ^ 2) (8 * prim.C * lg N) := by
  have hC := prim.pp_two_le_C
  have hL := one_le_lg N
  have hℓ := lg_succ_sq_le hN
  have hsq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  set ℓ := lg ((N + 1) ^ 2) with hℓdef
  have hit := Comp.DetB.iterate (step := prim.powClampStep N b) (powClampG N b)
    (fun j acc => acc = powClampV j N b) k (prim.C * ℓ ^ 2) (2 * prim.C * ℓ)
    (fun j x acc _ hI => by
      have hbd := powClampV_bounds j N hb0
      subst hI
      refine ⟨?_, prim.C * ℓ, prim.detB_powClampStep N hb0 hbN hbd.1 hbd.2, ?_⟩
      · exact min_mul_clamp hb0 j
      · have := bits_le_of_natAbs_le (x := powClampV j N b) (m := (N + 1) ^ 2)
          (by have := hbd.1; omega)
        nlinarith)
    (List.replicate k ()) 0 1 (by simp) (by simp [powClampV])
  have hfin := powClampV_foldl N hb0 k 0 1 (by simp [powClampV])
  rw [zero_add] at hfin
  rw [List.length_replicate] at hit
  rw [hfin] at hit
  refine hit.mono ?_ ?_
  · calc k * (prim.C * ℓ ^ 2) ≤ k * (prim.C * (4 * lg N) ^ 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓ 2))
      _ = 16 * k * prim.C * lg N ^ 2 := by ring
  · calc 2 * prim.C * ℓ ≤ 2 * prim.C * (4 * lg N) := Nat.mul_le_mul_left _ hℓ
      _ = 8 * prim.C * lg N := by ring

/-! ### (b) The `k`-th root by bisection -/

/-- One pass of the bisection for the least `r` with `N ≤ rᵏ` on the bracket `(lo, hi)`:
`mid = (lo + hi) div 2` by `add` and `divmod`, the clamped power `midᵏ` by `mul`, and the bracket
becomes `(lo, mid)` or `(mid, hi)`; a finished bracket (`hi ≤ lo + 1`) is kept, at no cost. The
comparisons are free. -/
noncomputable def krootPass (k N : ℕ) (_ : Unit) (s : ℤ × ℤ) : Comp (ℤ × ℤ) :=
  if s.2 ≤ s.1 + 1 then Comp.pure s else
  (prim.add s.1 s.2).run >>=ᶜ fun t => (prim.divmod t 2 (by norm_num)).run >>=ᶜ fun qr =>
  prim.powClampC k N qr.1 >>=ᶜ fun pw =>
    Comp.pure (if (N : ℤ) ≤ pw then (s.1, qr.1) else (qr.1, s.2))

/-- The bisection with `f` passes from `(lo, hi)`; the result is the final `hi`. -/
noncomputable def krootC (k N f : ℕ) (lo hi : ℤ) : Comp ℤ :=
  Comp.iterate (prim.krootPass k N) (List.replicate f ()) (lo, hi) >>=ᶜ fun s => Comp.pure s.2

set_option maxHeartbeats 800000 in
theorem detB_krootPass (k N : ℕ) (hk : 1 ≤ k) (hN : 2 ≤ N) {s : ℤ × ℤ} (h0 : 0 ≤ s.1)
    (hlt : s.1 < s.2) (hhi : s.2 ≤ N) :
    Comp.DetB (prim.krootPass k N () s) (krootStep k N s)
      (21 * k * prim.C * lg N ^ 2) (11 * prim.C * lg N) := by
  obtain ⟨lo, hi⟩ := s
  simp only at h0 hlt hhi
  unfold krootPass
  simp only
  by_cases hfin : hi ≤ lo + 1
  · rw [ite_eq_left hfin]
    have : krootStep k N (lo, hi) = (lo, hi) := ite_eq_left hfin
    rw [this]
    exact (Comp.detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  · rw [ite_eq_right hfin]
    have hC := prim.pp_two_le_C
    have hL2 := two_le_lg hN
    set L := lg N with hLdef
    have hlo : ilg lo ≤ L := ilg_le_of_natAbs_le (by omega)
    have hhi' : ilg hi ≤ L := ilg_le_of_natAbs_le (by omega)
    have hmax1 : max (ilg lo) (ilg hi) ≤ L := max_le hlo hhi'
    have h1 := (prim.add lo hi).detB
    have f1 := (prim.add lo hi).fits
    have hA : prim.C * max (ilg lo) (ilg hi) ≤ prim.C * L := Nat.mul_le_mul_left _ hmax1
    have hN2 : 2 * N ≤ N ^ 2 := by nlinarith
    have ht : ilg (lo + hi) ≤ 2 * L :=
      (ilg_le_of_natAbs_le (m := N ^ 2) (by omega)).trans (lg_sq_le N)
    have h2l : ilg (2 : ℤ) ≤ 2 * L :=
      (ilg_le_of_natAbs_le (m := N) (by show 2 ≤ N; exact hN)).trans (by omega)
    have hmax2 : max (ilg (lo + hi)) (ilg (2 : ℤ)) ≤ 2 * L := max_le ht h2l
    have h2 := (prim.divmod (lo + hi) 2 (by norm_num)).detB
    have f2 := (prim.divmod (lo + hi) 2 (by norm_num)).fits
    have hD : prim.C * max (ilg (lo + hi)) (ilg (2 : ℤ)) ≤ prim.C * (2 * L) :=
      Nat.mul_le_mul_left _ hmax2
    have hD2 : prim.C * max (ilg (lo + hi)) (ilg (2 : ℤ)) ^ 2 ≤ prim.C * (2 * L) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmax2 2)
    have hmid0 : 0 ≤ (lo + hi) / 2 := by omega
    have hmidN : (lo + hi) / 2 ≤ (N : ℤ) := by omega
    have hp := prim.detB_powClampC k N hN hmid0 hmidN
    have hpwb := powClampV_bounds k N hmid0
    have hpwbits : Sized.bits (powClampV k N ((lo + hi) / 2)) ≤ 8 * L := by
      have hsq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      have := bits_le_of_natAbs_le (x := powClampV k N ((lo + hi) / 2)) (m := (N + 1) ^ 2)
        (by omega)
      have := lg_succ_sq_le hN
      omega
    have hCLpos : 0 ≤ prim.C * L := Nat.zero_le _
    have hCL1 : prim.C * L ≤ prim.C * L ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) L)
    have hk1 : prim.C * L ^ 2 ≤ k * (prim.C * L ^ 2) := Nat.le_mul_of_pos_left _ hk
    have D3 : Comp.DetB (prim.powClampC k N ((lo + hi) / 2) >>=ᶜ fun pw =>
        Comp.pure (if (N : ℤ) ≤ pw then (lo, (lo + hi) / 2) else ((lo + hi) / 2, hi)))
        (if (N : ℤ) ≤ powClampV k N ((lo + hi) / 2) then (lo, (lo + hi) / 2)
          else ((lo + hi) / 2, hi))
        (16 * k * prim.C * L ^ 2) (8 * prim.C * L) :=
      hp.bind_le (f := fun pw =>
        Comp.pure (if (N : ℤ) ≤ pw then (lo, (lo + hi) / 2) else ((lo + hi) / 2, hi)))
        (Comp.detB_pure _) (by simpa using le_rfl)
        (max_le le_rfl (by simp only [add_zero]; nlinarith))
    have D2 : Comp.DetB ((prim.divmod (lo + hi) 2 (by norm_num)).run >>=ᶜ fun qr =>
        prim.powClampC k N qr.1 >>=ᶜ fun pw =>
        Comp.pure (if (N : ℤ) ≤ pw then (lo, qr.1) else (qr.1, hi)))
        (if (N : ℤ) ≤ powClampV k N ((lo + hi) / 2) then (lo, (lo + hi) / 2)
          else ((lo + hi) / 2, hi))
        (4 * prim.C * L ^ 2 + 16 * k * prim.C * L ^ 2) (10 * prim.C * L) :=
      h2.bind_le (f := fun qr => prim.powClampC k N qr.1 >>=ᶜ fun pw =>
        Comp.pure (if (N : ℤ) ≤ pw then (lo, qr.1) else (qr.1, hi))) D3
        (Nat.add_le_add (hD2.trans (le_of_eq (by ring))) le_rfl)
        (max_le (by linarith [hD, hCLpos]) (by linarith [f2.trans hD, hCLpos]))
    have D1 := h1.bind_le (f := fun t => (prim.divmod t 2 (by norm_num)).run >>=ᶜ fun qr =>
        prim.powClampC k N qr.1 >>=ᶜ fun pw =>
        Comp.pure (if (N : ℤ) ≤ pw then (lo, qr.1) else (qr.1, hi))) D2
        (t := 21 * k * prim.C * L ^ 2) (s := 11 * prim.C * L)
        (by linarith [hA, hCL1, hk1])
        (max_le (by linarith [hA, hCLpos]) (by linarith [f1.trans hA, hCLpos]))
    refine D1.of_eq ?_
    have hiff := le_powClampV_iff k N ((lo + hi) / 2)
    unfold krootStep
    simp only [ite_eq_right hfin, hiff]

/-- **The `k`-th root by bisection**: `lg N` passes from `(0, N)` return `krootR`, in time
`≤ 21 k C (lg N)³` and space `≤ 13 C lg N`. -/
theorem detB_krootC (k N : ℕ) (hk : 1 ≤ k) (hN : 2 ≤ N) :
    Comp.DetB (prim.krootC k N (lg N) 0 N) (krootR k N (lg N) 0 N)
      (lg N * (21 * k * prim.C * lg N ^ 2)) (13 * prim.C * lg N) := by
  have hC := prim.pp_two_le_C
  have hL2 := two_le_lg hN
  have hS : ∀ (j : ℕ) (s : ℤ × ℤ), KInv k N (lg N) j s →
      Sized.bits s + 11 * prim.C * lg N ≤ 13 * prim.C * lg N := by
    intro j s hs
    obtain ⟨lo, hi⟩ := s
    obtain ⟨h0, hlt, -, -, hhi, -⟩ := hs
    simp only at h0 hlt hhi
    have a1 := bits_le_of_natAbs_le (x := lo) (m := N) (by omega)
    have a2 := bits_le_of_natAbs_le (x := hi) (m := N) (by omega)
    have : Sized.bits (lo, hi) = Sized.bits lo + Sized.bits hi := rfl
    nlinarith
  have hit := Comp.DetB.iterate (step := prim.krootPass k N) (fun _ s => krootStep k N s)
    (KInv k N (lg N)) (lg N) (21 * k * prim.C * lg N ^ 2) (13 * prim.C * lg N)
    (fun j x s hj hI => ⟨kInv_step hj hI, 11 * prim.C * lg N,
      prim.detB_krootPass k N hk hN hI.1 hI.2.1 hI.2.2.2.2.1, hS j s hI⟩)
    (List.replicate (lg N) ()) 0 (0, (N : ℤ)) (by simp) (kInv_init hk hN)
  rw [List.length_replicate] at hit
  have hfin := kInv_foldl (k := k) (N := N) (L := lg N) (lg N) 0 (0, (N : ℤ)) (by omega)
    (kInv_init hk hN)
  rw [zero_add] at hfin
  obtain ⟨h0, hlt, -, -, hhi, -⟩ := hfin
  set v := (List.replicate (lg N) ()).foldl (fun s _ => krootStep k N s) (0, (N : ℤ)) with hv
  have a1 := bits_le_of_natAbs_le (x := v.1) (m := N) (by omega)
  have a2 := bits_le_of_natAbs_le (x := v.2) (m := N) (by omega)
  have hb : Sized.bits v = Sized.bits v.1 + Sized.bits v.2 := rfl
  have hCL : 2 * lg N ≤ prim.C * lg N := Nat.mul_le_mul_right _ hC
  exact hit.bind_le (f := fun s => Comp.pure s.2) (Comp.detB_pure _)
    (t := lg N * (21 * k * prim.C * lg N ^ 2)) (s := 13 * prim.C * lg N) (by simp)
    (max_le le_rfl (by simp only [add_zero]; nlinarith))

/-! ### (c) Exactness at `k` -/

/-- `some r` if the least `r` with `N ≤ rᵏ` has `rᵏ = N`, else `none`; the equality is tested on
the clamped power. -/
noncomputable def isKthPowerC (k N : ℕ) : Comp (Option ℤ) :=
  prim.krootC k N (lg N) 0 N >>=ᶜ fun r => prim.powClampC k N r >>=ᶜ fun pw =>
    Comp.pure (if pw = (N : ℤ) then some r else none)

theorem detB_isKthPowerC (k N : ℕ) (hk : 1 ≤ k) (hN : 2 ≤ N) :
    Comp.DetB (prim.isKthPowerC k N) (isKthV k N)
      (lg N * (21 * k * prim.C * lg N ^ 2) + 16 * k * prim.C * lg N ^ 2) (13 * prim.C * lg N) := by
  have hC := prim.pp_two_le_C
  have hL2 := two_le_lg hN
  obtain ⟨hr1, hrN, -, -⟩ := krootR_spec (k := k) hk hN
  set r := krootR k N (lg N) 0 N with hr
  have hr0 : 0 ≤ r := by omega
  have hp := prim.detB_powClampC k N hN hr0 hrN
  have hpw : Comp.DetB (prim.powClampC k N r >>=ᶜ fun pw =>
      Comp.pure (if pw = (N : ℤ) then some r else none)) (isKthV k N)
      (16 * k * prim.C * lg N ^ 2) (8 * prim.C * lg N) := by
    refine (hp.bind_le (f := fun pw => Comp.pure (if pw = (N : ℤ) then some r else none))
      (Comp.detB_pure _) (by simp) ?_).of_eq ?_
    · refine max_le le_rfl ?_
      simp only [add_zero]
      have hpwb := powClampV_bounds k N hr0
      have hsq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h1 := bits_le_of_natAbs_le (x := powClampV k N r) (m := (N + 1) ^ 2) (by omega)
      have h2 := lg_succ_sq_le hN
      have hL := one_le_lg N
      nlinarith
    · unfold isKthV
      simp only [powClampV_eq_iff]
      rw [← hr]
  have hk' := prim.detB_krootC k N hk hN
  have hCL : 2 * lg N ≤ prim.C * lg N := Nat.mul_le_mul_right _ hC
  refine hk'.bind_le (f := fun r => prim.powClampC k N r >>=ᶜ fun pw =>
    Comp.pure (if pw = (N : ℤ) then some r else none)) hpw le_rfl ?_
  refine max_le le_rfl ?_
  have a := bits_le_of_natAbs_le (x := r) (m := N) (by omega)
  nlinarith

/-- One pass of the outer loop: a found pair is kept; otherwise `isKthPowerC k n`, and a root
`r` becomes the pair `(r, k)`. -/
noncomputable def ppStep (n k : ℕ) (s : Option (ℕ × ℕ)) : Comp (Option (ℕ × ℕ)) :=
  match s with
  | some _ => Comp.pure s
  | none => prim.isKthPowerC k n >>=ᶜ fun o => Comp.pure (o.map fun r => (r.toNat, k))

/-- **The perfect-power check from `mul`, `add` and `divmod`**: `isKthPowerC k n` for
`k = 2, …, lg n`, keeping the first hit. -/
noncomputable def perfectPowerC (n : ℕ) (_hn : 2 ≤ n) : Comp (Option (ℕ × ℕ)) :=
  Comp.iterate (prim.ppStep n) (List.range' 2 (lg n - 1)) none

theorem detB_ppStep {n y : ℕ} (hn : 2 ≤ n) (hy2 : 2 ≤ y) (hy : y ≤ lg n)
    (s : Option (ℕ × ℕ)) :
    Comp.DetB (prim.ppStep n y s) (ppStepV n y s) (37 * prim.C * lg n ^ 4)
      (13 * prim.C * lg n) := by
  have hC := prim.pp_two_le_C
  have hL2 := two_le_lg hn
  rcases s with _ | p
  · have hk := prim.detB_isKthPowerC y n (by omega) hn
    have hb := bits_isKthV_le y n (by omega) hn
    have hCL : 2 * lg n ≤ prim.C * lg n := Nat.mul_le_mul_right _ hC
    unfold ppStep ppStepV
    refine (hk.bind_le (f := fun o => Comp.pure (o.map fun r => (r.toNat, y)))
      (Comp.detB_pure _) (t := 37 * prim.C * lg n ^ 4) (s := 13 * prim.C * lg n) ?_ ?_)
    · -- time
      have e1 : y * (prim.C * lg n ^ 2) ≤ lg n * (prim.C * lg n ^ 2) :=
        Nat.mul_le_mul_right _ hy
      have e2 : lg n * (prim.C * lg n ^ 2) ≤ prim.C * lg n ^ 3 := by
        apply le_of_eq; ring
      have e3 : prim.C * lg n ^ 2 ≤ prim.C * lg n ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
      have e4 : prim.C * lg n ^ 3 ≤ prim.C * lg n ^ 4 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by norm_num))
      have e5 : lg n * (21 * y * prim.C * lg n ^ 2) ≤
          21 * (lg n * (lg n * (prim.C * lg n ^ 2))) := by
        nlinarith [Nat.mul_le_mul_left (lg n) e1]
      simp only [add_zero]
      nlinarith
    · refine max_le le_rfl ?_
      simp only [add_zero]
      nlinarith
  · unfold ppStep ppStepV
    exact (Comp.detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)

/-- **`perfectPower` from `mul`, `add` and `divmod`.** `perfectPowerC n` returns a value meeting
the spec of the field `DetPrimitives.perfectPower` (`none` exactly when `n` is not a perfect
power; a `some (m, k)` is a witness `k ≥ 2`, `mᵏ = n`), in time `≤ 37 C (lg n)⁵` and space
`≤ 20 C lg n`. The field's time is `C (lg n)⁴`: the derivation is one factor `lg n` slower
(`lg n` values of `k`, each `lg n` bisection passes of a clamped power costing `k lg²n`). -/
theorem detB_perfectPowerC (n : ℕ) (hn : 2 ≤ n) :
    ∃ v : Option (ℕ × ℕ),
      Comp.DetB (prim.perfectPowerC n hn) v (37 * prim.C * lg n ^ 5) (20 * prim.C * lg n) ∧
      (v = none ↔ ¬ ∃ m k, 2 ≤ k ∧ m ^ k = n) ∧
      (∀ m k, v = some (m, k) → 2 ≤ k ∧ m ^ k = n) := by
  have hC := prim.pp_two_le_C
  have hL2 := two_le_lg hn
  have hinit : PPInv n (lg n) 2 none := ⟨le_rfl, fun _ k m _ hk => by omega, by simp⟩
  have hS : ∀ (y : ℕ) (s : Option (ℕ × ℕ)), PPInv n (lg n) y s →
      Sized.bits s + 13 * prim.C * lg n ≤ 20 * prim.C * lg n := by
    intro y s hs
    have hCL : 2 * lg n ≤ prim.C * lg n := Nat.mul_le_mul_right _ hC
    rcases s with _ | ⟨m, k⟩
    · show 1 + 0 + _ ≤ _
      nlinarith
    · obtain ⟨-, -, hmn, hkL⟩ := hs.2.2 m k rfl
      have a1 : m.size ≤ lg n := (Nat.size_le_size hmn).trans (le_max_right 1 _)
      have a2 : k.size ≤ lg n := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hkL
      show 1 + ((m.size + 1) + (k.size + 1)) + _ ≤ _
      nlinarith
  have hit := Comp.DetB.iterate_range' (step := prim.ppStep n) (ppStepV n) (PPInv n (lg n))
    (lg n + 1) (37 * prim.C * lg n ^ 4) (20 * prim.C * lg n)
    (fun y s hy hI => ⟨ppInv_step hn (by omega) hI, 13 * prim.C * lg n,
      prim.detB_ppStep hn hI.1 (by omega) s, hS y s hI⟩)
    (lg n - 1) 2 none (by omega) hinit
  have hfin := ppInv_foldl hn (lg n - 1) 2 none (by omega) hinit
  set v := (List.range' 2 (lg n - 1)).foldl (fun s y => ppStepV n y s) none with hv
  obtain ⟨-, hnone, hsome⟩ := hfin
  refine ⟨v, ?_, ?_, fun m k h => (hsome m k h).imp_right fun h' => h'.1⟩
  · refine hit.mono ?_ le_rfl
    calc (lg n - 1) * (37 * prim.C * lg n ^ 4) ≤ lg n * (37 * prim.C * lg n ^ 4) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = 37 * prim.C * lg n ^ 5 := by ring
  · constructor
    · intro h ⟨m, k, hk, hm⟩
      exact hnone h k m hk (by have := le_lg_of_pow_eq hn hk hm; omega) hm
    · intro h
      rcases hv' : v with _ | ⟨m, k⟩
      · rfl
      · exfalso
        obtain ⟨hk, hm, -⟩ := hsome m k hv'
        exact h ⟨m, k, hk, hm⟩

end DetPrimitives

end IntegerFactorization
