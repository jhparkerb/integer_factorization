import IntegerFactorization.Sec6.LapSampler

/-!
# Lemma 4.2(2): the sampler's cost class (PDF pp. 29–30)

Lemma 4.2(2) (PDF p. 29): "There is a uniform zero-error Las Vegas Turing machine outputting
`c̃ ∈ L̃_N ∩ B̃` with law `P_alg` … in expected time and deterministic space `(ln N)^{O(1)}`."

The proof (PDF p. 30) composes steps whose costs it states: "Draw `U ∈ 2^{−4P}ℤ ∩ [0,1)` from
`4P` fair bits"; the
binary search "(time `(ln N)^{O(1)}`, space `O(P)`)"; "apply deterministic `(3/4)`-LLL reduction
(Section 2.1)"; "compute `A_adj := N B_lat⁻¹` … in deterministic `(ln N)^{O(1)}` time and
`O(d³ ln N)` space"; the proposals "Draw `x ∼ Unif(ℤ^{d+1} ∩ B_R⁺)`, compute `y := A_adj(x − c̃₀)`,
`k_j := ⌊(2y_j + N)/(2N)⌋` …, and `c̃ := c̃₀ + B_lat k`", capped at `⌈10(L̂₁+1)²⌉` proposals,
each coordinate draw capped at `⌈10(L̂₁+1)²⌉` attempts (p. 29). The steps the paper is silent on
(`ζ̂`, `m_N`, `r_N`, the basis entries, `η_{d+1}`, `B_R⁺`) are compositions of §2.1 arithmetic
(docs/costs.md §C); `ζ̂` (`Params.zetaComp`) costs time `≤ (6P + 5) C E²` and space
`≤ 12(E+1) + C E` (`Params.detB_zetaComp`).

This file proves the class from the definition of big O, with explicit constants
(`lg = ` bit length, `C = prim.C`, the one constant of the §2.1 primitives):

* `PolyCtx.expTime_lapSampler_le`: expected time `≤ 2^20 (C+1)^3 (lg N)^(C+14)`;
* `PolyCtx.space_lapSampler_le`: space `≤ 2^20 (C+1)^2 (lg N)^(C+8)` on every coin sequence;

for every context covered by the sampler's law theorems (`P.Spec`, `LargeN N`, `C.Hyp`,
`RadiusParams P`). The exponent contains `C` because the paper's stated cost
"`(ln N)^{O(1)}`" of the binary search is charged as `C (lg N)^C`. `A_adj` is computed by
fraction-free Gaussian elimination from §2.1 primitives (`Primitives.detB_aadjC`).

The capped deterministic-time claim of Lemma 4.2(2) ("Capping … runs in deterministic
`(ln N)^{O(1)}` time") is not proved here. Its input, a deterministic time bound for one capped
draw, is available: `Primitives.uniformCapped` and `Primitives.bernoulli` run in time
`≤ T · C lg K` on every coin sequence.

## Method
Every integer the sampler forms is bounded in absolute value by `2^E`, `E = 16 (C+1) (lg N)^5`
(`Ebig`); each §2.1 arithmetic primitive on such operands is charged `≤ C E²` time and `≤ C E`
space. The deterministic steps are tracked by `Comp.DetB c v t s` (value `v`, time `≤ t` and space
`≤ s` on every coin sequence); the loops are overwrite loops (`Comp.iterate`), whose space is the
maximum over passes (`Comp.DetB.iterate`, `Comp.space_iterate_le_idx`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

/-! ### Sizes -/

namespace LapCost

theorem ilg_le_of_lt {a : ℤ} {E : ℕ} (hE : 1 ≤ E) (h : a.natAbs < 2 ^ E) : ilg a ≤ E :=
  max_le hE (Nat.size_le.2 h)

theorem bits_int_le {a : ℤ} {E : ℕ} (h : a.natAbs < 2 ^ E) : Sized.bits a ≤ E + 1 := by
  show a.natAbs.size + 1 ≤ E + 1
  have := Nat.size_le.2 h; omega

theorem bits_nat_le {a : ℕ} {E : ℕ} (h : a < 2 ^ E) : Sized.bits a ≤ E + 1 := by
  show a.size + 1 ≤ E + 1
  have := Nat.size_le.2 h; omega

theorem natAbs_lt_of_bits {a : ℤ} {s : ℕ} (h : Sized.bits a ≤ s) : a.natAbs < 2 ^ s := by
  have h1 : a.natAbs.size + 1 ≤ s := h
  exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem nat_lt_of_bits {a : ℕ} {s : ℕ} (h : Sized.bits a ≤ s) : a < 2 ^ s := by
  have h1 : a.size + 1 ≤ s := h
  exact lt_of_lt_of_le (Nat.lt_size_self _) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem lt_two_pow_lg (n : ℕ) : n < 2 ^ lg n :=
  lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

theorem pow_lt_pow_add {a b : ℕ} (k : ℕ) (h : a < 2 ^ b) : a < 2 ^ (b + k) :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem natAbs_mono {a : ℤ} {e e' : ℕ} (h : a.natAbs < 2 ^ e) (he : e ≤ e') :
    a.natAbs < 2 ^ e' := lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) he)

theorem natAbs_add_lt {a b : ℤ} {e : ℕ} (ha : a.natAbs < 2 ^ e) (hb : b.natAbs < 2 ^ e) :
    (a + b).natAbs < 2 ^ (e + 1) := by
  have := Int.natAbs_add_le a b
  rw [pow_succ]; omega

theorem natAbs_mul_lt {a b : ℤ} {e₁ e₂ : ℕ} (ha : a.natAbs < 2 ^ e₁) (hb : b.natAbs < 2 ^ e₂) :
    (a * b).natAbs < 2 ^ (e₁ + e₂) := by
  rw [Int.natAbs_mul, pow_add]
  exact Nat.mul_lt_mul'' ha hb

theorem natAbs_natCast_lt {a : ℕ} {e : ℕ} (h : a < 2 ^ e) : ((a : ℤ)).natAbs < 2 ^ e := by
  simpa using h

/-- Bits of a vector of entries of at most `b` bits each. -/
theorem bits_vec_le {n : ℕ} {α : Type} [Sized α] {v : Fin n → α} {b : ℕ}
    (h : ∀ i, Sized.bits (v i) ≤ b) : Sized.bits v ≤ n * b := by
  show ∑ i, Sized.bits (v i) ≤ n * b
  calc ∑ i, Sized.bits (v i) ≤ ∑ _i : Fin n, b := Finset.sum_le_sum fun i _ => h i
    _ = n * b := by simp

theorem bits_list_le {α : Type} [Sized α] {l : List α} {b : ℕ}
    (h : ∀ a ∈ l, Sized.bits a ≤ b) : Sized.bits l ≤ l.length * b + 1 := by
  show (l.map Sized.bits).sum + 1 ≤ l.length * b + 1
  have := List.sum_le_length_nsmul (l.map Sized.bits) b (by simpa using h)
  simp only [List.length_map, smul_eq_mul] at this
  omega

end LapCost

open LapCost

/-! ### Loops of deterministic steps with bounded cost (`Comp.DetB`, `PrimSteps.lean`) -/

namespace Comp

variable {α β : Type}

/-- **Space of the overwrite loop with an indexed invariant** (`I k` after `k` passes). -/
theorem space_iterate_le_idx {γ σ : Type} [Sized σ] (step : γ → σ → Comp σ)
    (I : ℕ → σ → Prop) (K : ℕ) (S : ℕ∞)
    (hI : ∀ k x s, k < K → I k s → ∀ ω s', (step x s).out ω = some s' → I (k + 1) s')
    (hS : ∀ k x s, k < K → I k s → ∀ ω, Sized.bits s + (step x s).space ω ≤ S) :
    ∀ (xs : List γ) (k : ℕ) (s : σ), k + xs.length ≤ K → I k s → ∀ ω,
      (Comp.iterate step xs s).space ω ≤ S
  | [], _, s, _, _, ω => by simp [iterate_nil, space, pure]
  | x :: xs, k, s, hk, hs, ω => by
    simp only [List.length_cons] at hk
    rw [space_iterate_cons]
    have h1 := hS k x s (by omega) hs (evens ω)
    rcases hp : step x s (evens ω) with _ | ⟨s', q⟩
    · simp only [space, hp, Option.elim_none, add_top] at h1
      simp [top_le_iff.1 h1]
    · simp only [space, hp, Option.elim_some] at h1
      simp only [Option.elim_some]
      exact max_le h1 (space_iterate_le_idx step I K S hI hS xs (k + 1) s' (by omega)
        (hI k x s (by omega) hs (evens ω) s' (by simp [out, hp])) (odds ω))

/-- **`mapC` with deterministic entries**: `n` entries of time `≤ t`, space `≤ s`, each of at
most `b` bits: time `≤ n t`, space `≤ n b + 1 + max s b` (the list of results so far is the
overwritten state). -/
theorem DetB.mapC [Sized α] {n : ℕ} {f : Fin n → Comp α} {v : Fin n → α} {t s b : ℕ}
    (hf : ∀ i, DetB (f i) (v i) t s) (hb : ∀ i, Sized.bits (v i) ≤ b) :
    DetB (Comp.mapC n f) v (n * t) (n * b + 1 + max s b) := by
  have hit := DetB.iterate (step := mapPass f) (fun i l => l ++ [v i])
    (fun k l => l.length = k ∧ ∀ a ∈ l, Sized.bits a ≤ b) n t (n * b + 1 + max s b)
    (fun k i l hk hl => by
      refine ⟨⟨by simp [hl.1], fun a ha => ?_⟩, max s (Sized.bits (v i) + 0), ?_, ?_⟩
      · rcases List.mem_append.1 ha with ha | ha
        · exact hl.2 a ha
        · rw [List.mem_singleton.1 ha]; exact hb i
      · exact ((hf i).bind (detB_pure (l ++ [v i]))).mono (by simp) le_rfl
      · have h1 := bits_list_le hl.2
        rw [hl.1] at h1
        have h2 : k * b ≤ n * b := Nat.mul_le_mul_right _ hk.le
        have h3 := hb i
        have : max s (Sized.bits (v i) + 0) ≤ max s b := max_le_max le_rfl (by omega)
        omega)
    (List.finRange n) 0 [] (by simp) ⟨rfl, by simp⟩
  have hfold : (List.finRange n).foldl (fun l i => l ++ [v i]) [] = List.ofFn v := by
    rw [foldl_append_map, List.nil_append, List.ofFn_eq_map]
  rw [hfold] at hit
  have hlen : (List.ofFn v).length = n := List.length_ofFn
  have hcont : DetB ((fun l : List α =>
      if h : l.length = n then Comp.pure (fun i => l.get (i.cast h.symm)) else diverge)
      (List.ofFn v)) (fun i : Fin n => (List.ofFn v).get (i.cast hlen.symm)) 0 0 := by
    simp only [dite_eq_left hlen]; exact detB_pure _
  have hb2 := bits_list_le (l := List.ofFn v) (b := b) (fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha; exact hb i)
  rw [hlen] at hb2
  refine ((hit.bind hcont).mono (by simp) ?_).of_out (out_mapC n (fun i ω => (hf i).out ω))
  simp only [add_zero]
  exact max_le le_rfl (by omega)

end Comp

/-! ### The §2.1 arithmetic on operands below `2^E` -/

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

theorem cost_le {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    prim.C * max (ilg a) (ilg b) ^ 2 ≤ prim.C * E ^ 2 ∧ prim.C * max (ilg a) (ilg b) ≤ prim.C * E :=
  ⟨Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le (ilg_le_of_lt hE ha) (ilg_le_of_lt hE hb)) 2),
    Nat.mul_le_mul_left _ (max_le (ilg_le_of_lt hE ha) (ilg_le_of_lt hE hb))⟩

theorem detB_add {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    DetB (prim.add a b).run (a + b) (prim.C * E ^ 2) (prim.C * E) :=
  (prim.add a b).detB.mono (prim.cost_le hE ha hb).1 (prim.cost_le hE ha hb).2

theorem detB_mul {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    DetB (prim.mul a b).run (a * b) (prim.C * E ^ 2) (prim.C * E) :=
  (prim.mul a b).detB.mono (prim.cost_le hE ha hb).1 (prim.cost_le hE ha hb).2

theorem detB_divmod {a b : ℤ} (hb0 : b ≠ 0) {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E)
    (hb : b.natAbs < 2 ^ E) :
    DetB (prim.divmod a b hb0).run (a / b, a % b) (prim.C * E ^ 2) (prim.C * E) :=
  (prim.divmod a b hb0).detB.mono (prim.cost_le hE ha hb).1 (prim.cost_le hE ha hb).2

theorem detB_xgcd {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E)
    (hb : b.natAbs < 2 ^ E) :
    DetB (prim.xgcd a b).run (prim.xgcd a b).val (prim.C * E ^ 2) (prim.C * E) :=
  (prim.xgcd a b).cost.detB.mono (prim.cost_le hE ha hb).1 (prim.cost_le hE ha hb).2

/-- The Bézout coefficient `s` of `xgcd(a, b)` has fewer than `C E` bits (it fits in the
primitive's stated space, `DetCost.fits`). -/
theorem xgcd_s_lt {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E)
    (hb : b.natAbs < 2 ^ E) : (prim.xgcd a b).val.2.1.natAbs < 2 ^ (prim.C * E) := by
  have h1 := (prim.xgcd a b).cost.fits
  have h2 := (prim.cost_le hE ha hb).2
  have h3 : Sized.bits (prim.xgcd a b).val.2.1 ≤ Sized.bits (prim.xgcd a b).val := by
    show _ ≤ Sized.bits (prim.xgcd a b).val.1 + (Sized.bits (prim.xgcd a b).val.2.1 +
      Sized.bits (prim.xgcd a b).val.2.2)
    omega
  exact natAbs_lt_of_bits (by omega)

theorem lt_pow_of_le_mul {x k e n : ℕ} (hx : x ≤ k * 2 ^ e) (hk : k < 2 ^ n) :
    x < 2 ^ (e + n) := by
  rw [pow_add, mul_comm (2 ^ e)]
  exact lt_of_le_of_lt hx (Nat.mul_lt_mul_of_pos_right hk (by positivity))

/-- **`∑ aᵢ bᵢ`** (`dotC`, `n` passes of `mul` and `add`) for `|aᵢ| < 2^{e₁}`, `|bᵢ| < 2^{e₂}`,
`e₁ + e₂ + n + 1 ≤ E`: time `≤ 2n C E²`, space `≤ 2(E+1) + C E`. -/
theorem detB_dotC {n : ℕ} (a b : Fin n → ℤ) {e₁ e₂ E : ℕ} (hE : e₁ + e₂ + n + 1 ≤ E)
    (ha : ∀ i, (a i).natAbs < 2 ^ e₁) (hb : ∀ i, (b i).natAbs < 2 ^ e₂) :
    DetB (prim.dotC n a b) (∑ i, a i * b i) (n * (2 * (prim.C * E ^ 2)))
      (2 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have hit := DetB.iterate (step := prim.dotPass a b) (fun i s => a i * b i + s)
    (fun k s => s.natAbs ≤ k * 2 ^ (e₁ + e₂)) n (2 * (prim.C * E ^ 2))
    (2 * (E + 1) + prim.C * E) (fun k i s hk hs => by
      have hp : (a i * b i).natAbs < 2 ^ (e₁ + e₂) := natAbs_mul_lt (ha i) (hb i)
      have hs' : s.natAbs < 2 ^ (e₁ + e₂ + n) :=
        lt_pow_of_le_mul hs (lt_of_lt_of_le hk (Nat.lt_two_pow_self).le)
      refine ⟨?_, max (prim.C * E) (Sized.bits (a i * b i) + prim.C * E), ?_, ?_⟩
      · have := Int.natAbs_add_le (a i * b i) s
        rw [add_mul, one_mul]; omega
      · exact (prim.detB_mul hE1 (natAbs_mono (ha i) (by omega))
          (natAbs_mono (hb i) (by omega))).bind_le
          (prim.detB_add hE1 (natAbs_mono hp (by omega)) (natAbs_mono hs' (by omega)))
          (by ring_nf; omega) le_rfl
      · have h1 := bits_int_le (natAbs_mono hp (show e₁ + e₂ ≤ E by omega))
        have h2 := bits_int_le (natAbs_mono hs' (show e₁ + e₂ + n ≤ E by omega))
        omega)
    (List.finRange n).reverse 0 0 (by simp) (by simp)
  simp only [List.length_reverse, List.length_finRange] at hit
  exact hit.of_out (prim.out_dotC n a b)

theorem natAbs_sum_mul_lt {n : ℕ} (a b : Fin n → ℤ) {e₁ e₂ : ℕ}
    (ha : ∀ i, (a i).natAbs < 2 ^ e₁) (hb : ∀ i, (b i).natAbs < 2 ^ e₂) :
    (∑ i, a i * b i).natAbs < 2 ^ (e₁ + e₂ + n) := by
  refine lt_pow_of_le_mul ?_ Nat.lt_two_pow_self
  calc (∑ i, a i * b i).natAbs ≤ ∑ i, (a i * b i).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ _i : Fin n, 2 ^ (e₁ + e₂) := Finset.sum_le_sum fun i _ =>
        (natAbs_mul_lt (ha i) (hb i)).le
    _ = n * 2 ^ (e₁ + e₂) := by simp

/-! ### Arithmetic steps: `rdC`, `modC`, `powC` -/

theorem foldl_inv {γ σ : Type} (g : γ → σ → σ) (I : ℕ → σ → Prop) (K : ℕ)
    (h : ∀ k x s, k < K → I k s → I (k + 1) (g x s)) :
    ∀ (xs : List γ) (k : ℕ) (s : σ), k + xs.length ≤ K → I k s →
      I (k + xs.length) (xs.foldl (fun s x => g x s) s)
  | [], k, s, _, hs => by simpa using hs
  | x :: xs, k, s, hk, hs => by
    simp only [List.length_cons] at hk ⊢
    rw [List.foldl_cons, show k + (xs.length + 1) = (k + 1) + xs.length by omega]
    exact foldl_inv g I K h xs (k + 1) (g x s) (by omega) (h k x s (by omega) hs)

theorem two_mul_natAbs_lt {p : ℤ} {e : ℕ} (h : p.natAbs < 2 ^ e) :
    (2 * p).natAbs < 2 ^ (e + 1) := by
  rw [Int.natAbs_mul, pow_succ]
  have : (2 : ℤ).natAbs = 2 := rfl
  rw [this]; omega

theorem two_natAbs_lt {E : ℕ} (hE : 2 ≤ E) : (2 : ℤ).natAbs < 2 ^ E := by
  have : 2 < 2 ^ E := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hE)
  simpa using this

theorem bits_divmod_le {p b : ℤ} {E : ℕ} (hp : p.natAbs < 2 ^ E) (hb0 : 0 < b)
    (hb : b.natAbs < 2 ^ E) : Sized.bits ((p / b, p % b) : ℤ × ℤ) ≤ 2 * (E + 1) := by
  have h1 := bits_int_le (lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs p b) hp)
  have h2 : (p % b).natAbs < 2 ^ E := by
    have := Int.emod_nonneg p hb0.ne'
    have := Int.emod_lt_of_pos p hb0
    omega
  have h3 := bits_int_le h2
  show Sized.bits (p / b) + Sized.bits (p % b) ≤ 2 * (E + 1)
  omega

/-- **`k = ⌊(2p + N)/(2N)⌋`** (`rdC`: two `mul`, one `add`, one `divmod`). -/
theorem detB_rdC (p : ℤ) {N e E : ℕ} (hN : 1 ≤ N) (hp : p.natAbs < 2 ^ e) (hNe : N < 2 ^ e)
    (hE : e + 2 ≤ E) :
    DetB (prim.rdC p N) (roundDiv p N) (4 * (prim.C * E ^ 2)) (5 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have h2 := two_natAbs_lt (show 2 ≤ E by omega)
  have hpE : p.natAbs < 2 ^ E := natAbs_mono hp (by omega)
  have hN' : ((N : ℤ)).natAbs < 2 ^ e := natAbs_natCast_lt hNe
  have hNE : ((N : ℤ)).natAbs < 2 ^ E := natAbs_mono hN' (by omega)
  have h2p : (2 * p).natAbs < 2 ^ (e + 1) := two_mul_natAbs_lt hp
  have hb : (2 * p + N).natAbs < 2 ^ (e + 2) := natAbs_add_lt h2p (natAbs_mono hN' (by omega))
  have hc : (2 * (N : ℤ)).natAbs < 2 ^ (e + 1) := two_mul_natAbs_lt hN'
  have hc0 : (2 * (N : ℤ)) ≠ 0 := by omega
  have b1 := bits_int_le (natAbs_mono h2p (show e + 1 ≤ E by omega))
  have b2 := bits_int_le (natAbs_mono hb hE)
  have b3 := bits_int_le (natAbs_mono hc (show e + 1 ≤ E by omega))
  have b4 := bits_divmod_le (natAbs_mono hb hE) (show (0 : ℤ) < 2 * N by omega)
    (natAbs_mono hc (show e + 1 ≤ E by omega))
  unfold rdC
  refine DetB.bind_le (t₂ := 3 * (prim.C * E ^ 2)) (s₂ := 4 * (E + 1) + prim.C * E)
    (prim.detB_mul hE1 h2 hpE) ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := 2 * (prim.C * E ^ 2)) (s₂ := 3 * (E + 1) + prim.C * E)
    (prim.detB_add hE1 (natAbs_mono h2p (by omega)) hNE) ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := prim.C * E ^ 2) (s₂ := 2 * (E + 1) + prim.C * E)
    (prim.detB_mul hE1 h2 hNE) ?_ (by omega) (by omega)
  simp only [hc0, ↓reduceDIte]
  exact DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_divmod hc0 hE1 (natAbs_mono hb hE)
    (natAbs_mono hc (by omega))) (detB_pure _) (by omega) (by omega)

theorem natAbs_roundDiv_le (p : ℤ) (N : ℕ) : (roundDiv p N).natAbs ≤ (2 * p + N).natAbs :=
  Int.natAbs_ediv_le_natAbs _ _

/-- **`p mod N`** (`modC`: one `divmod`). -/
theorem detB_modC (p : ℤ) {N E : ℕ} (hN : 1 ≤ N) (hE : 1 ≤ E) (hp : p.natAbs < 2 ^ E)
    (hNE : N < 2 ^ E) :
    DetB (prim.modC p N) (p % N) (prim.C * E ^ 2) (2 * (E + 1) + prim.C * E) := by
  have hN0 : (N : ℤ) ≠ 0 := by omega
  have b := bits_divmod_le hp (show (0 : ℤ) < N by omega) (natAbs_natCast_lt hNE)
  unfold modC
  simp only [hN0, ↓reduceDIte]
  exact DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_divmod hN0 hE hp (natAbs_natCast_lt hNE))
    (detB_pure _) (by omega) (by omega)

/-- **`aᵏ`** (`powC`: `k` passes of `mul`). -/
theorem detB_powC (a : ℤ) (k : ℕ) {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E)
    (hpow : ∀ j ≤ k, (a ^ j).natAbs < 2 ^ E) :
    DetB (prim.powC a k) (a ^ k) (k * (prim.C * E ^ 2)) (E + 1 + prim.C * E) := by
  have hit := DetB.iterate (step := prim.powPass a) (fun _ p => p * a) (fun j p => p = a ^ j) k
    (prim.C * E ^ 2) (E + 1 + prim.C * E) (fun j x p hj hp => by
      subst hp
      refine ⟨by ring, prim.C * E, prim.detB_mul hE (hpow j hj.le) ha, ?_⟩
      have := bits_int_le (hpow j hj.le); omega) (List.replicate k ()) 0 1 (by simp) (by simp)
  simp only [List.length_replicate] at hit
  exact hit.of_out (prim.out_powC a k)

end Primitives

/-! ### `m_N` and `r_N` -/

namespace LapCost

theorem five_three_lt (d : ℕ) : 5 + 3 * d < 2 ^ (d + 3) := by
  have := Nat.lt_two_pow_self (n := d)
  rw [pow_add]; omega

/-- A product `c Nᵐ` with `c ≤ 5 + 3d`, `m ≤ d + 1`, `N < 2^L` is below `2^{L(d+1)+d+3}`. -/
theorem lt_big {N L d c m x : ℕ} (hNL : N < 2 ^ L) (hN1 : 1 ≤ N) (hx : x ≤ c * N ^ m)
    (hc : c ≤ 5 + 3 * d) (hm : m ≤ d + 1) : x < 2 ^ (L * (d + 1) + d + 3) := by
  have h1 : N ^ m ≤ N ^ (d + 1) := Nat.pow_le_pow_right hN1 hm
  have h2 : N ^ (d + 1) ≤ 2 ^ (L * (d + 1)) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hNL.le _
  have h3 := five_three_lt d
  have h4 : 0 < 2 ^ (L * (d + 1)) := by positivity
  calc x ≤ c * N ^ m := hx
    _ ≤ (5 + 3 * d) * 2 ^ (L * (d + 1)) := Nat.mul_le_mul hc (h1.trans h2)
    _ < 2 ^ (d + 3) * 2 ^ (L * (d + 1)) := Nat.mul_lt_mul_of_pos_right h3 h4
    _ = 2 ^ (L * (d + 1) + d + 3) := by rw [← pow_add]; ring_nf

end LapCost

namespace PolyCtx

variable (C : PolyCtx) (prim : Primitives)

open _root_.IntegerFactorization.Comp Primitives

/-- The exponent `H = L(d+1) + d + 3` bounding every integer of the Horner evaluation. -/
abbrev Hh (L : ℕ) : ℕ := L * (C.d + 1) + C.d + 3

/-- **Homogeneous Horner** (`hornC`, `k ≤ d` passes of three `mul` and one `add`), from
`|acc| ≤ 5N`, `gp = 1`, for `g₀, g₁ ≤ N < 2^L`, `h̄ᵢ < 3`. -/
theorem detB_hornC {k E L : ℕ} (hk : k ≤ C.d) (hN1 : 1 ≤ C.N) (hNL : C.N < 2 ^ L)
    (hg0 : C.g₀ ≤ C.N) (hg1 : C.g₁ ≤ C.N) (hh : ∀ i, C.hbar i < 3) {acc : ℤ}
    (hacc : acc.natAbs ≤ 5 * C.N) (hE : C.Hh L ≤ E) :
    ∃ F : ℤ, DetB (C.hornC prim k acc 1) F (k * (4 * (prim.C * E ^ 2)))
      (6 * (E + 1) + prim.C * E) ∧ F.natAbs < 2 ^ C.Hh L := by
  set N := C.N
  have hE1 : 1 ≤ E := by simp only [Hh] at hE; omega
  have big : ∀ {c m x : ℕ}, x ≤ c * N ^ m → c ≤ 5 + 3 * C.d → m ≤ C.d + 1 → x < 2 ^ E :=
    fun hx hc hm => lt_of_lt_of_le (lt_big hNL hN1 hx hc hm)
      (Nat.pow_le_pow_right (by norm_num) hE)
  have big' : ∀ {c m x : ℕ}, x ≤ c * N ^ m → c ≤ 5 + 3 * C.d → m ≤ C.d + 1 → x < 2 ^ C.Hh L :=
    fun hx hc hm => lt_big hNL hN1 hx hc hm
  let g : ℕ → ℤ × ℤ → ℤ × ℤ := fun j s =>
    (s.1 * (C.g₀ : ℤ) + (C.hbar j : ℤ) * (s.2 * (C.g₁ : ℤ)), s.2 * (C.g₁ : ℤ))
  let I : ℕ → ℤ × ℤ → Prop := fun i s =>
    s.2.natAbs ≤ N ^ i ∧ s.1.natAbs ≤ (5 + 3 * i) * N ^ (i + 1)
  have step : ∀ i j s, i < k → I i s → I (i + 1) (g j s) ∧
      ∃ sp, DetB (C.hornPass prim j s) (g j s) (4 * (prim.C * E ^ 2)) sp ∧
        Sized.bits s + sp ≤ 6 * (E + 1) + prim.C * E := by
    intro i j s hi hs
    obtain ⟨h2, h1⟩ := hs
    have hgp : (s.2 * (C.g₁ : ℤ)).natAbs ≤ 1 * N ^ (i + 1) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, one_mul, pow_succ]; exact Nat.mul_le_mul h2 hg1
    have hx : (s.1 * (C.g₀ : ℤ)).natAbs ≤ (5 + 3 * i) * N ^ (i + 2) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, show i + 2 = (i + 1) + 1 by omega, pow_succ,
        ← mul_assoc]
      exact Nat.mul_le_mul h1 hg0
    have hy : ((C.hbar j : ℤ) * (s.2 * (C.g₁ : ℤ))).natAbs ≤ 2 * N ^ (i + 2) := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      have : N ^ (i + 1) ≤ N ^ (i + 2) := Nat.pow_le_pow_right hN1 (by omega)
      have := hh j
      calc C.hbar j * (s.2 * (C.g₁ : ℤ)).natAbs ≤ 2 * (1 * N ^ (i + 1)) :=
            Nat.mul_le_mul (by omega) hgp
        _ ≤ 2 * N ^ (i + 2) := by omega
    have hacc' : (g j s).1.natAbs ≤ (5 + 3 * (i + 1)) * N ^ (i + 1 + 1) := by
      have := Int.natAbs_add_le (s.1 * (C.g₀ : ℤ)) ((C.hbar j : ℤ) * (s.2 * (C.g₁ : ℤ)))
      show (s.1 * (C.g₀ : ℤ) + (C.hbar j : ℤ) * (s.2 * (C.g₁ : ℤ))).natAbs ≤ _
      have e : (5 + 3 * (i + 1)) * N ^ (i + 1 + 1) =
          (5 + 3 * i) * N ^ (i + 2) + 3 * N ^ (i + 2) := by ring
      rw [e]; omega
    have hid : i + 2 ≤ C.d + 1 := by omega
    have hic : 5 + 3 * i ≤ 5 + 3 * C.d := by omega
    have hic' : 5 + 3 * (i + 1) ≤ 5 + 3 * C.d := by omega
    have a1 : s.2.natAbs < 2 ^ E := big (c := 1) (by simpa using h2) (by omega) (by omega)
    have a2 : s.1.natAbs < 2 ^ E := big h1 hic (by omega)
    have a3 : ((C.g₁ : ℤ)).natAbs < 2 ^ E := big (c := 1) (m := 1) (by simpa using hg1)
      (by omega) (by omega)
    have a4 : ((C.g₀ : ℤ)).natAbs < 2 ^ E := big (c := 1) (m := 1) (by simpa using hg0)
      (by omega) (by omega)
    have a5 : ((C.hbar j : ℤ)).natAbs < 2 ^ E := big (c := 3) (m := 0)
      (by simpa using (hh j).le) (by omega) (by omega)
    have a6 := big hgp (by omega) (by omega)
    have a7 := big hx hic hid
    have a8 := big hy (by omega) hid
    have a9 := big hacc' hic' (by omega)
    have b0 : Sized.bits s ≤ 2 * (E + 1) := by
      show Sized.bits s.1 + Sized.bits s.2 ≤ _
      have := bits_int_le a1; have := bits_int_le a2; omega
    have b6 := bits_int_le a6
    have b7 := bits_int_le a7
    have b8 := bits_int_le a8
    have b9 : Sized.bits (s.1 * (C.g₀ : ℤ) + (C.hbar j : ℤ) * (s.2 * (C.g₁ : ℤ))) ≤ E + 1 :=
      bits_int_le a9
    refine ⟨⟨by simpa [g] using hgp, hacc'⟩, 4 * (E + 1) + prim.C * E, ?_, by omega⟩
    unfold hornPass
    refine DetB.bind_le (t₂ := 3 * (prim.C * E ^ 2)) (s₂ := 3 * (E + 1) + prim.C * E)
      (prim.detB_mul hE1 a1 a3) ?_ (by omega) (by omega)
    refine DetB.bind_le (t₂ := 2 * (prim.C * E ^ 2)) (s₂ := 2 * (E + 1) + prim.C * E)
      (prim.detB_mul hE1 a2 a4) ?_ (by omega) (by omega)
    refine DetB.bind_le (t₂ := prim.C * E ^ 2) (s₂ := (E + 1) + prim.C * E)
      (prim.detB_mul hE1 a5 a6) ?_ (by omega) (by omega)
    exact DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_add hE1 a7 a8) (detB_pure _) (by omega)
      (by omega)
  have h0 : I 0 (acc, 1) := ⟨by simp, by simpa using hacc⟩
  have hit := DetB.iterate g I k _ _ step (List.range k).reverse 0 (acc, 1) (by simp) h0
  have hinv := foldl_inv g I k (fun i j s hi hs => (step i j s hi hs).1) (List.range k).reverse 0
    (acc, 1) (by simp) h0
  simp only [List.length_reverse, List.length_range, zero_add] at hit hinv
  set sf := (List.range k).reverse.foldl (fun s x => g x s) (acc, 1)
  have hf1 : sf.1.natAbs < 2 ^ E := big hinv.2 (by omega) (by omega)
  have hf2 : sf.2.natAbs < 2 ^ E := big (c := 1) (by simpa using hinv.1) (by omega) (by omega)
  have : Sized.bits sf ≤ 2 * (E + 1) := by
    show Sized.bits sf.1 + Sized.bits sf.2 ≤ _
    have := bits_int_le hf1
    have := bits_int_le hf2
    omega
  exact ⟨sf.1, DetB.bind_le (t₂ := 0) (s₂ := 0) hit (detB_pure _) (by omega) (by omega),
    big' hinv.2 (by omega) (by omega)⟩

/-- **`f₀(g₀, g₁)`** (`f0C`: `M + 3W + 1` by `mul`, `add`, `add`, then Horner from it). -/
theorem detB_f0C {E L : ℕ} (hN1 : 1 ≤ C.N) (hNL : C.N < 2 ^ L) (hg0 : C.g₀ ≤ C.N)
    (hg1 : C.g₁ ≤ C.N) (hh : ∀ i, C.hbar i < 3) (hM : C.P.M ≤ C.N) (hW : C.P.W ≤ C.N)
    (hE : C.Hh L ≤ E) :
    ∃ F : ℤ, DetB (C.f0C prim) F (3 * (prim.C * E ^ 2) + C.d * (4 * (prim.C * E ^ 2)))
      (9 * (E + 1) + prim.C * E) ∧ F.natAbs < 2 ^ C.Hh L := by
  have hE1 : 1 ≤ E := by simp only [Hh] at hE; omega
  have big : ∀ {x : ℕ}, x ≤ 5 * C.N → x < 2 ^ E := fun {x} hx =>
    lt_of_lt_of_le (lt_big (m := 1) hNL hN1 (by simpa using hx) (by omega) (by omega))
      (Nat.pow_le_pow_right (by norm_num) hE)
  have a3 : ((3 : ℤ)).natAbs < 2 ^ E := big (by simp; omega)
  have aW : ((C.P.W : ℤ)).natAbs < 2 ^ E := big (by simp; omega)
  have aM : ((C.P.M : ℤ)).natAbs < 2 ^ E := big (by simp; omega)
  have a1 : ((1 : ℤ)).natAbs < 2 ^ E := big (by simp; omega)
  have aa : (3 * (C.P.W : ℤ)).natAbs < 2 ^ E := big (by
    rw [Int.natAbs_mul]; simp; omega)
  have ab : ((C.P.M : ℤ) + 3 * C.P.W).natAbs < 2 ^ E := big (by omega)
  have htop : ((C.P.M : ℤ) + 3 * C.P.W + 1).natAbs ≤ 5 * C.N := by omega
  have at' : ((C.P.M : ℤ) + 3 * C.P.W + 1).natAbs < 2 ^ E := big htop
  have b1 := bits_int_le aa
  have b2 := bits_int_le ab
  have b3 := bits_int_le at'
  obtain ⟨F, hF, hFb⟩ := C.detB_hornC prim (k := C.d) le_rfl hN1 hNL hg0 hg1 hh htop hE
  refine ⟨F, ?_, hFb⟩
  unfold f0C
  refine DetB.bind_le (t₂ := 2 * (prim.C * E ^ 2) + C.d * (4 * (prim.C * E ^ 2)))
    (s₂ := 8 * (E + 1) + prim.C * E) (prim.detB_mul hE1 a3 aW) ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := prim.C * E ^ 2 + C.d * (4 * (prim.C * E ^ 2)))
    (s₂ := 7 * (E + 1) + prim.C * E) (prim.detB_add hE1 aM aa) ?_ (by omega) (by omega)
  exact DetB.bind_le (prim.detB_add hE1 ab a1) hF (by omega) (by omega)

/-- **`m_N`** (`mNC`: `xgcd`, `mul`, `divmod`): some value `< N`. -/
theorem detB_mNC {E L : ℕ} (hN1 : 1 ≤ C.N) (hNL : C.N < 2 ^ L) (hL1 : 1 ≤ L)
    (hg0 : C.g₀ ≤ C.N) (hg1 : C.g₁ ≤ C.N) (hE : prim.C * L + L + 1 ≤ E) :
    ∃ m : ℕ, DetB (C.mNC prim) m (3 * (prim.C * E ^ 2)) (5 * (E + 1) + 2 * (prim.C * E)) ∧
      m < C.N := by
  unfold mNC
  have hE1 : 1 ≤ E := by omega
  have hNL' : ((C.N : ℤ)).natAbs < 2 ^ L := natAbs_natCast_lt hNL
  have hg1L : ((C.g₁ : ℤ)).natAbs < 2 ^ L := natAbs_natCast_lt (lt_of_le_of_lt hg1 hNL)
  have hg0L : ((C.g₀ : ℤ)).natAbs < 2 ^ L := natAbs_natCast_lt (lt_of_le_of_lt hg0 hNL)
  have hs : (prim.xgcd (C.g₁ : ℤ) (C.N : ℤ)).val.2.1.natAbs < 2 ^ (prim.C * L) :=
      prim.xgcd_s_lt hL1 hg1L hNL'
  have hp : ((prim.xgcd (C.g₁ : ℤ) (C.N : ℤ)).val.2.1 * C.g₀).natAbs < 2 ^ E :=
    natAbs_mono (natAbs_mul_lt hs hg0L) (by omega)
  have hv : Sized.bits (prim.xgcd (C.g₁ : ℤ) (C.N : ℤ)).val ≤ prim.C * E :=
    (prim.xgcd C.g₁ C.N).cost.fits.trans (prim.cost_le hE1 (natAbs_mono hg1L (by omega))
      (natAbs_mono hNL' (by omega))).2
  have hNE : C.N < 2 ^ E := lt_of_lt_of_le hNL (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hr0 := Int.emod_nonneg ((prim.xgcd (C.g₁ : ℤ) (C.N : ℤ)).val.2.1 * C.g₀)
      (show ((C.N : ℕ) : ℤ) ≠ 0 by omega)
  have hr1 := Int.emod_lt_of_pos ((prim.xgcd (C.g₁ : ℤ) (C.N : ℤ)).val.2.1 * C.g₀)
      (show (0 : ℤ) < (C.N : ℕ) by omega)
  have hrE : (((prim.xgcd (C.g₁ : ℤ) (C.N : ℤ)).val.2.1 * C.g₀) % (C.N : ℤ)).natAbs < 2 ^ E :=
      by omega
  have bp := bits_int_le hp
  have br := bits_int_le hrE
  refine ⟨(((prim.xgcd (C.g₁ : ℤ) (C.N : ℤ)).val.2.1 * C.g₀) % (C.N : ℤ)).toNat, ?_, by omega⟩
  refine DetB.bind_le (t₂ := 2 * (prim.C * E ^ 2)) (s₂ := 3 * (E + 1) + prim.C * E)
    (prim.detB_xgcd hE1 (natAbs_mono hg1L (by omega)) (natAbs_mono hNL' (by omega))) ?_
    (by omega) (by omega)
  refine DetB.bind_le (t₂ := prim.C * E ^ 2) (s₂ := 2 * (E + 1) + prim.C * E)
    (prim.detB_mul hE1 (natAbs_mono hs (by omega)) (natAbs_mono hg0L (by omega))) ?_
    (by omega) (by omega)
  exact DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_modC _ hN1 hE1 hp hNE) (detB_pure _)
    (by omega) (by omega)

/-- **`r_N`** (`rNC`: `f₀(g₀, g₁)`, `g₁ᵈ`, `3g₁ᵈ`, `xgcd`, `mul`, `divmod`): some value `< N`. -/
theorem detB_rNC {E L : ℕ} (hN1 : 1 ≤ C.N) (hNL : C.N < 2 ^ L) (hg0 : C.g₀ ≤ C.N)
    (hg1 : C.g₁ ≤ C.N) (hh : ∀ i, C.hbar i < 3) (hM : C.P.M ≤ C.N) (hW : C.P.W ≤ C.N)
    (hE : (prim.C + 1) * C.Hh L ≤ E) :
    ∃ r : ℕ, DetB (C.rNC prim) r (7 * (prim.C * E ^ 2) + C.d * (4 * (prim.C * E ^ 2)) +
      C.d * (prim.C * E ^ 2)) (9 * (E + 1) + 2 * (prim.C * E)) ∧ r < C.N := by
  set H := C.Hh L
  have hH1 : 1 ≤ H := by simp only [H, Hh]; omega
  have hHE : H ≤ E := by nlinarith
  have hE1 : 1 ≤ E := by omega
  have bigH : ∀ {c m x : ℕ}, x ≤ c * C.N ^ m → c ≤ 5 + 3 * C.d → m ≤ C.d + 1 → x < 2 ^ H :=
    fun hx hc hm => lt_big hNL hN1 hx hc hm
  have big : ∀ {c m x : ℕ}, x ≤ c * C.N ^ m → c ≤ 5 + 3 * C.d → m ≤ C.d + 1 → x < 2 ^ E :=
    fun hx hc hm => lt_of_lt_of_le (bigH hx hc hm) (Nat.pow_le_pow_right (by norm_num) hHE)
  obtain ⟨F, hF, hFb⟩ := C.detB_f0C prim hN1 hNL hg0 hg1 hh hM hW hHE
  unfold rNC
  have hpow : ∀ j ≤ C.d, ((C.g₁ : ℤ) ^ j).natAbs < 2 ^ E := fun j hj => by
    refine big (c := 1) (m := j) ?_ (by omega) (by omega)
    rw [Int.natAbs_pow, Int.natAbs_natCast, one_mul]; exact Nat.pow_le_pow_left hg1 _
  have hg1E : ((C.g₁ : ℤ)).natAbs < 2 ^ E := big (c := 1) (m := 1) (by simpa using hg1)
    (by omega) (by omega)
  have a3 : ((3 : ℤ)).natAbs < 2 ^ E := big (c := 3) (m := 0) (by simp) (by omega) (by omega)
  have hu : (3 * (C.g₁ : ℤ) ^ C.d).natAbs ≤ 3 * C.N ^ C.d := by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul (by simp) (Nat.pow_le_pow_left hg1 _)
  have huH : (3 * (C.g₁ : ℤ) ^ C.d).natAbs < 2 ^ H := bigH hu (by omega) (by omega)
  have hNH : ((C.N : ℤ)).natAbs < 2 ^ H := bigH (c := 1) (m := 1) (by simp) (by omega) (by omega)
  have hs : (prim.xgcd (3 * (C.g₁ : ℤ) ^ C.d) (C.N : ℤ)).val.2.1.natAbs < 2 ^ (prim.C * H) :=
      prim.xgcd_s_lt hH1 huH hNH
  have hp : (-F * (prim.xgcd (3 * (C.g₁ : ℤ) ^ C.d) (C.N : ℤ)).val.2.1).natAbs < 2 ^ E := by
    refine natAbs_mono (natAbs_mul_lt (e₁ := H) (by simpa using hFb) hs) ?_
    nlinarith
  have hv : Sized.bits (prim.xgcd (3 * (C.g₁ : ℤ) ^ C.d) (C.N : ℤ)).val ≤ prim.C * E :=
    (prim.xgcd _ _).cost.fits.trans (prim.cost_le hE1 (natAbs_mono huH hHE)
      (natAbs_mono hNH hHE)).2
  have hNE : C.N < 2 ^ E := by simpa using natAbs_mono hNH hHE
  have hr0 := Int.emod_nonneg (-F * (prim.xgcd (3 * (C.g₁ : ℤ) ^ C.d) (C.N : ℤ)).val.2.1)
      (show ((C.N : ℕ) : ℤ) ≠ 0 by omega)
  have hr1 := Int.emod_lt_of_pos (-F * (prim.xgcd (3 * (C.g₁ : ℤ) ^ C.d) (C.N : ℤ)).val.2.1)
      (show (0 : ℤ) < (C.N : ℕ) by omega)
  have hrE : ((-F * (prim.xgcd (3 * (C.g₁ : ℤ) ^ C.d) (C.N : ℤ)).val.2.1) % (C.N : ℤ)).natAbs <
      2 ^ E := by omega
  have bF := bits_int_le (natAbs_mono hFb hHE)
  have bg := bits_int_le (hpow C.d le_rfl)
  have bu := bits_int_le (natAbs_mono huH hHE)
  have bp := bits_int_le hp
  have br := bits_int_le hrE
  refine ⟨((-F * (prim.xgcd (3 * (C.g₁ : ℤ) ^ C.d) (C.N : ℤ)).val.2.1) % (C.N : ℤ)).toNat,
      ?_, by omega⟩
  refine DetB.bind_le (t₂ := 4 * (prim.C * E ^ 2) + C.d * (prim.C * E ^ 2))
    (s₂ := 5 * (E + 1) + 2 * (prim.C * E)) hF ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := 4 * (prim.C * E ^ 2)) (s₂ := 4 * (E + 1) + 2 * (prim.C * E))
    (prim.detB_powC _ C.d hE1 hg1E hpow) ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := 3 * (prim.C * E ^ 2)) (s₂ := 3 * (E + 1) + 2 * (prim.C * E))
    (prim.detB_mul hE1 a3 (hpow C.d le_rfl)) ?_
    (by omega) (by omega)
  refine DetB.bind_le (t₂ := 2 * (prim.C * E ^ 2)) (s₂ := 3 * (E + 1) + prim.C * E)
    (prim.detB_xgcd hE1 (natAbs_mono huH hHE) (natAbs_mono hNH hHE)) ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := prim.C * E ^ 2) (s₂ := 2 * (E + 1) + prim.C * E)
    (prim.detB_mul hE1 (by simpa using natAbs_mono hFb hHE)
      (natAbs_mono hs (by nlinarith))) ?_ (by omega) (by omega)
  exact DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_modC _ hN1 hE1 hp hNE) (detB_pure _)
    (by omega) (by omega)


end PolyCtx

/-! ### Expected time across a bind -/

namespace Comp

variable {α β : Type}

/-- Expected time across a bind: `≤ A + B` when the first part has expected time `≤ A` and the
continuation, at every value the first part returns, has expected time `≤ B`. -/
theorem expTime_bind_le [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.Meas)
    (hf : ∀ x, (f x).Meas) {A B : ℝ≥0∞} (hA : c.expTime ≤ A)
    (hB : ∀ ω x, c.out ω = some x → (f x).expTime ≤ B) : (c >>=ᶜ f).expTime ≤ A + B := by
  rw [expTime_bind hc hf]
  refine add_le_add hA ?_
  calc ∫⁻ ω, (c ω).elim 0 (fun p => (f p.1).expTime) ∂coinMeasure ≤ ∫⁻ _ω, B ∂coinMeasure :=
        lintegral_mono fun ω => by
          rcases h : c ω with _ | ⟨x, q⟩
          · exact zero_le
          · exact hB ω x (by simp [out, h])
    _ = B := by simp

theorem expTime_bind_pure [Sized α] {c : Comp α} (hc : c.Meas) (g : α → β) :
    (c >>=ᶜ fun x => pure (g x)).expTime = c.expTime := by
  rw [expTime_bind hc fun _ => meas_pure _]
  simp only [expTime_pure]
  have : ∀ ω, (c ω).elim 0 (fun _ => (0 : ℝ≥0∞)) = 0 := fun ω => by rcases c ω <;> rfl
  simp [this]

/-! ### The radius draw (PDF p. 30) -/

theorem bitPass_out_le (x : Unit) (r : ℕ) (ω : ℕ → Bool) (s : ℕ)
    (h : (bitPass x r).out ω = some s) : s ≤ 2 * r + 1 := by
  rw [bitPass, out_bind] at h
  simp only [out, coin, pure, Option.map_some, Option.bind_some, Option.some.injEq] at h
  split_ifs at h <;> omega

theorem time_bitPass_le (x : Unit) (r : ℕ) (ω : ℕ → Bool) : (bitPass x r).time ω ≤ 1 := by
  have := time_bind_le (c := coin) (f := fun b => pure (2 * r + if b then 1 else 0))
    (t₁ := 1) (t₂ := 0) (fun _ => by simp [time, coin]) (fun _ _ _ _ => by simp [time, pure]) ω
  unfold bitPass; simpa using this

theorem space_bitPass_le (x : Unit) (r : ℕ) (ω : ℕ → Bool) : (bitPass x r).space ω ≤ 1 := by
  refine space_bind_le (c := coin) (fun _ => by simp [space, coin]) (fun _ b _ _ => ?_) ω
  simp [space, pure, Sized.bits]

/-- **`n` fair bits** (`bitsDraw`): time `n` (Def. 2.1: unit cost per bit read), space `≤ n + 2`
(the integer read so far, `< 2ᵏ` after `k` bits, is the overwritten state). -/
theorem time_bitsDraw_le (n : ℕ) (ω : ℕ → Bool) : (bitsDraw n).time ω ≤ n := by
  have := time_iterate_le bitPass (fun _ => True) (fun _ => 1) (fun _ _ _ _ _ _ => trivial)
    (fun x s _ ω => time_bitPass_le x s ω) (List.replicate n ()) 0 trivial ω
  unfold bitsDraw; simpa using this

theorem space_bitsDraw_le (n : ℕ) (ω : ℕ → Bool) : (bitsDraw n).space ω ≤ (n + 2 : ℕ) := by
  refine space_iterate_le_idx bitPass (fun k r => r < 2 ^ k) n _ (fun k x r hk hr ω s hs => ?_)
    (fun k x r hk hr ω => ?_) (List.replicate n ()) 0 0 (by simp) (by simp) ω
  · have := bitPass_out_le x r ω s hs
    rw [pow_succ]; omega
  · have h1 := bits_nat_le hr
    have h2 := space_bitPass_le x r ω
    calc (Sized.bits r : ℕ∞) + (bitPass x r).space ω ≤ ((k + 1 : ℕ) : ℕ∞) + 1 :=
          add_le_add (by exact_mod_cast h1) h2
      _ ≤ ((n + 2 : ℕ) : ℕ∞) := by exact_mod_cast (show k + 1 + 1 ≤ n + 2 by omega)

end Comp

namespace Params

variable (P : Params) (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-- The bound `W_max = max W_cut W` on a radius (`radiusDraw_mem`). -/
abbrev Wm : ℕ := max P.Wcut P.W

/-- **One radius** (PDF p. 30: "Draw `U` … from `4P` fair bits and locate `R_i` … by binary search
… (time `(ln N)^{O(1)}`, space `O(P)`)"): time `≤ 4P + C (lg N)^C`, space `≤ 4P + 2 + C P`. -/
theorem time_radiusDraw_le [StatedStepCosts prim.C] (z : ℤ) (ω : ℕ → Bool) :
    (P.radiusDraw prim z).time ω ≤ ((4 * P.prec + prim.C * lg P.N ^ prim.C : ℕ) : ℕ∞) := by
  unfold radiusDraw
  refine (time_bind_le (t₁ := (4 * P.prec : ℕ)) (t₂ := (prim.C * lg P.N ^ prim.C : ℕ))
    (fun ω => time_bitsDraw_le _ ω) (fun _ _ _ ω => StatedCost.time_charge_le _ _ ω) ω).trans ?_
  push_cast; exact le_rfl

theorem space_radiusDraw_le [StatedStepCosts prim.C] (z : ℤ) (ω : ℕ → Bool) :
    (P.radiusDraw prim z).space ω ≤ ((4 * P.prec + 2 + prim.C * P.prec : ℕ) : ℕ∞) := by
  refine space_bind_le (fun ω => (space_bitsDraw_le _ ω).trans (by exact_mod_cast (by omega)))
    (fun ω u hu ω' => ?_) ω
  have h1 := bits_nat_le (bitsDraw_lt _ ω u hu)
  have h2 := (StatedStepCosts.radiusSearch (C := prim.C) P.N P.prec).space_le
  simp only [space, charge, Option.elim_some]
  exact_mod_cast (show Sized.bits u +
    (StatedStepCosts.radiusSearch (C := prim.C) P.N P.prec).space ≤
      4 * P.prec + 2 + prim.C * P.prec by omega)

/-- **The `d + 1` radii** (`radiiDraw`, an overwrite loop whose state is the vector of radii). -/
theorem radiiDraw_inv [StatedStepCosts prim.C] (z : ℤ) (n : ℕ) (ω : ℕ → Bool) (R : Fin n → ℕ)
    (h : (P.radiiDraw prim z n).out ω = some R) : ∀ i, R i ≤ P.Wm := by
  refine out_iterate_inv (P.radiusPass prim z) (fun rs => ∀ i, rs i ≤ P.Wm)
    (fun i rs hrs ω' rs' h' => ?_) (List.finRange n) _ (fun _ => Nat.zero_le _) ω R h
  rw [radiusPass, out_bind] at h'
  obtain ⟨r, hr, h'⟩ := Option.bind_eq_some_iff.1 h'
  simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h'
  subst h'
  intro j
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self]; exact (Finset.mem_Icc.1 (P.radiusDraw_mem prim z _ r hr)).2
  · rw [Function.update_of_ne hj]; exact hrs j

theorem time_radiiDraw_le [StatedStepCosts prim.C] (z : ℤ) (n : ℕ) (ω : ℕ → Bool) :
    (P.radiiDraw prim z n).time ω ≤ ((n * (4 * P.prec + prim.C * lg P.N ^ prim.C) : ℕ) : ℕ∞) := by
  have := time_iterate_le (P.radiusPass prim z) (fun _ => True)
    (fun _ => ((4 * P.prec + prim.C * lg P.N ^ prim.C : ℕ) : ℕ∞)) (fun _ _ _ _ _ _ => trivial)
    (fun i rs _ ω => by
      have := time_bind_le (c := P.radiusDraw prim z)
        (f := fun r => Comp.pure (Function.update rs i r))
        (t₂ := 0) (fun ω => P.time_radiusDraw_le prim z ω)
        (fun _ _ _ _ => by simp [Comp.time, Comp.pure]) ω
      unfold radiusPass; simpa using this) (List.finRange n) (fun _ => 0) trivial ω
  unfold radiiDraw; simpa [mul_add] using this

theorem space_radiiDraw_le [StatedStepCosts prim.C] (z : ℤ) (n : ℕ) (ω : ℕ → Bool) :
    (P.radiiDraw prim z n).space ω ≤
      ((n * (lg P.Wm + 1) + (lg P.Wm + 1) + (4 * P.prec + 2 + prim.C * P.prec) : ℕ) : ℕ∞) := by
  refine space_iterate_le (P.radiusPass prim z) (fun rs => ∀ i, rs i ≤ P.Wm) _
    (fun i rs hrs ω' rs' h' => ?_) (fun i rs hrs ω' => ?_) (List.finRange n) _
    (fun _ => Nat.zero_le _) ω
  · rw [radiusPass, out_bind] at h'
    obtain ⟨r, hr, h'⟩ := Option.bind_eq_some_iff.1 h'
    simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h'
    subst h'
    intro j
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]; exact (Finset.mem_Icc.1 (P.radiusDraw_mem prim z _ r hr)).2
    · rw [Function.update_of_ne hj]; exact hrs j
  · have hb : Sized.bits rs ≤ n * (lg P.Wm + 1) :=
      bits_vec_le fun j => bits_nat_le (lt_of_le_of_lt (hrs j) (lt_two_pow_lg _))
    have hp := space_bind_le (c := P.radiusDraw prim z)
      (f := fun r => Comp.pure (Function.update rs i r))
      (S := (((lg P.Wm + 1) + (4 * P.prec + 2 + prim.C * P.prec) : ℕ) : ℕ∞))
      (fun ω => (P.space_radiusDraw_le prim z ω).trans (by exact_mod_cast (by omega)))
      (fun ω r hr ω' => by
        have := bits_nat_le (lt_of_le_of_lt (Finset.mem_Icc.1 (P.radiusDraw_mem prim z _ r hr)).2
          (lt_two_pow_lg P.Wm))
        simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
        exact_mod_cast (by omega)) ω'
    calc (Sized.bits rs : ℕ∞) + (P.radiusPass prim z i rs).space ω'
        ≤ ((n * (lg P.Wm + 1) : ℕ) : ℕ∞) + (((lg P.Wm + 1) +
            (4 * P.prec + 2 + prim.C * P.prec) : ℕ) : ℕ∞) := add_le_add (by exact_mod_cast hb) hp
      _ = _ := by push_cast; ring

/-! #### `ζ̂` (PDF p. 30), the composition of §2.1 primitives `zetaComp` -/

/-- Sizes of the state of the series loop for `ζ̂` (`A = 2^{2P}`): `|a_k| ≤ 2^{2P + Lk}`,
`|b_k| ≤ 2^{(L+P)k}`, `|S_k| ≤ (k+1) 2^{2P + LP}` for `k ≤ P`, when `Λ₀, W < 2^L`. -/
theorem zetaVal_bounds {L : ℕ} (hΛ : P.Λ0 < 2 ^ L) (hW : P.W < 2 ^ L) :
    ∀ k ≤ P.prec,
      (P.zetaVal (2 ^ P.prec * 2 ^ P.prec) k).2.1.natAbs ≤ 2 ^ (2 * P.prec + L * k) ∧
      (P.zetaVal (2 ^ P.prec * 2 ^ P.prec) k).2.2.natAbs ≤ 2 ^ ((L + P.prec) * k) ∧
      (P.zetaVal (2 ^ P.prec * 2 ^ P.prec) k).1.natAbs ≤
        (k + 1) * 2 ^ (2 * P.prec + L * P.prec) := by
  have ha : ∀ k, (2 ^ P.prec * 2 ^ P.prec * (-(P.Λ0 : ℤ)) ^ k).natAbs ≤
      2 ^ (2 * P.prec + L * k) := fun k => by
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_mul,
      Int.natAbs_pow]
    calc (2 : ℤ).natAbs ^ P.prec * (2 : ℤ).natAbs ^ P.prec * P.Λ0 ^ k
        = 2 ^ P.prec * 2 ^ P.prec * P.Λ0 ^ k := rfl
      _ ≤ 2 ^ P.prec * 2 ^ P.prec * (2 ^ L) ^ k := by gcongr
      _ = 2 ^ (2 * P.prec + L * k) := by rw [← pow_mul, ← pow_add, ← pow_add, two_mul]
  intro k hk
  refine ⟨ha k, ?_, ?_⟩
  · simp only [zetaVal, Int.natAbs_natCast]
    rw [add_mul, pow_add, pow_mul, pow_mul]
    refine Nat.mul_le_mul (Nat.pow_le_pow_left hW.le k) ((Nat.factorial_le_pow k).trans ?_)
    exact Nat.pow_le_pow_left ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by norm_num) hk)) k
  · simp only [zetaVal]
    induction k with
    | zero =>
      have := (ha 0).trans (Nat.pow_le_pow_right (by norm_num)
        (show 2 * P.prec + L * 0 ≤ 2 * P.prec + L * P.prec by simp))
      simpa using this
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 := (Int.natAbs_ediv_le_natAbs (2 ^ P.prec * 2 ^ P.prec * (-(P.Λ0 : ℤ)) ^ (k + 1))
        ((P.W ^ (k + 1) * (k + 1).factorial : ℕ) : ℤ)).trans ((ha (k + 1)).trans
          (Nat.pow_le_pow_right (by norm_num)
            (show 2 * P.prec + L * (k + 1) ≤ 2 * P.prec + L * P.prec by gcongr)))
      have := Int.natAbs_add_le (∑ i ∈ Finset.range (k + 1), 2 ^ P.prec * 2 ^ P.prec *
        (-(P.Λ0 : ℤ)) ^ i / ((P.W ^ i * i.factorial : ℕ) : ℤ))
        (2 ^ P.prec * 2 ^ P.prec * (-(P.Λ0 : ℤ)) ^ (k + 1) /
          ((P.W ^ (k + 1) * (k + 1).factorial : ℕ) : ℤ))
      nlinarith

/-- **One pass of the series loop** (`zetaPass`: three `mul`, one `divmod`, one `add`), operands
below `2^E`: time `≤ 5 C E²`, space `≤ 6(E+1) + C E`. -/
theorem detB_zetaPass {E : ℕ} (hE : 1 ≤ E) (y : ℕ) (s : ℤ × ℤ × ℤ) (hb0 : 0 ≤ s.2.2)
    (hS : s.1.natAbs < 2 ^ E) (ha : s.2.1.natAbs < 2 ^ E) (hb : s.2.2.natAbs < 2 ^ E)
    (hΛ : P.Λ0 < 2 ^ E) (hW : P.W < 2 ^ E) (hy : y < 2 ^ E)
    (ha' : (s.2.1 * -(P.Λ0 : ℤ)).natAbs < 2 ^ E) (hw : (s.2.2 * (P.W : ℤ)).natAbs < 2 ^ E)
    (hb' : (s.2.2 * (P.W : ℤ) * (y : ℤ)).natAbs < 2 ^ E)
    (hS' : (P.zetaStep y s).1.natAbs < 2 ^ E) :
    DetB (P.zetaPass prim y s) (P.zetaStep y s) (5 * (prim.C * E ^ 2))
      (6 * (E + 1) + prim.C * E) := by
  have hΛ' : (-(P.Λ0 : ℤ)).natAbs < 2 ^ E := by rw [Int.natAbs_neg]; exact natAbs_natCast_lt hΛ
  have ht : ((s.2.1 * -(P.Λ0 : ℤ)) / (s.2.2 * (P.W : ℤ) * (y : ℤ))).natAbs < 2 ^ E :=
    lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) ha'
  have hdiv : DetB (if h : s.2.2 * (P.W : ℤ) * (y : ℤ) = 0 then Comp.pure 0 else
      (prim.divmod (s.2.1 * -(P.Λ0 : ℤ)) (s.2.2 * (P.W : ℤ) * (y : ℤ)) h).run >>=ᶜ
        fun qr => Comp.pure qr.1)
      ((s.2.1 * -(P.Λ0 : ℤ)) / (s.2.2 * (P.W : ℤ) * (y : ℤ)))
      (prim.C * E ^ 2) (2 * (E + 1) + prim.C * E) := by
    by_cases h0 : s.2.2 * (P.W : ℤ) * (y : ℤ) = 0
    · rw [dite_eq_left_of_eq_true (eq_true h0), h0, Int.ediv_zero]
      exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    · rw [dite_eq_right_of_eq_false (eq_false h0)]
      have hpos : 0 < s.2.2 * (P.W : ℤ) * (y : ℤ) := lt_of_le_of_ne (by positivity) (Ne.symm h0)
      have hr := Primitives.bits_divmod_le ha' hpos hb'
      exact DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_divmod h0 hE ha' hb') (detB_pure _)
        (by omega) (by omega)
  have hbt := bits_int_le ht
  have hba := bits_int_le ha'
  have hbw := bits_int_le hw
  have hbb := bits_int_le hb'
  have hbS := bits_int_le hS'
  simp only [zetaStep] at hbS
  unfold zetaPass
  refine ((prim.detB_mul hE ha hΛ').bind ((prim.detB_mul hE hb (natAbs_natCast_lt hW)).bind
    ((prim.detB_mul hE hw (natAbs_natCast_lt hy)).bind (hdiv.bind
      ((prim.detB_add hE hS ht).bind (detB_pure (P.zetaStep y s))))))).mono
        (le_of_eq (by ring)) ?_
  simp only [add_zero]
  omega

/-- **`ζ̂`** (`zetaComp`, PDF p. 30): with `Λ₀, W < 2^L` and `E ≥ (P+3)(L+P+3)`, every operand is
below `2^E`, so on every coin sequence it returns `zetaNum` in time `≤ (6P + 5) C E²` (`P` `mul`
for `2^P`, one for `2^{2P}`, five per term for `P` terms, four for the rounding) and space
`≤ 12(E+1) + C E`. -/
theorem detB_zetaComp {L E : ℕ} (hΛ : P.Λ0 < 2 ^ L) (hW : P.W < 2 ^ L)
    (hE : (P.prec + 3) * (L + P.prec + 3) ≤ E) :
    DetB (P.zetaComp prim) P.zetaNum ((6 * P.prec + 5) * (prim.C * E ^ 2))
      (12 * (E + 1) + prim.C * E) := by
  set p := P.prec with hp
  have hE' : p * L + p * p + 6 * p + 3 * L + 9 ≤ E := by
    have : (p + 3) * (L + p + 3) = p * L + p * p + 6 * p + 3 * L + 9 := by ring
    omega
  have hE1 : 1 ≤ E := by omega
  have hLE : L ≤ E := by omega
  have lt_of : ∀ {x : ℕ} {e : ℕ}, x ≤ 2 ^ e → e + 1 ≤ E → x < 2 ^ E := fun hx he =>
    lt_of_le_of_lt hx (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hΛE : P.Λ0 < 2 ^ E := lt_of_lt_of_le hΛ (Nat.pow_le_pow_right (by norm_num) hLE)
  have hWE : P.W < 2 ^ E := lt_of_lt_of_le hW (Nat.pow_le_pow_right (by norm_num) hLE)
  have hpow : ∀ j ≤ p, ((2 : ℤ) ^ j).natAbs < 2 ^ E := fun j hj => by
    rw [Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : (2 : ℤ).natAbs < 2 ^ E := Primitives.two_natAbs_lt (by omega)
  have hP2 := hpow p le_rfl
  have hA : ((2 : ℤ) ^ p * 2 ^ p).natAbs < 2 ^ E := by
    rw [← pow_add, Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hq : ((2 : ℤ) * 2 ^ p).natAbs < 2 ^ E := by
    rw [← pow_succ', Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hk1 : ∀ k ≤ p, (k + 1) * 2 ^ (2 * p + L * p) ≤ 2 ^ (3 * p + L * p + 1) := fun k hk => by
    have e : 2 ^ (3 * p + L * p + 1) = 2 ^ (p + 1) * 2 ^ (2 * p + L * p) := by
      rw [← pow_add]; congr 1; ring
    rw [e]
    exact Nat.mul_le_mul_right _ ((show k + 1 ≤ p + 1 by omega).trans Nat.lt_two_pow_self.le)
  have eLp : ∀ k ≤ p, L * k ≤ L * p := fun k hk => Nat.mul_le_mul_left _ hk
  have eLPp : ∀ k ≤ p, (L + p) * k ≤ (L + p) * p := fun k hk => Nat.mul_le_mul_left _ hk
  have eLP : (L + p) * p = p * L + p * p := by ring
  have eLp' : L * p = p * L := by ring
  -- the loop
  have hB := P.zetaVal_bounds hΛ hW
  rw [← hp] at hB
  have hloop := DetB.iterate_range' (step := P.zetaPass prim) (fun y s => P.zetaStep y s)
    (fun y s => 1 ≤ y ∧ s = P.zetaVal (2 ^ p * 2 ^ p) (y - 1)) (p + 1)
    (5 * (prim.C * E ^ 2)) (9 * (E + 1) + prim.C * E) (fun y s hy hs => by
      obtain ⟨hy1, rfl⟩ := hs
      obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have hkp : k + 1 ≤ p := by omega
      obtain ⟨b1, b2, b3⟩ := hB k (by omega)
      obtain ⟨c1, c2, c3⟩ := hB (k + 1) hkp
      have hl1 := eLp k (by omega)
      have hl2 := eLPp k (by omega)
      have hl3 := eLp (k + 1) hkp
      have hl4 := eLPp (k + 1) hkp
      have hs1 : (P.zetaVal (2 ^ p * 2 ^ p) k).1.natAbs < 2 ^ E :=
        lt_of (b3.trans (hk1 k (by omega))) (by omega)
      have hs2 : (P.zetaVal (2 ^ p * 2 ^ p) k).2.1.natAbs < 2 ^ E := lt_of b1 (by omega)
      have hs3 : (P.zetaVal (2 ^ p * 2 ^ p) k).2.2.natAbs < 2 ^ E := lt_of b2 (by omega)
      refine ⟨⟨by omega, by rw [Nat.add_sub_cancel, P.zetaStep_val]⟩, 6 * (E + 1) + prim.C * E,
        ?_, ?_⟩
      · have e := P.zetaStep_val (2 ^ p * 2 ^ p) k
        have hw : ((P.zetaVal (2 ^ p * 2 ^ p) k).2.2 * (P.W : ℤ)).natAbs ≤
            2 ^ ((L + p) * k + L) := by
          rw [Int.natAbs_mul, pow_add, Int.natAbs_natCast]
          exact Nat.mul_le_mul b2 hW.le
        have hl5 : (L + p) * (k + 1) = (L + p) * k + L + p := by ring
        refine P.detB_zetaPass prim hE1 (k + 1) _ (by simp only [zetaVal]; positivity) hs1 hs2 hs3
          hΛE hWE
          (lt_of_le_of_lt (show k + 1 ≤ p by omega) (lt_of_lt_of_le Nat.lt_two_pow_self
            (Nat.pow_le_pow_right (by norm_num) (by omega))))
          ?_ (lt_of hw (by omega)) ?_ ?_
        · have := congrArg (fun v => v.2.1) e
          simp only [zetaStep] at this
          rw [this]; exact lt_of c1 (by omega)
        · have := congrArg (fun v => v.2.2) e
          simp only [zetaStep] at this
          rw [this]; exact lt_of c2 (by omega)
        · rw [e]; exact lt_of (c3.trans (hk1 (k + 1) hkp)) (by omega)
      · have s1 := bits_int_le hs1
        have s2 := bits_int_le hs2
        have s3 := bits_int_le hs3
        show Sized.bits _ + (Sized.bits _ + Sized.bits _) + _ ≤ _
        omega) p 1 (2 ^ p * 2 ^ p, 2 ^ p * 2 ^ p, 1) (by omega) ⟨le_rfl, by simp [zetaVal]⟩
  rw [P.zeta_fold] at hloop
  -- after the loop
  obtain ⟨-, -, b3⟩ := hB p le_rfl
  have hSl : (P.zetaVal (2 ^ p * 2 ^ p) p).1.natAbs < 2 ^ (3 * p + L * p + 2) :=
    lt_of_le_of_lt (b3.trans (hk1 p le_rfl)) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hSE : (P.zetaVal (2 ^ p * 2 ^ p) p).1.natAbs < 2 ^ E :=
    lt_of_lt_of_le hSl (Nat.pow_le_pow_right (by norm_num) (by omega))
  have h2S := Primitives.two_mul_natAbs_lt hSl
  have h2SE : (2 * (P.zetaVal (2 ^ p * 2 ^ p) p).1).natAbs < 2 ^ E :=
    lt_of_lt_of_le h2S (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hP2' : ((2 : ℤ) ^ p).natAbs < 2 ^ (p + 1) := by
    rw [Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hr : (2 * (P.zetaVal (2 ^ p * 2 ^ p) p).1 + 2 ^ p).natAbs < 2 ^ E := by
    have := natAbs_add_lt h2S (lt_of_lt_of_le hP2' (Nat.pow_le_pow_right (by norm_num)
      (show p + 1 ≤ 3 * p + L * p + 2 + 1 by omega)))
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hq0 : (2 : ℤ) * 2 ^ p ≠ 0 := by positivity
  have hfin : DetB (if h : (2 : ℤ) * 2 ^ p = 0 then Comp.pure 0 else
      (prim.divmod (2 * (P.zetaVal (2 ^ p * 2 ^ p) p).1 + 2 ^ p) (2 * 2 ^ p) h).run >>=ᶜ
        fun qr => Comp.pure qr.1)
      ((2 * (P.zetaVal (2 ^ p * 2 ^ p) p).1 + 2 ^ p) / (2 * 2 ^ p))
      (prim.C * E ^ 2) (2 * (E + 1) + prim.C * E) := by
    rw [dite_eq_right_of_eq_false (eq_false hq0)]
    have hb := Primitives.bits_divmod_le hr (by positivity) hq
    exact DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_divmod hq0 hE1 hr hq) (detB_pure _)
      (by omega) (by omega)
  have bP := bits_int_le hP2
  have bA := bits_int_le hA
  have bq := bits_int_le hq
  have b2S := bits_int_le h2SE
  have br := bits_int_le hr
  have bs : Sized.bits (P.zetaVal (2 ^ p * 2 ^ p) p) ≤ 3 * (E + 1) := by
    obtain ⟨b1, b2, -⟩ := hB p le_rfl
    have := bits_int_le hSE
    have := bits_int_le (lt_of b1 (by omega))
    have := bits_int_le (lt_of b2 (by omega))
    show Sized.bits _ + (Sized.bits _ + Sized.bits _) ≤ _
    omega
  unfold zetaComp
  refine (((prim.detB_powC 2 p hE1 h2 hpow).bind ((prim.detB_mul hE1 hP2 hP2).bind
    (hloop.bind ((prim.detB_mul hE1 h2 hP2).bind ((prim.detB_mul hE1 h2 hSE).bind
      ((prim.detB_add hE1 h2SE hP2).bind hfin)))))).mono (le_of_eq (by ring)) ?_).of_out
    (P.out_zetaComp prim)
  omega

/-- **The radius sampler** (`radiusSampler`: `ζ̂`, then `d + 1` radii): given time `≤ t_ζ` for
`ζ̂` (`detB_zetaComp`), time `≤ t_ζ + (d+1)(4P + C (lg N)^C)` on every coin sequence. -/
theorem time_radiusSampler_le [StatedStepCosts prim.C] {tz : ℕ}
    (hz : ∀ ω, (P.zetaComp prim).time ω ≤ tz)
    (ω : ℕ → Bool) :
    (P.radiusSampler prim).time ω ≤ ((tz +
      (P.d + 1) * (4 * P.prec + prim.C * lg P.N ^ prim.C) : ℕ) : ℕ∞) := by
  have := time_bind_le (c := P.zetaComp prim) (t₁ := (tz : ℕ)) hz
    (fun _ z _ ω' => P.time_radiiDraw_le prim z (P.d + 1) ω') ω
  exact this.trans (by push_cast; exact le_rfl)

/-- Space of the radius sampler, given space `≤ s_ζ` for `ζ̂` (`detB_zetaComp`) and
`|ζ̂ · 2^P| < 2^P` (true for large `N`). -/
theorem space_radiusSampler_le [StatedStepCosts prim.C] {sz : ℕ}
    (hzs : ∀ ω, (P.zetaComp prim).space ω ≤ sz)
    (hz : P.zetaNum.natAbs < 2 ^ P.prec) (ω : ℕ → Bool) :
    (P.radiusSampler prim).space ω ≤ ((sz + ((P.prec + 1) +
      ((P.d + 1) * (lg P.Wm + 1) + (lg P.Wm + 1) + (4 * P.prec + 2 + prim.C * P.prec))) : ℕ) :
        ℕ∞) := by
  refine space_bind_le (fun ω => ?_) (fun ω z hz' ω' => ?_) ω
  · exact (hzs ω).trans (by exact_mod_cast (by omega))
  have hzv : z = P.zetaNum := by rw [P.out_zetaComp prim] at hz'; exact (Option.some.inj hz').symm
  subst hzv
  have h1 := bits_int_le hz
  have h2 := P.space_radiiDraw_le prim P.zetaNum (P.d + 1) ω'
  calc (Sized.bits P.zetaNum : ℕ∞) + (P.radiiDraw prim P.zetaNum (P.d + 1)).space ω'
      ≤ ((P.prec + 1 : ℕ) : ℕ∞) + (((P.d + 1) * (lg P.Wm + 1) + (lg P.Wm + 1) +
          (4 * P.prec + 2 + prim.C * P.prec) : ℕ) : ℕ∞) := add_le_add (by exact_mod_cast h1) h2
    _ ≤ _ := by exact_mod_cast (by omega)

theorem radiusSampler_inv [StatedStepCosts prim.C] (ω : ℕ → Bool) (R : Fin (P.d + 1) → ℕ)
    (h : (P.radiusSampler prim).out ω = some R) : ∀ i, R i ≤ P.Wm := by
  rw [radiusSampler, out_bind] at h
  obtain ⟨z, -, h⟩ := Option.bind_eq_some_iff.1 h
  exact P.radiiDraw_inv prim z _ _ R h

end Params

/-! ### The lattice set-up (PDF p. 30): basis entries, LLL, `A_adj` -/

namespace LapCost

open LatDraw

theorem lg_le_of_lt {N L : ℕ} (hNL : N < 2 ^ L) (hL : 1 ≤ L) : lg N ≤ L :=
  max_le hL (Nat.size_le.2 hNL)

/-- An entry of a stored matrix has at most as many bits as the whole matrix. -/
theorem bits_entry_le {n : ℕ} (b : Fin n → Fin n → ℤ) (j i : Fin n) :
    Sized.bits (b j i) ≤ Sized.bits b := by
  show Sized.bits (b j i) ≤ ∑ j', ∑ i', Sized.bits (b j' i')
  calc Sized.bits (b j i) ≤ ∑ i', Sized.bits (b j i') :=
        Finset.single_le_sum (f := fun i' => Sized.bits (b j i')) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
    _ ≤ ∑ j', ∑ i', Sized.bits (b j' i') :=
        Finset.single_le_sum (f := fun j' => ∑ i', Sized.bits (b j' i'))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- **`|A_adj| < 2^{L + n² + e n}`** for entries of `B_lat` below `2^e` and `N < 2^L`: an entry of
the adjugate is an `n × n` determinant with entries `≤ 2^e` (`Matrix.det_le`), and
`A_adj = N adj(B_lat) / det B_lat`. -/
theorem aadj_natAbs_lt {n : ℕ} (N : ℕ) (b : Fin n → Fin n → ℤ) {e L : ℕ}
    (hb : ∀ j i, (b j i).natAbs < 2 ^ e) (hNL : N < 2 ^ L) :
    ∀ j s, (aadj N b j s).natAbs < 2 ^ (L + n * n + e * n) := by
  intro j s
  have hent : ∀ i k, |((blat b).updateRow s (Pi.single j 1)) i k| ≤ (2 : ℤ) ^ e := by
    intro i k
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · simp only [abs_one]; exact one_le_pow₀ (by norm_num)
      · simp only [abs_zero]; positivity
    · rw [blat_apply, Int.abs_eq_natAbs]
      exact_mod_cast (hb k i).le
  have hdet := Matrix.det_le (abv := AbsoluteValue.abs) hent
  simp only [Fintype.card_fin, AbsoluteValue.abs_apply, nsmul_eq_mul] at hdet
  have hadj : ((blat b).adjugate j s).natAbs ≤ n.factorial * 2 ^ (e * n) := by
    rw [Matrix.adjugate_apply]
    have : (|((blat b).updateRow s (Pi.single j 1)).det| : ℤ) ≤
        ((n.factorial * 2 ^ (e * n) : ℕ) : ℤ) := by
      push_cast; rw [pow_mul]; exact hdet
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have hfac : n.factorial ≤ 2 ^ (n * n) := by
    calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
      _ ≤ (2 ^ n) ^ n := Nat.pow_le_pow_left (Nat.lt_two_pow_self).le n
      _ = 2 ^ (n * n) := by rw [← pow_mul]
  have h1 : (aadj N b j s).natAbs ≤ N * (n.factorial * 2 ^ (e * n)) := by
    unfold aadj
    refine (Int.natAbs_ediv_le_natAbs _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ hadj
  have h2 : n.factorial * 2 ^ (e * n) ≤ 2 ^ (n * n + e * n) := by
    rw [pow_add]; exact Nat.mul_le_mul_right _ hfac
  calc (aadj N b j s).natAbs ≤ N * 2 ^ (n * n + e * n) := h1.trans (Nat.mul_le_mul_left _ h2)
    _ < 2 ^ L * 2 ^ (n * n + e * n) := Nat.mul_lt_mul_of_pos_right hNL (by positivity)
    _ = 2 ^ (L + n * n + e * n) := by rw [← pow_add, add_assoc]

end LapCost

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp LatDraw

/-- **A basis entry `−mʲ mod N`** (`entC`: `modpow`, `add`). -/
theorem detB_entC {n : ℕ} (N m : ℕ) (j : Fin n) {L E : ℕ} (hNL : N < 2 ^ L) (hjN : (j : ℕ) ≤ N)
    (hLE : L ≤ E) :
    DetB (prim.entC N m j) (entV N m j) (prim.C * L ^ 3 + prim.C * E ^ 2)
      (E + 1 + prim.C * E) := by
  unfold entC entV
  by_cases h1 : (j : ℕ) = 0
  · simp only [h1, ↓reduceIte]
    exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  · simp only [h1, ↓reduceIte]
    by_cases h2 : 2 ≤ N ∧ m < N
    · simp only [h2, and_self, ↓reduceDIte]
      have hL1 : 1 ≤ L := by
        by_contra h; have : L = 0 := by omega
        subst this; simp at hNL; omega
      have hE1 : 1 ≤ E := by omega
      have hlgN := lg_le_of_lt hNL hL1
      have hlgj : lg j ≤ L := (lg_mono hjN).trans hlgN
      have ht : prim.C * lg j * lg N ^ 2 ≤ prim.C * L ^ 3 := by
        have : lg j * lg N ^ 2 ≤ L * L ^ 2 := Nat.mul_le_mul hlgj (Nat.pow_le_pow_left hlgN 2)
        calc prim.C * lg j * lg N ^ 2 = prim.C * (lg j * lg N ^ 2) := by ring
          _ ≤ prim.C * (L * L ^ 2) := Nat.mul_le_mul_left _ this
          _ = prim.C * L ^ 3 := by ring
      have hs : prim.C * lg N ≤ prim.C * E := Nat.mul_le_mul_left _ (hlgN.trans hLE)
      have hv : m ^ (j : ℕ) % N < N := Nat.mod_lt _ (by omega)
      have hbv := bits_nat_le (lt_of_lt_of_le hv
        (hNL.le.trans (Nat.pow_le_pow_right (by norm_num) hLE)))
      refine DetB.bind_le (t₂ := prim.C * E ^ 2) (s₂ := prim.C * E)
        (prim.modpow m j N h2.1 h2.2).detB ?_ (by omega) (by omega)
      by_cases h3 : m ^ (j : ℕ) % N = 0
      · simp only [negMod, h3, ↓reduceIte]
        exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
      · simp only [negMod, h3, ↓reduceIte]
        have hNE : N < 2 ^ E := lt_of_lt_of_le hNL (Nat.pow_le_pow_right (by norm_num) hLE)
        refine prim.detB_add hE1 (natAbs_natCast_lt hNE) ?_
        rw [Int.natAbs_neg]; exact natAbs_natCast_lt (lt_trans hv hNE)
    · simp only [h2, ↓reduceDIte]
      exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)

theorem entV_natAbs_lt {n : ℕ} (N m : ℕ) (j : Fin n) (hN : 1 ≤ N) : (entV N m j).natAbs < N := by
  unfold entV
  split_ifs with h1 h2
  · simp; omega
  · obtain ⟨a, b, -⟩ := negMod_spec N m j hN; omega
  · simp; omega

theorem lllV_bits {n : ℕ} (N : ℕ) (e : Fin n → ℤ) {b : Fin n → Fin n → ℤ}
    (h : prim.lllV N e = some b) : Sized.bits b ≤ prim.C * n ^ 3 * lg N := by
  unfold lllV at h
  split_ifs at h with hok
  · cases h; exact (prim.lll _ _ _ _ _ _ _).cost.fits

/-- **The `(3/4)`-LLL step** (`lllC`: the §2.1 `lll` on the standard basis, `B₀ = N`). -/
theorem detB_lllC {n : ℕ} (N : ℕ) (e : Fin n → ℤ) {L : ℕ} (hL : lg N ≤ L) :
    DetB (prim.lllC N e) (prim.lllV N e) (prim.C * n ^ 6 * L ^ 3) (prim.C * n ^ 3 * L) := by
  have h3 : prim.C * n ^ 3 * lg N ≤ prim.C * n ^ 3 * L := Nat.mul_le_mul_left _ hL
  have h6 : prim.C * n ^ 6 * lg N ^ 3 ≤ prim.C * n ^ 6 * L ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 3)
  unfold lllC lllV
  split_ifs with hok
  · refine DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.lll n hok.1 (stdBasis N e) hok.2.2.1 N hok.2.1
      hok.2.2.2).cost.detB (detB_pure _) (by omega) ?_
    have := (prim.lll n hok.1 (stdBasis N e) hok.2.2.1 N hok.2.1 hok.2.2.2).cost.fits
    omega
  · exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)

/-! ### `η_{d+1}` (PDF p. 30; paper silent on its cost, §2.1 arithmetic) -/

theorem two_pow_natAbs (k : ℕ) : ((2 : ℤ) ^ k).natAbs = 2 ^ k := by
  rw [Int.natAbs_pow]; rfl

/-- **`2ᵏ`** (`pow2C`: `k` passes of `mul` by `2`). -/
theorem detB_pow2C (k : ℕ) {E : ℕ} (hk : k + 2 ≤ E) :
    DetB (prim.pow2C k) (2 ^ k) (k * (prim.C * E ^ 2)) (E + 1 + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have hp : ∀ j ≤ k, ((2 : ℤ) ^ j).natAbs < 2 ^ E := fun j hj => by
    rw [two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hit := DetB.iterate (step := prim.pow2Pass) (fun _ p => 2 * p) (fun j p => p = 2 ^ j) k
    (prim.C * E ^ 2) (E + 1 + prim.C * E) (fun j x p hj hpj => by
      subst hpj
      refine ⟨by ring, prim.C * E, prim.detB_mul hE1 (two_natAbs_lt (by omega)) (hp j hj.le), ?_⟩
      have := bits_int_le (hp j hj.le); omega) (List.replicate k ()) 0 1 (by simp) (by simp)
  simp only [List.length_replicate] at hit
  exact hit.of_out (prim.out_pow2C k)

theorem size_half_lt {n : ℕ} (hn : 1 ≤ n) : (n / 2).size + 1 ≤ n.size := by
  have h1 : 1 ≤ n.size := by
    rw [Nat.one_le_iff_ne_zero]; intro h; rw [Nat.size_eq_zero] at h; omega
  have h2 : (n / 2).size ≤ n.size - 1 := by
    rw [Nat.size_le, Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ,
      Nat.sub_add_cancel h1]
    exact Nat.lt_size_self n
  omega

/-- The potential of the binary search for `⌈√X⌉`: the bit length of `hi − lo − 1`. -/
def csqPot (s : ℤ × ℤ) : ℕ := ((s.2 - s.1 - 1).toNat).size

/-- The bracket invariant `0 ≤ lo ≤ hi ≤ X`. -/
def CsqInv (X : ℤ) (s : ℤ × ℤ) : Prop := 0 ≤ s.1 ∧ s.1 ≤ s.2 ∧ s.2 ≤ X

theorem csqInv_step (X : ℤ) {s : ℤ × ℤ} (hs : CsqInv X s) : CsqInv X (LatDraw.csqrtStep X s) := by
  obtain ⟨h1, h2, h3⟩ := hs
  unfold LatDraw.csqrtStep
  split_ifs
  all_goals (refine ⟨?_, ?_, ?_⟩ <;> (try dsimp only) <;> omega)

theorem csqPot_step (X : ℤ) {s : ℤ × ℤ} (hs : CsqInv X s) (h : s.1 + 1 < s.2) :
    csqPot (LatDraw.csqrtStep X s) + 1 ≤ csqPot s := by
  obtain ⟨h1, h2, h3⟩ := hs
  have hle : ((LatDraw.csqrtStep X s).2 - (LatDraw.csqrtStep X s).1 - 1).toNat ≤
      (s.2 - s.1 - 1).toNat / 2 := by
    unfold LatDraw.csqrtStep
    split_ifs <;> (try dsimp only) <;> omega
  unfold csqPot
  exact (Nat.add_le_add_right (Nat.size_le_size hle) 1).trans (size_half_lt (by omega))

theorem bits_csq_le {X : ℤ} {E : ℕ} (hX : X.natAbs < 2 ^ E) {s : ℤ × ℤ} (hs : CsqInv X s) :
    Sized.bits s ≤ 2 * (E + 1) := by
  obtain ⟨h1, h2, h3⟩ := hs
  show Sized.bits s.1 + Sized.bits s.2 ≤ _
  have := bits_int_le (show s.1.natAbs < 2 ^ E by omega)
  have := bits_int_le (show s.2.natAbs < 2 ^ E by omega)
  omega

/-- One pass of the binary search: free on a finished bracket, otherwise `add`, `divmod`, `mul`. -/
theorem csqrtPass_cases (X : ℤ) {EX E : ℕ} (hX : X.natAbs < 2 ^ EX) (hE : 2 * EX + 2 ≤ E)
    {s : ℤ × ℤ} (hs : CsqInv X s) :
    (s.2 ≤ s.1 + 1 ∧ prim.csqrtPass X () s = Comp.pure s) ∨
      (s.1 + 1 < s.2 ∧ DetB (prim.csqrtPass X () s) (LatDraw.csqrtStep X s)
        (3 * (prim.C * E ^ 2)) (4 * (E + 1) + prim.C * E)) := by
  by_cases h : s.2 ≤ s.1 + 1
  · left; exact ⟨h, by unfold csqrtPass; simp [h]⟩
  · right
    refine ⟨by omega, ?_⟩
    obtain ⟨h1, h2, h3⟩ := hs
    have hE1 : 1 ≤ E := by omega
    have hEX : EX + 2 ≤ E := by omega
    have hs1 : s.1.natAbs < 2 ^ E := natAbs_mono (show s.1.natAbs < 2 ^ EX by omega) (by omega)
    have hs2 : s.2.natAbs < 2 ^ E := natAbs_mono (show s.2.natAbs < 2 ^ EX by omega) (by omega)
    have ht : (s.1 + s.2).natAbs < 2 ^ (EX + 1) := by rw [pow_succ]; omega
    have hm : ((s.1 + s.2) / 2).natAbs < 2 ^ EX := by omega
    have hsq : ((s.1 + s.2) / 2 * ((s.1 + s.2) / 2)).natAbs < 2 ^ (EX + EX) :=
      natAbs_mul_lt hm hm
    have b1 := bits_int_le (natAbs_mono ht (show EX + 1 ≤ E by omega))
    have b2 := bits_divmod_le (natAbs_mono ht (show EX + 1 ≤ E by omega)) (show (0 : ℤ) < 2 by
      norm_num) (two_natAbs_lt (by omega))
    have b3 := bits_int_le (natAbs_mono hsq (show EX + EX ≤ E by omega))
    have hv : LatDraw.csqrtStep X s = if X ≤ ((s.1 + s.2) / 2) * ((s.1 + s.2) / 2) then
        (s.1, (s.1 + s.2) / 2) else ((s.1 + s.2) / 2, s.2) := by
      unfold LatDraw.csqrtStep; simp [h]
    rw [hv]
    unfold csqrtPass
    simp only [h, ↓reduceIte]
    refine DetB.bind_le (t₂ := 2 * (prim.C * E ^ 2)) (s₂ := 3 * (E + 1) + prim.C * E)
      (prim.detB_add hE1 hs1 hs2) ?_ (by omega) (by omega)
    refine DetB.bind_le (t₂ := prim.C * E ^ 2) (s₂ := (E + 1) + prim.C * E)
      (prim.detB_divmod (by norm_num) hE1 (natAbs_mono ht (by omega)) (two_natAbs_lt (by omega)))
      ?_ (by omega) (by omega)
    dsimp only
    exact DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_mul hE1 (natAbs_mono hm (by omega))
      (natAbs_mono hm (by omega))) (detB_pure _) (by omega) (by omega)

theorem csqrt_iter (X : ℤ) {EX E : ℕ} (hX : X.natAbs < 2 ^ EX) (hE : 2 * EX + 2 ≤ E) :
    ∀ (f : ℕ) (s : ℤ × ℤ), CsqInv X s → ∀ ω,
      (Comp.iterate (prim.csqrtPass X) (List.replicate f ()) s).time ω ≤
        ((csqPot s * (3 * (prim.C * E ^ 2)) : ℕ) : ℕ∞)
  | 0, s, _, ω => by simp [iterate_nil, Comp.time, Comp.pure]
  | f + 1, s, hs, ω => by
    rw [List.replicate_succ, time_iterate_cons]
    rcases prim.csqrtPass_cases X hX hE hs with ⟨h, hp⟩ | ⟨h, hd⟩
    · rw [hp]
      simp only [Comp.pure, Option.elim_some, zero_add]
      exact csqrt_iter X hX hE f s hs (odds ω)
    · obtain ⟨q, hq, hqt, -⟩ := hd.eq_some (evens ω)
      rw [hq]
      simp only [Option.elim_some]
      have ih := csqrt_iter X hX hE f _ (csqInv_step X hs) (odds ω)
      have hpot := csqPot_step X hs h
      calc q.time + (Comp.iterate (prim.csqrtPass X) (List.replicate f ())
            (LatDraw.csqrtStep X s)).time (odds ω)
          ≤ ((3 * (prim.C * E ^ 2) : ℕ) : ℕ∞) +
            ((csqPot (LatDraw.csqrtStep X s) * (3 * (prim.C * E ^ 2)) : ℕ) : ℕ∞) :=
            add_le_add hqt ih
        _ ≤ _ := by
          rw [← Nat.cast_add]
          refine Nat.cast_le.2 ?_
          calc 3 * (prim.C * E ^ 2) + csqPot (LatDraw.csqrtStep X s) * (3 * (prim.C * E ^ 2))
              = (csqPot (LatDraw.csqrtStep X s) + 1) * (3 * (prim.C * E ^ 2)) := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ hpot

/-- **`⌈√X⌉` by binary search** (`csqrtC`): at most `csqPot (lo, hi)` charged passes. -/
theorem detB_csqrtC (X : ℤ) {EX E : ℕ} (hX : X.natAbs < 2 ^ EX) (hE : 2 * EX + 2 ≤ E)
    (f : ℕ) {lo hi : ℤ} (hs : CsqInv X (lo, hi)) :
    DetB (prim.csqrtC X f lo hi) (LatDraw.csqrtV X f lo hi)
      (csqPot (lo, hi) * (3 * (prim.C * E ^ 2))) (6 * (E + 1) + prim.C * E) := by
  have hXE : X.natAbs < 2 ^ E := natAbs_mono hX (by omega)
  refine ⟨prim.out_csqrtC X f lo hi, fun ω => ?_, fun ω => ?_⟩
  · have := time_bind_le (c := Comp.iterate (prim.csqrtPass X) (List.replicate f ()) (lo, hi))
      (f := fun s => Comp.pure s.2) (t₂ := 0)
      (fun ω => prim.csqrt_iter X hX hE f _ hs ω) (fun _ _ _ _ => by simp [Comp.time, Comp.pure]) ω
    unfold csqrtC; simpa using this
  · unfold csqrtC
    refine space_bind_le (fun ω => ?_) (fun ω s hs' ω' => ?_) ω
    · refine space_iterate_le (prim.csqrtPass X) (CsqInv X) _ (fun x s hs ω s' h' => ?_)
        (fun x s hs ω => ?_) _ _ hs ω
      · rcases prim.csqrtPass_cases X hX hE hs with ⟨-, hp⟩ | ⟨-, hd⟩
        · rw [hp] at h'; simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h'
          rw [← h']; exact hs
        · rw [hd.out, Option.some.injEq] at h'; rw [← h']; exact csqInv_step X hs
      · have hb := bits_csq_le hXE hs
        rcases prim.csqrtPass_cases X hX hE hs with ⟨-, hp⟩ | ⟨-, hd⟩
        · rw [hp]; simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
          exact_mod_cast (by omega)
        · calc (Sized.bits s : ℕ∞) + (prim.csqrtPass X x s).space ω
              ≤ (Sized.bits s : ℕ∞) + ((4 * (E + 1) + prim.C * E : ℕ) : ℕ∞) :=
                add_le_add le_rfl (hd.space ω)
            _ ≤ _ := by exact_mod_cast (by omega)
    · have hinv := out_iterate_inv (prim.csqrtPass X) (CsqInv X) (fun x s hs ω s' h' => by
        rcases prim.csqrtPass_cases X hX hE hs with ⟨-, hp⟩ | ⟨-, hd⟩
        · rw [hp] at h'; simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h'
          rw [← h']; exact hs
        · rw [hd.out, Option.some.injEq] at h'; rw [← h']; exact csqInv_step X hs) _ _ hs ω s hs'
      have := bits_csq_le hXE hinv
      simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
      exact_mod_cast (by omega)

/-- **`η_{d+1}`** (`etaC`: `X = (d+1)² 2^{d+2} G²` by `add`, `mul`, `pow2C`, then `⌈√X⌉`), for
`d + 1 ≤ L`, `G < 2^L`, `10L + 6 ≤ E`. -/
theorem detB_etaC (d G : ℕ) {L E : ℕ} (hd : d + 1 ≤ L) (hG : G < 2 ^ L) (hE : 10 * L + 6 ≤ E) :
    DetB (prim.etaC d G) (LatDraw.etaV d G)
      (5 * (prim.C * E ^ 2) + (d + 2) * (prim.C * E ^ 2) +
        (5 * L + 2) * (3 * (prim.C * E ^ 2))) (12 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have hL : L < 2 ^ L := Nat.lt_two_pow_self
  have hd1 : ((d : ℤ) + 1).natAbs < 2 ^ L := by omega
  have ha : (((d : ℤ) + 1) * ((d : ℤ) + 1)).natAbs < 2 ^ (L + L) := natAbs_mul_lt hd1 hd1
  have hp : ((2 : ℤ) ^ (d + 2)).natAbs < 2 ^ (L + 2) := by
    rw [two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hap : (((d : ℤ) + 1) * ((d : ℤ) + 1) * 2 ^ (d + 2)).natAbs < 2 ^ (L + L + (L + 2)) :=
    natAbs_mul_lt ha hp
  have hG' : ((G : ℤ)).natAbs < 2 ^ L := natAbs_natCast_lt hG
  have hg2 : ((G : ℤ) * G).natAbs < 2 ^ (L + L) := natAbs_mul_lt hG' hG'
  have hX : (((d : ℤ) + 1) * ((d : ℤ) + 1) * 2 ^ (d + 2) * ((G : ℤ) * G)).natAbs <
      2 ^ (5 * L + 2) := by
    have := natAbs_mul_lt hap hg2
    rwa [show L + L + (L + 2) + (L + L) = 5 * L + 2 by ring] at this
  have b1 := bits_int_le (natAbs_mono hd1 (show L ≤ E by omega))
  have b2 := bits_int_le (natAbs_mono ha (show L + L ≤ E by omega))
  have b3 := bits_int_le (natAbs_mono hp (show L + 2 ≤ E by omega))
  have b4 := bits_int_le (natAbs_mono hap (show L + L + (L + 2) ≤ E by omega))
  have b5 := bits_int_le (natAbs_mono hg2 (show L + L ≤ E by omega))
  have b6 := bits_int_le (natAbs_mono hX (show 5 * L + 2 ≤ E by omega))
  unfold LatDraw.etaV LatDraw.etaX
  unfold etaC
  refine DetB.bind_le (t₂ := 4 * (prim.C * E ^ 2) + (d + 2) * (prim.C * E ^ 2) +
      (5 * L + 2) * (3 * (prim.C * E ^ 2))) (s₂ := 11 * (E + 1) + prim.C * E)
    (prim.detB_add hE1 (natAbs_mono (natAbs_natCast_lt (show d < 2 ^ L by omega)) (by omega))
      (by simpa using (show 1 < 2 ^ E from Nat.one_lt_two_pow (by omega)))) ?_ (by omega)
    (by omega)
  refine DetB.bind_le (t₂ := 3 * (prim.C * E ^ 2) + (d + 2) * (prim.C * E ^ 2) +
      (5 * L + 2) * (3 * (prim.C * E ^ 2))) (s₂ := 10 * (E + 1) + prim.C * E)
    (prim.detB_mul hE1 (natAbs_mono hd1 (by omega)) (natAbs_mono hd1 (by omega))) ?_ (by omega)
    (by omega)
  refine DetB.bind_le (t₂ := 3 * (prim.C * E ^ 2) + (5 * L + 2) * (3 * (prim.C * E ^ 2)))
    (s₂ := 9 * (E + 1) + prim.C * E) (prim.detB_pow2C (d + 2) (show d + 2 + 2 ≤ E by omega)) ?_
    (by omega) (by omega)
  refine DetB.bind_le (t₂ := 2 * (prim.C * E ^ 2) + (5 * L + 2) * (3 * (prim.C * E ^ 2)))
    (s₂ := 8 * (E + 1) + prim.C * E)
    (prim.detB_mul hE1 (natAbs_mono ha (by omega)) (natAbs_mono hp (by omega))) ?_ (by omega)
    (by omega)
  refine DetB.bind_le (t₂ := prim.C * E ^ 2 + (5 * L + 2) * (3 * (prim.C * E ^ 2)))
    (s₂ := 7 * (E + 1) + prim.C * E)
    (prim.detB_mul hE1 (natAbs_mono hG' (by omega)) (natAbs_mono hG' (by omega))) ?_ (by omega)
    (by omega)
  refine DetB.bind_le (t₂ := (5 * L + 2) * (3 * (prim.C * E ^ 2)))
    (s₂ := 6 * (E + 1) + prim.C * E)
    (prim.detB_mul hE1 (natAbs_mono hap (by omega)) (natAbs_mono hg2 (by omega))) ?_ (by omega)
    (by omega)
  set X := ((d : ℤ) + 1) * ((d : ℤ) + 1) * 2 ^ (d + 2) * ((G : ℤ) * G)
  by_cases hX1 : X ≤ 1
  · simp only [hX1, ↓reduceIte]
    exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  · simp only [hX1, ↓reduceIte]
    have hinv : CsqInv X (1, X) := ⟨by norm_num, by omega, le_rfl⟩
    have hpot : csqPot (1, X) ≤ 5 * L + 2 := by
      unfold csqPot
      rw [Nat.size_le]; simp only; omega
    exact (prim.detB_csqrtC X hX (by omega) X.toNat hinv).mono
      (Nat.mul_le_mul_right _ hpot) le_rfl

/-! ### `A_adj` by fraction-free Gaussian elimination (`aadjC`, PDF p. 30)

Every entry the elimination holds is below `2^F`, `F = AdjElim.elimExp n e` (`ElimInv.natAbs_lt`,
for entries of `B_lat` below `2^e`), so each product, sum and quotient of a pass is below
`2^{2F+1}`, and each §2.1 operation costs `≤ C E²` for `2F + L + 1 ≤ E`. -/

theorem bits_divmod_le_of_ne {p b : ℤ} {E : ℕ} (hp : p.natAbs < 2 ^ E) (hb0 : b ≠ 0)
    (hb : b.natAbs < 2 ^ E) : Sized.bits ((p / b, p % b) : ℤ × ℤ) ≤ 2 * (E + 1) := by
  have h1 := bits_int_le (lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs p b) hp)
  have h2 : (p % b).natAbs < 2 ^ E := by
    have := Int.emod_nonneg p hb0
    have := Int.emod_lt p hb0
    omega
  have h3 := bits_int_le h2
  show Sized.bits (p / b) + Sized.bits (p % b) ≤ 2 * (E + 1)
  omega

/-- **One entry of a pass** (`elimEntryC`: two `mul`, one `add`, one `divmod`) for operands below
`2^F`, `2F + 1 ≤ E`: time `≤ 4 C E²`, space `≤ 5(E + 1) + C E`. -/
theorem detB_elimEntryC {D D' a x y : ℤ} {F E : ℕ} (hE : 2 * F + 1 ≤ E)
    (hD : D.natAbs < 2 ^ F) (hD' : D'.natAbs < 2 ^ F) (ha : a.natAbs < 2 ^ F)
    (hx : x.natAbs < 2 ^ F) (hy : y.natAbs < 2 ^ F) :
    DetB (prim.elimEntryC D D' a x y) ((D' * x + -(a * y)) / D) (4 * (prim.C * E ^ 2))
      (5 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have mE : ∀ {z : ℤ} {e : ℕ}, z.natAbs < 2 ^ e → e ≤ E → z.natAbs < 2 ^ E :=
    fun hz he => natAbs_mono hz he
  unfold elimEntryC
  split_ifs with h0
  · rw [h0, Int.ediv_zero]
    exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  · have hp : (D' * x).natAbs < 2 ^ (F + F) := natAbs_mul_lt hD' hx
    have hq : (a * y).natAbs < 2 ^ (F + F) := natAbs_mul_lt ha hy
    have ht : (D' * x + -(a * y)).natAbs < 2 ^ (F + F + 1) :=
      natAbs_add_lt hp (by rw [Int.natAbs_neg]; exact hq)
    have bp := bits_int_le (mE hp (by omega))
    have bq := bits_int_le (mE hq (by omega))
    have bt := bits_int_le (mE ht (by omega))
    have bqr := bits_divmod_le_of_ne (mE ht (by omega)) h0 (mE hD (by omega))
    refine DetB.bind_le (prim.detB_mul hE1 (mE hD' (by omega)) (mE hx (by omega))) ?_
      (t₂ := 3 * (prim.C * E ^ 2)) (s₂ := 4 * (E + 1) + prim.C * E) (by omega) (by omega)
    refine DetB.bind_le (prim.detB_mul hE1 (mE ha (by omega)) (mE hy (by omega))) ?_
      (t₂ := 2 * (prim.C * E ^ 2)) (s₂ := 3 * (E + 1) + prim.C * E) (by omega) (by omega)
    refine DetB.bind_le (prim.detB_add hE1 (mE hp (by omega))
      (by rw [Int.natAbs_neg]; exact mE hq (by omega))) ?_
      (t₂ := prim.C * E ^ 2) (s₂ := 2 * (E + 1) + prim.C * E) (by omega) (by omega)
    exact DetB.bind_le (prim.detB_divmod h0 hE1 (mE ht (by omega)) (mE hD (by omega)))
      (detB_pure _) (t₂ := 0) (s₂ := 0) (by omega) (by omega)

/-- The space of the row operation on one half of `[B | I]`. -/
abbrev Shalf (C n E : ℕ) : ℕ :=
  n * (n * (E + 1)) + 1 + (n * (E + 1) + 1 + (5 * (E + 1) + C * E))

/-- **The row operation on one half of `[B | I]`** (`elimRowOpC`, `n²` entries by `elimEntryC`),
for entries below `2^F` before and after: time `≤ n² · 4 C E²`, space `≤ Shalf`. -/
theorem detB_elimRowOpC {n : ℕ} {D D' : ℤ} {u : Fin n → ℤ} {r : Fin n} {X : Fin n → Fin n → ℤ}
    {F E : ℕ} (hE : 2 * F + 1 ≤ E) (hD : D.natAbs < 2 ^ F) (hD' : D'.natAbs < 2 ^ F)
    (hu : ∀ i, (u i).natAbs < 2 ^ F) (hX : ∀ i c, (X i c).natAbs < 2 ^ F)
    (hY : ∀ i c, (AdjElim.rowOp D D' u r X i c).natAbs < 2 ^ F) :
    DetB (prim.elimRowOpC D D' u r X) (AdjElim.rowOp D D' u r X)
      (n * (n * (4 * (prim.C * E ^ 2)))) (Shalf prim.C n E) := by
  have hbE : ∀ i c, Sized.bits (AdjElim.rowOp D D' u r X i c) ≤ E + 1 := fun i c =>
    bits_int_le (natAbs_mono (hY i c) (by omega))
  have hrow : ∀ i, DetB (if i = r then Comp.pure (X r) else
      Comp.mapC n fun c => prim.elimEntryC D D' (u i) (X i c) (X r c))
      (AdjElim.rowOp D D' u r X i) (n * (4 * (prim.C * E ^ 2)))
      (n * (E + 1) + 1 + (5 * (E + 1) + prim.C * E)) := by
    intro i
    by_cases hi : i = r
    · rw [ite_eq_left hi]
      have : AdjElim.rowOp D D' u r X i = X r := by
        funext c; simp [AdjElim.rowOp, hi]
      rw [this]
      exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    · rw [ite_eq_right hi]
      have hm := DetB.mapC (f := fun c => prim.elimEntryC D D' (u i) (X i c) (X r c))
        (v := fun c => AdjElim.rowOp D D' u r X i c) (b := E + 1)
        (fun c => (prim.detB_elimEntryC hE hD hD' (hu i) (hX i c) (hX r c)).of_out
          (fun ω => by rw [prim.out_elimEntryC]; simp [AdjElim.rowOp, hi]))
        (fun c => hbE i c)
      exact hm.mono le_rfl (by omega)
  have hbr : ∀ i, Sized.bits (AdjElim.rowOp D D' u r X i) ≤ n * (E + 1) := fun i =>
    bits_vec_le (hbE i)
  exact (DetB.mapC hrow hbr).mono le_rfl (by simp only [Shalf]; omega)

/-- **One pass of the elimination** (`elimPassC`) from a state the passes reach (`AdjElim.Reach`),
for entries of `B` below `2^e`: time `≤ 2 n² · 4 C E²`, space `≤ n²(E+1) + Shalf`. -/
theorem detB_elimPassC {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {e E k : ℕ}
    (hB : ∀ i j, (B i j).natAbs < 2 ^ e) (hE : 2 * AdjElim.elimExp n e + 1 ≤ E) (hk : k < n)
    {s : Option (AdjElim.ElimSt n)} (hs : AdjElim.Reach B k s) :
    DetB (prim.elimPassC k s) (AdjElim.passV k s) (2 * (n * (n * (4 * (prim.C * E ^ 2)))))
      (n * (n * (E + 1)) + Shalf prim.C n E) := by
  rcases hs with ⟨rfl, -⟩ | ⟨piv, ⟨D, U, V⟩, rfl, hi⟩
  · exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  · obtain ⟨hD, hU, hV⟩ := hi.natAbs_lt hB
    simp only [elimPassC, AdjElim.passV, hk, ↓reduceDIte]
    rcases hp : AdjElim.pivotRow U k hk with _ | r
    · exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    · obtain ⟨h1, h2⟩ := AdjElim.pivotRow_some hp
      have hr : piv r = none := (hi.free_iff r).1 h1
      have hn := AdjElim.elimInv_step hi hk hr h2
      obtain ⟨-, hU', hV'⟩ := hn.natAbs_lt hB
      have hbU : Sized.bits (AdjElim.rowOp D (U r ⟨k, hk⟩) (fun i => U i ⟨k, hk⟩) r U) ≤
          n * (n * (E + 1)) :=
        bits_vec_le fun i => bits_vec_le fun c => bits_int_le (natAbs_mono (hU' i c) (by omega))
      have hbV : Sized.bits (AdjElim.rowOp D (U r ⟨k, hk⟩) (fun i => U i ⟨k, hk⟩) r V) ≤
          n * (n * (E + 1)) :=
        bits_vec_le fun i => bits_vec_le fun c => bits_int_le (natAbs_mono (hV' i c) (by omega))
      refine DetB.bind_le (prim.detB_elimRowOpC (F := AdjElim.elimExp n e) (by omega) hD
        (hU r _) (fun i => hU i _) hU hU') ?_
        (t₂ := n * (n * (4 * (prim.C * E ^ 2)))) (s₂ := Shalf prim.C n E) (by omega) (by omega)
      exact DetB.bind_le (prim.detB_elimRowOpC (F := AdjElim.elimExp n e) (by omega) hD
        (hU r _) (fun i => hU i _) hV hV') (detB_pure _) (t₂ := 0) (s₂ := 0) (by omega)
        (by simp only [Shalf]; omega)

/-- The bits of a state the passes reach. -/
theorem bits_reach_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} {e E k : ℕ}
    (hB : ∀ i j, (B i j).natAbs < 2 ^ e) (hE : AdjElim.elimExp n e ≤ E)
    {s : Option (AdjElim.ElimSt n)} (hs : AdjElim.Reach B k s) :
    Sized.bits s ≤ 2 + E + 2 * (n * (n * (E + 1))) := by
  rcases hs with ⟨rfl, -⟩ | ⟨piv, ⟨D, U, V⟩, rfl, hi⟩
  · show 1 + 0 ≤ _; omega
  · obtain ⟨hD, hU, hV⟩ := hi.natAbs_lt hB
    have h1 : Sized.bits D ≤ E + 1 := bits_int_le (natAbs_mono hD hE)
    have h2 : Sized.bits U ≤ n * (n * (E + 1)) :=
      bits_vec_le fun i => bits_vec_le fun c => bits_int_le (natAbs_mono (hU i c) hE)
    have h3 : Sized.bits V ≤ n * (n * (E + 1)) :=
      bits_vec_le fun i => bits_vec_le fun c => bits_int_le (natAbs_mono (hV i c) hE)
    show 1 + (Sized.bits D + (Sized.bits U + Sized.bits V)) ≤ _
    omega

/-- The space of the `n` passes. -/
abbrev Sloop (C n E : ℕ) : ℕ := 2 + E + 2 * (n * (n * (E + 1))) + (n * (n * (E + 1)) + Shalf C n E)

/-- **The `n` passes** (an overwrite loop, `Comp.iterate`): time `≤ n · 2n² · 4 C E²`, space
`≤ Sloop`. -/
theorem detB_elimLoop {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ) {e E : ℕ}
    (hB : ∀ i j, (B i j).natAbs < 2 ^ e) (hE : 2 * AdjElim.elimExp n e + 1 ≤ E) :
    DetB (Comp.iterate prim.elimPassC (List.range n) (some (AdjElim.initSt B)))
      (AdjElim.elimV B) (n * (2 * (n * (n * (4 * (prim.C * E ^ 2)))))) (Sloop prim.C n E) := by
  have hit := DetB.iterate_range' (step := prim.elimPassC) (fun k s => AdjElim.passV k s)
    (fun k s => AdjElim.Reach B k s) n (2 * (n * (n * (4 * (prim.C * E ^ 2)))))
    (Sloop prim.C n E)
    (fun y s hy hs => ⟨AdjElim.reach_passV hy hs, _, prim.detB_elimPassC hB hE hy hs, by
      have := bits_reach_le (E := E) hB (by omega) hs
      simp only [Sloop]; omega⟩)
    n 0 (some (AdjElim.initSt B)) (by omega) (Or.inr ⟨_, _, rfl, AdjElim.elimInv_init B⟩)
  rw [← List.range_eq_range'] at hit
  exact hit

/-- **One entry of the readout** (`adjReadEntryC`: one `mul`, one `divmod`), `ε = ±1`, `N < 2^L`,
`|D|, |v| < 2^F`, `L + F ≤ E`: time `≤ 2 C E²`, space `≤ 3(E+1) + C E`. -/
theorem detB_adjReadEntryC {N : ℕ} {ε D v : ℤ} {F L E : ℕ} (hε : ε.natAbs = 1)
    (hNL : N < 2 ^ L) (hD : D.natAbs < 2 ^ F) (hv : v.natAbs < 2 ^ F) (hE : L + F + 1 ≤ E) :
    DetB (prim.adjReadEntryC N ε D v) (ε * ((N : ℤ) * v) / (ε * D)) (2 * (prim.C * E ^ 2))
      (3 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have mE : ∀ {z : ℤ} {e : ℕ}, z.natAbs < 2 ^ e → e ≤ E → z.natAbs < 2 ^ E :=
    fun hz he => natAbs_mono hz he
  unfold adjReadEntryC
  split_ifs with h0
  · rw [h0, Int.ediv_zero]
    exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  · have hp : ((N : ℤ) * v).natAbs < 2 ^ (L + F) := natAbs_mul_lt (natAbs_natCast_lt hNL) hv
    have hεp : (ε * ((N : ℤ) * v)).natAbs < 2 ^ (L + F) := by
      rw [Int.natAbs_mul, hε, one_mul]; exact hp
    have hεD : (ε * D).natAbs < 2 ^ F := by rw [Int.natAbs_mul, hε, one_mul]; exact hD
    have bp := bits_int_le (mE hp (by omega))
    have bqr := bits_divmod_le_of_ne (mE hεp (by omega)) h0 (mE hεD (by omega))
    refine DetB.bind_le (prim.detB_mul hE1 (mE (natAbs_natCast_lt hNL) (by omega))
      (mE hv (by omega))) ?_ (t₂ := prim.C * E ^ 2) (s₂ := 2 * (E + 1) + prim.C * E) (by omega)
      (by omega)
    exact DetB.bind_le (prim.detB_divmod h0 hE1 (mE hεp (by omega)) (mE hεD (by omega)))
      (detB_pure _) (t₂ := 0) (s₂ := 0) (by omega) (by omega)

/-- The space of the readout. -/
abbrev Sread (C n E : ℕ) : ℕ :=
  n * (n * (E + 1)) + 1 + (n * (E + 1) + 1 + (3 * (E + 1) + C * E))

/-- **The readout** (`adjReadC`, `n²` entries by `adjReadEntryC`) after the `n` passes: time
`≤ n² · 2 C E²`, space `≤ Sread`. -/
theorem detB_adjReadC {n : ℕ} {B : Matrix (Fin n) (Fin n) ℤ} (N : ℕ) {e L E : ℕ}
    (hB : ∀ i j, (B i j).natAbs < 2 ^ e) (hNL : N < 2 ^ L)
    (hE : 2 * AdjElim.elimExp n e + L + 1 ≤ E) {s : Option (AdjElim.ElimSt n)}
    (hs : AdjElim.Reach B n s) :
    DetB (prim.adjReadC N s) (AdjElim.readV N s) (n * (n * (2 * (prim.C * E ^ 2))))
      (Sread prim.C n E) := by
  rcases hs with ⟨rfl, -⟩ | ⟨piv, ⟨D, U, V⟩, rfl, hi⟩
  · exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  · obtain ⟨hD, -, hV⟩ := hi.natAbs_lt hB
    have hε := AdjElim.natAbs_pivSign U
    have hent : ∀ j s, (AdjElim.pivSign U * ((N : ℤ) * V j s) /
        (AdjElim.pivSign U * D)).natAbs < 2 ^ E := fun j s => by
      refine lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) ?_
      rw [Int.natAbs_mul, hε, one_mul]
      exact natAbs_mono (natAbs_mul_lt (natAbs_natCast_lt hNL) (hV j s)) (by omega)
    have hbrow : ∀ l, Sized.bits (AdjElim.readV N (some (D, U, V)) l) ≤ n * (E + 1) := by
      intro l
      simp only [AdjElim.readV]
      rcases AdjElim.readRow U l with _ | j
      · exact bits_vec_le fun _ => bits_int_le (by simp)
      · exact bits_vec_le fun s => bits_int_le (hent j s)
    refine (DetB.mapC (f := fun l => (match AdjElim.readRow U l with
        | none => Comp.pure fun _ : Fin n => (0 : ℤ)
        | some j => Comp.mapC n fun s => prim.adjReadEntryC N (AdjElim.pivSign U) D (V j s) :
          Comp (Fin n → ℤ)))
      (t := n * (2 * (prim.C * E ^ 2))) (s := n * (E + 1) + 1 + (3 * (E + 1) + prim.C * E))
      (fun l => ?_) hbrow).mono le_rfl (by simp only [Sread]; omega)
    simp only [AdjElim.readV]
    rcases AdjElim.readRow U l with _ | j
    · exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    · exact (DetB.mapC (fun s => prim.detB_adjReadEntryC (F := AdjElim.elimExp n e) hε hNL hD
        (hV j s) (by omega)) (fun s => bits_int_le (hent j s))).mono le_rfl (by omega)

/-- The time of `aadjC`: `8 n³ C E² + 2 n² C E²`. -/
abbrev Taadj (C n E : ℕ) : ℕ :=
  n * (2 * (n * (n * (4 * (C * E ^ 2))))) + n * (n * (2 * (C * E ^ 2)))

/-- The space of `aadjC`. -/
abbrev Saadj (C n E : ℕ) : ℕ := Sloop C n E + (2 + E + 2 * (n * (n * (E + 1))) + Sread C n E)

/-- **`A_adj` by exact Gaussian elimination** (`aadjC`, PDF p. 30: "compute
`A_adj := N B_lat⁻¹ ∈ ℤ^{(d+1)×(d+1)}` by exact Gaussian elimination in deterministic
`(ln N)^{O(1)}` time"): for the entries of `B_lat` below `2^e`, `N < 2^L` and
`2 (n² + e n + e + n + 1) + L + 1 ≤ E`, it returns `A_adj` in time `≤ Taadj = 8n³ C E² + 2n² C E²`
and space `≤ Saadj = O(n² E + C E)`. -/
theorem detB_aadjC {n : ℕ} (N : ℕ) (b : Fin n → Fin n → ℤ) {e L E : ℕ}
    (hb : ∀ j i, (b j i).natAbs < 2 ^ e) (hNL : N < 2 ^ L)
    (hE : 2 * AdjElim.elimExp n e + L + 1 ≤ E) :
    DetB (prim.aadjC N b) (aadj N b) (Taadj prim.C n E) (Saadj prim.C n E) := by
  have hB : ∀ i j, ((blat b) i j).natAbs < 2 ^ e := fun i j => hb j i
  have hloop := prim.detB_elimLoop (E := E) (blat b) hB (by omega)
  have hreach := AdjElim.elimV_inv (blat b)
  have hbits := bits_reach_le (E := E) hB (by omega) hreach
  unfold aadjC
  refine (DetB.bind_le hloop (prim.detB_adjReadC N hB hNL hE hreach) le_rfl ?_).of_out
    (prim.out_aadjC N b)
  simp only [Saadj]
  omega

end Primitives

namespace Params

variable (prim : Primitives) (P : Params)

open _root_.IntegerFactorization.Comp Primitives LatDraw

/-- The bit bound `L + n² + e n` of the `A_adj` entries, `e = C n³ L` (`n = d + 1`). -/
abbrev Ba (C L : ℕ) : ℕ := L + (P.d + 1) * (P.d + 1) + C * (P.d + 1) ^ 3 * L * (P.d + 1)

/-- The exponent condition on `E` for `A_adj` (`detB_aadjC`, the entries of `B_lat` below
`2^{C n³ L}`, `n = d + 1`). -/
abbrev EadjOK (C L E : ℕ) : Prop :=
  2 * AdjElim.elimExp (P.d + 1) (C * (P.d + 1) ^ 3 * L) + L + 1 ≤ E

/-- The time of the set-up. -/
abbrev Tset (C L E : ℕ) : ℕ :=
  (P.d + 1) * (C * L ^ 3 + C * E ^ 2) + C * (P.d + 1) ^ 6 * L ^ 3 + (Taadj C (P.d + 1) E +
    (5 * (C * E ^ 2) + (P.d + 2) * (C * E ^ 2) + (5 * L + 2) * (3 * (C * E ^ 2))))

/-- The space of the set-up. -/
abbrev Sset (C L E : ℕ) : ℕ :=
  (P.d + 1) * (L + 1) + 1 + (E + 1 + C * E) + (L + 1) + (1 + C * (P.d + 1) ^ 3 * L) +
    Saadj C (P.d + 1) E + (P.d + 1) * ((P.d + 1) * (P.Ba C L + 1)) + (12 * (E + 1) + C * E) +
    (E + 1) + C * (P.d + 1) ^ 3 * L

theorem latSetupV_some {m : ℕ} {b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ} {η : ℤ}
    (h : latSetupV prim P m = some (b, A, η)) :
    prim.lllV P.N (fun j : Fin (P.d + 1) => entV P.N m j) = some b ∧ A = aadj P.N b ∧
      η = etaV P.d P.G := by
  unfold latSetupV at h
  rcases hb : prim.lllV P.N (fun j : Fin (P.d + 1) => entV P.N m j) with _ | b'
  · rw [hb] at h; cases h
  · rw [hb] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl⟩

/-- The `B_lat` entries are below `2^{C n³ L}` (they fit in the `lll` primitive's stated space). -/
theorem latSetupV_b_lt {m L : ℕ} (hL : lg P.N ≤ L) {b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ}
    {η : ℤ} (h : latSetupV prim P m = some (b, A, η)) :
    ∀ j i, (b j i).natAbs < 2 ^ (prim.C * (P.d + 1) ^ 3 * L) := by
  intro j i
  have h1 := prim.lllV_bits P.N _ (P.latSetupV_some prim h).1
  have h2 := bits_entry_le b j i
  refine natAbs_lt_of_bits (h2.trans (h1.trans (Nat.mul_le_mul_left _ hL)))

theorem latSetupV_A_lt {m L : ℕ} (hNL : P.N < 2 ^ L) (hL : lg P.N ≤ L)
    {b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ} {η : ℤ}
    (h : latSetupV prim P m = some (b, A, η)) : ∀ j i, (A j i).natAbs < 2 ^ P.Ba prim.C L := by
  obtain ⟨-, rfl, -⟩ := P.latSetupV_some prim h
  exact aadj_natAbs_lt P.N b (P.latSetupV_b_lt prim hL h) hNL

/-- **The set-up** (PDF p. 30: the standard basis, "apply deterministic `(3/4)`-LLL reduction",
"compute `A_adj` … by exact Gaussian elimination" (`detB_aadjC`), `η_{d+1}`). -/
theorem detB_latSetup (m : ℕ) {L E : ℕ} (hN1 : 1 ≤ P.N)
    (hNL : P.N < 2 ^ L) (hL1 : 1 ≤ L)
    (hd : P.d + 1 ≤ L)
    (hdN : P.d ≤ P.N) (hG : P.G < 2 ^ L) (hE : 10 * L + 6 ≤ E) (hEa : P.EadjOK prim.C L E)
    (hη : (etaV P.d P.G).natAbs < 2 ^ L) :
    DetB (latSetup prim P m) (latSetupV prim P m) (P.Tset prim.C L E) (P.Sset prim.C L E) := by
  have hlg : lg P.N ≤ L := lg_le_of_lt hNL hL1
  have hLE : L ≤ E := by omega
  have hent : ∀ j : Fin (P.d + 1), DetB (prim.entC P.N m j) (entV P.N m j)
      (prim.C * L ^ 3 + prim.C * E ^ 2) (E + 1 + prim.C * E) := fun j =>
    prim.detB_entC P.N m j hNL (by have := j.2; omega) hLE
  have hentb : ∀ j : Fin (P.d + 1), Sized.bits (entV P.N m j) ≤ L + 1 := fun j =>
    bits_int_le (lt_trans (entV_natAbs_lt P.N m j hN1) hNL)
  have hmap := DetB.mapC hent hentb
  have hbe : Sized.bits (entV P.N m : Fin (P.d + 1) → ℤ) ≤ (P.d + 1) * (L + 1) :=
    bits_vec_le hentb
  unfold latSetup
  refine DetB.bind_le hmap ?_ (t₂ := prim.C * (P.d + 1) ^ 6 * L ^ 3 + (Taadj prim.C (P.d + 1) E +
    (5 * (prim.C * E ^ 2) + (P.d + 2) * (prim.C * E ^ 2) + (5 * L + 2) * (3 * (prim.C * E ^ 2)))))
    (s₂ := P.Sset prim.C L E - ((P.d + 1) * (L + 1) + 1 + (E + 1 + prim.C * E) + (L + 1)))
    (by simp only [Tset]; omega) (by simp only [Sset]; omega)
  refine DetB.bind_le (prim.detB_lllC P.N _ hlg) ?_
    (t₂ := Taadj prim.C (P.d + 1) E + (5 * (prim.C * E ^ 2) + (P.d + 2) * (prim.C * E ^ 2) +
      (5 * L + 2) * (3 * (prim.C * E ^ 2))))
    (s₂ := Saadj prim.C (P.d + 1) E + (P.d + 1) * ((P.d + 1) * (P.Ba prim.C L + 1)) +
      (12 * (E + 1) + prim.C * E) + (E + 1)) (by omega) ?_
  · unfold latSetupV
    rcases hb : prim.lllV P.N (fun j : Fin (P.d + 1) => entV P.N m j) with _ | b
    · exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
    · have hbl : ∀ j i, (b j i).natAbs < 2 ^ (prim.C * (P.d + 1) ^ 3 * L) := fun j i =>
        natAbs_lt_of_bits ((bits_entry_le b j i).trans ((prim.lllV_bits P.N _ hb).trans
          (Nat.mul_le_mul_left _ hlg)))
      have hA := aadj_natAbs_lt P.N b hbl hNL
      have hAb : Sized.bits (aadj P.N b) ≤ (P.d + 1) * ((P.d + 1) * (P.Ba prim.C L + 1)) :=
        bits_vec_le fun j => bits_vec_le fun i => bits_int_le (hA j i)
      have hηb := bits_int_le (natAbs_mono hη hLE)
      refine DetB.bind_le (prim.detB_aadjC P.N b hbl hNL hEa) ?_ (t₂ := 5 * (prim.C * E ^ 2) +
        (P.d + 2) * (prim.C * E ^ 2) + (5 * L + 2) * (3 * (prim.C * E ^ 2)))
        (s₂ := 12 * (E + 1) + prim.C * E + (E + 1)) (by omega) (by omega)
      refine DetB.bind_le (prim.detB_etaC P.d P.G hd hG hE) (detB_pure _) (t₂ := 0) (s₂ := 0)
        (by omega) (by omega)
  · have : Sized.bits (prim.lllV P.N (entV P.N m : Fin (P.d + 1) → ℤ)) ≤
        1 + prim.C * (P.d + 1) ^ 3 * L := by
      rcases hb : prim.lllV P.N (entV P.N m : Fin (P.d + 1) → ℤ) with _ | b
      · show 1 + 0 ≤ _; omega
      · show 1 + Sized.bits b ≤ _
        have := (prim.lllV_bits P.N _ hb).trans (Nat.mul_le_mul_left _ hlg); omega
    simp only [Sset]; omega

/-- **The bounds of `B_R⁺`** (`latBounds`: `Rᵢ + η`, `2(Rᵢ + η) + 1` by `add`, `mul`, `add`). -/
theorem detB_latBounds (R : Fin (P.d + 1) → ℕ) (η : ℤ) {L E : ℕ} (hNL : P.N < 2 ^ L)
    (hR : ∀ i, R i ≤ P.N + 1) (hη0 : 0 ≤ η) (hηN : η ≤ P.N) (hE : L + 4 ≤ E) :
    DetB (latBounds prim P R η) (latBoundsV P R η) ((P.d + 1) * (3 * (prim.C * E ^ 2)))
      ((P.d + 1) * (2 * (E + 1)) + 1 + (3 * (E + 1) + prim.C * E)) := by
  have hE1 : 1 ≤ E := by omega
  have hpow : 2 ^ (L + 4) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE
  have h2 := two_natAbs_lt (show 2 ≤ E by omega)
  have h1 : ((1 : ℤ)).natAbs < 2 ^ E := by simpa using Nat.one_lt_two_pow (show E ≠ 0 by omega)
  have hent : ∀ i, DetB ((prim.add (R i) η).run >>=ᶜ fun h => (prim.mul 2 h).run >>=ᶜ fun t =>
      (prim.add t 1).run >>=ᶜ fun K => Comp.pure (h, K.toNat)) (latBoundsV P R η i)
      (3 * (prim.C * E ^ 2)) (3 * (E + 1) + prim.C * E) ∧
      Sized.bits (latBoundsV P R η i) ≤ 2 * (E + 1) := by
    intro i
    have hRi := hR i
    have hNp : P.N < 2 ^ (L + 4) :=
        lt_of_lt_of_le hNL (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hh : ((R i : ℤ) + η).natAbs < 2 ^ (L + 2) := by
      have : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
      omega
    have ht : (2 * ((R i : ℤ) + η)).natAbs < 2 ^ (L + 3) := two_mul_natAbs_lt hh
    have hK : (2 * ((R i : ℤ) + η) + 1).natAbs < 2 ^ (L + 4) := by
      have : 2 ^ (L + 4) = 2 * 2 ^ (L + 3) := by rw [pow_succ]; ring
      omega
    have bh := bits_int_le (natAbs_mono hh (show L + 2 ≤ E by omega))
    have bt := bits_int_le (natAbs_mono ht (show L + 3 ≤ E by omega))
    have bK := bits_int_le (natAbs_mono hK hE)
    have bK' := bits_nat_le (show (2 * ((R i : ℤ) + η) + 1).toNat < 2 ^ E by omega)
    refine ⟨?_, ?_⟩
    · refine DetB.bind_le (t₂ := 2 * (prim.C * E ^ 2)) (s₂ := 2 * (E + 1) + prim.C * E)
        (prim.detB_add hE1 (natAbs_natCast_lt (show R i < 2 ^ E by omega))
          (show η.natAbs < 2 ^ E by omega)) ?_ (by omega) (by omega)
      refine DetB.bind_le (t₂ := prim.C * E ^ 2) (s₂ := (E + 1) + prim.C * E)
        (prim.detB_mul hE1 h2 (natAbs_mono hh (by omega))) ?_ (by omega) (by omega)
      exact DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_add hE1 (natAbs_mono ht (by omega)) h1)
        (detB_pure _) (by omega) (by omega)
    · show Sized.bits ((R i : ℤ) + η) + Sized.bits (2 * ((R i : ℤ) + η) + 1).toNat ≤ _
      omega
  have := DetB.mapC (fun i => (hent i).1) (fun i => (hent i).2)
  refine this.mono le_rfl ?_
  omega

end Params

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp LatDraw

/-- The time of the deterministic part of a proposal (`detC`). -/
abbrev Tdet (C n E : ℕ) : ℕ :=
  n * (C * E ^ 2) + n * (C * E ^ 2) + n * (n * (2 * (C * E ^ 2))) + n * (4 * (C * E ^ 2)) +
    n * (n * (2 * (C * E ^ 2)) + C * E ^ 2)

/-- **The deterministic part of a proposal** (PDF p. 30: `x = u − h`, `y := A_adj(x − c̃₀)`,
`k_j := ⌊(2y_j + N)/(2N)⌋`, `c̃ := c̃₀ + B_lat k`; `detC`, by `add`, `mul`, `divmod`). -/
theorem detB_detC {n : ℕ} (N : ℕ) (b A : Fin n → Fin n → ℤ) (c0 h : Fin n → ℤ) (u : Fin n → ℕ)
    {Bb Ba ex E : ℕ} (hN1 : 1 ≤ N) (hNe : N < 2 ^ ex) (hb : ∀ j i, (b j i).natAbs < 2 ^ Bb)
    (hA : ∀ j i, (A j i).natAbs < 2 ^ Ba) (hc0 : ∀ s, (c0 s).natAbs < 2 ^ ex)
    (hh : ∀ s, (h s).natAbs < 2 ^ ex) (hu : ∀ s, u s < 2 ^ ex)
    (hE : Bb + Ba + ex + 2 * n + 6 ≤ E) :
    ∃ c, DetB (prim.detC N b A c0 h u) c (Tdet prim.C n E)
      (5 * (n * (E + 1)) + 6 * (E + 1) + prim.C * E + 1) ∧ Sized.bits c ≤ n * (E + 1) := by
  have hE1 : 1 ≤ E := by omega
  have mE : ∀ {a : ℤ} {e : ℕ}, a.natAbs < 2 ^ e → e ≤ E → a.natAbs < 2 ^ E :=
    fun ha he => natAbs_mono ha he
  -- `x = u − h`
  have hx : ∀ s, ((u s : ℤ) + -h s).natAbs < 2 ^ (ex + 1) := fun s =>
    natAbs_add_lt (natAbs_natCast_lt (hu s)) (by rw [Int.natAbs_neg]; exact hh s)
  have m1 := DetB.mapC (f := fun s => (prim.add (u s) (-h s)).run)
    (v := fun s => (u s : ℤ) + -h s) (b := E + 1)
    (fun s => prim.detB_add hE1 (mE (natAbs_natCast_lt (hu s)) (by omega))
      (by rw [Int.natAbs_neg]; exact mE (hh s) (by omega)))
    (fun s => bits_int_le (mE (hx s) (by omega)))
  set x : Fin n → ℤ := fun s => (u s : ℤ) + -h s
  -- `z = x − c̃₀`
  have hz : ∀ s, (x s + -c0 s).natAbs < 2 ^ (ex + 2) := fun s =>
    natAbs_add_lt (hx s) (by rw [Int.natAbs_neg]; exact natAbs_mono (hc0 s) (by omega))
  have m2 := DetB.mapC (f := fun s => (prim.add (x s) (-c0 s)).run)
    (v := fun s => x s + -c0 s) (b := E + 1)
    (fun s => prim.detB_add hE1 (mE (hx s) (by omega))
      (by rw [Int.natAbs_neg]; exact mE (hc0 s) (by omega)))
    (fun s => bits_int_le (mE (hz s) (by omega)))
  set z : Fin n → ℤ := fun s => x s + -c0 s
  -- `y = A_adj z`
  have hy : ∀ j, (∑ t, A j t * z t).natAbs < 2 ^ (Ba + (ex + 2) + n) := fun j =>
    natAbs_sum_mul_lt (A j) z (hA j) hz
  have m3 := DetB.mapC (f := fun j => prim.dotC n (A j) z)
    (v := fun j => ∑ t, A j t * z t) (b := E + 1)
    (fun j => prim.detB_dotC (E := E) (A j) z (by omega) (hA j) hz)
    (fun j => bits_int_le (mE (hy j) (by omega)))
  set y : Fin n → ℤ := fun j => ∑ t, A j t * z t
  -- `k = ⌊(2y + N)/(2N)⌋`
  have hk : ∀ j, (roundDiv (y j) N).natAbs < 2 ^ (Ba + ex + n + 4) := fun j => by
    refine lt_of_le_of_lt (natAbs_roundDiv_le _ _) ?_
    have h2y := two_mul_natAbs_lt (hy j)
    have hN' : ((N : ℤ)).natAbs < 2 ^ (Ba + (ex + 2) + n + 1) :=
      natAbs_mono (natAbs_natCast_lt hNe) (by omega)
    have := natAbs_add_lt h2y hN'
    exact natAbs_mono this (by omega)
  have m4 := DetB.mapC (f := fun j => prim.rdC (y j) N)
    (v := fun j => roundDiv (y j) N) (b := E + 1)
    (fun j => prim.detB_rdC (E := E) (y j) hN1 (hy j)
      (lt_of_lt_of_le hNe (Nat.pow_le_pow_right (by norm_num) (by omega))) (by omega))
    (fun j => bits_int_le (mE (hk j) (by omega)))
  set k : Fin n → ℤ := fun j => roundDiv (y j) N
  -- `c̃ = c̃₀ + B_lat k`
  have hs : ∀ s, (∑ j, b j s * k j).natAbs < 2 ^ (Bb + (Ba + ex + n + 4) + n) := fun s =>
    natAbs_sum_mul_lt (fun j => b j s) k (fun j => hb j s) hk
  have hcs : ∀ s, (c0 s + ∑ j, b j s * k j).natAbs < 2 ^ E := fun s =>
    mE (natAbs_add_lt (natAbs_mono (hc0 s) (by omega)) (hs s)) (by omega)
  have m5 := DetB.mapC (f := fun s => prim.dotC n (fun j => b j s) k >>=ᶜ fun t =>
      (prim.add (c0 s) t).run)
    (v := fun s => c0 s + ∑ j, b j s * k j) (b := E + 1)
    (t := n * (2 * (prim.C * E ^ 2)) + prim.C * E ^ 2) (s := 2 * (E + 1) + prim.C * E)
    (fun s => DetB.bind_le (prim.detB_dotC (E :=
        E) (fun j => b j s) k (by omega) (fun j => hb j s) hk)
      (prim.detB_add hE1 (mE (hc0 s) (by omega)) (mE (hs s) (by omega))) le_rfl
      (by have := bits_int_le (mE (hs s) (by omega)); omega))
    (fun s => bits_int_le (hcs s))
  have bx : Sized.bits x ≤ n * (E + 1) := bits_vec_le fun s => bits_int_le (mE (hx s) (by omega))
  have bz : Sized.bits z ≤ n * (E + 1) := bits_vec_le fun s => bits_int_le (mE (hz s) (by omega))
  have by' : Sized.bits y ≤ n * (E + 1) :=
    bits_vec_le fun s => bits_int_le (mE (hy s) (by omega))
  have bk : Sized.bits k ≤ n * (E + 1) := bits_vec_le fun s => bits_int_le (mE (hk s) (by omega))
  refine ⟨fun s => c0 s + ∑ j, b j s * k j, ?_, bits_vec_le fun s => bits_int_le (hcs s)⟩
  unfold detC
  refine DetB.bind_le m1 ?_ (t₂ := Tdet prim.C n E - n * (prim.C * E ^ 2))
    (s₂ := 4 * (n * (E + 1)) + 6 * (E + 1) + prim.C * E + 1) (by simp only [Tdet]; omega)
    (by omega)
  refine DetB.bind_le m2 ?_ (t₂ := Tdet prim.C n E - n * (prim.C * E ^ 2) - n * (prim.C * E ^ 2))
    (s₂ := 3 * (n * (E + 1)) + 6 * (E + 1) + prim.C * E + 1) (by simp only [Tdet]; omega)
    (by omega)
  refine DetB.bind_le m3 ?_ (t₂ := n * (4 * (prim.C * E ^ 2)) +
      n * (n * (2 * (prim.C * E ^ 2)) + prim.C * E ^ 2))
    (s₂ := 2 * (n * (E + 1)) + 6 * (E + 1) + prim.C * E + 1) (by simp only [Tdet]; omega)
    (by omega)
  refine DetB.bind_le m4 m5 (by omega) (by omega)

/-- **The proposal's deterministic part with its test** (`propDetC`: "accepting iff `c̃ ∈ B_R`",
the test uncharged); its result has at most `2 + n (L + 2)` bits when every `Rᵢ < 2^{L+1}`. -/
theorem detB_propDetC {n : ℕ} (N : ℕ) (b A : Fin n → Fin n → ℤ) (c0 h : Fin n → ℤ)
    (R : Fin n → ℕ) (u : Fin n → ℕ) {Bb Ba ex E L : ℕ} (hN1 : 1 ≤ N) (hNe : N < 2 ^ ex)
    (hb : ∀ j i, (b j i).natAbs < 2 ^ Bb) (hA : ∀ j i, (A j i).natAbs < 2 ^ Ba)
    (hc0 : ∀ s, (c0 s).natAbs < 2 ^ ex) (hh : ∀ s, (h s).natAbs < 2 ^ ex)
    (hu : ∀ s, u s < 2 ^ ex) (hE : Bb + Ba + ex + 2 * n + 6 ≤ E) (hR : ∀ s, R s < 2 ^ (L + 1)) :
    ∃ o, DetB (prim.propDetC N b A c0 h R u) o (Tdet prim.C n E)
      (5 * (n * (E + 1)) + 6 * (E + 1) + prim.C * E + 1) ∧ Sized.bits o ≤ 2 + n * (L + 2) := by
  obtain ⟨c, hc, hcb⟩ := prim.detB_detC N b A c0 h u hN1 hNe hb hA hc0 hh hu hE
  refine ⟨_, DetB.bind_le hc (detB_pure _) (t₂ := 0) (s₂ := 0) (by omega) (by omega), ?_⟩
  · split_ifs with hcR
    · show 1 + (1 + Sized.bits c) ≤ _
      have : Sized.bits c ≤ n * (L + 2) := bits_vec_le fun s => bits_int_le
        (lt_of_le_of_lt (by have := hcR s; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this)
          (hR s))
      omega
    · show 1 + (1 + 0) ≤ _; omega

/-! ### The capped coordinate draws (§2.1 `uniform`: expected time and deterministic space
`O(log₂(K+1))`) -/

theorem expTime_drawU_le (K T : ℕ) : (prim.drawU K T).expTime ≤ ((prim.C * lg K : ℕ) : ℝ≥0∞) := by
  unfold drawU
  split_ifs with h
  · exact (prim.uniformCapped K T h.1 h.2).2.1.2.1
  · rw [Comp.expTime_pure]; exact zero_le

theorem drawU_spec (K T : ℕ) (ω : ℕ → Bool) : ∃ o, (prim.drawU K T).out ω = some o ∧
    Sized.bits o ≤ prim.C * lg K + 1 ∧ (prim.drawU K T).space ω ≤ (prim.C * lg K : ℕ) := by
  unfold drawU
  split_ifs with h
  · obtain ⟨o, ho, hb, hs⟩ := (prim.uniformCapped K T h.1 h.2).2.1.2.2 ω
    exact ⟨o, ho, by omega, hs⟩
  · exact ⟨none, rfl, by show 1 + 0 ≤ _; omega, by simp [Comp.space, Comp.pure]⟩

/-- The invariant of `drawVec`: every coordinate drawn so far has at most `C Lk + 1` bits. -/
def VecInv {n : ℕ} (B : ℕ) (s : Option (Fin n → ℕ)) : Prop :=
  ∀ v, s = some v → ∀ j, Sized.bits (v j) ≤ B

theorem vecPass_inv (T : ℕ) {n : ℕ} (K : Fin n → ℕ) {Lk : ℕ} (hK : ∀ i, lg (K i) ≤ Lk)
    (i : Fin n) (s : Option (Fin n → ℕ)) (hs : VecInv (prim.C * Lk + 1) s) (ω : ℕ → Bool)
    (s' : Option (Fin n → ℕ)) (h : (prim.vecPass T K i s).out ω = some s') :
    VecInv (prim.C * Lk + 1) s' := by
  rcases s with _ | v
  · simp only [vecPass, Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
    subst h; intro v hv; cases hv
  · simp only [vecPass, Comp.out_bind] at h
    obtain ⟨o, ho, hb, -⟩ := prim.drawU_spec (K i) T (evens ω)
    rw [ho, Option.bind_some] at h
    simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
    subst h
    rcases o with _ | a
    · intro v hv; cases hv
    · intro v' hv' j
      simp only [Option.map_some, Option.some.injEq] at hv'
      subst hv'
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]
        have : 1 + Sized.bits a ≤ prim.C * lg (K j) + 1 := hb
        have := Nat.mul_le_mul_left prim.C (hK j); omega
      · rw [Function.update_of_ne hj]; exact hs v rfl j

theorem space_vecPass_le (T : ℕ) {n : ℕ} (K : Fin n → ℕ) {Lk : ℕ} (hK : ∀ i, lg (K i) ≤ Lk)
    (i : Fin n) (s : Option (Fin n → ℕ)) (hs : VecInv (prim.C * Lk + 1) s) (ω : ℕ → Bool) :
    Sized.bits s + (prim.vecPass T K i s).space ω ≤
      ((1 + n * (prim.C * Lk + 1) + (prim.C * Lk + 1) : ℕ) : ℕ∞) := by
  have hbs : Sized.bits s ≤ 1 + n * (prim.C * Lk + 1) := by
    rcases s with _ | v
    · show 1 + 0 ≤ _; omega
    · show 1 + Sized.bits v ≤ _
      have := bits_vec_le (hs v rfl); omega
  have hCK : prim.C * lg (K i) ≤ prim.C * Lk := Nat.mul_le_mul_left _ (hK i)
  rcases s with _ | v
  · simp only [vecPass, Comp.space, Comp.pure, Option.elim_some, add_zero]
    exact_mod_cast (by omega)
  · have hsp : (prim.vecPass T K i (some v)).space ω ≤ ((prim.C * Lk + 1 : ℕ) : ℕ∞) := by
      simp only [vecPass]
      refine space_bind_le (fun ω => ?_) (fun ω o ho ω' => ?_) ω
      · obtain ⟨o, -, -, hs⟩ := prim.drawU_spec (K i) T ω
        exact hs.trans (by exact_mod_cast (by omega))
      · obtain ⟨o', ho', hb, -⟩ := prim.drawU_spec (K i) T ω
        rw [ho] at ho'; cases ho'
        simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
        exact_mod_cast (by omega)
    calc (Sized.bits (some v) : ℕ∞) + (prim.vecPass T K i (some v)).space ω
        ≤ ((1 + n * (prim.C * Lk + 1) : ℕ) : ℕ∞) + ((prim.C * Lk + 1 : ℕ) : ℕ∞) :=
          add_le_add (by exact_mod_cast hbs) hsp
      _ = _ := by push_cast; ring

theorem expTime_vecPass_le (T : ℕ) {n : ℕ} (K : Fin n → ℕ) {Lk : ℕ} (hK : ∀ i, lg (K i) ≤ Lk)
    (i : Fin n) (s : Option (Fin n → ℕ)) :
    (prim.vecPass T K i s).expTime ≤ ((prim.C * Lk : ℕ) : ℝ≥0∞) := by
  rcases s with _ | v
  · simp only [vecPass, Comp.expTime_pure]; exact zero_le
  · simp only [vecPass]
    rw [Comp.expTime_bind_pure (prim.meas_drawU _ _)]
    exact (prim.expTime_drawU_le _ _).trans (by exact_mod_cast Nat.mul_le_mul_left _ (hK i))

/-- **The `d + 1` capped coordinate draws** (`drawVec`, an overwrite loop): expected time
`≤ n C Lk`, space `≤ 1 + n (C Lk + 1) + C Lk + 1` for `lg Kᵢ ≤ Lk`. -/
theorem expTime_drawVec_le (T n : ℕ) (K : Fin n → ℕ) {Lk : ℕ} (hK : ∀ i, lg (K i) ≤ Lk) :
    (prim.drawVec T n K).expTime ≤ ((n * (prim.C * Lk) : ℕ) : ℝ≥0∞) := by
  have := Comp.expTime_iterate_le (prim.vecPass T K) (prim.meas_vecPass T K) (fun _ => True)
    ((prim.C * Lk : ℕ) : ℝ≥0∞) (fun _ _ _ _ _ _ => trivial)
    (fun i s _ => prim.expTime_vecPass_le T K hK i s) (List.finRange n) (some fun _ => 0) trivial
  unfold drawVec
  refine this.trans ?_
  simp

theorem space_drawVec_le (T n : ℕ) (K : Fin n → ℕ) {Lk : ℕ} (hK : ∀ i, lg (K i) ≤ Lk)
    (ω : ℕ → Bool) : (prim.drawVec T n K).space ω ≤
      ((1 + n * (prim.C * Lk + 1) + (prim.C * Lk + 1) : ℕ) : ℕ∞) :=
  Comp.space_iterate_le (prim.vecPass T K) (VecInv (prim.C * Lk + 1)) _
    (fun i s hs ω s' h => prim.vecPass_inv T K hK i s hs ω s' h)
    (fun i s hs ω => prim.space_vecPass_le T K hK i s hs ω) (List.finRange n) _
    (fun v hv j => by cases hv; show Sized.bits 0 ≤ _; show (0 : ℕ).size + 1 ≤ _; simp) ω

theorem drawVec_inv (T n : ℕ) (K : Fin n → ℕ) {Lk : ℕ} (hK : ∀ i, lg (K i) ≤ Lk)
    (ω : ℕ → Bool) (o : Option (Fin n → ℕ)) (h : (prim.drawVec T n K).out ω = some o) :
    VecInv (prim.C * Lk + 1) o :=
  Comp.out_iterate_inv (prim.vecPass T K) (VecInv (prim.C * Lk + 1))
    (fun i s hs ω s' h => prim.vecPass_inv T K hK i s hs ω s' h) (List.finRange n) _
    (fun v hv j => by cases hv; show (0 : ℕ).size + 1 ≤ _; simp) ω o h

end Primitives

/-! ### The capped loop's space -/

namespace Comp

/-- **Space of the capped loop**: the overwritten state is the last proposal's result (at most
`B ≥ 2` bits), so the loop runs in space `≤ B + S` for proposals of space `≤ S`. -/
theorem space_capLoop_le {α : Type} [Sized α] (T : ℕ) {prop : Comp (Option (Option α))} {B S : ℕ}
    (hB : 2 ≤ B) (hout : ∀ ω o, prop.out ω = some o → Sized.bits o ≤ B)
    (hsp : ∀ ω, prop.space ω ≤ S) (ω : ℕ → Bool) : (capLoop T prop).space ω ≤ (B + S : ℕ) := by
  have hpass_out : ∀ (x : Unit) (s : Option (Option α)), Sized.bits s ≤ B → ∀ ω s',
      (capPass prop x s).out ω = some s' → Sized.bits s' ≤ B := by
    intro x s hs ω s' h
    rcases s with _ | _ | a
    · simp only [capPass, out, pure, Option.map_some, Option.some.injEq] at h; subst h; exact hs
    · exact hout ω s' h
    · simp only [capPass, out, pure, Option.map_some, Option.some.injEq] at h; subst h; exact hs
  unfold capLoop
  refine space_bind_le (fun ω => ?_) (fun ω s hs ω' => ?_) ω
  · refine space_iterate_le (capPass prop) (fun s => Sized.bits s ≤ B) _ hpass_out
      (fun x s hs ω => ?_) _ _ (by show 1 + (1 + 0) ≤ B; omega) ω
    rcases s with _ | _ | a
    · simp only [capPass, space, pure, Option.elim_some, add_zero]; exact_mod_cast (by omega)
    · calc (Sized.bits (some none : Option (Option α)) : ℕ∞) + (capPass prop x (some none)).space ω
          ≤ (B : ℕ∞) + (S : ℕ∞) := add_le_add (by exact_mod_cast hs) (hsp ω)
        _ = _ := by push_cast; rfl
    · simp only [capPass, space, pure, Option.elim_some, add_zero]; exact_mod_cast (by omega)
  · have := out_iterate_inv (capPass prop) (fun s => Sized.bits s ≤ B) hpass_out _ _
      (by show 1 + (1 + 0) ≤ B; omega) ω s hs
    simp only [space, pure, Option.elim_some, add_zero]
    exact_mod_cast (by omega)

end Comp

/-! ### One proposal and the capped lattice draw (PDF p. 30) -/

namespace Params

variable (prim : Primitives) (P : Params)

open _root_.IntegerFactorization.Comp Primitives LatDraw

/-- The exponent bounding the drawn point and the inputs of a proposal. -/
abbrev ex (C L : ℕ) : ℕ := C * (L + 4) + L + 3

/-- The space of one proposal. -/
abbrev Sprop (C L E : ℕ) : ℕ :=
  (1 + (P.d + 1) * (C * (L + 4) + 1)) + (C * (L + 4) + 1) +
    (5 * ((P.d + 1) * (E + 1)) + 6 * (E + 1) + C * E + 1)

/-- The exponent condition on `E` for a proposal. -/
abbrev EpropOK (C L E : ℕ) : Prop :=
  C * (P.d + 1) ^ 3 * L + P.Ba C L + ex C L + 2 * (P.d + 1) + 6 ≤ E

theorem lgK_le (R : Fin (P.d + 1) → ℕ) (η : ℤ) {L : ℕ} (hNL : P.N < 2 ^ L)
    (hR : ∀ i, R i ≤ P.N + 1) (hη0 : 0 ≤ η) (hηN : η ≤ P.N) :
    ∀ i, lg (latBoundsV P R η i).2 ≤ L + 4 := by
  intro i
  refine lg_le_of_lt ?_ (by omega)
  have := hR i
  have : 2 ^ (L + 4) = 16 * 2 ^ L := by rw [pow_add]; ring
  simp only [latBoundsV]
  omega

theorem latProp_costs (b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ) (r : ℕ) (R : Fin (P.d + 1) → ℕ)
    (η : ℤ) {L E : ℕ} (hN1 : 1 ≤ P.N) (hNL : P.N < 2 ^ L) (hR : ∀ i, R i ≤ P.N + 1)
    (hη0 : 0 ≤ η) (hηN : η ≤ P.N) (hr : r < P.N)
    (hb : ∀ j i, (b j i).natAbs < 2 ^ (prim.C * (P.d + 1) ^ 3 * L))
    (hA : ∀ j i, (A j i).natAbs < 2 ^ P.Ba prim.C L) (hE : P.EpropOK prim.C L E) :
    (latProp prim P (latBoundsV P R η) b A r R).expTime ≤
        (((P.d + 1) * (prim.C * (L + 4)) + Tdet prim.C (P.d + 1) E : ℕ) : ℝ≥0∞) ∧
      (∀ ω, (latProp prim P (latBoundsV P R η) b A r R).space ω ≤ (P.Sprop prim.C L E : ℕ)) ∧
      (∀ ω o, (latProp prim P (latBoundsV P R η) b A r R).out ω = some o →
        Sized.bits o ≤ 2 + (P.d + 1) * (L + 2)) := by
  set K : Fin (P.d + 1) → ℕ := fun i => (latBoundsV P R η i).2
  have hex : ex prim.C L = prim.C * (L + 4) + L + 3 := rfl
  have hK := P.lgK_le R η hNL hR hη0 hηN
  have hpow : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h => Nat.pow_le_pow_right (by norm_num) h
  have hNe : P.N < 2 ^ ex prim.C L := lt_of_lt_of_le hNL (hpow (by omega))
  have hc0 : ∀ s, (c0v P r s).natAbs < 2 ^ ex prim.C L := fun s => by
    unfold c0v; split_ifs
    · exact natAbs_natCast_lt (lt_trans hr hNe)
    · simp
  have hh : ∀ s, ((latBoundsV P R η s).1).natAbs < 2 ^ ex prim.C L := fun s => by
    have := hR s
    have h4 : 2 ^ (L + 2) ≤ 2 ^ ex prim.C L := hpow (by omega)
    have : 2 ^ (L + 2) = 4 * 2 ^ L := by rw [pow_add]; ring
    simp only [latBoundsV]; omega
  have hRL : ∀ s, R s < 2 ^ (L + 1) := fun s => by
    have := hR s; rw [pow_succ]; omega
  have hcont : ∀ u : Fin (P.d + 1) → ℕ, VecInv (prim.C * (L + 4) + 1) (some u) →
      ∃ o, DetB (prim.propDetC P.N b A (c0v P r) (fun i => (latBoundsV P R η i).1) R u) o
        (Tdet prim.C (P.d + 1) E) (5 * ((P.d + 1) * (E + 1)) + 6 * (E + 1) + prim.C * E + 1) ∧
        Sized.bits o ≤ 2 + (P.d + 1) * (L + 2) := fun u hu =>
    prim.detB_propDetC P.N b A (c0v P r) _ R u hN1 hNe hb hA hc0 hh
      (fun s => lt_of_lt_of_le (nat_lt_of_bits (hu u rfl s)) (hpow (by omega))) hE hRL
  refine ⟨?_, fun ω => ?_, fun ω o ho => ?_⟩
  · unfold latProp
    refine (Comp.expTime_bind_le (prim.meas_drawVec _ _ _) (fun o => by
      rcases o with _ | u
      · exact Comp.meas_pure _
      · exact prim.meas_propDetC _ _ _ _ _ _ _) (prim.expTime_drawVec_le _ _ K hK)
      (B := ((Tdet prim.C (P.d + 1) E : ℕ) : ℝ≥0∞)) (fun ω o ho => ?_)).trans (by push_cast; rfl)
    rcases o with _ | u
    · rw [Comp.expTime_pure]; exact zero_le
    · obtain ⟨o', hd, -⟩ := hcont u (prim.drawVec_inv _ _ K hK ω _ ho)
      exact (Comp.expTime_le_of_time_le hd.time).trans (by simp)
  · unfold latProp
    refine space_bind_le (fun ω => (prim.space_drawVec_le _ _ K hK ω).trans
      (by exact_mod_cast (by simp only [Sprop]; omega))) (fun ω o ho ω' => ?_) ω
    have hinv := prim.drawVec_inv _ _ K hK ω _ ho
    have hbo : Sized.bits o ≤ 1 + (P.d + 1) * (prim.C * (L + 4) + 1) := by
      rcases o with _ | u
      · show 1 + 0 ≤ _; omega
      · show 1 + Sized.bits u ≤ _
        have := bits_vec_le (hinv u rfl); omega
    rcases o with _ | u
    · simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
      exact_mod_cast (by simp only [Sprop]; omega)
    · obtain ⟨o', hd, -⟩ := hcont u hinv
      calc (Sized.bits (some u) : ℕ∞) + (prim.propDetC P.N b A (c0v P r)
            (fun i => (latBoundsV P R η i).1) R u).space ω'
          ≤ ((1 + (P.d + 1) * (prim.C * (L + 4) + 1) : ℕ) : ℕ∞) +
            ((5 * ((P.d + 1) * (E + 1)) + 6 * (E + 1) + prim.C * E + 1 : ℕ) : ℕ∞) :=
            add_le_add (by exact_mod_cast hbo) (hd.space ω')
        _ ≤ _ := by rw [← Nat.cast_add]; exact_mod_cast (by simp only [Sprop]; omega)
  · unfold latProp at ho
    rw [Comp.out_bind] at ho
    obtain ⟨o₁, h₁, ho⟩ := Option.bind_eq_some_iff.1 ho
    rcases o₁ with _ | u
    · simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at ho
      subst ho; show 1 + 0 ≤ _; omega
    · obtain ⟨o', hd, hb'⟩ := hcont u (prim.drawVec_inv _ _ K hK _ _ h₁)
      rw [hd.out, Option.some.injEq] at ho
      subst ho; exact hb'

/-- The time of the capped lattice draw. -/
noncomputable abbrev Tlat (C L E : ℕ) : ℕ :=
  P.Tset C L E + ((P.d + 1) * (3 * (C * E ^ 2)) +
    P.Tel * ((P.d + 1) * (C * (L + 4)) + Tdet C (P.d + 1) E))

/-- The space of the capped lattice draw. -/
abbrev Slat (C L E : ℕ) : ℕ :=
  P.Sset C L E + (1 + C * (P.d + 1) ^ 3 * L + (P.d + 1) * ((P.d + 1) * (P.Ba C L + 1)) + (L + 1)) +
    ((P.d + 1) * (2 * (E + 1)) + 1 + (3 * (E + 1) + C * E)) + (P.d + 1) * (2 * (E + 1)) +
    (2 + (P.d + 1) * (L + 2)) + P.Sprop C L E

/-- **The capped lattice draw of Lemma 4.2(2)** (`latDraw`: the set-up, the bounds of `B_R⁺`, and
at most `⌈10(L̂₁+1)²⌉` proposals): expected time `≤ Tlat`, space `≤ Slat` on every coin
sequence. -/
theorem latDraw_costs (m r : ℕ) (R : Fin (P.d + 1) → ℕ) {L E : ℕ}
    (hN1 : 1 ≤ P.N)
    (hNL : P.N < 2 ^ L) (hL1 : 1 ≤ L) (hd : P.d + 1 ≤ L) (hdN : P.d ≤ P.N) (hG : P.G < 2 ^ L)
    (hE10 : 10 * L + 6 ≤ E) (hR : ∀ i, R i ≤ P.N + 1) (hr : r < P.N)
    (hη0 : 0 ≤ etaV P.d P.G) (hηN : etaV P.d P.G ≤ P.N) (hE : P.EpropOK prim.C L E)
    (hEa : P.EadjOK prim.C L E) :
    (latDraw prim P m r R).expTime ≤ (P.Tlat prim.C L E : ℝ≥0∞) ∧
      ∀ ω, (latDraw prim P m r R).space ω ≤ (P.Slat prim.C L E : ℕ) := by
  have hlg : lg P.N ≤ L := lg_le_of_lt hNL hL1
  have hηL : (etaV P.d P.G).natAbs < 2 ^ L := by omega
  have hS := P.detB_latSetup prim m hN1 hNL hL1 hd hdN hG hE10 hEa hηL
  have hcont_meas : ∀ st : Option (LatData P), (match st with
      | none => Comp.pure none
      | some (b, A, η) => latBounds prim P R η >>=ᶜ fun hK =>
          Comp.capLoop P.Tel (latProp prim P hK b A r R)).Meas := fun st => by
    rcases st with _ | ⟨b, A, η⟩
    · exact Comp.meas_pure _
    · exact Comp.meas_bind (meas_latBounds prim P R η) fun _ =>
        Comp.meas_capLoop (meas_latProp prim P _ _ _ _ _) _
  -- the facts at a setup value `some (b, A, η)`
  have hfacts : ∀ {b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ} {η : ℤ},
      latSetupV prim P m = some (b, A, η) →
      η = etaV P.d P.G ∧ (∀ j i, (b j i).natAbs < 2 ^ (prim.C * (P.d + 1) ^ 3 * L)) ∧
        (∀ j i, (A j i).natAbs < 2 ^ P.Ba prim.C L) ∧
        Sized.bits b ≤ prim.C * (P.d + 1) ^ 3 * L := fun h =>
    ⟨(P.latSetupV_some prim h).2.2, P.latSetupV_b_lt prim hlg h, P.latSetupV_A_lt prim hNL hlg h,
      (prim.lllV_bits P.N _ (P.latSetupV_some prim h).1).trans (Nat.mul_le_mul_left _ hlg)⟩
  have hB := fun η (h0 : 0 ≤ η) (hN : η ≤ (P.N : ℤ)) =>
    P.detB_latBounds prim R η hNL hR h0 hN (E := E) (by omega)
  refine ⟨?_, fun ω => ?_⟩
  · unfold latDraw
    refine (Comp.expTime_bind_le (meas_latSetup prim P m) hcont_meas
      (Comp.expTime_le_of_time_le hS.time) (B := (((P.d + 1) * (3 * (prim.C * E ^ 2)) +
        P.Tel * ((P.d + 1) * (prim.C * (L + 4)) + Tdet prim.C (P.d + 1) E) : ℕ) : ℝ≥0∞))
      (fun ω st hst => ?_)).trans (by simp only [Tlat]; push_cast; rfl)
    rw [hS.out, Option.some.injEq] at hst
    subst hst
    rcases hsv : latSetupV prim P m with _ | ⟨b, A, η⟩
    · simp only [Comp.expTime_pure]; exact zero_le
    · obtain ⟨rfl, hb, hA, -⟩ := hfacts hsv
      have hBd := hB _ hη0 hηN
      simp only
      refine (Comp.expTime_bind_le (meas_latBounds prim P R _)
        (fun _ => Comp.meas_capLoop (meas_latProp prim P _ _ _ _ _) _)
        (Comp.expTime_le_of_time_le hBd.time) (B := ((P.Tel * ((P.d + 1) * (prim.C * (L + 4)) +
          Tdet prim.C (P.d + 1) E) : ℕ) : ℝ≥0∞)) (fun ω hK hhK => ?_)).trans (by simp)
      rw [hBd.out, Option.some.injEq] at hhK
      subst hhK
      have := (P.latProp_costs prim b A r R _ hN1 hNL hR hη0 hηN hr hb hA hE).1
      exact (Comp.expTime_capLoop_le _ (meas_latProp prim P _ _ _ _ _) this).trans (by simp)
  · unfold latDraw
    refine space_bind_le (fun ω => (hS.space ω).trans (by exact_mod_cast (by
      simp only [Slat]; omega))) (fun ω st hst ω' => ?_) ω
    rw [hS.out, Option.some.injEq] at hst
    subst hst
    rcases hsv : latSetupV prim P m with _ | ⟨b, A, η⟩
    · simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
      exact_mod_cast (show Sized.bits (none : Option (LatData P)) ≤ P.Slat prim.C L E by
        show 1 + 0 ≤ _; simp only [Slat]; omega)
    · obtain ⟨rfl, hb, hA, hbb⟩ := hfacts hsv
      have hBd := hB _ hη0 hηN
      have hAb : Sized.bits A ≤ (P.d + 1) * ((P.d + 1) * (P.Ba prim.C L + 1)) :=
        bits_vec_le fun j => bits_vec_le fun i => bits_int_le (hA j i)
      have hηb := bits_int_le hηL
      have hst : Sized.bits (some (b, A, etaV P.d P.G) : Option (LatData P)) ≤
          1 + prim.C * (P.d + 1) ^ 3 * L + (P.d + 1) * ((P.d + 1) * (P.Ba prim.C L + 1)) +
            (L + 1) := by
        show 1 + (Sized.bits b + (Sized.bits A + Sized.bits (etaV P.d P.G))) ≤ _; omega
      have hKb : Sized.bits (latBoundsV P R (etaV P.d P.G)) ≤ (P.d + 1) * (2 * (E + 1)) := by
        refine bits_vec_le fun i => ?_
        show Sized.bits ((R i : ℤ) + etaV P.d P.G) +
          Sized.bits (2 * ((R i : ℤ) + etaV P.d P.G) + 1).toNat ≤ _
        have := hR i
        have hpE : 2 ^ (L + 4) ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ (L + 4) = 16 * 2 ^ L := by rw [pow_add]; ring
        have h1 := bits_int_le (show ((R i : ℤ) + etaV P.d P.G).natAbs < 2 ^ E by omega)
        have h2 := bits_nat_le (show (2 * ((R i : ℤ) + etaV P.d P.G) + 1).toNat < 2 ^ E by omega)
        omega
      have hlp := P.latProp_costs prim b A r R _ hN1 hNL hR hη0 hηN hr hb hA hE
      have hcap := fun ω => Comp.space_capLoop_le P.Tel (by omega) hlp.2.2 hlp.2.1 ω
      have hcont : ∀ ω', (latBounds prim P R (etaV P.d P.G) >>=ᶜ fun hK =>
          Comp.capLoop P.Tel (latProp prim P hK b A r R)).space ω' ≤
          (((P.d + 1) * (2 * (E + 1)) + 1 + (3 * (E + 1) + prim.C * E) +
            (P.d + 1) * (2 * (E + 1)) + ((2 + (P.d + 1) * (L + 2)) + P.Sprop prim.C L E) : ℕ) :
              ℕ∞) := fun ω' =>
        space_bind_le (fun ω => (hBd.space ω).trans (by exact_mod_cast (by omega)))
          (fun ω hK hhK ω'' => by
            rw [hBd.out, Option.some.injEq] at hhK
            subst hhK
            calc (Sized.bits (latBoundsV P R (etaV P.d P.G)) : ℕ∞) +
                  Comp.space (Comp.capLoop P.Tel
                    (latProp prim P (latBoundsV P R (etaV P.d P.G)) b A r R)) ω''
                ≤ (((P.d + 1) * (2 * (E + 1)) : ℕ) : ℕ∞) +
                  ((2 + (P.d + 1) * (L + 2) + P.Sprop prim.C L E : ℕ) : ℕ∞) :=
                  add_le_add (by exact_mod_cast hKb) (hcap ω'')
              _ ≤ _ := by rw [← Nat.cast_add]; exact_mod_cast (by omega)) ω'
      simp only
      calc (Sized.bits (some (b, A, etaV P.d P.G) : Option (LatData P)) : ℕ∞) +
            (latBounds prim P R (etaV P.d P.G) >>=ᶜ fun hK =>
              Comp.capLoop P.Tel (latProp prim P hK b A r R)).space ω'
          ≤ ((1 + prim.C * (P.d + 1) ^ 3 * L + (P.d + 1) * ((P.d + 1) * (P.Ba prim.C L + 1)) +
              (L + 1) : ℕ) : ℕ∞) + _ := add_le_add (by exact_mod_cast hst) (hcont ω')
        _ ≤ _ := by rw [← Nat.cast_add]; exact_mod_cast (by simp only [Slat]; omega)

end Params

/-! ### The parameter facts the composition uses (Lemma 2.8, Definition 4.1) -/

namespace PolyCtx

variable (C : PolyCtx) (prim : Primitives)

open _root_.IntegerFactorization.Comp Primitives LatDraw Real

/-- The facts about the parameters that the cost bound uses, from `P.Spec`, `LargeN N`,
`C.Hyp` and `RadiusParams P` (the hypotheses of the sampler's law theorems). -/
structure LapFacts : Prop where
  N1 : 1 ≤ C.N
  dL : C.d + 1 ≤ lg C.N
  dN : C.d ≤ C.N
  GN : C.P.G ≤ C.N
  g0 : C.g₀ ≤ C.N
  g1 : C.g₁ ≤ C.N
  hb : ∀ i, C.hbar i < 3
  M : C.P.M ≤ C.N
  W : C.P.W ≤ C.N
  Wm : C.P.Wm ≤ C.N + 1
  η0 : 0 ≤ etaV C.d C.P.G
  ηN : etaV C.d C.P.G ≤ C.N
  z : C.P.zetaNum.natAbs < 2 ^ C.P.prec
  p : C.P.prec ≤ 9 * lg C.N
  T : C.P.Tel ≤ 11 * lg C.N ^ 2
  Λ : C.P.Λ0 ≤ C.N
  L10 : 10 ≤ lg C.N

theorem lg_le_self {N : ℕ} (hN : 1 ≤ N) : lg N ≤ N :=
  max_le hN (Nat.size_le.2 Nat.lt_two_pow_self)

/-- The facts the cost proofs of Lemma 4.2(2) use, from the parameters and the context's sizes
only: `g₀, g₁ ≤ N` and `h̄ᵢ < 3` (no other part of Definition 4.1's hypotheses). -/
theorem lapFacts_of {C : PolyCtx} (hP : C.P.Spec) (hL : LargeN C.P.N) (hg0 : C.g₀ ≤ C.N)
    (hg1 : C.g₁ ≤ C.N) (hhb : ∀ i, C.hbar i < 3) (hR : Params.RadiusParams C.P) :
    C.LapFacts := by
  have hCN : C.N = C.P.N := rfl
  have hCd : C.d = C.P.d := rfl
  have hl := Params.latLarge hP hL
  have hN4 := hP.four_le_N
  have hlg := log_le_lg C.P.N
  have hlogN := hL.logN
  have hNpos : (0 : ℝ) < C.P.N := by exact_mod_cast (show 0 < C.P.N by omega)
  -- `2G ≤ N`
  have hG : 2 * C.P.G ≤ C.P.N := by
    have h := Params.two_G_le hP hL
    have hpos : (0 : ℝ) < 2 * C.P.G + 1 := by positivity
    have h1 : log (2 * C.P.G + 1) ≤ log C.P.N := by
      linarith [log_nonneg (show (1 : ℝ) ≤ C.P.N by exact_mod_cast (show 1 ≤ C.P.N by omega))]
    have h2 : (2 * (C.P.G : ℝ) + 1) ≤ C.P.N := (log_le_log_iff hpos hNpos).1 h1
    have : 2 * (C.P.G : ℝ) ≤ C.P.N := by linarith
    exact_mod_cast this
  -- `M ≤ N` (as in `radius_params`)
  obtain ⟨hm, -, eN, -⟩ := Params.m_facts hP hL
  have hU := hL.U
  obtain ⟨hM1, hM2, hM0⟩ := Params.M_log hP hL
  have hMN : C.P.M ≤ C.P.N := by
    have hlN : log (C.P.M : ℝ) ≤ log (C.P.N : ℝ) := by rw [eN]; nlinarith
    have hM0' : (0 : ℝ) < C.P.M := by linarith
    have : (C.P.M : ℝ) ≤ C.P.N := by
      rw [← exp_log hM0', ← exp_log hNpos]; exact exp_le_exp.2 hlN
    exact_mod_cast this
  have hlogM : 1 ≤ log (C.P.M : ℝ) := by nlinarith
  have hM2' : 2 ≤ C.P.M := by
    have : (2 : ℝ) ≤ C.P.M := by
      have h := exp_log (show (0 : ℝ) < C.P.M by linarith)
      rw [← h]
      have := add_one_le_exp (log (C.P.M : ℝ)); linarith
    exact_mod_cast this
  have hWM : C.P.W ≤ C.P.M := Nat.div_le_self _ _
  have hWc := (Params.Wcut_bounds hP hL).2
  have hlgN1 : (10 : ℝ) ≤ lg C.P.N := by linarith
  refine ⟨by omega
      , ?_, ?_, by omega, by omega, by omega, hhb, hMN, by omega, ?_, Params.etaV_nonneg _ _,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hl.dlog
    have : ((C.d + 1 : ℕ) : ℝ) ≤ lg C.P.N := by push_cast; linarith
    exact_mod_cast this
  · have : ((C.d + 1 : ℕ) : ℝ) ≤ lg C.P.N := by have := hl.dlog; push_cast; linarith
    have h1 : C.d + 1 ≤ lg C.P.N := by exact_mod_cast this
    have := lg_le_self (show 1 ≤ C.P.N by omega); omega
  · show max C.P.Wcut C.P.W ≤ C.P.N + 1; omega
  · -- `η_{d+1} ≤ W_cut ≤ W ≤ N`
    have h1 := (Params.eta_le_slack C.d C.P.G).2
    have h2 := hl.slack
    have h3 := hl.wcut
    have hL39 : (1 : ℝ) ≤ L23 C.P.N 3.9 := one_le_exp (by nlinarith [hl.lam])
    have hWc0 : (0 : ℝ) ≤ C.P.Wcut := by positivity
    have h4 : (C.P.Wcut : ℝ) / L23 C.P.N 3.9 ≤ C.P.Wcut := div_le_self hWc0 hL39
    have hc0 : (0 : ℝ) ≤ (⌈((C.d + 1 : ℝ) * 2 ^ (((C.d : ℝ) + 3) / 2) * C.P.G)⌉₊ : ℝ) := by
      positivity
    have h5 : (⌈((C.d + 1 : ℝ) * 2 ^ (((C.d : ℝ) + 3) / 2) * C.P.G)⌉₊ : ℝ) ≤
        (16 * (C.d + 1) * ⌈((C.d + 1 : ℝ) * 2 ^ (((C.d : ℝ) + 3) / 2) * C.P.G)⌉₊ : ℝ) := by
      have : (1 : ℝ) ≤ 16 * ((C.d : ℝ) + 1) := by have := Nat.cast_nonneg (α := ℝ) C.d; linarith
      nlinarith
    have h6 : (etaV C.d C.P.G : ℝ) ≤ C.P.Wcut := by linarith
    have h7 : (C.P.Wcut : ℤ) ≤ C.P.N := by exact_mod_cast (by omega : C.P.Wcut ≤ C.P.N)
    have h8 : etaV C.d C.P.G ≤ (C.P.Wcut : ℤ) := by exact_mod_cast h6
    omega
  · obtain ⟨h0, h1, -⟩ := hR.zeta_facts
    unfold Params.zq at h0 h1
    have hp : (0 : ℝ) < 2 ^ C.P.prec := by positivity
    rw [div_pos_iff_of_pos_right hp] at h0
    rw [div_lt_one hp] at h1
    have h0' : 0 < C.P.zetaNum := by exact_mod_cast h0
    have h1' : C.P.zetaNum < 2 ^ C.P.prec := by exact_mod_cast h1
    rw [← Int.ofNat_lt, Int.natCast_natAbs, abs_of_pos h0']
    exact_mod_cast h1'
  · have hlnh := abs_le.1 (hP.lnh_nat_err_le_hundredth hM2' hMN)
    have h0r : (0 : ℝ) ≤ 8 * ((C.P.lnh (C.P.M : ℚ) : ℚ) : ℝ) := by
      have : (0 : ℝ) ≤ log (C.P.M : ℝ) := by linarith
      linarith [hlnh.1]
    have h0q : (0 : ℚ) ≤ 8 * C.P.lnh (C.P.M : ℚ) := by exact_mod_cast h0r
    have h1q : (C.P.prec : ℚ) < 8 * C.P.lnh (C.P.M : ℚ) + 1 := Nat.ceil_lt_add_one h0q
    have h1 : (C.P.prec : ℝ) < 8 * ((C.P.lnh (C.P.M : ℚ) : ℚ) : ℝ) + 1 := by exact_mod_cast h1q
    have hlogMN : log (C.P.M : ℝ) ≤ log C.P.N :=
      log_le_log (by linarith) (by exact_mod_cast hMN)
    have : (C.P.prec : ℝ) ≤ 9 * lg C.P.N := by linarith [hlnh.2]
    exact_mod_cast this
  · have h1 := hl.Thi
    have h2 : (log C.P.N) ^ 2 ≤ (lg C.P.N : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hlg 2
    have : (C.P.Tel : ℝ) ≤ 11 * (lg C.P.N : ℝ) ^ 2 := by linarith
    exact_mod_cast this
  · -- `Λ₀ = α_Lap W ≤ W/4 ≤ N` (`RadiusParams`: `α_Lap ≤ 1/4`)
    obtain ⟨-, hαW, -⟩ := hR.αL_facts
    obtain ⟨hW2, -, -, hα, -⟩ := hR
    have hW0 : (0 : ℝ) ≤ C.P.W := by positivity
    have h1 : (C.P.Λ0 : ℝ) ≤ C.P.W := by nlinarith
    have h2 : C.P.Λ0 ≤ C.P.W := by exact_mod_cast h1
    omega
  · exact_mod_cast hlgN1

/-- `LapFacts` for a context satisfying Definition 4.1's hypotheses (`G ≤ g₀, g₁ ≤ 2G ≤ N`). -/
theorem lapFacts {C : PolyCtx} (hP : C.P.Spec) (hL : LargeN C.P.N) (hH : C.Hyp)
    (hR : Params.RadiusParams C.P) : C.LapFacts := by
  obtain ⟨⟨-, -, hG0', -, hG1', -, -⟩, -, hhb, -⟩ := hH
  have hN4 := hP.four_le_N
  have hG : 2 * C.P.G ≤ C.P.N := by
    have h := Params.two_G_le hP hL
    have hpos : (0 : ℝ) < 2 * C.P.G + 1 := by positivity
    have hNpos : (0 : ℝ) < C.P.N := by exact_mod_cast (show 0 < C.P.N by omega)
    have h1 : log (2 * C.P.G + 1) ≤ log C.P.N := by
      linarith [log_nonneg (show (1 : ℝ) ≤ C.P.N by exact_mod_cast (show 1 ≤ C.P.N by omega))]
    have h2 : (2 * (C.P.G : ℝ) + 1) ≤ C.P.N := (log_le_log_iff hpos hNpos).1 h1
    have : 2 * (C.P.G : ℝ) ≤ C.P.N := by linarith
    exact_mod_cast this
  exact lapFacts_of hP hL (by show C.g₀ ≤ C.P.N; omega) (by show C.g₁ ≤ C.P.N; omega) hhb hR

end PolyCtx

/-! ### The arithmetic of the totals -/

namespace LapCost



/-- The bit bound `E = 16 (C + 1) L⁵` on every integer of the sampler. -/
abbrev Ebig (C L : ℕ) : ℕ := 16 * (C + 1) * L ^ 5

theorem E_conds (C L d : ℕ) (hL : 1 ≤ L) (hd : d + 1 ≤ L) :
    C * L + L + 1 ≤ Ebig C L ∧ (C + 1) * (L * (d + 1) + d + 3) ≤ Ebig C L ∧
      10 * L + 6 ≤ Ebig C L ∧
      C * (d + 1) ^ 3 * L + (L + (d + 1) * (d + 1) + C * (d + 1) ^ 3 * L * (d + 1)) +
        (C * (L + 4) + L + 3) + 2 * (d + 1) + 6 ≤ Ebig C L ∧
      2 * AdjElim.elimExp (d + 1) (C * (d + 1) ^ 3 * L) + L + 1 ≤ Ebig C L := by
  obtain ⟨j, rfl⟩ : ∃ j, L = d + 1 + j := ⟨L - (d + 1), by omega⟩
  simp only [Ebig, AdjElim.elimExp]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf <;> omega

/-- The expected-time total: radii, `m_N`, `r_N`, the capped lattice draw. -/
theorem time_arith (C L A d p T E : ℕ) (hE : E = 16 * (C + 1) * L ^ 5) (hd : d ≤ L)
    (hp : p ≤ 9 * L) (hT : T ≤ 11 * L ^ 2) (hL : 1 ≤ L) (hA : 1 ≤ A) :
    ((6 * p + 5) * (C * E ^ 2) + (d + 1) * (4 * p + C * A)) + (3 * (C * E ^ 2) + (7 * (C * E ^ 2) +
      d * (4 * (C * E ^ 2)) + d * (C * E ^ 2) + (((d + 1) * (C * L ^ 3 + C * E ^ 2) +
      C * (d + 1) ^ 6 * L ^ 3 + (Primitives.Taadj C (d + 1) E + (5 * (C * E ^ 2) +
      (d + 2) * (C * E ^ 2) +
      (5 * L + 2) * (3 * (C * E ^ 2))))) + ((d + 1) * (3 * (C * E ^ 2)) +
      T * ((d + 1) * (C * (L + 4)) + ((d + 1) * (C * E ^ 2) + (d + 1) * (C * E ^ 2) +
        (d + 1) * ((d + 1) * (2 * (C * E ^ 2))) + (d + 1) * (4 * (C * E ^ 2)) +
        (d + 1) * ((d + 1) * (2 * (C * E ^ 2)) + C * E ^ 2)))))))
      ≤ 2 ^ 20 * (C + 1) ^ 3 * (L ^ 14 * A) := by
  subst hE
  simp only [Primitives.Taadj]
  have hd1 : d + 1 ≤ L + 1 := by omega
  have hd2 : d + 2 ≤ L + 2 := by omega
  calc _ ≤ ((6 * (9 * L) + 5) * (C * (16 * (C + 1) * L ^ 5) ^ 2) +
      (L + 1) * (4 * (9 * L) + C * A)) + (3 * (C * (16 * (C + 1) * L ^ 5) ^ 2) +
      (7 * (C * (16 * (C + 1) * L ^ 5) ^ 2) + L * (4 * (C * (16 * (C + 1) * L ^ 5) ^ 2)) +
      L * (C * (16 * (C + 1) * L ^ 5) ^ 2) + (((L + 1) * (C * L ^ 3 +
      C * (16 * (C + 1) * L ^ 5) ^ 2) + C * (L + 1) ^ 6 * L ^ 3 +
      ((L + 1) * (2 * ((L + 1) * ((L + 1) * (4 * (C * (16 * (C + 1) * L ^ 5) ^ 2))))) +
        (L + 1) * ((L + 1) * (2 * (C * (16 * (C + 1) * L ^ 5) ^ 2))) +
      (5 * (C * (16 * (C + 1) * L ^ 5) ^ 2) + (L + 2) * (C * (16 * (C + 1) * L ^ 5) ^ 2) +
      (5 * L + 2) * (3 * (C * (16 * (C + 1) * L ^ 5) ^ 2))))) +
      ((L + 1) * (3 * (C * (16 * (C + 1) * L ^ 5) ^ 2)) +
      (11 * L ^ 2) * ((L + 1) * (C * (L + 4)) + ((L + 1) * (C * (16 * (C + 1) * L ^ 5) ^ 2) +
        (L + 1) * (C * (16 * (C + 1) * L ^ 5) ^ 2) +
        (L + 1) * ((L + 1) * (2 * (C * (16 * (C + 1) * L ^ 5) ^ 2))) +
        (L + 1) * (4 * (C * (16 * (C + 1) * L ^ 5) ^ 2)) +
        (L + 1) * ((L + 1) * (2 * (C * (16 * (C + 1) * L ^ 5) ^ 2)) +
          C * (16 * (C + 1) * L ^ 5) ^ 2))))))) := by gcongr
    _ ≤ _ := by
      obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
      obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
      ring_nf
      omega

/-- The space total (with `P ≤ 9L`, `lg max(W_cut, W+1) ≤ L + 1` already substituted). -/
theorem space_arith (P : Params) (C L A : ℕ) (hd : P.d + 1 ≤ L)
    (hA : 1 ≤ A) :
    (12 * (Ebig C L + 1) + C * Ebig C L) + (9 * L + 1) + (P.d + 1) * (L + 2) + (L + 2) +
      (36 * L + 2 + C * (9 * L)) +
      (P.d + 1) * (L + 2) + (5 * (Ebig C L + 1) + 2 * (C * Ebig C L)) + (L + 1) +
      (9 * (Ebig C L + 1) + 2 * (C * Ebig C L)) + (L + 1) + P.Slat C L (Ebig C L) ≤
      2 ^ 20 * (C + 1) ^ 2 * (L ^ 8 * A) := by
  simp only [Params.Slat, Params.Sset, Params.Sprop, Params.Ba, Ebig]
  generalize P.d = d at *
  let F : ℕ → ℕ := fun d =>
    (12 * (16 * (C + 1) * L ^ 5 + 1) + C * (16 * (C + 1) * L ^ 5)) + (9 * L + 1) +
      (d + 1) * (L + 2) + (L + 2) + (36 * L + 2 + C * (9 * L)) +
      (d + 1) * (L + 2) + (5 * (16 * (C + 1) * L ^ 5 + 1) + 2 * (C * (16 * (C + 1) * L ^ 5))) +
      (L + 1) + (9 * (16 * (C + 1) * L ^ 5 + 1) + 2 * (C * (16 * (C + 1) * L ^ 5))) + (L + 1) +
      ((d + 1) * (L + 1) + 1 + (16 * (C + 1) * L ^ 5 + 1 + C * (16 * (C + 1) * L ^ 5)) + (L + 1) +
        (1 + C * (d + 1) ^ 3 * L) + Primitives.Saadj C (d + 1) (16 * (C + 1) * L ^ 5) +
        (d + 1) * ((d + 1) * (L + (d + 1) * (d + 1) + C * (d + 1) ^ 3 * L * (d + 1) + 1)) +
        (12 * (16 * (C + 1) * L ^ 5 + 1) + C * (16 * (C + 1) * L ^ 5)) +
        (16 * (C + 1) * L ^ 5 + 1) + C * (d + 1) ^ 3 * L +
      (1 + C * (d + 1) ^ 3 * L +
        (d + 1) * ((d + 1) * (L + (d + 1) * (d + 1) + C * (d + 1) ^ 3 * L * (d + 1) + 1)) +
        (L + 1)) +
      ((d + 1) * (2 * (16 * (C + 1) * L ^ 5 + 1)) + 1 +
        (3 * (16 * (C + 1) * L ^ 5 + 1) + C * (16 * (C + 1) * L ^ 5))) +
      (d + 1) * (2 * (16 * (C + 1) * L ^ 5 + 1)) + (2 + (d + 1) * (L + 2)) +
      ((1 + (d + 1) * (C * (L + 4) + 1)) + (C * (L + 4) + 1) +
        (5 * ((d + 1) * (16 * (C + 1) * L ^ 5 + 1)) + 6 * (16 * (C + 1) * L ^ 5 + 1) +
          C * (16 * (C + 1) * L ^ 5) + 1)))
  show F d ≤ _
  have h1 : F d ≤ F L := by
    have : d ≤ L := by omega
    simp only [F, Primitives.Saadj, Primitives.Sloop, Primitives.Shalf, Primitives.Sread]
    gcongr
  refine h1.trans ?_
  simp only [F, Primitives.Saadj, Primitives.Sloop, Primitives.Shalf, Primitives.Sread]
  obtain ⟨l, rfl⟩ : ∃ l, L = l + 1 := ⟨L - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ a, A = a + 1 := ⟨A - 1, by omega⟩
  ring_nf
  omega

end LapCost

/-! ### Lemma 4.2(2): the cost class -/

namespace PolyCtx

variable (C : PolyCtx) (prim : Primitives)

open _root_.IntegerFactorization.Comp Primitives LatDraw

/-- `E = Ebig C L` covers the operands of `ζ̂` (`detB_zetaComp`): `(P+3)(L+P+3) ≤ 16(C+1)L⁵`
for `P ≤ 9L`, `L ≥ 10`. -/
theorem zeta_cond (c : ℕ) {p L : ℕ} (hp : p ≤ 9 * L) (hL : 10 ≤ L) :
    (p + 3) * (L + p + 3) ≤ Ebig c L := by
  have h1 : (p + 3) * (L + p + 3) ≤ (9 * L + 3) * (10 * L + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (9 * L + 3) * (10 * L + 3) ≤ 16 * 1 * L ^ 5 := by
    obtain ⟨l, rfl⟩ : ∃ l, L = l + 10 := ⟨L - 10, by omega⟩
    ring_nf; omega
  have h3 : 16 * 1 * L ^ 5 ≤ Ebig c L := by
    simp only [Ebig]; gcongr; omega
  omega

variable {C} in
include prim in
theorem lap_conds (hf : C.LapFacts) :
    prim.C * lg C.N + lg C.N + 1 ≤ Ebig prim.C (lg C.N) ∧
      (prim.C + 1) * C.Hh (lg C.N) ≤ Ebig prim.C (lg C.N) ∧
      10 * lg C.N + 6 ≤ Ebig prim.C (lg C.N) ∧
      C.P.EpropOK prim.C (lg C.N) (Ebig prim.C (lg C.N)) ∧
      C.P.EadjOK prim.C (lg C.N) (Ebig prim.C (lg C.N)) :=
  E_conds prim.C (lg C.N) C.d (one_le_lg _) hf.dL

/-- **Lemma 4.2(2), expected time** (PDF p. 29: "There is a uniform zero-error Las Vegas Turing
machine outputting `c̃ ∈ L̃_N ∩ B̃` … in expected time … `(ln N)^{O(1)}`"), by the composition of
PDF p. 30: `ζ̂` and the `d + 1` radii ("`4P` fair bits", binary search "time `(ln N)^{O(1)}`"),
`m_N`, `r_N`, the set-up (`(3/4)`-LLL, `A_adj` "in deterministic `(ln N)^{O(1)}` time", `η_{d+1}`),
and at most `⌈10(L̂₁+1)²⌉ ≤ 11 (lg N)²` proposals: expected time
`≤ 2^20 (C+1)³ (lg N)^(C+14)`, for every context of the law theorems (`P.Spec`, `LargeN N`,
`C.Hyp`, `RadiusParams P`). -/
theorem expTime_lapSampler_le [StatedStepCosts prim.C] (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hH : C.Hyp)
    (hR : Params.RadiusParams C.P) :
    (C.lapSampler prim).expTime ≤
      ((2 ^ 20 * (prim.C + 1) ^ 3 * lg C.N ^ (prim.C + 14) : ℕ) : ℝ≥0∞) := by
  have hf := lapFacts hP hL hH hR
  have hNL : C.N < 2 ^ lg C.N := lt_two_pow_lg _
  have hL1 : 1 ≤ lg C.N := one_le_lg _
  obtain ⟨c1, c2, c3, c4, c5⟩ := lap_conds prim hf
  have hGL : C.P.G < 2 ^ lg C.N := lt_of_le_of_lt hf.GN hNL
  obtain ⟨m₀, hm, -⟩ := C.detB_mNC prim hf.N1 hNL hL1 hf.g0 hf.g1 c1
  obtain ⟨r₀, hr, hrN⟩ := C.detB_rNC prim hf.N1 hNL hf.g0 hf.g1 hf.hb hf.M hf.W c2
  have hz := C.P.detB_zetaComp prim (L := lg C.N) (E := Ebig prim.C (lg C.N))
    (lt_of_le_of_lt hf.Λ hNL) (lt_of_le_of_lt hf.W hNL) (zeta_cond prim.C hf.p hf.L10)
  unfold lapSampler
  refine (Comp.expTime_bind_le (C.P.meas_radiusSampler prim) (fun _ =>
      Comp.meas_bind (C.meas_mNC prim) fun _ => Comp.meas_bind (C.meas_rNC prim) fun _ =>
        Params.meas_latDraw prim C.P _ _ _)
    (Comp.expTime_le_of_time_le (C.P.time_radiusSampler_le prim hz.time))
    (B := ((3 * (prim.C * Ebig prim.C (lg C.N) ^ 2) : ℕ) : ℝ≥0∞) +
      ((((7 * (prim.C * Ebig prim.C (lg C.N) ^ 2) +
        C.d * (4 * (prim.C * Ebig prim.C (lg C.N) ^ 2)) +

        C.d * (prim.C * Ebig prim.C (lg C.N) ^ 2)) : ℕ) : ℝ≥0∞) +
      (C.P.Tlat prim.C (lg C.N) (Ebig prim.C (lg C.N)) : ℝ≥0∞))) (fun ω R hRo => ?_)).trans ?_
  · have hR' : ∀ i, R i ≤ C.N + 1 := fun i => (C.P.radiusSampler_inv prim ω R hRo i).trans hf.Wm
    refine Comp.expTime_bind_le (C.meas_mNC prim) (fun _ => Comp.meas_bind (C.meas_rNC prim)
      fun _ => Params.meas_latDraw prim C.P _ _ _) ((Comp.expTime_le_of_time_le hm.time).trans
        (by simp)) (fun ω m hmo => ?_)
    rw [hm.out, Option.some.injEq] at hmo
    subst hmo
    refine Comp.expTime_bind_le (C.meas_rNC prim) (fun _ => Params.meas_latDraw prim C.P _ _ _)
      ((Comp.expTime_le_of_time_le hr.time).trans (by simp)) (fun ω r hro => ?_)
    rw [hr.out, Option.some.injEq] at hro
    subst hro
    exact (Params.latDraw_costs prim C.P _ _ R hf.N1 hNL hL1 hf.dL hf.dN hGL c3 hR' hrN hf.η0
      hf.ηN c4 c5).1
  · have key := time_arith prim.C (lg C.N) (lg C.N ^ prim.C) C.d C.P.prec C.P.Tel
      (Ebig prim.C (lg C.N)) rfl (by have := hf.dL; omega) hf.p hf.T hL1
      (Nat.one_le_pow _ _ hL1)
    have hpow : lg C.N ^ (prim.C + 14) = lg C.N ^ 14 * lg C.N ^ prim.C := by ring
    rw [hpow]
    simp only [ENat.toENNReal_coe]
    exact_mod_cast key

/-- **Lemma 4.2(2), deterministic space** (PDF p. 29: "… and deterministic space
`(ln N)^{O(1)}`"), by the composition of PDF p. 30 (the binary search "space `O(P)`", `A_adj`
"`O(d³ ln N)` space", the loops overwriting their state): on every coin sequence, space
`≤ 2^20 (C+1)² (lg N)^(C+8)`, for every context of the law theorems. -/
theorem space_lapSampler_le_of [StatedStepCosts prim.C] (hf : C.LapFacts) (ω : ℕ → Bool) :
    (C.lapSampler prim).space ω ≤
      ((2 ^ 20 * (prim.C + 1) ^ 2 * lg C.N ^ (prim.C + 8) : ℕ) : ℕ∞) := by
  have hNL : C.N < 2 ^ lg C.N := lt_two_pow_lg _
  have hL1 : 1 ≤ lg C.N := one_le_lg _
  obtain ⟨c1, c2, c3, c4, c5⟩ := lap_conds prim hf
  have hGL : C.P.G < 2 ^ lg C.N := lt_of_le_of_lt hf.GN hNL
  obtain ⟨m₀, hm, hmN⟩ := C.detB_mNC prim hf.N1 hNL hL1 hf.g0 hf.g1 c1
  obtain ⟨r₀, hr, hrN⟩ := C.detB_rNC prim hf.N1 hNL hf.g0 hf.g1 hf.hb hf.M hf.W c2
  have hz := C.P.detB_zetaComp prim (L := lg C.N) (E := Ebig prim.C (lg C.N))
    (lt_of_le_of_lt hf.Λ hNL) (lt_of_le_of_lt hf.W hNL) (zeta_cond prim.C hf.p hf.L10)
  set L := lg C.N
  set E := Ebig prim.C L
  have hWm : lg C.P.Wm ≤ L + 1 := lg_le_of_lt (lt_of_le_of_lt hf.Wm (by rw [pow_succ]; omega))
    (by omega)
  have hbm := bits_nat_le (lt_trans hmN hNL)
  have hbr := bits_nat_le (lt_trans hrN hNL)
  have hCp : prim.C * C.P.prec ≤ prim.C * (9 * L) := Nat.mul_le_mul_left _ hf.p
  have hdw : (C.P.d + 1) * (lg C.P.Wm + 1) ≤ (C.P.d + 1) * (L + 2) :=
    Nat.mul_le_mul_left _ (by omega)
  have hp : C.P.prec ≤ 9 * L := hf.p
  set Slat := C.P.Slat prim.C L E
  have key : (12 * (E + 1) + prim.C * E) + (9 * L + 1) + (C.P.d + 1) * (L + 2) + (L + 2) +
      (36 * L + 2 + prim.C * (9 * L)) + (C.P.d + 1) * (L + 2) +
      (5 * (E + 1) + 2 * (prim.C * E)) + (L + 1) + (9 * (E + 1) + 2 * (prim.C * E)) + (L + 1) +
      Slat ≤ 2 ^ 20 * (prim.C + 1) ^ 2 * (L ^ 8 * L ^ prim.C) :=
    space_arith C.P prim.C L (L ^ prim.C) hf.dL (Nat.one_le_pow _ _ hL1)
  obtain ⟨S, hS⟩ : ∃ S, S = (12 * (E + 1) + prim.C * E) + ((C.P.prec + 1) +
      ((C.P.d + 1) * (lg C.P.Wm + 1) + (lg C.P.Wm + 1) + (4 * C.P.prec + 2 +
        prim.C * C.P.prec))) + (C.P.d + 1) * (L + 2) + (5 * (E + 1) + 2 * (prim.C * E)) +
      (L + 1) + (9 * (E + 1) + 2 * (prim.C * E)) + (L + 1) + Slat := ⟨_, rfl⟩
  have htot : S ≤ 2 ^ 20 * (prim.C + 1) ^ 2 * lg C.N ^ (prim.C + 8) := by
    have hpow : lg C.N ^ (prim.C + 8) = L ^ 8 * L ^ prim.C := by ring
    rw [hpow]
    omega
  refine (space_bind_le (S := (S : ℕ∞))
    (fun ω => (C.P.space_radiusSampler_le prim hz.space hf.z ω).trans
    (by exact_mod_cast (by omega))) (fun ω R hRo ω' => ?_) ω).trans (by exact_mod_cast htot)
  have hR' : ∀ i, R i ≤ C.N + 1 := fun i => (C.P.radiusSampler_inv prim ω R hRo i).trans hf.Wm
  have hbR : Sized.bits R ≤ (C.P.d + 1) * (L + 2) := bits_vec_le fun i =>
    bits_nat_le (lt_of_le_of_lt (hR' i) (by rw [pow_succ]; omega))
  have hlat := (Params.latDraw_costs prim C.P m₀ r₀ R hf.N1 hNL hL1 hf.dL hf.dN hGL c3 hR' hrN
    hf.η0 hf.ηN c4 c5).2
  have hrest : ∀ ω'', (C.mNC prim >>=ᶜ fun m => C.rNC prim >>=ᶜ fun r =>
      Params.latDraw prim C.P m r R).space ω'' ≤
      (((5 * (E + 1) + 2 * (prim.C * E)) + (L + 1) + (9 * (E + 1) + 2 * (prim.C * E)) +
        (L + 1) + Slat : ℕ) : ℕ∞) := fun ω'' => by
    refine space_bind_le (fun ω => (hm.space ω).trans (by exact_mod_cast (by omega)))
      (fun ω m hmo ω₁ => ?_) ω''
    rw [hm.out, Option.some.injEq] at hmo
    subst hmo
    have hr2 : ∀ ω₂, (C.rNC prim >>=ᶜ fun r => Params.latDraw prim C.P m₀ r R).space ω₂ ≤
        (((9 * (E + 1) + 2 * (prim.C * E)) + (L + 1) + Slat : ℕ) : ℕ∞) := fun ω₂ => by
      refine space_bind_le (fun ω => (hr.space ω).trans (by exact_mod_cast (by omega)))
        (fun ω r hro ω₃ => ?_) ω₂
      rw [hr.out, Option.some.injEq] at hro
      subst hro
      calc (Sized.bits r₀ : ℕ∞) + (Params.latDraw prim C.P m₀ r₀ R).space ω₃
          ≤ ((L + 1 : ℕ) : ℕ∞) + (Slat : ℕ∞) := add_le_add (by exact_mod_cast hbr) (hlat ω₃)
        _ ≤ _ := by rw [← Nat.cast_add]; exact_mod_cast (by omega)
    calc (Sized.bits m₀ : ℕ∞) + (C.rNC prim >>=ᶜ fun r => Params.latDraw prim C.P m₀ r R).space ω₁
        ≤ ((L + 1 : ℕ) : ℕ∞) + _ := add_le_add (by exact_mod_cast hbm) (hr2 ω₁)
      _ ≤ _ := by rw [← Nat.cast_add]; exact_mod_cast (by omega)
  calc (Sized.bits R : ℕ∞) + (C.mNC prim >>=ᶜ fun m => C.rNC prim >>=ᶜ fun r =>
        Params.latDraw prim C.P m r R).space ω'
      ≤ (((C.P.d + 1) * (L + 2) : ℕ) : ℕ∞) + _ := add_le_add (by exact_mod_cast hbR) (hrest ω')
    _ ≤ _ := by rw [← Nat.cast_add]; exact_mod_cast (by omega)

/-- `space_lapSampler_le_of` for a context satisfying Definition 4.1's hypotheses. -/
theorem space_lapSampler_le [StatedStepCosts prim.C] (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hH : C.Hyp)
    (hR : Params.RadiusParams C.P) (ω : ℕ → Bool) :
    (C.lapSampler prim).space ω ≤
      ((2 ^ 20 * (prim.C + 1) ^ 2 * lg C.N ^ (prim.C + 8) : ℕ) : ℕ∞) :=
  space_lapSampler_le_of C prim (lapFacts hP hL hH hR) ω

end PolyCtx

end IntegerFactorization
