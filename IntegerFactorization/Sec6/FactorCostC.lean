module

public import IntegerFactorization.Sec6.SpaceFinC
public import IntegerFactorization.Sec6.CostFrameC
public import IntegerFactorization.Sec6.LapSamplerCost
public import Mathlib.Algebra.Order.Floor.Extended

@[expose] public section

/-!
# `Factor`'s own steps and the worklist count (PDF pp. 47–48)

Step 4 of the proof of Theorem 1.1 (PDF p. 48): "In `Factor(N)`, splitting a composite worklist
item `N₁ = N₂^{k₂}` into `k₂` copies of `d*` and `k₂` copies of `N₂/d*` decreases the nonnegative
potential `∑_{x∈W}(Ω(x) − 1) ≤ Ω(N) − 1 < log₂ N` by `2k₂ − 1 ≥ 1`. Hence `SingleSplit` is called
at most `Ω(N) − 1 < log₂ N` times, and at most `2Ω(N) − 1 < 2 log₂ N` worklist items are ever
popped. For every worklist item `N₂ ≤ N`, … `B(N₂) ≤ 2B(N)`. Across all `< 2 log₂ N` worklist
items, preprocessing, perfect-power tests, AKS certifications, and trial divisions up to
`B(N₂) ≤ 2B(N)` cost at most `L_N(1/3, 19)`, and calls to `SingleSplit(N₂)` with `N₂ ≤ N₀` cost
at most `C_time`."

Step 2 (PDF p. 47): "In `Factor(N)` for `N > N₀`, the worklist `W` and multiset `O` occupy
`O((log₂ N)²)` bits, and each call to `SingleSplit(N₂)` overwrites the same tape segment, using at
most `C_sp` bits if `N₂ ≤ N₀` …".

* `factorC_expTime_le_singleSplitC`:
  `E[T(Factor(N))] ≤ L_N(1/3, 19) + 2 log₂ N · (C₀ + max E[T(SingleSplit(N₂))])`;
* `factorC_worstSpace_le_singleSplitC`:
  `S(Factor(N)) ≤ L_N(1/3, 1) + (C₀ + max S(SingleSplit(N₂)))`,
the maxima over the `N₀ < N₂ ≤ N` on which `Factor` calls `SingleSplit` (`SSIn`).

The worklist is the recursion `procC` (Sec6/FactorC.lean): the count `2Ω(N₁) − 1` of popped items
is proved by strong induction (`procC_expTime_le`), and the space by the potential
`Ω(N₁) · D` of the held lists (`procC_space_le`). The deterministic steps are bounded with
`Comp.DetB` (PrimSteps.lean) on operands below `2^E`, `E = lg N + 1`.
-/

namespace IntegerFactorization

open MeasureTheory Real Filter LapCost
open scoped ENNReal _root_.IntegerFactorization.Comp

/-! ### The overwrite loop over listed elements -/

namespace Comp

/-- **The overwrite loop, deterministic passes over elements satisfying `P`** (indexed invariant
`I k` after `k` passes): `DetB.iterate` with the passes' bounds needed only on the listed
elements; the final state satisfies the invariant. -/
theorem DetB.iterate_memI {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (g : γ → σ → σ)
    (P : γ → Prop) (I : ℕ → σ → Prop) (K t S : ℕ)
    (h : ∀ k x s, P x → k < K → I k s → I (k + 1) (g x s) ∧
      ∃ sp, DetB (step x s) (g x s) t sp ∧ Sized.bits s + sp ≤ S) :
    ∀ (xs : List γ) (k : ℕ) (s : σ), (∀ x ∈ xs, P x) → k + xs.length ≤ K → I k s →
      I (k + xs.length) (xs.foldl (fun s x => g x s) s) ∧
      DetB (Comp.iterate step xs s) (xs.foldl (fun s x => g x s) s) (xs.length * t) S
  | [], k, s, _, _, hs => ⟨by simpa using hs, (detB_pure s).mono (by simp) (Nat.zero_le _)⟩
  | x :: xs, k, s, hP, hk, hs => by
    simp only [List.length_cons] at hk
    obtain ⟨hI, sp, hd, hS⟩ := h k x s (hP x (List.mem_cons_self ..)) (by omega) hs
    obtain ⟨hI', ih⟩ := DetB.iterate_memI g P I K t S h xs (k + 1) (g x s)
      (fun y hy => hP y (List.mem_cons_of_mem _ hy)) (by omega) hI
    refine ⟨by rw [List.foldl_cons, List.length_cons, ← add_assoc, add_right_comm]; exact hI',
      fun ω => ?_, fun ω => ?_, fun ω => ?_⟩
    · rw [out_iterate_cons, hd.out, Option.bind_some, ih.out, List.foldl_cons]
    · rw [time_iterate_cons]
      obtain ⟨q, hq, hqt, -⟩ := hd.eq_some (evens ω)
      rw [hq]
      simp only [Option.elim_some, List.length_cons]
      have := ih.time (odds ω)
      calc q.time + (Comp.iterate step xs (g x s)).time (odds ω)
          ≤ (t : ℕ∞) + ((xs.length * t : ℕ) : ℕ∞) := add_le_add hqt this
        _ = (((xs.length + 1) * t : ℕ) : ℕ∞) := by push_cast; ring
    · rw [space_iterate_cons]
      obtain ⟨q, hq, -, hqs⟩ := hd.eq_some (evens ω)
      rw [hq]
      simp only [Option.elim_some]
      refine max_le ?_ (ih.space (odds ω))
      calc (Sized.bits s : ℕ∞) + q.space ≤ (Sized.bits s : ℕ∞) + (sp : ℕ∞) :=
            add_le_add le_rfl hqs
        _ = ((Sized.bits s + sp : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ (S : ℕ∞) := by exact_mod_cast hS

end Comp

/-! ### Sizes below `2^E` -/

theorem bits_natInt_le {a E : ℕ} (h : a < 2 ^ E) : Sized.bits (a : ℤ) ≤ E + 1 :=
  bits_int_le (natAbs_natCast_lt h)

/-! ### `Ω` -/

open ArithmeticFunction in
/-- A list of primes with product `≤ N < 2^E` takes `≤ Ω(∏) (E + 1) + 1` bits. -/
theorem bits_primes_le {O : List ℕ} {N E : ℕ} (hp : ∀ p ∈ O, p.Prime) (hle : O.prod ≤ N)
    (hNE : N < 2 ^ E) : Sized.bits O ≤ cardFactors O.prod * (E + 1) + 1 := by
  have hpos : 0 < O.prod := List.prod_pos fun p hp' => (hp p hp').pos
  have hlen : O.length = cardFactors O.prod :=
    (Nat.primeFactorsList_unique rfl hp).length_eq.trans cardFactors_apply.symm
  rw [← hlen]
  exact bits_list_le fun p hp' => LapCost.bits_nat_le
    (lt_of_le_of_lt (le_trans (Nat.le_of_dvd hpos (List.dvd_prod hp')) hle) hNE)

theorem natE_add_le {a b : ℕ} (W : ℕ∞) (h : a ≤ b) : (a : ℕ∞) + W ≤ (b : ℕ∞) + W :=
  add_le_add_left (by exact_mod_cast h) W

theorem hold_le {b r R : ℕ} (W : ℕ∞) (h : b + r ≤ R) :
    (b : ℕ∞) + ((r : ℕ∞) + W) ≤ (R : ℕ∞) + W := by
  rw [← add_assoc]; exact natE_add_le W (by exact_mod_cast h)

theorem le_natE_add {s W : ℕ∞} (a : ℕ) (h : s ≤ W) : s ≤ (a : ℕ∞) + W := h.trans le_add_self

open ArithmeticFunction in
/-- `2^{Ω(n)} ≤ n`, so `Ω(n) ≤ log₂ n`. -/
theorem two_pow_cardFactors_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ cardFactors n ≤ n := by
  rw [cardFactors_apply]
  calc 2 ^ n.primeFactorsList.length ≤ n.primeFactorsList.prod :=
        List.pow_length_le_prod _ _ fun p hp => (Nat.prime_of_mem_primeFactorsList hp).two_le
    _ = n := Nat.prod_primeFactorsList (by omega)

open ArithmeticFunction in
theorem length_facList_le (N : ℕ) : (facList N).length ≤ cardFactors N := by
  rw [facList, List.length_map, Finset.length_sort, cardFactors_apply, Nat.primeFactors]
  exact List.toFinset_card_le _

theorem mem_facList_facts {N p e : ℕ} (hN : 1 ≤ N) (h : (p, e) ∈ facList N) :
    p.Prime ∧ 2 ≤ p ∧ 1 ≤ e ∧ p ^ e ≤ N := by
  obtain ⟨q, hq, hqe⟩ := List.mem_map.1 h
  cases hqe
  have hq' := Nat.mem_primeFactors.1 ((Finset.mem_sort _).1 hq)
  exact ⟨hq'.1, hq'.1.two_le, Nat.one_le_iff_ne_zero.2
    (Nat.Prime.factorization_pos_of_dvd hq'.1 hq'.2.2 hq'.2.1).ne',
    Nat.le_of_dvd (by omega) (Nat.ordProj_dvd N p)⟩

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-! ### Trial division -/

/-- `divC n t` for `t, n < 2^E`: one §2.1 `divmod` (or nothing for `t = 0`). -/
theorem detB_divC_nat {n t E : ℕ} (hE : 1 ≤ E) (ht : t < 2 ^ E) (hn : n < 2 ^ E) :
    DetB (prim.divC n t) ((n : ℤ) / t, (n : ℤ) % t) (prim.C * E ^ 2) (prim.C * E) := by
  unfold divC
  split
  · rename_i h
    have h0 : t = 0 := by exact_mod_cast h
    subst h0
    simpa using (detB_pure ((0 : ℤ), (n : ℤ))).mono (Nat.zero_le (prim.C * E ^ 2))
      (Nat.zero_le (prim.C * E))
  · exact prim.detB_divmod _ hE (natAbs_natCast_lt hn) (natAbs_natCast_lt ht)

theorem bits_divmod_nat {n t E : ℕ} (hn : n < 2 ^ E) :
    Sized.bits (((n : ℤ) / t, (n : ℤ) % t) : ℤ × ℤ) ≤ 2 * (E + 1) := by
  show Sized.bits ((n : ℤ) / t) + Sized.bits ((n : ℤ) % t) ≤ 2 * (E + 1)
  rw [← Int.natCast_div, ← Int.natCast_mod]
  have h1 := bits_natInt_le (lt_of_le_of_lt (Nat.div_le_self n t) hn)
  have h2 := bits_natInt_le (lt_of_le_of_lt (Nat.mod_le n t) hn)
  omega

/-- `t ∣ n` by `dvdC` for `t ≤ n < 2^E`. -/
theorem detB_dvdC_nat {n t E : ℕ} (hE : 1 ≤ E) (ht : t ≤ n) (hn : n < 2 ^ E) :
    DetB (prim.dvdC t n) (decide ((t : ℤ) ∣ n)) (prim.C * E ^ 2) (prim.C * E + 2 * (E + 1)) := by
  have h : DetB (prim.dvdC t n) (decide (((n : ℤ) / t, (n : ℤ) % t).2 = 0)) (prim.C * E ^ 2)
      (prim.C * E + 2 * (E + 1)) := by
    unfold dvdC
    refine DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_divC_nat hE (lt_of_le_of_lt ht hn) hn)
      (detB_pure _)
      (by omega) ?_
    have := bits_divmod_nat (t := t) hn
    omega
  exact h.of_out (prim.out_dvdC t n)

/-- One trial-division pass for `t ≤ n < 2^E`. -/
theorem detB_tdPass {n t E : ℕ} (hE : 1 ≤ E) (ht : t ≤ n) (hn : n < 2 ^ E) (s : Option ℕ) :
    DetB (prim.tdPass n t s) (tdVal n t s) (prim.C * E ^ 2) (prim.C * E + 2 * (E + 1) + 1) := by
  cases s with
  | some d => exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)
  | none =>
    have h : DetB (prim.tdPass n t none) (if decide ((t : ℤ) ∣ n) then some t else none)
        (prim.C * E ^ 2) (prim.C * E + 2 * (E + 1) + 1) := by
      show DetB (prim.dvdC t n >>=ᶜ fun b => Comp.pure (if b then some t else none)) _ _ _
      refine DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_dvdC_nat hE ht hn) (detB_pure _)
        (by omega) ?_
      show max _ (1 + 0) ≤ _
      omega
    exact h.of_out (prim.out_tdPass n t none)

/-- **Trial division** of `n < 2^E` by candidates `≤ n`: one `divmod` per candidate. -/
theorem detB_trialDivC {n E : ℕ} (hE : 1 ≤ E) (hn : n < 2 ^ E) {ts : List ℕ}
    (hts : ∀ t ∈ ts, t ≤ n) :
    DetB (prim.trialDivC n ts) (ts.find? fun t => decide (t ∣ n)) (ts.length * (prim.C * E ^ 2))
      (prim.C * E + 3 * (E + 1) + 2) := by
  have h := DetB.iterate_memI (step := prim.tdPass n) (fun t s => tdVal n t s) (· ≤ n)
    (fun _ s => ∀ d, s = some d → d ≤ n) ts.length (prim.C * E ^ 2)
    (prim.C * E + 3 * (E + 1) + 2) (fun k t s ht _ hs => by
      refine ⟨?_, _, prim.detB_tdPass hE ht hn s, ?_⟩
      · intro d hd
        cases s with
        | some d' => exact hs d hd
        | none =>
          simp only [tdVal] at hd
          split_ifs at hd with h
          cases hd; exact ht
      · cases s with
        | none => show 1 + 0 + _ ≤ _; omega
        | some d =>
          have := LapCost.bits_nat_le (lt_of_le_of_lt (hs d rfl) hn)
          show 1 + Sized.bits d + _ ≤ _
          omega) ts 0 none hts (by omega) (by simp)
  exact h.2.of_out (prim.out_trialDivC n ts)

/-! ### Stripping `2^{v₂(N)}` -/

theorem halveStep_inv {N : ℕ} (s : ℕ × ℕ × Bool) (hs : s.1 * 2 ^ s.2.1 = N ∧ 1 ≤ s.1) :
    (halveStep s).1 * 2 ^ (halveStep s).2.1 = N ∧ 1 ≤ (halveStep s).1 := by
  obtain ⟨m, v, _ | _⟩ := s
  · simp only [halveStep]
    split_ifs with h
    · refine ⟨?_, by simp only at hs ⊢; omega⟩
      simp only at hs ⊢
      rw [← hs.1, pow_succ]
      have : m = 2 * (m / 2) := by omega
      conv_rhs => rw [this]
      ring
    · exact hs
  · exact hs

theorem bits_state_le {m v E : ℕ} (hm : m < 2 ^ E) (hv : v < 2 ^ E) (b : Bool) :
    Sized.bits ((m, v, b) : ℕ × ℕ × Bool) ≤ 2 * (E + 1) + 1 := by
  have h1 := LapCost.bits_nat_le hm
  have h2 := LapCost.bits_nat_le hv
  show Sized.bits m + (Sized.bits v + 1) ≤ _
  omega

theorem lt_of_mul_two_pow {m v N : ℕ} (h : m * 2 ^ v = N) (hm : 1 ≤ m) : m ≤ N ∧ v < N := by
  have h2 : 2 ^ v ≤ N := by rw [← h]; exact Nat.le_mul_of_pos_left _ hm
  exact ⟨by rw [← h]; exact Nat.le_mul_of_pos_right _ (by positivity),
    lt_of_lt_of_le Nat.lt_two_pow_self h2⟩

/-- **Strip off `2^{v₂(N)}`** (Definition 6.1 (2), PDF p. 44): at most `lg N ≤ E` halvings, one
`divmod` each. -/
theorem detB_strip2C {N E : ℕ} (hE : 2 ≤ E) (hN : 1 ≤ N) (hNE : N < 2 ^ E) :
    ∃ v, DetB (prim.strip2C N) v (E * (prim.C * E ^ 2)) (prim.C * E + 5 * (E + 1) + 1) := by
  have h2E : 2 < 2 ^ E := lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) hE)
  set S := prim.C * E + 5 * (E + 1) + 1
  have hit := DetB.iterate_memI (step := prim.halvePass) (fun _ s => halveStep s) (fun _ => True)
    (fun _ s => s.1 * 2 ^ s.2.1 = N ∧ 1 ≤ s.1) (lg N) (prim.C * E ^ 2) S
    (fun k u s _ _ hs => by
      refine ⟨halveStep_inv s hs, ?_⟩
      obtain ⟨m, v, b⟩ := s
      obtain ⟨hmN, hvN⟩ := lt_of_mul_two_pow hs.1 hs.2
      have hb := bits_state_le (lt_of_le_of_lt hmN hNE) (lt_trans hvN hNE) b
      cases b with
      | true =>
        exact ⟨0, (detB_pure _).mono (Nat.zero_le _) le_rfl, by dsimp only at hb ⊢; omega⟩
      | false =>
        refine ⟨prim.C * E + 2 * (E + 1), ?_, by dsimp only at hb ⊢; omega⟩
        have h : DetB (prim.halvePass u (m, v, false))
            ((fun qr : ℤ × ℤ => if qr.2 = 0 then (qr.1.toNat, v + 1, false) else (m, v, true))
              ((m : ℤ) / (2 : ℕ), (m : ℤ) % (2 : ℕ))) (prim.C * E ^ 2)
            (prim.C * E + 2 * (E + 1)) := by
          show DetB (prim.divC m 2 >>=ᶜ fun qr =>
            Comp.pure (if qr.2 = 0 then (qr.1.toNat, v + 1, false) else (m, v, true))) _ _ _
          refine DetB.bind_le (t₂ := 0) (s₂ := 0)
            (prim.detB_divC_nat (n := m) (t := 2) (by omega) h2E (lt_of_le_of_lt hmN hNE))
            (detB_pure _) (by omega) ?_
          have := bits_divmod_nat (t := 2) (lt_of_le_of_lt hmN hNE)
          dsimp only at this ⊢
          omega
        exact h.of_out (prim.out_halvePass u _))
    (List.range (lg N)) 0 (N, 0, false) (by simp) (by simp) ⟨by simp, hN⟩
  obtain ⟨hI, hd⟩ := hit
  set f := (List.range (lg N)).foldl (fun s x => halveStep s) (N, 0, false)
  obtain ⟨hmN, hvN⟩ := lt_of_mul_two_pow hI.1 hI.2
  have hb : Sized.bits f ≤ 2 * (E + 1) + 1 :=
    bits_state_le (lt_of_le_of_lt hmN hNE) (lt_trans hvN hNE) f.2.2
  have hlg : lg N ≤ E := lg_le_of_lt hNE (by omega)
  refine ⟨_, DetB.bind_le (t₂ := 0) (s₂ := 0) hd (detB_pure (f.1, f.2.1)) ?_ ?_⟩
  · rw [List.length_range, add_zero]; exact Nat.mul_le_mul_right _ hlg
  · simp only [add_zero, max_le_iff, le_refl, true_and, S]; omega

/-! ### Perfect-power extraction -/

theorem pow_facts {m k n : ℕ} (h : m ^ k = n) (hm : 2 ≤ m) (hk : 1 ≤ k) : m ≤ n ∧ k < n := by
  subst h
  refine ⟨?_, ?_⟩
  · calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ k := Nat.pow_le_pow_right (by omega) hk
  · calc k < 2 ^ k := Nat.lt_two_pow_self
      _ ≤ m ^ k := Nat.pow_le_pow_left hm k

/-- The invariant of the extraction: `n^k = N₁`, `n ≥ 2`, `k ≥ 1`. -/
theorem ppStep_inv {N1 : ℕ} (s : ℕ × ℕ × Bool) (hs : s.1 ^ s.2.1 = N1 ∧ 2 ≤ s.1 ∧ 1 ≤ s.2.1) :
    (prim.ppStep s).1 ^ (prim.ppStep s).2.1 = N1 ∧ 2 ≤ (prim.ppStep s).1 ∧
      1 ≤ (prim.ppStep s).2.1 := by
  obtain ⟨n, k, b⟩ := s
  obtain ⟨hs1, hn, hk⟩ := hs
  dsimp only at hs1 hn hk
  cases b with
  | true => simp only [ppStep, if_true]; exact ⟨hs1, hn, hk⟩
  | false =>
    simp only [ppStep, Bool.false_eq_true, if_false, dif_pos hn]
    have hspec := (prim.perfectPower n hn).spec
    rcases hv : (prim.perfectPower n hn).val with _ | ⟨m, k'⟩
    · exact ⟨hs1, hn, hk⟩
    · obtain ⟨hk', hmk⟩ := hspec.2 m k' hv
      have hm2 : 2 ≤ m := by
        by_contra hm
        interval_cases m
        · rw [zero_pow (by omega)] at hmk; omega
        · rw [one_pow] at hmk; omega
      refine ⟨?_, hm2, Nat.mul_pos (by omega) (by omega)⟩
      show m ^ (k * k') = N1
      rw [mul_comm, pow_mul, hmk, hs1]

/-- **Perfect-power extraction** of `2 ≤ N₁ < 2^E` (Definition 6.1 (2), PDF p. 45): at most
`lg N₁ ≤ E` passes, each one §2.1 perfect-power check and one §2.1 `mul` (the exponent
`k₀ · k`). -/
theorem detB_ppExtC {N1 E : ℕ} (hE : 1 ≤ E) (h2 : 2 ≤ N1) (hNE : N1 < 2 ^ E) :
    ∃ v, DetB (prim.ppExtC N1) v (E * (prim.C * E ^ 4 + prim.C * E ^ 2))
      (prim.C * E + 5 * (E + 1) + 2) := by
  set S := prim.C * E + 5 * (E + 1) + 2
  have hit := DetB.iterate_memI (step := prim.ppPass) (fun _ s => prim.ppStep s) (fun _ => True)
    (fun _ s => s.1 ^ s.2.1 = N1 ∧ 2 ≤ s.1 ∧ 1 ≤ s.2.1) (lg N1) (prim.C * E ^ 4 + prim.C * E ^ 2)
    S
    (fun k u s _ _ hs => by
      refine ⟨prim.ppStep_inv s hs, ?_⟩
      obtain ⟨n, kk, b⟩ := s
      obtain ⟨hnN, hkN⟩ := pow_facts hs.1 hs.2.1 hs.2.2
      have hnE : n < 2 ^ E := lt_of_le_of_lt hnN hNE
      have hb := bits_state_le hnE (lt_trans hkN hNE) b
      dsimp only at hb hs
      cases b with
      | true =>
        exact ⟨0, (detB_pure _).mono (Nat.zero_le _) le_rfl, by omega⟩
      | false =>
        refine ⟨prim.C * E + 3 * (E + 1) + 1, ?_, by omega⟩
        have hn := hs.2.1
        have hlg : lg n ≤ E := lg_le_of_lt hnE hE
        have hpp := (prim.perfectPower n hn).cost.detB
        have hval : Sized.bits (prim.perfectPower n hn).val ≤ 2 * (E + 1) + 1 := by
          rcases hv : (prim.perfectPower n hn).val with _ | ⟨m, k'⟩
          · show 1 + 0 ≤ _; omega
          · obtain ⟨hk', hmk⟩ := (prim.perfectPower n hn).spec.2 m k' hv
            have hm2 : 2 ≤ m := by
              by_contra hm
              interval_cases m
              · rw [zero_pow (by omega)] at hmk; omega
              · rw [one_pow] at hmk; omega
            obtain ⟨hmn, hkn⟩ := pow_facts hmk hm2 (by omega)
            have h1 := LapCost.bits_nat_le (lt_of_le_of_lt hmn hnE)
            have h2 := LapCost.bits_nat_le (lt_trans hkn hnE)
            show 1 + (Sized.bits m + Sized.bits k') ≤ _
            omega
        -- the continuation: the exponent `kk · k'` (one `mul`), `kk · k' < N₁ < 2^E`
        have hcont : ∃ w, DetB ((fun v : Option (ℕ × ℕ) => match v with
              | none => Comp.pure (n, kk, true)
              | some (m, k) => (prim.mul (kk : ℤ) (k : ℤ)).run >>=ᶜ fun k₂ =>
                  Comp.pure (m, k₂.toNat, false)) (prim.perfectPower n hn).val) w
            (prim.C * E ^ 2) (prim.C * E + (E + 1)) := by
          rcases hv : (prim.perfectPower n hn).val with _ | ⟨m, k'⟩
          · exact ⟨_, (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _)⟩
          · obtain ⟨hk', hmk⟩ := (prim.perfectPower n hn).spec.2 m k' hv
            have hm2 : 2 ≤ m := by
              by_contra hm
              interval_cases m
              · rw [zero_pow (by omega)] at hmk; omega
              · rw [one_pow] at hmk; omega
            have hk'n := (pow_facts hmk hm2 (by omega)).2
            have hmkk : m ^ (kk * k') = N1 := by rw [mul_comm, pow_mul, hmk, hs.1]
            have hkkN := (pow_facts hmkk hm2 (Nat.mul_pos (by omega) (by omega))).2
            have l1 : ilg (kk : ℤ) ≤ E := by
              rw [ilg_natCast]; exact lg_le_of_lt (lt_trans hkN hNE) hE
            have l2 : ilg (k' : ℤ) ≤ E := by
              rw [ilg_natCast]; exact lg_le_of_lt (lt_trans hk'n hnE) hE
            have hb2 : Sized.bits ((kk : ℤ) * (k' : ℤ)) ≤ E + 1 := by
              show ((kk : ℤ) * (k' : ℤ)).natAbs.size + 1 ≤ E + 1
              rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
              have := Nat.size_le.2 (lt_trans hkkN hNE)
              omega
            refine ⟨_, DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.mulSq _ _).detB (detB_pure _) ?_ ?_⟩
            · have : prim.C * max (ilg (kk : ℤ)) (ilg (k' : ℤ)) ^ 2 ≤ prim.C * E ^ 2 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (max_le l1 l2) 2)
              omega
            · have : prim.C * max (ilg (kk : ℤ)) (ilg (k' : ℤ)) ≤ prim.C * E :=
                Nat.mul_le_mul_left _ (max_le l1 l2)
              omega
        obtain ⟨w, hw⟩ := hcont
        have h : DetB (prim.ppPass u (n, kk, false)) w
            (prim.C * E ^ 4 + prim.C * E ^ 2) (prim.C * E + 3 * (E + 1) + 1) := by
          show DetB (if (false : Bool) = true then Comp.pure (n, kk, false) else
            if h : 2 ≤ n then (prim.perfectPower n h).run >>=ᶜ fun v => match v with
              | none => Comp.pure (n, kk, true)
              | some (m, k) => (prim.mul (kk : ℤ) (k : ℤ)).run >>=ᶜ fun k₂ =>
                  Comp.pure (m, k₂.toNat, false)
            else Comp.pure (n, kk, true)) _ _ _
          rw [if_neg (by simp), dif_pos hn]
          refine DetB.bind_le hpp hw ?_ ?_
          · have : prim.C * lg n ^ 4 ≤ prim.C * E ^ 4 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlg 4)
            omega
          · have : prim.C * lg n ≤ prim.C * E := Nat.mul_le_mul_left _ hlg
            omega
        exact h.of_out (prim.out_ppPass u _))
    (List.range (lg N1)) 0 (N1, 1, false) (by simp) (by simp) ⟨by simp, h2, le_rfl⟩
  obtain ⟨hI, hd⟩ := hit
  set f := (List.range (lg N1)).foldl (fun s x => prim.ppStep s) (N1, 1, false)
  obtain ⟨hnN, hkN⟩ := pow_facts hI.1 hI.2.1 hI.2.2
  have hb : Sized.bits f ≤ 2 * (E + 1) + 1 :=
    bits_state_le (lt_of_le_of_lt hnN hNE) (lt_trans hkN hNE) f.2.2
  have hlg : lg N1 ≤ E := lg_le_of_lt hNE hE
  refine ⟨_, DetB.bind_le (t₂ := 0) (s₂ := 0) hd (detB_pure (f.1, f.2.1)) ?_ ?_⟩
  · rw [List.length_range, add_zero]; exact Nat.mul_le_mul_right _ hlg
  · simp only [add_zero, max_le_iff, le_refl, true_and, S]; omega

/-! ### Step (3): the AKS and product checks -/

/-- The AKS loop of step (3) over entries below `2^E`. -/
theorem detB_aksLoop {E : ℕ} (hE : 1 ≤ E) {L : List (ℕ × ℕ)} (hL : ∀ x ∈ L, x.1 < 2 ^ E) :
    ∃ v, DetB (Comp.iterate prim.aksPass L true) v (L.length * (prim.C * E ^ 11))
      (prim.C * E ^ 7 + 2) := by
  obtain ⟨-, h⟩ := DetB.iterate_memI (step := prim.aksPass)
    (fun pe ok => if 2 ≤ pe.1 then (ok && decide pe.1.Prime) else false) (fun x => x.1 < 2 ^ E)
    (fun _ _ => True) L.length (prim.C * E ^ 11) (prim.C * E ^ 7 + 2)
    (fun k pe ok hpe _ _ => by
      refine ⟨trivial, prim.C * E ^ 7 + 1, ?_, by show 1 + _ ≤ _; omega⟩
      unfold aksPass
      split_ifs with h2
      · have hlg : lg pe.1 ≤ E := lg_le_of_lt hpe hE
        refine DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.aks pe.1 h2).detB (detB_pure _) ?_ ?_
        · have : prim.C * lg pe.1 ^ 11 ≤ prim.C * E ^ 11 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlg 11)
          omega
        · have : prim.C * lg pe.1 ^ 7 ≤ prim.C * E ^ 7 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlg 7)
          show max _ (1 + 0) ≤ _
          omega
      · exact (detB_pure _).mono (Nat.zero_le _) (Nat.zero_le _))
    L 0 true hL (by omega) trivial
  exact ⟨_, h⟩

/-- The product loop of step (3) over `p^e ≤ N < 2^E` (`p ≥ 2`), at most `E` entries: the
running product stays `≤ N^k < 2^{E²}`. -/
theorem detB_mulLoop {N E : ℕ} (hE : 1 ≤ E) (hN : 1 ≤ N) (hNE : N < 2 ^ E)
    {L : List (ℕ × ℕ)} (hL : ∀ x ∈ L, 2 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 ^ x.2 ≤ N) (hlen : L.length ≤ E) :
    ∃ v, Sized.bits v ≤ E * E + 1 ∧ DetB (Comp.iterate prim.mulPowPass L 1) v
      (L.length * (2 * (prim.C * E ^ 4)))
      (E * E + 1 + (E + 1 + prim.C * E + prim.C * (E * E))) := by
  have hNk : ∀ k ≤ E, N ^ k < 2 ^ (E * E) := fun k hk =>
    calc N ^ k ≤ N ^ E := Nat.pow_le_pow_right hN hk
      _ < (2 ^ E) ^ E := Nat.pow_lt_pow_left hNE (by omega)
      _ = 2 ^ (E * E) := by rw [← pow_mul]
  have hEE : 1 ≤ E * E := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨hI, h⟩ := DetB.iterate_memI (step := prim.mulPowPass)
    (fun pe acc => acc * (pe.1 : ℤ) ^ pe.2) (fun x => 2 ≤ x.1 ∧ 1 ≤ x.2 ∧ x.1 ^ x.2 ≤ N)
    (fun k acc => ∃ a : ℕ, acc = a ∧ 1 ≤ a ∧ a ≤ N ^ k) E (2 * (prim.C * E ^ 4))
    (E * E + 1 + (E + 1 + prim.C * E + prim.C * (E * E)))
    (fun k pe acc hpe hk hacc => by
      obtain ⟨a, rfl, ha1, haN⟩ := hacc
      obtain ⟨p, e⟩ := pe
      obtain ⟨hp2, he1, hpe⟩ := hpe
      dsimp only at hp2 he1 hpe ⊢
      have hpeE : p ^ e < 2 ^ E := lt_of_le_of_lt hpe hNE
      have heE : e ≤ E := by
        have : 2 ^ e < 2 ^ E := lt_of_le_of_lt (Nat.pow_le_pow_left hp2 e) hpeE
        exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this).le
      have haE : a < 2 ^ (E * E) := lt_of_le_of_lt haN (hNk k hk.le)
      refine ⟨⟨a * p ^ e, by push_cast; ring, Nat.mul_pos ha1 (by positivity), ?_⟩,
        E + 1 + prim.C * E + prim.C * (E * E), ?_, ?_⟩
      · rw [pow_succ]; exact Nat.mul_le_mul haN hpe
      · have hpj : ∀ j ≤ e, ((p : ℤ) ^ j).natAbs < 2 ^ E := fun j hj => by
          rw [← Nat.cast_pow]
          exact natAbs_natCast_lt (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hj) hpeE)
        have hpow := prim.detB_powC (p : ℤ) e hE (by simpa using hpj 1 he1) hpj
        have hmul := prim.detB_mul (a := (a : ℤ)) (b := (p : ℤ) ^ e) hEE (natAbs_natCast_lt haE)
          (lt_of_lt_of_le (hpj e le_rfl) (Nat.pow_le_pow_right (by norm_num)
            (Nat.le_mul_of_pos_left E (by omega))))
        have hb := bits_int_le (hpj e le_rfl)
        refine DetB.bind_le hpow hmul ?_ ?_
        · have h1 : e * (prim.C * E ^ 2) ≤ prim.C * E ^ 4 := by
            calc e * (prim.C * E ^ 2) ≤ E * (prim.C * E ^ 2) := Nat.mul_le_mul_right _ heE
              _ = prim.C * E ^ 3 := by ring
              _ ≤ prim.C * E ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hE (by norm_num))
          have h2 : prim.C * (E * E) ^ 2 = prim.C * E ^ 4 := by ring
          omega
        · omega
      · have := bits_natInt_le haE
        omega)
    L 0 1 hL (by omega) ⟨1, by simp, le_rfl, by simp⟩
  obtain ⟨a, ha, -, haN⟩ := hI
  refine ⟨_, ?_, h⟩
  rw [ha]
  exact bits_natInt_le (lt_of_le_of_lt haN (hNk _ (by omega)))

/-- **Step (3) of `Factor(N)`** (Definition 6.1, PDF p. 45) on the primes `ps` of `N < 2^E`:
"Sort and group `O` as `p₁^{e₁} ⋯ p_k^{e_k}`, verify AKS primality of each `pᵢ` and exact
multiplication `∏ pᵢ^{eᵢ} = N`". -/
theorem detB_finishC {N E : ℕ} (hE : 1 ≤ E) (hN : 1 ≤ N) (hNE : N < 2 ^ E) {ps : List ℕ}
    (hp : ∀ p ∈ ps, p.Prime) (hprod : ps.prod = N) :
    ∃ v, DetB (prim.finishC N ps) v (E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)))
      (prim.C * E ^ 7 + 2 + (1 + (E * E + 1 + (E + 1 + prim.C * E + prim.C * (E * E))))) := by
  have hlen : (facList N).length ≤ E := by
    have h1 := length_facList_le N
    have h2 := two_pow_cardFactors_le hN
    have : ArithmeticFunction.cardFactors N < E :=
      (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt h2 hNE)
    omega
  have hmem := fun (x : ℕ × ℕ) (hx : x ∈ facList N) => mem_facList_facts hN hx
  obtain ⟨v₁, h₁⟩ := prim.detB_aksLoop hE (L := facList N) fun x hx =>
    lt_of_le_of_lt (le_trans (Nat.le_self_pow (by have := (hmem x hx).2.2.1; omega) _)
      (hmem x hx).2.2.2) hNE
  obtain ⟨v₂, hb₂, h₂⟩ := prim.detB_mulLoop hE hN hNE (L := facList N)
    (fun x hx => ⟨(hmem x hx).2.1, (hmem x hx).2.2.1, (hmem x hx).2.2.2⟩) hlen
  have e : prim.finishC N ps = prim.finishLC N (facList N) := by
    rw [finishC, groupL_eq_facList hp hprod]
  rw [e]
  refine ⟨_, DetB.bind_le h₁ (DetB.bind_le (t₂ := 0) (s₂ := 0) h₂ (detB_pure _) le_rfl le_rfl)
    ?_ ?_⟩
  · simp only [add_zero]
    exact add_le_add (Nat.mul_le_mul_right _ hlen) (Nat.mul_le_mul_right _ hlen)
  · show max _ (1 + max _ (Sized.bits v₂ + 0)) ≤ _
    omega

/-! ### The worklist count (Step 4, PDF p. 48) -/

variable (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- `Factor`'s own cost per popped worklist item below `2^E`: the perfect-power extraction, one
AKS test and the verification `d* ∣ N₂`. -/
def ownT (E : ℕ) : ℕ := E * (prim.C * E ^ 4 + prim.C * E ^ 2) + prim.C * E ^ 11 + prim.C * E ^ 2

theorem meas_procCont [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) (N1 : ℕ) (x : ℕ × ℕ) :
    (if hx : 2 ≤ x.1 ∧ x.1 ≤ N1 then
        (prim.aks x.1 hx.1).run >>=ᶜ fun isP =>
          if isP then Comp.pure (List.replicate x.2 x.1)
          else prim.findDivC fac x.1 >>=ᶜ fun d => prim.dvdC d x.1 >>=ᶜ fun ok =>
            if _hd : 1 < d ∧ d < x.1 ∧ ok = true then
              Comp.iterate (fun (_ : ℕ) (acc : List ℕ) =>
                prim.procC fac d >>=ᶜ fun a => prim.procC fac (x.1 / d) >>=ᶜ fun b =>
                  Comp.pure (acc ++ a ++ b)) (List.range x.2) []
            else Comp.pure []
      else Comp.pure []).Meas := by
  split_ifs with hx
  · refine meas_bind (DetCost.meas_run _) fun isP => ?_
    split_ifs
    · exact meas_pure _
    · refine meas_bind (prim.ok_findDivC fac hfac _).1 fun d =>
        meas_bind (prim.ok_dvdC _ _).1 fun ok => ?_
      split_ifs
      · exact meas_iterate _ (fun _ _ => meas_bind (prim.ok_procC fac hfac _).1 fun _ =>
          meas_bind (prim.ok_procC fac hfac _).1 fun _ => meas_pure _) _ _
      · exact meas_pure _
  · exact meas_pure _

open ArithmeticFunction in
/-- **The worklist count, time** (PDF p. 48): "splitting a composite worklist item
`N₁ = N₂^{k₂}` into `k₂` copies of `d*` and `k₂` copies of `N₂/d*` decreases the nonnegative
potential … by `2k₂ − 1 ≥ 1`. Hence … at most `2Ω(N) − 1` worklist items are ever popped." By
strong induction: `E[procC N₁] ≤ (2Ω(N₁) − 1) · K` with `K` the own cost of one item plus a bound
`K_fd` on the search for `d*` (which calls `SingleSplit`). -/
theorem procC_expTime_le [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) {N E : ℕ} (hE : 2 ≤ E)
    (hNE : N < 2 ^ E)
    (Kfd : ℝ≥0∞)
    (hfd : ∀ N2, Odd N2 → 3 ≤ N2 → N2 ≤ N → ¬ N2.Prime → (¬ ∃ m k, 2 ≤ k ∧ m ^ k = N2) →
      (prim.findDivC fac N2).expTime ≤ Kfd) :
    ∀ N1, Odd N1 → N1 ≤ N → (prim.procC fac N1).expTime ≤
      ((2 * cardFactors N1 - 1 : ℕ) : ℝ≥0∞) * ((prim.ownT E : ℝ≥0∞) + Kfd) := by
  intro N1
  induction N1 using Nat.strong_induction_on with
  | _ N1 ih =>
  intro hodd hN1
  set K : ℝ≥0∞ := (prim.ownT E : ℝ≥0∞) + Kfd with hK
  rw [procC]
  split_ifs with h3
  swap
  · rw [expTime_pure]; exact zero_le
  have hN1E : N1 < 2 ^ E := lt_of_le_of_lt hN1 hNE
  have hΩ1 : 1 ≤ cardFactors N1 := cardFactors_pos_iff_one_lt.2 (by omega)
  have hn1 : (1 : ℝ≥0∞) ≤ ((2 * cardFactors N1 - 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ 2 * cardFactors N1 - 1 by omega)
  obtain ⟨v, hv⟩ := prim.detB_ppExtC (by omega) (by omega : 2 ≤ N1) hN1E
  obtain ⟨n0, k0, hx, hpow, h2, hk, hnpp⟩ := prim.out_ppExtC (by omega : 2 ≤ N1) (fun _ => false)
  rw [hv.out] at hx
  cases hx
  have hle : n0 ≤ N1 := (pow_facts hpow h2 hk).1
  have hodd0 : Odd n0 := Odd.of_dvd_nat hodd (hpow ▸ dvd_pow_self n0 (by omega))
  have hn0E : n0 < 2 ^ E := lt_of_le_of_lt hle hN1E
  have hlgE : lg n0 ≤ E := lg_le_of_lt hn0E (by omega)
  have htpp : (prim.ppExtC N1).expTime ≤ ((E * (prim.C * E ^ 4 + prim.C * E ^ 2) : ℕ) : ℝ≥0∞) :=
    (expTime_le_of_time_le hv.time).trans (by exact_mod_cast le_rfl)
  have haks : ((prim.aks n0 h2).run).expTime ≤ ((prim.C * E ^ 11 : ℕ) : ℝ≥0∞) :=
    (expTime_le_of_time_le (prim.aks n0 h2).detB.time).trans
      (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlgE 11))
  set m := 2 * cardFactors N1 - 2
  refine (expTime_bind_le (prim.ok_ppExtC N1).1 (prim.meas_procCont fac hfac N1) htpp
    (B := ((prim.C * E ^ 11 : ℕ) : ℝ≥0∞) + (Kfd + (((prim.C * E ^ 2 : ℕ) : ℝ≥0∞) +
      (m : ℝ≥0∞) * K))) fun ω x hx' => ?_).trans ?_
  · rw [hv.out] at hx'
    cases hx'
    simp only [dif_pos (⟨h2, hle⟩ : 2 ≤ n0 ∧ n0 ≤ N1)]
    refine expTime_bind_le (DetCost.meas_run _) (fun isP => ?_) haks fun ω' isP hisP => ?_
    · split_ifs
      · exact meas_pure _
      · refine meas_bind (prim.ok_findDivC fac hfac _).1 fun d =>
          meas_bind (prim.ok_dvdC _ _).1 fun ok => ?_
        split_ifs
        · exact meas_iterate _ (fun _ _ => meas_bind (prim.ok_procC fac hfac _).1 fun _ =>
            meas_bind (prim.ok_procC fac hfac _).1 fun _ => meas_pure _) _ _
        · exact meas_pure _
    rw [DetCost.out_run] at hisP
    cases hisP
    by_cases hP : n0.Prime
    · rw [if_pos (decide_eq_true hP), expTime_pure]; exact zero_le
    rw [if_neg (fun h => hP (of_decide_eq_true h))]
    have h30 : 3 ≤ n0 := by
      rcases Nat.eq_or_lt_of_le h2 with h | h
      · subst h; exact absurd Nat.prime_two hP
      · omega
    have hfdn := hfd n0 hodd0 h30 (le_trans hle hN1) hP hnpp
    refine expTime_bind_le (prim.ok_findDivC fac hfac _).1 (fun d => ?_) hfdn
      fun ω'' d hd => ?_
    · refine meas_bind (prim.ok_dvdC _ _).1 fun ok => ?_
      split_ifs
      · exact meas_iterate _ (fun _ _ => meas_bind (prim.ok_procC fac hfac _).1 fun _ =>
          meas_bind (prim.ok_procC fac hfac _).1 fun _ => meas_pure _) _ _
      · exact meas_pure _
    obtain ⟨hd1, hdn, hdvd⟩ := prim.allOut_findDivC fac hodd0 h30 hP ω'' d hd
    have hdv := prim.detB_dvdC_nat (by omega) hdn.le hn0E
    refine expTime_bind_le (prim.ok_dvdC _ _).1 (fun ok => ?_)
      (expTime_le_of_time_le hdv.time) fun ω₃ ok hok => ?_
    · split_ifs
      · exact meas_iterate _ (fun _ _ => meas_bind (prim.ok_procC fac hfac _).1 fun _ =>
          meas_bind (prim.ok_procC fac hfac _).1 fun _ => meas_pure _) _ _
      · exact meas_pure _
    rw [hdv.out] at hok
    cases hok
    rw [dif_pos ⟨hd1, hdn, decide_eq_true (Int.natCast_dvd_natCast.2 hdvd)⟩]
    -- the `k₀` passes
    have hdo : Odd d := Odd.of_dvd_nat hodd0 hdvd
    have hqo : Odd (n0 / d) := Odd.of_dvd_nat hodd0 (Nat.div_dvd_of_dvd hdvd)
    have hqlt : n0 / d < N1 := lt_of_lt_of_le (Nat.div_lt_self (by omega) hd1) hle
    have hq1 : 1 < n0 / d := by
      rcases Nat.lt_or_ge 1 (n0 / d) with h | h
      · exact h
      · exfalso
        have := Nat.div_mul_cancel hdvd
        interval_cases h' : n0 / d <;> omega
    have hIt := expTime_iterate_le (step := fun (_ : ℕ) (acc : List ℕ) =>
        prim.procC fac d >>=ᶜ fun a => prim.procC fac (n0 / d) >>=ᶜ fun b =>
          Comp.pure (acc ++ a ++ b))
      (fun _ _ => meas_bind (prim.ok_procC fac hfac _).1 fun _ =>
        meas_bind (prim.ok_procC fac hfac _).1 fun _ => meas_pure _) (fun _ => True)
      (((2 * cardFactors d - 1 : ℕ) : ℝ≥0∞) * K + ((2 * cardFactors (n0 / d) - 1 : ℕ) : ℝ≥0∞) * K)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ acc _ => by
        refine expTime_bind_le (prim.ok_procC fac hfac _).1
          (fun _ => meas_bind (prim.ok_procC fac hfac _).1 fun _ => meas_pure _)
          (ih d (by omega) hdo (by omega)) fun _ a _ => ?_
        rw [expTime_bind_pure (prim.ok_procC fac hfac _).1]
        exact ih _ hqlt hqo (by omega))
      (List.range k0) [] trivial
    rw [List.length_range] at hIt
    refine hIt.trans ?_
    -- `k₀ (2Ω(d) − 1 + 2Ω(N₂/d) − 1) ≤ 2Ω(N₁) − 2`
    have hΩd : 1 ≤ cardFactors d := cardFactors_pos_iff_one_lt.2 hd1
    have hΩq : 1 ≤ cardFactors (n0 / d) := cardFactors_pos_iff_one_lt.2 hq1
    have hΩn0 : cardFactors n0 = cardFactors d + cardFactors (n0 / d) := by
      rw [← cardFactors_mul (by omega) (by omega), Nat.mul_div_cancel' hdvd]
    have hΩN1 : cardFactors N1 = k0 * cardFactors n0 := by rw [← hpow, cardFactors_pow]
    have hcount : k0 * ((2 * cardFactors d - 1) + (2 * cardFactors (n0 / d) - 1)) ≤ m := by
      have : k0 * ((2 * cardFactors d - 1) + (2 * cardFactors (n0 / d) - 1)) + 2 * k0 =
          2 * cardFactors N1 := by
        rw [hΩN1, hΩn0]
        have e : (2 * cardFactors d - 1) + (2 * cardFactors (n0 / d) - 1) + 2 =
            2 * (cardFactors d + cardFactors (n0 / d)) := by omega
        calc _ = k0 * ((2 * cardFactors d - 1) + (2 * cardFactors (n0 / d) - 1) + 2) := by ring
          _ = _ := by rw [e]; ring
      omega
    calc (k0 : ℝ≥0∞) * (((2 * cardFactors d - 1 : ℕ) : ℝ≥0∞) * K +
          ((2 * cardFactors (n0 / d) - 1 : ℕ) : ℝ≥0∞) * K)
        = ((k0 * ((2 * cardFactors d - 1) + (2 * cardFactors (n0 / d) - 1)) : ℕ) : ℝ≥0∞) * K := by
          push_cast; ring
      _ ≤ (m : ℝ≥0∞) * K := by gcongr
  · -- `tpp + taks + (K_fd + tdv + m K) = (m + 1) K`
    have hm : 2 * cardFactors N1 - 1 = m + 1 := by omega
    rw [hm]
    calc ((E * (prim.C * E ^ 4 + prim.C * E ^ 2) : ℕ) : ℝ≥0∞) + (((prim.C * E ^ 11 : ℕ) : ℝ≥0∞) +
          (Kfd + (((prim.C * E ^ 2 : ℕ) : ℝ≥0∞) + (m : ℝ≥0∞) * K)))
        = K + (m : ℝ≥0∞) * K := by rw [hK, ownT]; push_cast; ring
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * K := by push_cast; ring
      _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * K := le_rfl

/-- The worklist's per-level overhead in bits: the held `(N₂, k₂)`, the AKS bit, `d*` and the
verification bit. -/
def ovh (E : ℕ) : ℕ := 3 * (E + 1) + 2

/-- The potential's weight per prime factor (`Ω` times this bounds the held lists and frames). -/
def potD (E : ℕ) : ℕ := (E + 1) + ovh E + 3

/-- `Factor`'s own workspace per worklist level: the overhead and the largest of the
extraction, AKS and verification workspaces. -/
def ownS (E : ℕ) : ℕ := ovh E + (prim.C * E ^ 7 + prim.C * E + 5 * (E + 1) + 2)

open ArithmeticFunction in
/-- **The worklist, workspace** (PDF p. 47): "the worklist `W` and multiset `O` occupy
`O((log₂ N)²)` bits, and each call to `SingleSplit(N₂)` overwrites the same tape segment".
On every coin sequence, `S(procC N₁) ≤ Ω(N₁) · D + own + W` with `W` a bound on the search for
`d*` (which calls `SingleSplit`); the held prime lists and frames of the recursion are paid by the
potential `Ω · D`. -/
theorem procC_space_le [StatedStepCosts prim.C] {N E : ℕ} (hE : 2 ≤ E) (hNE : N < 2 ^ E)
    (W : ℕ∞)
    (hfd : ∀ N2, Odd N2 → 3 ≤ N2 → N2 ≤ N → ¬ N2.Prime → (¬ ∃ m k, 2 ≤ k ∧ m ^ k = N2) →
      ∀ ω, (prim.findDivC fac N2).space ω ≤ W) :
    ∀ N1, Odd N1 → N1 ≤ N → ∀ ω, (prim.procC fac N1).space ω ≤
      ((cardFactors N1 * potD E : ℕ) : ℕ∞) + ((prim.ownS E : ℕ) + W) := by
  intro N1
  induction N1 using Nat.strong_induction_on with
  | _ N1 ih =>
  intro hodd hN1 ω
  set W' : ℕ∞ := (prim.ownS E : ℕ) + W with hW'
  set D := potD E
  have hD : D = (E + 1) + ovh E + 3 := rfl
  have hovS : ∀ a : ℕ, a ≤ prim.ownS E → ∀ b : ℕ, (a : ℕ∞) ≤ (b : ℕ∞) + W' := fun a ha b =>
    le_natE_add b ((show (a : ℕ∞) ≤ (prim.ownS E : ℕ) by exact_mod_cast ha).trans le_self_add)
  rw [procC]
  split_ifs with h3
  swap
  · simp [Comp.space, Comp.pure]
  have hN1E : N1 < 2 ^ E := lt_of_le_of_lt hN1 hNE
  set T := cardFactors N1
  have hΩ1 : 1 ≤ T := cardFactors_pos_iff_one_lt.2 (by omega)
  obtain ⟨v, hv⟩ := prim.detB_ppExtC (by omega) (by omega : 2 ≤ N1) hN1E
  obtain ⟨n0, k0, hx, hpow, h2, hk, hnpp⟩ := prim.out_ppExtC (by omega : 2 ≤ N1) (fun _ => false)
  rw [hv.out] at hx
  cases hx
  have hle : n0 ≤ N1 := (pow_facts hpow h2 hk).1
  have hkN : k0 < N1 := (pow_facts hpow h2 hk).2
  have hodd0 : Odd n0 := Odd.of_dvd_nat hodd (hpow ▸ dvd_pow_self n0 (by omega))
  have hn0E : n0 < 2 ^ E := lt_of_le_of_lt hle hN1E
  have hlgE : lg n0 ≤ E := lg_le_of_lt hn0E (by omega)
  have hbx : Sized.bits (n0, k0) ≤ 2 * (E + 1) := by
    have := LapCost.bits_nat_le hn0E
    have := LapCost.bits_nat_le (lt_trans hkN hN1E)
    show Sized.bits n0 + Sized.bits k0 ≤ _
    omega
  have hovh : ovh E = 3 * (E + 1) + 2 := rfl
  have hTD : ovh E ≤ T * D := le_trans (by omega) (Nat.le_mul_of_pos_left D hΩ1)
  refine Comp.space_bind_le (fun ω => (hv.space ω).trans (hovS _ (by unfold ownS; omega) _))
    (fun ω x hx' ω' => ?_) ω
  rw [hv.out] at hx'
  cases hx'
  simp only [dif_pos (⟨h2, hle⟩ : 2 ≤ n0 ∧ n0 ≤ N1)]
  set R1 := T * D - Sized.bits (n0, k0)
  refine (add_le_add le_rfl (Comp.space_bind_le (S := (R1 : ℕ∞) + W')
    (fun ω => ((prim.aks n0 h2).detB.space ω).trans (hovS _ ?_ _))
    (fun ω isP hisP ω'' => ?_) ω')).trans (hold_le W' (by omega))
  · have : prim.C * lg n0 ^ 7 ≤ prim.C * E ^ 7 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlgE 7)
    unfold ownS; omega
  rw [DetCost.out_run] at hisP
  cases hisP
  set R2 := R1 - 1
  refine (add_le_add le_rfl ?_).trans (hold_le (b := Sized.bits (decide n0.Prime)) (r := R2) W'
    (by show 1 + R2 ≤ R1; omega))
  by_cases hP : n0.Prime
  · rw [if_pos (decide_eq_true hP)]
    simp [Comp.space, Comp.pure]
  rw [if_neg (fun h => hP (of_decide_eq_true h))]
  have h30 : 3 ≤ n0 := by
    rcases Nat.eq_or_lt_of_le h2 with h | h
    · subst h; exact absurd Nat.prime_two hP
    · omega
  refine Comp.space_bind_le
    (fun ω => (hfd n0 hodd0 h30 (le_trans hle hN1) hP hnpp ω).trans
      (le_natE_add R2 le_add_self)) (fun ω d hd ω₂ => ?_) ω''
  obtain ⟨hd1, hdn, hdvd⟩ := prim.allOut_findDivC fac hodd0 h30 hP ω d hd
  have hbd : Sized.bits d ≤ E + 1 := LapCost.bits_nat_le (lt_trans hdn hn0E)
  set R3 := R2 - Sized.bits d
  have hdv := prim.detB_dvdC_nat (by omega) hdn.le hn0E
  refine (add_le_add le_rfl (Comp.space_bind_le (S := (R3 : ℕ∞) + W')
    (fun ω => (hdv.space ω).trans (hovS _ (by unfold ownS ovh; omega) _))
    (fun ω ok hok ω₃ => ?_) ω₂)).trans (hold_le W' (by omega))
  rw [hdv.out] at hok
  cases hok
  rw [dif_pos ⟨hd1, hdn, decide_eq_true (Int.natCast_dvd_natCast.2 hdvd)⟩]
  set R4 := R3 - 1
  refine (add_le_add le_rfl ?_).trans (hold_le (b := Sized.bits (decide ((d : ℤ) ∣ n0)))
    (r := R4) W' (by show 1 + R4 ≤ R3; omega))
  -- the `k₀` passes
  have hR4 : T * D ≤ R4 + ovh E := by unfold ovh at hTD ⊢; omega
  have hdo : Odd d := Odd.of_dvd_nat hodd0 hdvd
  have hqo : Odd (n0 / d) := Odd.of_dvd_nat hodd0 (Nat.div_dvd_of_dvd hdvd)
  have hqlt : n0 / d < N1 := lt_of_lt_of_le (Nat.div_lt_self (by omega) hd1) hle
  have hq1 : 1 < n0 / d := by
    rcases Nat.lt_or_ge 1 (n0 / d) with h | h
    · exact h
    · exfalso
      have := Nat.div_mul_cancel hdvd
      interval_cases h' : n0 / d <;> omega
  have hΩd : 1 ≤ cardFactors d := cardFactors_pos_iff_one_lt.2 hd1
  have hΩq : 1 ≤ cardFactors (n0 / d) := cardFactors_pos_iff_one_lt.2 hq1
  have hΩn0 : cardFactors n0 = cardFactors d + cardFactors (n0 / d) := by
    rw [← cardFactors_mul (by omega) (by omega), Nat.mul_div_cancel' hdvd]
  have hΩN1 : T = k0 * cardFactors n0 := by
    rw [show T = cardFactors N1 from rfl, ← hpow, cardFactors_pow]
  set y := cardFactors d
  set z := cardFactors (n0 / d)
  have hy' : ovh E + 3 ≤ y * (ovh E + 3) := Nat.le_mul_of_pos_left _ hΩd
  have hz' : ovh E + 3 ≤ z * (ovh E + 3) := Nat.le_mul_of_pos_left _ hΩq
  have hyD : y * D = y * (E + 1) + y * (ovh E + 3) := by rw [hD]; ring
  have hzD : z * D = z * (E + 1) + z * (ovh E + 3) := by rw [hD]; ring
  have hNle : ∀ j ≤ k0, n0 ^ j ≤ N := fun j hj =>
    le_trans (Nat.pow_le_pow_right (by omega) hj) (hpow ▸ hN1)
  have hpass : ∀ (acc : List ℕ), (∀ p ∈ acc, p.Prime) → (prim.procC fac d >>=ᶜ fun a =>
      prim.procC fac (n0 / d) >>=ᶜ fun b => Comp.pure (acc ++ a ++ b)).AllOut
        fun r => (∀ p ∈ r, p.Prime) ∧ r.prod = acc.prod * n0 := fun acc hacc =>
    Comp.allOut_bind (prim.allOut_procC fac d hdo) fun a ha =>
      Comp.allOut_bind (prim.allOut_procC fac _ hqo) fun b hb =>
        Comp.allOut_pure ⟨fun p hp' => by
          simp only [List.mem_append] at hp'
          rcases hp' with (h | h) | h
          · exact hacc p h
          · exact ha.1 p h
          · exact hb.1 p h, by
          rw [List.prod_append, List.prod_append, ha.2, hb.2, mul_assoc,
            Nat.mul_div_cancel' hdvd]⟩
  refine Comp.space_iterate_le_idx _ (fun j acc => (∀ p ∈ acc, p.Prime) ∧ acc.prod = n0 ^ j) k0
    _ (fun j u acc hj hacc ω s' hs' => ?_) (fun j u acc hj hacc ω => ?_) (List.range k0) 0 []
    (by simp) ⟨by simp, by simp⟩ ω₃
  · obtain ⟨hp', hpr⟩ := hpass acc hacc.1 ω s' hs'
    exact ⟨hp', by rw [hpr, hacc.2, pow_succ]⟩
  · -- the held list `acc` (product `n₀^j`), then `a` (product `d*`), then `b`
    have hba := bits_primes_le hacc.1 (hacc.2 ▸ hNle j hj.le) hNE
    rw [hacc.2, cardFactors_pow] at hba
    set x := j * cardFactors n0
    have hxyz : (x + y + z) * D ≤ T * D := by
      refine Nat.mul_le_mul_right _ ?_
      rw [hΩN1, hΩn0]
      calc x + y + z = (j + 1) * (y + z) := by rw [show x = j * (y + z) from by rw [← hΩn0]]; ring
        _ ≤ k0 * (y + z) := Nat.mul_le_mul_right _ (by omega)
    have hexp : (x + y + z) * D = x * D + y * D + z * D := by ring
    have hxD : x * (E + 1) ≤ x * D := Nat.mul_le_mul_left _ (by rw [hD]; omega)
    set P := T * D with hP
    set ba := Sized.bits acc
    refine (add_le_add le_rfl (Comp.space_bind_le (S := ((R4 - ba : ℕ) : ℕ∞) + W')
      (fun ω => (ih d (by omega) hdo (by omega) ω).trans
        (natE_add_le W' (show y * D ≤ R4 - ba by omega)))
      (fun ω a ha ω' => ?_) ω)).trans (hold_le W' (by omega))
    obtain ⟨hpa, hpra⟩ := prim.allOut_procC fac d hdo ω a ha
    have hbA := bits_primes_le hpa (hpra ▸ (lt_of_lt_of_le hdn hle).le.trans hN1) hNE
    have hbA' : Sized.bits a ≤ y * (E + 1) + 1 := by rw [hpra] at hbA; exact hbA
    clear hbA
    set bA := Sized.bits a
    refine (add_le_add le_rfl (Comp.space_bind_le (S := ((R4 - ba - bA : ℕ) : ℕ∞) + W')
      (fun ω => (ih _ hqlt hqo (by omega) ω).trans
        (natE_add_le W' (show z * D ≤ R4 - ba - bA by omega)))
      (fun ω b hb ω'' => ?_) ω')).trans (hold_le W' (by omega))
    obtain ⟨hpb, hprb⟩ := prim.allOut_procC fac _ hqo ω b hb
    have hbB := bits_primes_le hpb (hprb ▸ (hqlt.le.trans hN1)) hNE
    have hbB' : Sized.bits b ≤ z * (E + 1) + 1 := by rw [hprb] at hbB; exact hbB
    clear hbB
    simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
    exact le_trans (by exact_mod_cast (show Sized.bits b ≤ R4 - ba - bA by omega)) le_self_add

/-! ### The search for `d*` -/

/-- Inside `Factor(N)`, the search for `d*` of an item `N₂ ≤ N` calls `SingleSplit(N₂)` with the
recursive `Factor(m)`, `m < N₂`. -/
theorem ite_facBelow [StatedStepCosts prim.C] {N N2 : ℕ} (h : N2 ≤ N) :
    (fun m => if m < N2 then prim.facBelow N m else Comp.pure []) = prim.facBelow N2 := by
  funext m
  unfold facBelow
  split_ifs <;> first | rfl | omega

theorem findDivC_facBelow [StatedStepCosts prim.C] {N N2 : ℕ} (h : N2 ≤ N) :
    prim.findDivC (prim.facBelow N) N2 = prim.findDivC (prim.facBelow N2) N2 := by
  unfold findDivC
  rw [prim.ite_facBelow h, prim.ite_facBelow le_rfl]

theorem length_oddList (U : ℕ) : (oddList U).length = (U - 1) / 2 := by
  simp [oddList]

/-- **The search for `d*`, time** (Definition 6.1 (2), PDF p. 45), for `N₂ > N_alg`: `B(N₂)`
(Lemma 2.8, `(ln N₂)^{O(1)}`), trial division by the odd `t ≤ min(B, N₂ − 2)` (at most `B`
`divmod`s), and `SingleSplit(N₂)` when no divisor is found. -/
theorem findDivC_expTime_le [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) {N2 E : ℕ}
    (hE : 1 ≤ E) (hN : Nalg < N2)
    (hNE : N2 < 2 ^ E) (K : ℝ≥0∞)
    (hss : (∀ t ∈ oddList (min (Params.ofN N2).B (N2 - 2)), ¬ t ∣ N2) →
      (prim.singleSplitC (fun m => if m < N2 then fac m else Comp.pure []) N2).expTime ≤ K) :
    (prim.findDivC fac N2).expTime ≤
      ((2 ^ 64 * (prim.C * E ^ 8) + (Params.ofN N2).B * (prim.C * E ^ 2) : ℕ) : ℝ≥0∞) + K := by
  set B := (Params.ofN N2).B
  set ss := prim.singleSplitC (fun m => if m < N2 then fac m else Comp.pure []) N2
  have hok : ∀ m, ((fun m => if m < N2 then fac m else Comp.pure []) m).Ok := fun m => by
    dsimp only; split_ifs
    · exact hfac m
    · exact Comp.ok_pure _
  have hts : ∀ t ∈ oddList (min B (N2 - 2)), t ≤ N2 := fun t ht => by
    have := mem_oddList ht; omega
  have htd := prim.detB_trialDivC hE hNE hts
  have hB := prim.detB_paramBCore (N := N2) (E := E) ⟨hN, hE, hNE⟩
  have hcont : ∀ o : Option ℕ, (match o with
      | some d => Comp.pure d
      | none => ss).Meas := fun o => by
    rcases o with _ | d
    · exact (prim.ok_singleSplitC _ hok N2).1
    · exact meas_pure _
  unfold findDivC
  rw [if_neg (by omega)]
  refine (expTime_bind_le (prim.ok_paramBCore _).1 (fun B' => meas_bind (prim.ok_trialDivC _ _).1
    hcont) (expTime_le_of_time_le hB.time)
    (B := (((oddList (min B (N2 - 2))).length * (prim.C * E ^ 2) : ℕ) : ℝ≥0∞) + K)
    fun ω B' hB' => ?_).trans ?_
  · rw [hB.out] at hB'
    cases hB'
    refine expTime_bind_le (prim.ok_trialDivC _ _).1 hcont (expTime_le_of_time_le htd.time)
      fun ω' o ho => ?_
    rw [htd.out] at ho
    cases ho
    rcases h : (oddList (min B (N2 - 2))).find? (fun t => decide (t ∣ N2)) with _ | d
    · refine hss fun t ht hdvd => ?_
      have := List.find?_eq_none.1 h t ht
      simp [hdvd] at this
    · simp only [expTime_pure]; exact zero_le
  · have hlen : (oddList (min B (N2 - 2))).length ≤ B := by
      rw [length_oddList]; omega
    have h2 : (oddList (min B (N2 - 2))).length * (prim.C * E ^ 2) ≤ B * (prim.C * E ^ 2) :=
      Nat.mul_le_mul_right _ hlen
    rw [← add_assoc]
    gcongr
    push_cast
    exact_mod_cast add_le_add (le_refl (2 ^ 64 * (prim.C * E ^ 8))) h2

/-- Bits of a trial-division result below `2^E`. -/
theorem bits_find_le {n E : ℕ} {ts : List ℕ} (hts : ∀ t ∈ ts, t ≤ n) (hn : n < 2 ^ E) :
    Sized.bits (ts.find? fun t => decide (t ∣ n)) ≤ E + 2 := by
  rcases h : ts.find? (fun t => decide (t ∣ n)) with _ | d
  · show 1 + 0 ≤ _; omega
  · have := LapCost.bits_nat_le (lt_of_le_of_lt (hts d (List.mem_of_find?_eq_some h)) hn)
    show 1 + Sized.bits d ≤ _; omega

/-- The workspace of the search for `d*` outside `SingleSplit`: `B(N₂)`'s computation and value,
the trial division and its result. -/
noncomputable def fdS (N2 E : ℕ) : ℕ :=
  2 ^ 32 * ((prim.C + 1) * E ^ 3) + Sized.bits (Params.ofN N2).B +
    (prim.C * E + 3 * (E + 1) + 2) + (E + 2)

/-- **The search for `d*`, workspace** (Definition 6.1 (2), PDF p. 45; Step 2, PDF p. 47: "each
call to `SingleSplit(N₂)` overwrites the same tape segment"): on every coin sequence, `B(N₂)`, the
trial division and the held result, plus a bound `W` on the worst-case workspace of
`SingleSplit(N₂)` when it is called (no divisor among the odd `t ≤ min(B, N₂ − 2)`). -/
theorem findDivC_space_le [StatedStepCosts prim.C] {N2 E : ℕ} (hE : 1 ≤ E) (hNE : N2 < 2 ^ E)
    (W : ℕ∞)
    (hss : Nalg < N2 → (∀ t ∈ oddList (min (Params.ofN N2).B (N2 - 2)), ¬ t ∣ N2) →
      (prim.singleSplitC (fun m => if m < N2 then fac m else Comp.pure []) N2).worstSpace ≤ W)
    (ω : ℕ → Bool) : (prim.findDivC fac N2).space ω ≤ (prim.fdS N2 E : ℕ∞) + W := by
  set ss := prim.singleSplitC (fun m => if m < N2 then fac m else Comp.pure []) N2
  unfold findDivC
  split_ifs with hN
  · -- `N₂ ≤ N_alg`: `min{t ≥ 3 : t ∣ N₂}` by trial division
    have hts : ∀ t ∈ List.range' 3 (N2 - 3), t ≤ N2 := fun t ht => by
      rw [List.mem_range'_1] at ht; omega
    have htd := prim.detB_trialDivC hE hNE hts
    have hb := bits_find_le hts hNE
    have h := DetB.bind_le (t₂ := 0) (s₂ := 0) (f := fun o => Comp.pure (o.getD 1)) htd
      (detB_pure _) le_rfl le_rfl
    refine (h.space ω).trans (le_trans ?_ le_self_add)
    unfold fdS
    exact_mod_cast (show max _ (_ + 0) ≤ _ by omega)
  · set B := (Params.ofN N2).B
    have hBeq : Sized.bits B = Sized.bits (Params.ofN N2).B := rfl
    have hts : ∀ t ∈ oddList (min B (N2 - 2)), t ≤ N2 := fun t ht => by
      have := mem_oddList ht; omega
    have htd := prim.detB_trialDivC hE hNE hts
    have hb := bits_find_le hts hNE
    have hBc := prim.detB_paramBCore (N := N2) (E := E) ⟨by omega, hE, hNE⟩
    refine Comp.space_bind_le (fun ω => ?_) (fun ω B' hB' ω' => ?_) ω
    · refine (hBc.space ω).trans (le_trans ?_ le_self_add)
      unfold fdS
      exact_mod_cast (show 2 ^ 32 * ((prim.C + 1) * E ^ 3) ≤ _ by omega)
    rw [hBc.out] at hB'
    cases hB'
    refine le_trans (add_le_add le_rfl (Comp.space_bind_le
      (S := ((prim.C * E + 3 * (E + 1) + 2 + (E + 2) : ℕ) : ℕ∞) + W)
      (fun ω => (htd.space ω).trans (le_trans (by exact_mod_cast (by omega)) le_self_add))
      (fun ω o ho ω'' => ?_) ω')) (hold_le _ (by unfold fdS; omega))
    rw [htd.out] at ho
    cases ho
    refine le_trans (add_le_add le_rfl ?_) (hold_le (b := Sized.bits
      ((oddList (min B (N2 - 2))).find? fun t => decide (t ∣ N2))) (r := 0) _ (by omega))
    rcases h : (oddList (min B (N2 - 2))).find? (fun t => decide (t ∣ N2)) with _ | d
    · simp only [Nat.cast_zero, zero_add]
      refine le_trans (le_iSup (fun ω => ss.space ω) ω'') (hss (by omega) fun t ht hdvd => ?_)
      have := List.find?_eq_none.1 h t ht
      simp [hdvd] at this
    · simp [Comp.space, Comp.pure]

end Primitives

/-! ### The items on which `SingleSplit` is called -/

/-- An item `N₂ > N_alg` on which `Factor` calls `SingleSplit(N₂)` (odd, AKS says composite,
not a perfect power, no divisor among the odd `t ≤ min(B, N₂ − 2)`) is a valid input of
`SingleSplit` (Definition 6.1, PDF p. 44: "odd composite non-prime-power integer `N > N_alg` free
of prime factors `≤ B`"). -/
theorem ssIn_of_item {N2 : ℕ} (hN : Nalg < N2) (hodd : Odd N2) (hnp : ¬ N2.Prime)
    (hnpp : ¬ ∃ m k, 2 ≤ k ∧ m ^ k = N2)
    (htd : ∀ t ∈ oddList (min (Params.ofN N2).B (N2 - 2)), ¬ t ∣ N2) : SSIn N2 := by
  refine ⟨hN, hodd, hnp, fun hpp => ?_, fun p hp hpN => ?_⟩
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).1 hpp
    rcases Nat.lt_or_ge k 2 with h | h
    · have : k = 1 := by omega
      subst this
      exact hnp (by simpa using hp)
    · exact hnpp ⟨p, k, h, rfl⟩
  · by_contra hB
    push Not at hB
    have hpo : Odd p := Odd.of_dvd_nat hodd hpN
    have hp3 : 3 ≤ p := by
      rcases Nat.lt_or_ge p 3 with h | h
      · have := hp.two_le
        have : p = 2 := by omega
        subst this; exact absurd hpo (by decide)
      · exact h
    obtain ⟨c, hc⟩ := hpN
    have hc1 : c ≠ 1 := fun h => hnp (by rw [hc, h, mul_one]; exact hp)
    have hco : Odd c := Odd.of_dvd_nat hodd ⟨p, by rw [hc, mul_comm]⟩
    have hc3 : 3 ≤ c := by
      obtain ⟨j, rfl⟩ := hco
      rcases j with _ | j
      · omega
      · omega
    have hpN2 : p ≤ N2 - 2 := by
      have : p * 3 ≤ p * c := Nat.mul_le_mul_left _ hc3
      omega
    exact htd p (mem_oddList_of hp3 (le_min hB hpN2) hpo) ⟨c, hc⟩

/-! ### Numerics -/

theorem lg_add_one_le {N : ℕ} (hN : 1 ≤ N) : ((lg N + 1 : ℕ) : ℝ) ≤ 4 * (log N + 1) := by
  have hs : 2 ^ (N.size - 1) ≤ N := by
    by_contra h
    push Not at h
    have h1 := Nat.size_le.2 h
    have h2 : 0 < N.size := Nat.size_pos.2 (by omega)
    omega
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have hlN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
  have hk : ((N.size - 1 : ℕ) : ℝ) * log 2 ≤ log N := by
    rw [← Real.log_pow]
    exact log_le_log (by positivity) (by exact_mod_cast hs)
  have hk' : ((N.size - 1 : ℕ) : ℝ) ≤ 2 * log N := by nlinarith
  have hsz : (N.size : ℝ) ≤ 2 * log N + 1 := by
    have : ((N.size - 1 : ℕ) : ℝ) = N.size - 1 := by
      rw [Nat.cast_sub (Nat.size_pos.2 (by omega))]; simp
    linarith
  have hlg : (lg N : ℝ) ≤ 2 * log N + 1 := by
    unfold lg
    rw [Nat.cast_max]
    exact max_le (by simp; linarith) hsz
  push_cast
  linarith

open ArithmeticFunction in
theorem cardFactors_le_logb {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    (cardFactors m : ℝ) ≤ logb 2 N := by
  have h := two_pow_cardFactors_le hm
  have : ((2 : ℝ) ^ cardFactors m) ≤ N := by exact_mod_cast h.trans hmN
  calc (cardFactors m : ℝ) = logb 2 ((2 : ℝ) ^ cardFactors m) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    _ ≤ logb 2 N := Real.logb_le_logb_of_le (by norm_num) (by positivity) this

theorem logb_le_four {N : ℕ} (hN : 1 ≤ N) : 2 * logb 2 (N : ℝ) ≤ 4 * (log N + 1) := by
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have hlN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN)
  have : logb 2 (N : ℝ) ≤ 2 * log N := by
    rw [logb, div_le_iff₀ (by linarith)]; nlinarith
  linarith

theorem Lambda13_mono {x y : ℝ} (hx1 : 1 ≤ x) (hx : exp 1 ≤ log x) (hxy : x ≤ y) :
    Lambda13 x ≤ Lambda13 y := by
  have hy : exp 1 ≤ log y := le_trans hx (log_le_log (by linarith) hxy)
  rw [← Lam_eq_Lambda13 hx, ← Lam_eq_Lambda13 hy]
  exact Lam_mono hx1 hxy

/-- `2B(N) ≤ e^{18Λ_{1/3}(N) + 20}` (Definition 2.7(2): `B = ⌈exp(18 Λ̂_{1/3})⌉` in its rounding
window, `|Λ̂_{1/3} − Λ_{1/3}| ≤ 1`). -/
theorem two_B_le_exp {N : ℕ} (hN : Nalg < N) :
    2 * ((Params.ofN N).B : ℝ) ≤ exp (18 * Lambda13 N + 20) := by
  have h1 := Params.ofN_spec N hN
  obtain ⟨-, hB⟩ := Params.expWin_bounds h1.B_win
  have hd := abs_le.1 h1.Λ13h_near
  rw [show (Params.ofN N).N = N from rfl] at hd
  have hX : exp (18 * ((Params.ofN N).Λ13h : ℝ)) ≤ exp 18 * exp (18 * Lambda13 N) := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have hG : 1 ≤ exp (18 * Lambda13 N) := by
    have h3 : (3 : ℝ) ≤ N := by
      have h3N : 3 ≤ Nalg := by
        unfold Nalg; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num)
          (show 2 ≤ 10000 by norm_num))
      have : 3 ≤ N := le_trans h3N hN.le
      exact_mod_cast this
    have he : exp 1 ≤ (N : ℝ) := le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) h3
    have hl : (1 : ℝ) ≤ log N := (Real.le_log_iff_exp_le (by linarith)).2 he
    exact one_le_exp (by have := Lambda13_nonneg_of_one_le_log hl; positivity)
  have e2 : (4 : ℝ) * exp 18 + 2 ≤ exp 20 := by
    clear * -
    have : exp (20 : ℝ) = exp 18 * exp 2 := by rw [← exp_add]; norm_num
    have h7 : (7 : ℝ) ≤ exp 2 := by
      have h := Real.exp_one_gt_d9
      have : exp (2 : ℝ) = exp 1 * exp 1 := by rw [← exp_add]; norm_num
      nlinarith
    have h18 : (1 : ℝ) ≤ exp 18 := one_le_exp (by norm_num)
    nlinarith
  have hexp : exp (18 * Lambda13 N + 20) = exp 20 * exp (18 * Lambda13 N) := by
    rw [exp_add]; ring
  rw [hexp]
  clear * - hB hX hG e2
  nlinarith

/-- **`B(N₂) ≤ 2B(N)`** for every worklist item `N_alg < N₂ ≤ N` (PDF p. 48, proof of Theorem 1.1,
Step 4): "For every worklist item `N₂ ≤ N`, since `Λ_{1/3}(N₂) ≤ Λ_{1/3}(N)` and
`|Λ̂_{1/3} − Λ_{1/3}| ≤ 2^{−20}`, we have `B(N₂) ≤ e^{18·2^{−19}} B(N) + 2 ≤ 2B(N)`." The rounding
window of `B = ⌈exp(18 Λ̂_{1/3})⌉` (Definition 2.7(2), `P_log ≥ 40`) enters the `+ 2`. -/
theorem B_le_two_B {N2 N : ℕ} (hN2 : Nalg < N2) (hL : LargeN N2) (hle : N2 ≤ N) :
    ((Params.ofN N2).B : ℝ) ≤ 2 * (Params.ofN N).B := by
  have hN : Nalg < N := lt_of_lt_of_le hN2 hle
  have h2 := Params.ofN_spec N2 hN2
  have h1 := Params.ofN_spec N hN
  have hΛ : Lambda13 (N2 : ℝ) ≤ Lambda13 N :=
    Lambda13_mono (by exact_mod_cast (show 1 ≤ N2 by omega)) hL.e_le_log (by exact_mod_cast hle)
  -- the windows, with `2^{−P_log} ≤ 2^{−40}`
  have hε : ∀ P : Params, (2 : ℝ)⁻¹ ^ P.Plog ≤ 2⁻¹ ^ 40 := fun P =>
    pow_le_pow_of_le_one (by norm_num) (by norm_num) Params.Plog_ge
  have e40 : (2 : ℝ)⁻¹ ^ 40 ≤ 1 / 1000 := by norm_num
  obtain ⟨-, hB2⟩ := h2.B_win
  obtain ⟨hB1, -⟩ := h1.B_win
  have hd2 := abs_le.1 h2.Λ13h_err
  have hd1 := abs_le.1 h1.Λ13h_err
  rw [show (Params.ofN N2).N = N2 from rfl] at hd2
  rw [show (Params.ofN N).N = N from rfl] at hd1
  have hlam : (10 : ℝ) ^ 4 ≤ Lambda13 (N2 : ℝ) := hL.lam
  set Λ₁ : ℝ := ((Params.ofN N).Λ13h : ℝ)
  set Λ₂ : ℝ := ((Params.ofN N2).Λ13h : ℝ)
  have e2 : (2 : ℝ)⁻¹ ^ 20 ≤ 1 / 1000000 := by norm_num
  have hΛ₂ : Λ₂ ≤ Λ₁ + 2 * 2⁻¹ ^ 20 := by
    simp only [Λ₁, Λ₂]; push_cast at hd1 hd2 ⊢; linarith
  -- `e^{18 Λ̂(N₂)} ≤ e^{18·2^{−19}} e^{18 Λ̂(N)}`, `e^{18·2^{−19}} ≤ 1 + 36·2^{−19}`
  set X : ℝ := exp (18 * Λ₁)
  have hX : exp (18 * Λ₂) ≤ exp (18 * (2 * 2⁻¹ ^ 20)) * X := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  have hsmall : |18 * (2 * (2 : ℝ)⁻¹ ^ 20)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; linarith
  have hexp : exp (18 * (2 * (2 : ℝ)⁻¹ ^ 20)) ≤ 1 + 2 * (18 * (2 * 2⁻¹ ^ 20)) := by
    have := Real.exp_bound hsmall (n := 1) (by norm_num)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      pow_one, Nat.succ_eq_add_one, Nat.factorial_one, mul_one] at this
    have := (abs_le.1 this).2
    rw [abs_of_nonneg (by positivity)] at this
    norm_num at this ⊢; linarith
  have hX4 : 4 ≤ X := by
    have : (2 : ℝ) ≤ 18 * Λ₁ := by
      simp only [Λ₁]; push_cast at hd1; linarith
    calc (4 : ℝ) ≤ 1 + 2 + 2 ^ 2 / 2 := by norm_num
      _ ≤ exp 2 := by
          have := Real.quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
          linarith
      _ ≤ X := exp_le_exp.2 this
  have hε2 := hε (Params.ofN N2)
  have hε1 := hε (Params.ofN N)
  have hX0 : 0 ≤ X := (exp_pos _).le
  have hE0 : 0 ≤ exp (18 * Λ₂) := (exp_pos _).le
  have hb2 : ((Params.ofN N2).B : ℝ) ≤ (1 + 1 / 1000) * exp (18 * Λ₂) + 1 := by
    refine hB2.trans ?_
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) + 2⁻¹ ^ (Params.ofN N2).Plog ≤
      1 + 1 / 1000 by linarith) hE0
    linarith
  have hb1 : (1 - 1 / 1000) * X - 1 ≤ ((Params.ofN N).B : ℝ) := by
    refine le_trans ?_ hB1
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) - 1 / 1000 ≤
      1 - 2⁻¹ ^ (Params.ofN N).Plog by linarith) hX0
    linarith
  have hk : exp (18 * Λ₂) ≤ (1 + 1 / 10000) * X := by
    refine hX.trans (mul_le_mul_of_nonneg_right ?_ hX0)
    linarith
  clear * - hb2 hb1 hk hX4
  nlinarith

namespace Primitives

variable (prim : Primitives)

/-- Time of stripping `2^{v₂(N)}` and of step (3). -/
def tSF (E : ℕ) : ℕ := E * (prim.C * E ^ 2) + (E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)))

theorem pow_le_pow_of {E a b : ℕ} (hE : 1 ≤ E) (h : a ≤ b) : E ^ a ≤ E ^ b :=
  Nat.pow_le_pow_right hE h

theorem tSF_ownT_le {E : ℕ} (hE : 1 ≤ E) :
    prim.tSF E ≤ 4 * (prim.C * E ^ (prim.C + 13)) ∧
      prim.ownT E ≤ 4 * (prim.C * E ^ (prim.C + 13)) ∧
      prim.C * E ^ 8 ≤ prim.C * E ^ (prim.C + 13) ∧
      prim.C * E ^ 2 ≤ prim.C * E ^ (prim.C + 13) := by
  have m : ∀ a ≤ prim.C + 13, prim.C * E ^ a ≤ prim.C * E ^ (prim.C + 13) := fun a ha =>
    Nat.mul_le_mul_left _ (pow_le_pow_of hE ha)
  have e3 : E * (prim.C * E ^ 2) = prim.C * E ^ 3 := by ring
  have e12 : E * (prim.C * E ^ 11) = prim.C * E ^ 12 := by ring
  have e5 : E * (2 * (prim.C * E ^ 4)) = 2 * (prim.C * E ^ 5) := by ring
  have e5' : E * (prim.C * E ^ 4 + prim.C * E ^ 2) = prim.C * E ^ 5 + prim.C * E ^ 3 := by ring
  have h3 := m 3 (by omega)
  have h12 := m 12 (by omega)
  have h5 := m 5 (by omega)
  have h11 := m 11 (by omega)
  have h2 := m 2 (by omega)
  have h8 := m 8 (by omega)
  refine ⟨?_, ?_, h8, h2⟩
  · unfold tSF; rw [e3, e12, e5]; omega
  · unfold ownT; rw [e5']; omega

/-- **The own steps of `Factor` are `≤ L_N(1/3, 19)`** (PDF p. 48: "Across all `< 2 log₂ N`
worklist items, preprocessing, perfect-power tests, AKS certifications, and trial divisions up
to `B(N₂) ≤ 2B(N)` cost at most `L_N(1/3, 19)`"), with `E = lg N + 1` and `B(N₂) ≤ e^{18Λ+20}`. -/
theorem time_absorb : ∀ᶠ N : ℕ in atTop,
    ((prim.tSF (lg N + 1) : ℕ) : ℝ) + 2 * logb 2 N * ((prim.ownT (lg N + 1) : ℝ) +
      (2 ^ 64 * ((prim.C : ℝ) * ((lg N + 1 : ℕ) : ℝ) ^ 8) +
        exp (18 * Lambda13 N + 20) * ((prim.C : ℝ) * ((lg N + 1 : ℕ) : ℝ) ^ 2))) ≤ L13 N 19 := by
  set k := prim.C + 13
  filter_upwards [polylog_le_L13 ((2 ^ 64 + 8 + exp 20) * prim.C * 4 ^ (k + 1)) (k + 1)
      (show (0 : ℝ) < 0.5 by norm_num), polylog_le_L13 2 0 (show (0 : ℝ) < 0.5 by norm_num),
    eventually_exp_one_le_log, eventually_ge_atTop 1] with N hQ h2 he hN1
  simp only [pow_zero, mul_one] at h2
  set E := lg N + 1
  have hE : 1 ≤ E := by omega
  obtain ⟨hT, hO, hC, h2E⟩ := prim.tSF_ownT_le hE
  set X : ℝ := 4 * (log N + 1)
  have hlN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN1)
  have hX1 : 1 ≤ X := by simp only [X]; linarith
  have hEX : (E : ℝ) ≤ X := lg_add_one_le hN1
  have hLg : 2 * logb 2 (N : ℝ) ≤ X := logb_le_four hN1
  have hLg0 : 0 ≤ 2 * logb 2 (N : ℝ) := by
    have : 0 ≤ logb 2 (N : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hN1)
    linarith
  have hT' : ((prim.tSF E : ℕ) : ℝ) ≤ 4 * ((prim.C : ℝ) * (E : ℝ) ^ k) := by exact_mod_cast hT
  have hO' : ((prim.ownT E : ℕ) : ℝ) ≤ 4 * ((prim.C : ℝ) * (E : ℝ) ^ k) := by exact_mod_cast hO
  have hC' : (prim.C : ℝ) * (E : ℝ) ^ 8 ≤ (prim.C : ℝ) * (E : ℝ) ^ k := by exact_mod_cast hC
  have h2' : (prim.C : ℝ) * (E : ℝ) ^ 2 ≤ (prim.C : ℝ) * (E : ℝ) ^ k := by exact_mod_cast h2E
  set Y : ℝ := (prim.C : ℝ) * (E : ℝ) ^ k
  have hY0 : 0 ≤ Y := by positivity
  have hYX : Y ≤ prim.C * X ^ k :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hEX k) (by positivity)
  set G := exp (18 * Lambda13 (N : ℝ))
  have hG1 : 1 ≤ G := one_le_exp (by
    have := Lambda13_nonneg_of_one_le_log (le_trans (by linarith [add_one_le_exp (1 : ℝ)]) he)
    positivity)
  have hexp : exp (18 * Lambda13 (N : ℝ) + 20) = exp 20 * G := by rw [exp_add]; ring
  have he20 : 0 ≤ exp (20 : ℝ) := (exp_pos _).le
  have hYG : Y ≤ Y * G := le_mul_of_one_le_right hY0 hG1
  have hO0 : (0 : ℝ) ≤ ((prim.ownT E : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ (prim.C : ℝ) * (E : ℝ) ^ 8 := by positivity
  have hc2 : (0 : ℝ) ≤ (prim.C : ℝ) * (E : ℝ) ^ 2 := by positivity
  -- the inner bracket
  set I := ((prim.ownT E : ℕ) : ℝ) + (2 ^ 64 * ((prim.C : ℝ) * (E : ℝ) ^ 8) +
      exp (18 * Lambda13 N + 20) * ((prim.C : ℝ) * (E : ℝ) ^ 2))
  have hI0 : 0 ≤ I := by positivity
  have hin : I ≤ (2 ^ 64 + 4 + exp 20) * Y * G := by
    have h1 : exp 20 * G * ((prim.C : ℝ) * (E : ℝ) ^ 2) ≤ exp 20 * G * Y :=
      mul_le_mul_of_nonneg_left h2' (by positivity)
    have h2 : (2 ^ 64 + 4 + exp 20) * Y * G
        = 2 ^ 64 * (Y * G) + 4 * (Y * G) + exp 20 * G * Y := by ring
    have h3 : 2 ^ 64 * ((prim.C : ℝ) * (E : ℝ) ^ 8) ≤ 2 ^ 64 * (Y * G) := by
      have := mul_le_mul_of_nonneg_left (hC'.trans hYG) (show (0 : ℝ) ≤ 2 ^ 64 by positivity)
      linarith
    simp only [I]
    rw [hexp, h2]
    linarith
  have hQ' : (2 ^ 64 + 8 + exp 20) * prim.C * X ^ (k + 1) ≤ exp (0.5 * Lambda13 N) := by
    calc (2 ^ 64 + 8 + exp 20) * prim.C * X ^ (k + 1)
        = (2 ^ 64 + 8 + exp 20) * prim.C * 4 ^ (k + 1) * (log N + 1) ^ (k + 1) := by
          simp only [X, mul_pow]; ring
      _ ≤ _ := hQ
  have hXY : X * Y ≤ prim.C * X ^ (k + 1) := by
    calc X * Y ≤ X * (prim.C * X ^ k) := mul_le_mul_of_nonneg_left hYX (by linarith)
      _ = _ := by ring
  have hstep : 2 * logb 2 (N : ℝ) * I ≤ X * ((2 ^ 64 + 4 + exp 20) * Y * G) :=
    mul_le_mul hLg hin hI0 (by linarith)
  have hsum : ((prim.tSF E : ℕ) : ℝ) + 2 * logb 2 (N : ℝ) * I ≤
      (2 ^ 64 + 8 + exp 20) * (X * Y) * G := by
    have hXYG : Y * G ≤ X * Y * G := by
      have := mul_le_mul_of_nonneg_right hX1 (by positivity : 0 ≤ Y * G)
      linarith
    have e : X * ((2 ^ 64 + 4 + exp 20) * Y * G)
        = (2 ^ 64 + 4) * (X * Y * G) + exp 20 * (X * Y * G) := by ring
    have e' : (2 ^ 64 + 8 + exp 20) * (X * Y) * G
        = (2 ^ 64 + 8) * (X * Y * G) + exp 20 * (X * Y * G) := by ring
    rw [e] at hstep
    rw [e']
    linarith
  have h05 : 1 ≤ exp (0.5 * Lambda13 (N : ℝ)) := le_trans (by norm_num) h2
  calc ((prim.tSF E : ℕ) : ℝ) + 2 * logb 2 (N : ℝ) * I
      ≤ (2 ^ 64 + 8 + exp 20) * (X * Y) * G := hsum
    _ ≤ (2 ^ 64 + 8 + exp 20) * (prim.C * X ^ (k + 1)) * G :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXY (by positivity)) (by linarith)
    _ = ((2 ^ 64 + 8 + exp 20) * prim.C * X ^ (k + 1)) * G := by ring
    _ ≤ exp (0.5 * Lambda13 N) * G := mul_le_mul_of_nonneg_right hQ' (by linarith)
    _ ≤ exp (0.5 * Lambda13 N) * (exp (0.5 * Lambda13 N) * G) :=
        le_mul_of_one_le_left (by positivity) h05
    _ = L13 N 19 := by
        show exp (0.5 * Lambda13 (N : ℝ)) * (exp (0.5 * Lambda13 (N : ℝ)) *
          exp (18 * Lambda13 (N : ℝ))) = exp (19 * Lambda13 (N : ℝ))
        rw [← exp_add, ← exp_add]; congr 1; ring

/-- The search for `d*`'s own workspace for `N₂ ≤ N < 2^E` (`bits B(N₂) ≤ E + 1`). -/
def aS (E : ℕ) : ℕ :=
  2 ^ 32 * ((prim.C + 1) * E ^ 3) + (E + 1) + (prim.C * E + 3 * (E + 1) + 2) + (E + 2)

/-- Step (3)'s workspace. -/
def finS (E : ℕ) : ℕ :=
  prim.C * E ^ 7 + 2 + (1 + (E * E + 1 + (E + 1 + prim.C * E + prim.C * (E * E))))

/-- `Factor`'s whole workspace outside `SingleSplit`: stripping, the held `(m, v₂)`, the worklist
(`Ω ≤ E` levels), the search for `d*`, the held `O` and step (3). -/
def sS (E : ℕ) : ℕ :=
  (prim.C * E + 5 * (E + 1) + 1) + 2 * (E + 1) + (E * potD E + prim.ownS E + prim.aS E) +
    (E * (E + 1) + 1) + prim.finS E

theorem sS_le {E : ℕ} (hE : 1 ≤ E) : prim.sS E ≤ 2 ^ 33 * ((prim.C + 1) * E ^ (prim.C + 7)) := by
  set P := (prim.C + 1) * E ^ (prim.C + 7)
  have hp : ∀ a ≤ prim.C + 7, E ^ a ≤ E ^ (prim.C + 7) := fun a ha => Nat.pow_le_pow_right hE ha
  have hP : ∀ a ≤ prim.C + 7, E ^ a ≤ P ∧ prim.C * E ^ a ≤ P := fun a ha =>
    ⟨le_trans (hp a ha) (Nat.le_mul_of_pos_left _ (by omega)),
      le_trans (Nat.mul_le_mul_left _ (hp a ha)) (Nat.mul_le_mul_right _ (by omega))⟩
  have hP3 : (prim.C + 1) * E ^ 3 ≤ P := Nat.mul_le_mul_left _ (hp 3 (by omega))
  obtain ⟨h0, -⟩ := hP 0 (by omega)
  obtain ⟨h1, hc1⟩ := hP 1 (by omega)
  obtain ⟨h2, hc2⟩ := hP 2 (by omega)
  obtain ⟨-, hc7⟩ := hP 7 (by omega)
  obtain ⟨-, hcC⟩ := hP prim.C (by omega)
  simp only [pow_zero, pow_one] at h0 h1 hc1
  unfold sS potD ownS aS finS ovh
  have e1 : E * (E + 1 + (3 * (E + 1) + 2) + 3) = 4 * E ^ 2 + 9 * E := by ring
  have e2 : E * (E + 1) = E ^ 2 + E := by ring
  have e3 : E * E = E ^ 2 := by ring
  rw [e1, e2, e3]
  omega

/-- **`Factor`'s own workspace is `≤ L_N(1/3, 1)`** (PDF p. 47: "the worklist `W` and multiset
`O` occupy `O((log₂ N)²)` bits"; the other steps are `(ln N)^{O(1)}`). -/
theorem space_absorb : ∀ᶠ N : ℕ in atTop, ((prim.sS (lg N + 1) : ℕ) : ℝ) ≤ L13 N 1 := by
  filter_upwards [polylog_le_L13 (2 ^ 33 * (prim.C + 1) * 4 ^ (prim.C + 7)) (prim.C + 7)
      (show (0 : ℝ) < 1 by norm_num), eventually_ge_atTop 1] with N hQ hN1
  have hE := lg_add_one_le hN1
  have hlN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN1)
  have h := prim.sS_le (E := lg N + 1) (by omega)
  calc ((prim.sS (lg N + 1) : ℕ) : ℝ)
        ≤ 2 ^ 33 * ((prim.C + 1) * ((lg N + 1 : ℕ) : ℝ) ^ (prim.C + 7)) := by exact_mod_cast h
    _ ≤ 2 ^ 33 * ((prim.C + 1) * (4 * (log N + 1)) ^ (prim.C + 7)) := by
        gcongr
    _ = 2 ^ 33 * (prim.C + 1) * 4 ^ (prim.C + 7) * (log N + 1) ^ (prim.C + 7) := by
        rw [mul_pow]; ring
    _ ≤ _ := hQ

theorem ok_facBelow [StatedStepCosts prim.C] (N m : ℕ) : (prim.facBelow N m).Ok := by
  unfold facBelow
  split_ifs
  · exact prim.ok_factorC m
  · exact Comp.ok_pure _

end Primitives

/-! ### Step 4: `Factor`'s own steps and the worklist count -/

open ArithmeticFunction in
/-- **Step 4 (worklist, `Factor` Steps 1–3)** (proof of Theorem 1.1, Step 4, PDF p. 48):
"`SingleSplit` is called at most `Ω(N) − 1 < log₂ N` times, and at most `2Ω(N) − 1 < 2 log₂ N`
worklist items are ever popped. For every worklist item `N₂ ≤ N`, … `B(N₂) ≤ 2B(N)`. Across all
`< 2 log₂ N` worklist items, preprocessing, perfect-power tests, AKS certifications, and trial
divisions up to `B(N₂) ≤ 2B(N)` cost at most `L_N(1/3, 19)`, and calls to `SingleSplit(N₂)` with
`N₂ ≤ N₀` cost at most `C_time`."

Every item `N₂` on which `SingleSplit` is called with `N₂` above the threshold is a valid input
(`SSIn`, `ssIn_of_item`); the finitely many items below it (and their searches for `d*`) cost at
most the constant `C₀`. Each of the `≤ 2Ω(N) − 1` items is charged once its own steps and once
`C₀ + max E[T(SingleSplit(N₂))]` (`procC_expTime_le`), and `2Ω(N) − 1 ≤ 2 log₂ N`. -/
theorem factorC_expTime_le_singleSplitC (prim : Primitives) [StatedStepCosts prim.C] :
    ∃ N₁ : ℕ, ∀ N₀ : ℕ, ∃ C₀ : ℝ, ∀ N, max N₀ N₁ < N →
      (prim.factorC N).expTime ≤ ENNReal.ofReal (L13 N 19) +
        ENNReal.ofReal (2 * logb 2 N) * (ENNReal.ofReal C₀ +
          ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂),
            (prim.singleSplitC (prim.facBelow N₂) N₂).expTime) := by
  obtain ⟨NL, hNL⟩ := eventually_atTop.1 eventually_LargeN
  obtain ⟨NA, hNA⟩ := eventually_atTop.1 prim.time_absorb
  refine ⟨max (max NL NA) (Nalg + 1), fun N₀ => ?_⟩
  set Nt := max (max N₀ Nalg) NL
  obtain ⟨T, hT⟩ := Comp.exists_bound_finset (Finset.range (Nt + 1))
    (fun N2 => prim.findDivC (prim.facBelow N2) N2) fun N2 _ => prim.timeBdd_findDivC _ N2
  refine ⟨T, fun N hN => ?_⟩
  have hNalg : Nalg < N := by omega
  set E := lg N + 1
  have hE : 2 ≤ E := by have := one_le_lg N; omega
  have hNE : N < 2 ^ E := lt_of_lt_of_le (lt_two_pow_lg N) (Nat.pow_le_pow_right (by norm_num)
    (by omega))
  set S := ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂),
    (prim.singleSplitC (prim.facBelow N₂) N₂).expTime
  set aR : ℝ := 2 ^ 64 * ((prim.C : ℝ) * (E : ℝ) ^ 8) +
    exp (18 * Lambda13 N + 20) * ((prim.C : ℝ) * (E : ℝ) ^ 2)
  set Kfd : ℝ≥0∞ := ENNReal.ofReal aR + (ENNReal.ofReal T + S)
  have hfac := prim.ok_facBelow N
  -- the search for `d*` of every item
  have hfd : ∀ N2, Odd N2 → 3 ≤ N2 → N2 ≤ N → ¬ N2.Prime → (¬ ∃ m k, 2 ≤ k ∧ m ^ k = N2) →
      (prim.findDivC (prim.facBelow N) N2).expTime ≤ Kfd := by
    intro N2 hodd h3 hle hnp hnpp
    by_cases hsmall : N2 ≤ Nt
    · rw [prim.findDivC_facBelow hle]
      refine (Comp.expTime_le_of_time_le (hT N2 (Finset.mem_range.2 (by omega)))).trans ?_
      refine le_trans ?_ (le_trans le_self_add le_add_self)
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
    · have hN2 : Nalg < N2 := by omega
      have hL : LargeN N2 := hNL N2 (by omega)
      refine (prim.findDivC_expTime_le _ hfac (by omega) hN2 (lt_of_le_of_lt hle hNE) S
        fun htd => ?_).trans ?_
      · rw [prim.ite_facBelow hle]
        exact le_iSup₂_of_le (f := fun N₂ (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂) =>
          (prim.singleSplitC (prim.facBelow N₂) N₂).expTime) N2
          ⟨by omega, hle, ssIn_of_item hN2 hodd hnp hnpp htd⟩ le_rfl
      · refine add_le_add ?_ le_add_self
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal ?_
        -- PDF p. 48: trial division of `N₂` up to `B(N₂) ≤ 2B(N)`, and `2B(N) ≤ e^{18Λ(N)+20}`
        have hB : ((Params.ofN N2).B : ℝ) ≤ exp (18 * Lambda13 N + 20) :=
          (B_le_two_B hN2 hL hle).trans (two_B_le_exp (lt_of_lt_of_le hN2 hle))
        push_cast
        have : ((Params.ofN N2).B : ℝ) * ((prim.C : ℝ) * (E : ℝ) ^ 2) ≤
            exp (18 * Lambda13 N + 20) * ((prim.C : ℝ) * (E : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hB (by positivity)
        simp only [aR]
        linarith
  -- `Factor(N)`: strip, the worklist, step (3)
  obtain ⟨v, hv⟩ := prim.detB_strip2C hE (by omega : 1 ≤ N) hNE
  obtain ⟨m, k, hmk, hprod, hodd⟩ := prim.out_strip2C (by omega : 1 ≤ N) (fun _ => false)
  rw [hv.out] at hmk
  cases hmk
  have hm1 : 1 ≤ m := by obtain ⟨j, rfl⟩ := hodd; omega
  have hmN : m ≤ N := by rw [← hprod]; exact Nat.le_mul_of_pos_right _ (by positivity)
  set n := 2 * cardFactors m - 1
  have hproc := prim.procC_expTime_le _ hfac hE hNE Kfd hfd m hodd hmN
  have hfin : ∀ ω O, (prim.procC (prim.facBelow N) m).out ω = some O →
      (prim.finishC N (List.replicate k 2 ++ O)).expTime ≤
        ((E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)) : ℕ) : ℝ≥0∞) := by
    intro ω O hO
    obtain ⟨hp, hpr⟩ := prim.allOut_procC _ m hodd ω O hO
    have hp' : ∀ p ∈ List.replicate k 2 ++ O, p.Prime := by
      intro p hp'
      rcases List.mem_append.1 hp' with h | h
      · rw [List.eq_of_mem_replicate h]; exact Nat.prime_two
      · exact hp p h
    have hprod' : (List.replicate k 2 ++ O).prod = N := by
      rw [List.prod_append, List.prod_replicate, hpr, ← hprod, mul_comm]
    obtain ⟨w, hw⟩ := prim.detB_finishC (by omega) (by omega : 1 ≤ N) hNE hp' hprod'
    exact (Comp.expTime_le_of_time_le hw.time).trans (by rw [ENat.toENNReal_coe])
  have hbody : (prim.factorC N).expTime ≤ ((E * (prim.C * E ^ 2) : ℕ) : ℝ≥0∞) +
      ((n : ℝ≥0∞) * ((prim.ownT E : ℝ≥0∞) + Kfd) +
        ((E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)) : ℕ) : ℝ≥0∞)) := by
    rw [prim.factorC_eq, if_neg (by omega)]
    refine Comp.expTime_bind_le (prim.ok_strip2C N).1
      (fun s => Comp.meas_bind (prim.ok_procC _ hfac _).1 fun O => (prim.ok_finishC _ _).1)
      ((Comp.expTime_le_of_time_le hv.time).trans (by rw [ENat.toENNReal_coe])) fun ω s hs => ?_
    rw [hv.out] at hs
    cases hs
    exact Comp.expTime_bind_le (prim.ok_procC _ hfac _).1 (fun O => (prim.ok_finishC _ _).1) hproc
      hfin
  -- the count `2Ω(m) − 1 ≤ 2 log₂ N` and the absorption into `L_N(1/3, 19)`
  have hn : (n : ℝ≥0∞) ≤ ENNReal.ofReal (2 * logb 2 N) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    have := cardFactors_le_logb hm1 hmN
    have h2 : ((n : ℕ) : ℝ) ≤ 2 * (cardFactors m : ℝ) := by
      have : n ≤ 2 * cardFactors m := by omega
      exact_mod_cast this
    linarith
  have habs := hNA N (by omega)
  have hlog0 : 0 ≤ 2 * logb 2 (N : ℝ) := by
    have : 0 ≤ logb 2 (N : ℝ) :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ N))
    linarith
  have haR0 : 0 ≤ aR := by positivity
  have hkey : ((E * (prim.C * E ^ 2) : ℕ) : ℝ≥0∞) +
      ((E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)) : ℕ) : ℝ≥0∞) +
      ENNReal.ofReal (2 * logb 2 N) * ((prim.ownT E : ℝ≥0∞) + ENNReal.ofReal aR) ≤
        ENNReal.ofReal (L13 N 19) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_add (by positivity) haR0, ← ENNReal.ofReal_mul hlog0,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) habs)
    simp only [Primitives.tSF, aR, E]
    push_cast
    ring
  calc (prim.factorC N).expTime
      ≤ ((E * (prim.C * E ^ 2) : ℕ) : ℝ≥0∞) + ((n : ℝ≥0∞) * ((prim.ownT E : ℝ≥0∞) + Kfd) +
        ((E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)) : ℕ) : ℝ≥0∞)) := hbody
    _ ≤ ((E * (prim.C * E ^ 2) : ℕ) : ℝ≥0∞) + (ENNReal.ofReal (2 * logb 2 N) *
        ((prim.ownT E : ℝ≥0∞) + Kfd) +
        ((E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)) : ℕ) : ℝ≥0∞)) := by gcongr
    _ = (((E * (prim.C * E ^ 2) : ℕ) : ℝ≥0∞) +
        ((E * (prim.C * E ^ 11) + E * (2 * (prim.C * E ^ 4)) : ℕ) : ℝ≥0∞) +
        ENNReal.ofReal (2 * logb 2 N) * ((prim.ownT E : ℝ≥0∞) + ENNReal.ofReal aR)) +
        ENNReal.ofReal (2 * logb 2 N) * (ENNReal.ofReal T + S) := by
        simp only [Kfd]; ring
    _ ≤ _ := by gcongr

/-! ### Step 2: `Factor`'s own workspace -/

open ArithmeticFunction in
/-- **Step 2 (worklist)** (proof of Theorem 1.1, Step 2, PDF p. 47): "In `Factor(N)` for
`N > N₀`, the worklist `W` and multiset `O` occupy `O((log₂ N)²)` bits, and each call to
`SingleSplit(N₂)` overwrites the same tape segment, using at most `C_sp` bits if `N₂ ≤ N₀` …".

On every coin sequence the workspace of `Factor(N)` is its own `(log₂ N)^{O(1)} ≤ L_N(1/3, 1)`
(`procC_space_le`, `space_absorb`) plus one `SingleSplit(N₂)` segment: a constant `C₀` for the
finitely many items below the threshold, else the worst case over the valid inputs
`N₀ < N₂ ≤ N` (`SSIn`, `ssIn_of_item`). -/
theorem factorC_worstSpace_le_singleSplitC (prim : Primitives) [StatedStepCosts prim.C] :
    ∃ N₁ : ℕ, ∀ N₀ : ℕ, ∃ C₀ : ℝ, ∀ N, max N₀ N₁ < N →
      ((prim.factorC N).worstSpace : ℝ≥0∞) ≤ ENNReal.ofReal (L13 N 1) + (ENNReal.ofReal C₀ +
        ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂),
          ((prim.singleSplitC (prim.facBelow N₂) N₂).worstSpace : ℝ≥0∞)) := by
  obtain ⟨NL, hNL⟩ := eventually_atTop.1 eventually_LargeN
  obtain ⟨NA, hNA⟩ := eventually_atTop.1 prim.space_absorb
  refine ⟨max (max NL NA) (Nalg + 1), fun N₀ => ?_⟩
  set Nt := max (max N₀ Nalg) NL
  set ss := fun N2 => prim.singleSplitC (prim.facBelow N2) N2
  set C₀ : ℕ := ∑ N2 ∈ Finset.range (Nt + 1),
    (prim.fdS N2 (lg N2) + (if Nalg < N2 then ((ss N2).worstSpace).toNat else 0))
  refine ⟨C₀, fun N hN => ?_⟩
  have hNalg : Nalg < N := by omega
  set E := lg N + 1
  have hE : 2 ≤ E := by have := one_le_lg N; omega
  have hNE : N < 2 ^ E := lt_of_lt_of_le (lt_two_pow_lg N) (Nat.pow_le_pow_right (by norm_num)
    (by omega))
  set Wsup : ℕ∞ := ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂), (ss N₂).worstSpace
  set X : ℕ∞ := (C₀ : ℕ∞) + Wsup
  set W : ℕ∞ := (prim.aS E : ℕ∞) + X
  -- the search for `d*` of every item
  have hfd : ∀ N2, Odd N2 → 3 ≤ N2 → N2 ≤ N → ¬ N2.Prime → (¬ ∃ m k, 2 ≤ k ∧ m ^ k = N2) →
      ∀ ω, (prim.findDivC (prim.facBelow N) N2).space ω ≤ W := by
    intro N2 hodd h3 hle hnp hnpp ω
    by_cases hsmall : N2 ≤ Nt
    · rw [prim.findDivC_facBelow hle]
      by_cases hNa : Nalg < N2
      · have hfin := prim.worstSpace_singleSplitC_lt_top hNa
        refine (prim.findDivC_space_le (fac := prim.facBelow N2) (E := lg N2) (one_le_lg N2)
          (lt_two_pow_lg N2) (ss N2).worstSpace
          (fun _ _ => by rw [prim.ite_facBelow le_rfl]) ω).trans
          (le_trans ?_ (le_trans le_self_add le_add_self))
        rw [← ENat.coe_toNat hfin.ne]
        have : prim.fdS N2 (lg N2) + (if Nalg < N2 then ((ss N2).worstSpace).toNat else 0) ≤ C₀ :=
          Finset.single_le_sum
            (f := fun N2 => prim.fdS N2 (lg N2) +
              (if Nalg < N2 then ((ss N2).worstSpace).toNat else 0))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
        rw [if_pos hNa] at this
        exact_mod_cast this
      · refine (prim.findDivC_space_le (fac := prim.facBelow N2) (E := lg N2) (one_le_lg N2)
          (lt_two_pow_lg N2) 0 (fun h _ => absurd h hNa) ω).trans
          (le_trans ?_ (le_trans le_self_add le_add_self))
        have : prim.fdS N2 (lg N2) + (if Nalg < N2 then ((ss N2).worstSpace).toNat else 0) ≤ C₀ :=
          Finset.single_le_sum
            (f := fun N2 => prim.fdS N2 (lg N2) +
              (if Nalg < N2 then ((ss N2).worstSpace).toNat else 0))
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
        rw [if_neg hNa] at this
        simp only [add_zero] at this ⊢
        exact_mod_cast this
    · have hN2 : Nalg < N2 := by omega
      have hL : LargeN N2 := hNL N2 (by omega)
      refine (prim.findDivC_space_le (fac := prim.facBelow N) (by omega)
        (lt_of_le_of_lt hle hNE) Wsup (fun _ htd => ?_) ω).trans ?_
      · rw [prim.ite_facBelow hle]
        exact le_iSup₂_of_le (f := fun N₂ (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂) =>
          (ss N₂).worstSpace) N2 ⟨by omega, hle, ssIn_of_item hN2 hodd hnp hnpp htd⟩ le_rfl
      · have hB : (Params.ofN N2).B ≤ N2 := Params.B_le_N (Params.ofN_spec N2 hN2) hL
        have hbB : Sized.bits (Params.ofN N2).B ≤ E + 1 :=
          LapCost.bits_nat_le (lt_of_le_of_lt (hB.trans hle) hNE)
        have : prim.fdS N2 E ≤ prim.aS E := by
          unfold Primitives.fdS Primitives.aS; omega
        calc (prim.fdS N2 E : ℕ∞) + Wsup ≤ (prim.aS E : ℕ∞) + Wsup := natE_add_le Wsup this
          _ ≤ W := add_le_add le_rfl le_add_self
  -- `Factor(N)`: strip, the worklist, step (3)
  obtain ⟨v, hv⟩ := prim.detB_strip2C hE (by omega : 1 ≤ N) hNE
  obtain ⟨m, k, hmk, hprod, hodd⟩ := prim.out_strip2C (by omega : 1 ≤ N) (fun _ => false)
  rw [hv.out] at hmk
  cases hmk
  have hm1 : 1 ≤ m := by obtain ⟨j, rfl⟩ := hodd; omega
  have hmN : m ≤ N := by rw [← hprod]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hΩ : cardFactors m ≤ E := by
    have h := two_pow_cardFactors_le hm1
    have : cardFactors m < E :=
      (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt (h.trans hmN) hNE)
    omega
  have hkN : k < N := (Primitives.lt_of_mul_two_pow hprod hm1).2
  have hbs : Sized.bits (m, k) ≤ 2 * (E + 1) := by
    have := LapCost.bits_nat_le (lt_of_le_of_lt hmN hNE)
    have := LapCost.bits_nat_le (lt_trans hkN hNE)
    show Sized.bits m + Sized.bits k ≤ _
    omega
  have hproc := prim.procC_space_le (prim.facBelow N) hE hNE W hfd m hodd hmN
  have hsp : ∀ ω, (prim.factorC N).space ω ≤ (prim.sS E : ℕ∞) + X := by
    intro ω
    rw [prim.factorC_eq, if_neg (by omega)]
    refine Comp.space_bind_le (fun ω => (hv.space ω).trans (le_trans ?_ le_self_add))
      (fun ω s hs ω' => ?_) ω
    · have : prim.C * E + 5 * (E + 1) + 1 ≤ prim.sS E := by unfold Primitives.sS; omega
      exact_mod_cast this
    rw [hv.out] at hs
    cases hs
    have hsSdef : prim.sS E = (prim.C * E + 5 * (E + 1) + 1) + 2 * (E + 1) +
        (E * Primitives.potD E + prim.ownS E + prim.aS E) + (E * (E + 1) + 1) + prim.finS E := rfl
    have hfinS : prim.finS E = prim.C * E ^ 7 + 2 + (1 + (E * E + 1 + (E + 1 + prim.C * E +
        prim.C * (E * E)))) := rfl
    set R := prim.sS E - Sized.bits (m, k)
    refine le_trans (add_le_add le_rfl (Comp.space_bind_le (S := (R : ℕ∞) + X)
      (fun ω => (hproc ω).trans ?_) (fun ω O hO ω'' => ?_) ω')) (hold_le X (by omega))
    · have h1 : cardFactors m * Primitives.potD E ≤ E * Primitives.potD E :=
        Nat.mul_le_mul_right _ hΩ
      calc ((cardFactors m * Primitives.potD E : ℕ) : ℕ∞) + ((prim.ownS E : ℕ) + W)
          = ((cardFactors m * Primitives.potD E + prim.ownS E + prim.aS E : ℕ) : ℕ∞) + X := by
            simp only [W]; push_cast; ring
        _ ≤ (R : ℕ∞) + X := natE_add_le X (by omega)
    · obtain ⟨hp, hpr⟩ := prim.allOut_procC _ m hodd ω O hO
      have hp' : ∀ p ∈ List.replicate k 2 ++ O, p.Prime := by
        intro p hp'
        rcases List.mem_append.1 hp' with h | h
        · rw [List.eq_of_mem_replicate h]; exact Nat.prime_two
        · exact hp p h
      have hprod' : (List.replicate k 2 ++ O).prod = N := by
        rw [List.prod_append, List.prod_replicate, hpr, ← hprod, mul_comm]
      obtain ⟨w, hw⟩ := prim.detB_finishC (by omega) (by omega : 1 ≤ N) hNE hp' hprod'
      have hbO := bits_primes_le hp (hpr ▸ hmN) hNE
      rw [hpr] at hbO
      have h2 : cardFactors m * (E + 1) ≤ E * (E + 1) := Nat.mul_le_mul_right _ hΩ
      refine le_trans (add_le_add le_rfl (hw.space ω'')) (le_trans ?_ le_self_add)
      have : Sized.bits O + (prim.C * E ^ 7 + 2 + (1 + (E * E + 1 + (E + 1 + prim.C * E +
          prim.C * (E * E))))) ≤ R := by omega
      exact_mod_cast this
  -- the worst case, in `ℝ≥0∞`
  have hW : (prim.factorC N).worstSpace ≤ (prim.sS E : ℕ∞) + X := iSup_le hsp
  have habs := hNA N (by omega)
  calc ((prim.factorC N).worstSpace : ℝ≥0∞)
      ≤ (((prim.sS E : ℕ∞) + X : ℕ∞) : ℝ≥0∞) := by exact_mod_cast hW
    _ = (prim.sS E : ℝ≥0∞) + ((C₀ : ℝ≥0∞) + ⨆ (N₂ : ℕ) (_ : N₀ < N₂ ∧ N₂ ≤ N ∧ SSIn N₂),
          ((ss N₂).worstSpace : ℝ≥0∞)) := by
        simp only [X, Wsup, ENat.toENNReal_add, ENat.toENNReal_coe, ENat.toENNReal_iSup]
    _ ≤ _ := by
        gcongr
        · rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal habs
        · rw [ENNReal.ofReal_natCast]

end IntegerFactorization
