import IntegerFactorization.Sec6.DescentTreeComp

/-!
# Values of the deterministic steps of the capped `DescentTree` (Definition 4.5, PDF pp. 38–39)

Lemma 4.6(2) (PDF p. 39) is about the algorithm of Definition 4.5. Its proof (PDF p. 40) reads
the deterministic steps of `AlgNode` and of the root step as the quantities they compute
("the pairs passing the deterministic filter of `AlgNode` coincide identically with `A_alg` of
Lemma 3.6(4)"). This file proves, for each deterministic step of `Sec6/DescentTreeComp.lean`,
the value it returns on every coin sequence:

* `out_fC`: `f_ι(a, b)` by homogeneous Horner is `X.fs ι w`;
* `out_fsqrtC`, `out_sqrtHalfC`: `⌊√X⌋` and `⌊½√N⌋` (`Params.sqrtHalf`);
* `out_resC`: `a b⁻¹ mod p` is `childRes p w` when `p ∤ b`, `p` prime;
* `out_vcapC`, `out_stripC`: `min(e, v_p(Y))` and `Δ / q^{v_q(Δ)}` (the fuel `Δ` of `stripC`
  is never reached);
* `out_bucketC`: the bucket index is `Params.bucket`.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

namespace Primitives

variable (prim : Primitives)

/-- Homogeneous Horner: with `k` passes left, the value is
`acc · aᵏ + bp · ∑_{i<k} cf(i) aⁱ b^{k−i}`. -/
theorem out_hornerC (cf : ℕ → ℤ) (a b : ℤ) : ∀ (k : ℕ) (acc bp : ℤ) (ω : ℕ → Bool),
    (prim.hornerC cf a b k acc bp).out ω =
      some (acc * a ^ k + bp * ∑ i ∈ Finset.range k, cf i * a ^ i * b ^ (k - i))
  | 0, acc, bp, ω => by simp [hornerC, Comp.out, Comp.pure]
  | k + 1, acc, bp, ω => by
    simp only [hornerC, Comp.out_bind, DetCost.out_run, Option.bind_some]
    rw [out_hornerC cf a b k]
    congr 1
    have hs : ∑ i ∈ Finset.range k, cf i * a ^ i * b ^ (k + 1 - i) =
        b * ∑ i ∈ Finset.range k, cf i * a ^ i * b ^ (k - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : k + 1 - i = (k - i) + 1 := by have := Finset.mem_range.1 hi; omega
      rw [this, pow_succ]; ring
    rw [Finset.sum_range_succ, hs, Nat.add_sub_cancel_left]
    ring

/-- `⌊√X⌋` (`0` for `X ≤ 0`). -/
theorem out_fsqrtC (X : ℤ) (ω : ℕ → Bool) :
    (prim.fsqrtC X).out ω = some (Nat.sqrt X.toNat : ℤ) := by
  unfold fsqrtC
  split_ifs with h0
  · have : X.toNat = 0 := Int.toNat_eq_zero.2 h0
    simp [Comp.out, Comp.pure, this]
  push Not at h0
  obtain ⟨h1, h2, h3⟩ := LatDraw.csqrtV_spec X X.toNat 0 X le_rfl h0 (by simpa using h0)
    (by nlinarith) (by omega)
  set c := LatDraw.csqrtV X X.toNat 0 X with hc
  simp only [Comp.out_bind, prim.out_csqrtC, ← hc, Option.bind_some, DetCost.out_run]
  -- the value `r` satisfies `r² ≤ X < (r+1)²`
  have key : ∀ r : ℤ, 0 ≤ r → r * r ≤ X → X < (r + 1) * (r + 1) →
      r = (Nat.sqrt X.toNat : ℤ) := by
    intro r hr0 hr1 hr2
    have hX : (X.toNat : ℤ) = X := Int.toNat_of_nonneg h0.le
    have e1 : r.toNat * r.toNat ≤ X.toNat := by
      have : ((r.toNat * r.toNat : ℕ) : ℤ) ≤ (X.toNat : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hr0, hX]; exact hr1
      exact_mod_cast this
    have e2 : X.toNat < (r.toNat + 1) * (r.toNat + 1) := by
      have : (X.toNat : ℤ) < ((((r.toNat + 1) * (r.toNat + 1)) : ℕ) : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hr0, hX]; exact hr2
      exact_mod_cast this
    have := Nat.eq_sqrt.2 ⟨e1, e2⟩
    rw [← this, Int.toNat_of_nonneg hr0]
  split_ifs with h4
  · simp only [Comp.out, Comp.pure, Option.map_some]
    congr 1
    exact key c (by omega) h4 (by nlinarith)
  · simp only [out_subC]
    congr 1
    exact key (c - 1) (by nlinarith) (by nlinarith) (by simp; omega)

/-- A product loop over deterministic terms: `acc · ∏_{x ∈ l} g(x)`. -/
theorem out_prodC {γ : Type} {term : γ → Comp ℤ} {g : γ → ℤ}
    (hg : ∀ x ω, (term x).out ω = some (g x)) :
    ∀ (l : List γ) (acc : ℤ) (ω : ℕ → Bool),
      (prim.prodC term l acc).out ω = some (acc * (l.map g).prod)
  | [], acc, ω => by simp [prodC, Comp.out, Comp.pure]
  | x :: xs, acc, ω => by
    simp only [prodC, Comp.out_bind, hg, DetCost.out_run, Option.bind_some]
    rw [out_prodC hg xs]
    simp [mul_assoc]

/-- `min(e, v_p(Y))` (`Y ≠ 0`, `p` prime): `m + min(k, v_p(Y))` after `k` passes. -/
theorem out_vcapC {p : ℕ} (hp : p.Prime) : ∀ (k : ℕ) (Y : ℤ) (m : ℕ), Y ≠ 0 → ∀ ω : ℕ → Bool,
    (prim.vcapC p k Y m).out ω = some (m + min k (Y.natAbs.factorization p))
  | 0, Y, m, _, ω => by simp [vcapC, Comp.out, Comp.pure]
  | k + 1, Y, m, hY, ω => by
    simp only [vcapC, Comp.out_bind, prim.out_divC, Option.bind_some]
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    by_cases hd : Y % (p : ℤ) = 0
    · rw [ite_eq_left hd]
      have hdvd : (p : ℤ) ∣ Y := Int.dvd_of_emod_eq_zero hd
      obtain ⟨Z, rfl⟩ := hdvd
      have hZ : Z ≠ 0 := by rintro rfl; simp at hY
      rw [Int.mul_ediv_cancel_left _ hp0, out_vcapC hp k Z (m + 1) hZ]
      have : (↑p * Z).natAbs.factorization p = Z.natAbs.factorization p + 1 := by
        rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.factorization_mul hp.ne_zero
          (Int.natAbs_ne_zero.2 hZ)]
        simp [hp.factorization_self, add_comm]
      rw [this]
      congr 1
      omega
    · rw [ite_eq_right hd]
      have hnd : ¬ p ∣ Y.natAbs := fun h =>
        hd (Int.emod_eq_zero_of_dvd (Int.natCast_dvd.2 h))
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
      simp [Comp.out, Comp.pure]

/-- `Δ / q^{v_q(Δ)}` (`Δ ≥ 1`, `q` prime): the fuel `f ≥ v_q(Δ)` is never reached. -/
theorem out_stripC {q : ℕ} (hq : q.Prime) : ∀ (f : ℕ) (x : ℕ), 1 ≤ x →
    x.factorization q ≤ f → ∀ ω : ℕ → Bool,
    (prim.stripC q f x).out ω = some ((x / q ^ x.factorization q : ℕ) : ℤ)
  | 0, x, _, hv, ω => by
    have : x.factorization q = 0 := by omega
    simp [stripC, Comp.out, Comp.pure, this]
  | f + 1, x, hx, hv, ω => by
    simp only [stripC, Comp.out_bind, prim.out_divC, Option.bind_some]
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    by_cases hd : (x : ℤ) % (q : ℤ) = 0
    · rw [ite_eq_left hd]
      have hdvd : q ∣ x := Int.natCast_dvd_natCast.1 (Int.dvd_of_emod_eq_zero hd)
      obtain ⟨y, rfl⟩ := hdvd
      have hy : 1 ≤ y := by
        rcases Nat.eq_zero_or_pos y with h | h
        · subst h; simp at hx
        · exact h
      have hfac : (q * y).factorization q = y.factorization q + 1 := by
        rw [Nat.factorization_mul hq.ne_zero (by omega)]
        simp [hq.factorization_self, add_comm]
      have e : ((q * y : ℕ) : ℤ) / (q : ℤ) = ((y : ℕ) : ℤ) := by
        push_cast; exact Int.mul_ediv_cancel_left _ hq0
      rw [e, out_stripC hq f y hy (by omega), hfac, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel_left _ hq.pos]
    · rw [ite_eq_right hd]
      have hnd : ¬ q ∣ x := fun h => hd (Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.2 h))
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
      simp [Comp.out, Comp.pure]

/-- `a b⁻¹ mod p` (`p` prime, `p ∤ b`) is `childRes p w`. -/
theorem out_resC {p : ℕ} (hp : p.Prime) (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) (ω : ℕ → Bool) :
    (prim.resC a b p).out ω = some (DescCtx.childRes p (a, b)) := by
  have := Fact.mk hp
  simp only [resC, Comp.out_bind, DetPrim.run, DetCost.out_run, Option.bind_some, prim.out_divC]
  simp only [Comp.out, Comp.pure, Option.map_some]
  congr 1
  obtain ⟨hg, hs⟩ := (prim.xgcd b p).spec
  set s := (prim.xgcd b p).val.2.1
  set t := (prim.xgcd b p).val.2.2
  have hcop : Int.gcd b p = 1 := by
    have hc : Nat.Coprime p b.natAbs :=
      (Nat.Prime.coprime_iff_not_dvd hp).2 fun h => hb (Int.natCast_dvd.2 h)
    show Nat.gcd b.natAbs (p : ℤ).natAbs = 1
    rw [Int.natAbs_natCast, Nat.gcd_comm]; exact hc
  rw [hg, hcop] at hs
  have hsb : (s : ZMod p) * (b : ZMod p) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hs
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
      add_zero, Nat.cast_one, Int.cast_one] at this
    exact this
  have hinv : (b : ZMod p)⁻¹ = (s : ZMod p) := by
    rw [ZMod.inv_eq_of_mul_eq_one]; rw [mul_comm]; exact hsb
  unfold DescCtx.childRes
  rw [hinv]
  simp only
  rw [← Int.cast_mul]
  have hv := ZMod.val_intCast (n := p) (a * s)
  omega

end Primitives

namespace DescCtx

variable (X : DescCtx) (prim : Primitives)

/-- `f_ι(a, b)` by homogeneous Horner from the stored coefficients is `f_ι(a)`. -/
theorem out_fC (ι : Side) (w : ℤ × ℤ) (ω : ℕ → Bool) :
    (X.fC prim ι w).out ω = some (X.fs ι w) := by
  unfold fC
  rw [prim.out_hornerC]
  congr 1
  have e : X.fs ι w = ∑ i ∈ Finset.range (X.C.d + 1), X.cf ι i * w.1 ^ i * w.2 ^ (X.C.d - i) := by
    unfold fs PolyCtx.f
    rw [← Fin.sum_univ_eq_sum_range (fun i => X.cf ι i * w.1 ^ i * w.2 ^ (X.C.d - i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [cf, i.2]
  rw [e, Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, one_mul, add_comm]

/-- `⌊½√N⌋`. -/
theorem out_sqrtHalfC (ω : ℕ → Bool) :
    (X.sqrtHalfC prim).out ω = some (X.C.P.sqrtHalf : ℤ) := by
  unfold sqrtHalfC
  simp only [Comp.out_bind, prim.out_fsqrtC, prim.out_divC, Option.bind_some]
  simp [Comp.out, Comp.pure, Params.sqrtHalf]

/-- The bucket search: from `j ≤ j'` with `q ≤ Y_{i+1}` for `j ≤ i < j'` and `Y_{j'+1} < q`,
with fuel `k > j' − j`, the result is `j'`. -/
theorem out_bucketC_aux (q j' : ℕ)
    (hlast : (X.C.P.Y (j' + 1) : ℤ) < q) :
    ∀ (k j : ℕ), j ≤ j' → j' < j + k → (∀ i, j ≤ i → i < j' → (q : ℤ) ≤ X.C.P.Y (i + 1)) →
      ∀ ω : ℕ → Bool, (X.bucketC q k j).out ω = some j'
  | 0, j, h1, h2, _, _ => by omega
  | k + 1, j, h1, h2, hmid, ω => by
    unfold bucketC
    by_cases hj : j = j'
    · subst hj; rw [ite_eq_left hlast]; rfl
    · have hnot : ¬ ((X.C.P.Y (j + 1) : ℤ) < q) := not_lt.2 (hmid j le_rfl (by omega))
      rw [ite_eq_right hnot]
      exact out_bucketC_aux q j' hlast k (j + 1) (by omega)
        (by omega) (fun i hi hi' => hmid i (by omega) hi') ω

end DescCtx

end IntegerFactorization
