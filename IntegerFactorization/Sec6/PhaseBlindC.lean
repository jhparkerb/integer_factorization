import IntegerFactorization.Sec6.PhaseAccPC

/-!
# Step 3 over `Comp`: the blind collector for frozen tail coins (PDF pp. 47–48)

Proof of Theorem 1.1, Step 3 (PDF p. 48): "Because `Factor` has zero error, its returned
factorizations depend solely on `w_m`", so, given the coins of the trials other than the draws
`z_m`, the collection of Steps 3–4 is a blind collector in the sense of `Phase.Blind`: trial `m`
sees only `w_m = z_m² mod N`.

For tail coins `b : Fin M → (ℕ → Bool)` (trial `m`'s coins after its `z`-draw, `out_trialC`),
`frozenBlind` is that collector: trial `m` on `w` is the Comp trial's value `tailV` on `w` with
coins `b m`, sanitised by `sanOut` (an accepted record that violates the invariant `AccRecordInv`,
stores a parity vector other than `parity`, or stores a `w` other than `w_m` is read as a
rejection; by `aeOut_trialC_accP` this changes the trial only on a null set of coins). Its coin
space is the one-point law on `Option (Fin M)` (the coins are frozen; trial `m` uses the index
`some m`).

* `tailV_split_proper`, `frozenBlind_splitsProper`: trial splits are proper divisors;
* `frozenBlind_finishSpec`: Step 4 (`finish (paperFinisher P)`) succeeds on any `R_tot` accepted
  relations of the frozen collector, by `finish_spec_of_accInv` (PDF p. 48);
* `frozen_informative_le`: for every `b`, the informative draws are at most twice the draws on which
  the phase returns a proper divisor (`Blind.informative_le_two_success`: direct splits, and
  `step_dixon` on each `rel T Y` fibre, PDF p. 48).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open Phase Finset

namespace PhaseC

variable {P : Params} (σ : Setup P)

/-- A trial value read as a blind-collector trial outcome on `w`: splits are kept, an accepted
record counts only if it satisfies `AccRecordInv`, stores `parity` of its relation and stores `w`;
everything else (rejection, no value) is a rejection. -/
noncomputable def sanOut (w : ZMod P.N) : Option TrOut → TrialOut PRel
  | some (.split g) => .split g
  | some (.accept _ a) =>
    haveI := Classical.dec (AccRecordInv σ a ∧ a.2.2 = parity σ (accRel a) ∧ a.1 = w.val)
    if AccRecordInv σ a ∧ a.2.2 = parity σ (accRel a) ∧ a.1 = w.val then .accept (accRel a)
    else .reject
  | _ => .reject

theorem sanOut_split {w : ZMod P.N} {o : Option TrOut} {g : ℕ} (h : sanOut σ w o = .split g) :
    o = some (.split g) := by
  rcases o with _ | (_ | g' | z | ⟨z, a⟩)
  · cases h
  · cases h
  · cases h; rfl
  · cases h
  · simp only [sanOut] at h
    split_ifs at h

theorem sanOut_accept {w : ZMod P.N} {o : Option TrOut} {r : PRel}
    (h : sanOut σ w o = .accept r) : ∃ z a, o = some (.accept z a) ∧ r = accRel a ∧
      AccRecordInv σ a ∧ a.2.2 = parity σ (accRel a) ∧ a.1 = w.val := by
  rcases o with _ | (_ | g' | z | ⟨z, a⟩)
  · cases h
  · cases h
  · cases h
  · cases h
  · simp only [sanOut] at h
    split_ifs at h with hc
    cases h
    exact ⟨z, a, rfl, rfl, hc⟩

variable (prim : Primitives) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- The prefix `preV` splits only at proper divisors (`gcd(x₁, N)`, `gcd(y₁, N)` in `(1, N)`). -/
theorem preV_split_proper {s : ℤ} {w g : ℕ} (h : preV σ s w = .split g) : Proper P.N g := by
  classical
  unfold preV at h
  dsimp only at h
  split_ifs at h with k1 k2
  · cases h
    exact ⟨k1.1, k1.2, Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)⟩
  · cases h
    exact ⟨k2.1, k2.2, Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)⟩

/-- The Comp trial's value on `w` splits only at proper divisors: `preV`'s gcds, or a descent
`SPLIT(d)` that passed the check `d ∣ N`, `1 < d < N`. -/
theorem tailV_split_proper [StatedStepCosts prim.C] (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) {s : ℤ}
    {w : ℕ}
    {b : ℕ → Bool} {g : ℕ} (h : tailV prim σ fac ps fb₁ fb₂ s w b = some (.split g)) :
    Proper P.N g := by
  unfold tailV at h
  rcases hp : preV σ s w with _ | g' | ⟨la, lb⟩ <;> rw [hp] at h
  · cases h
  · cases h
    exact preV_split_proper σ hp
  · dsimp only at h
    obtain ⟨o, -, ho⟩ := Option.bind_eq_some_iff.1 h
    unfold postV at ho
    rcases o with _ | d | ts
    · cases ho
    · have h' := Option.some.inj ho
      split_ifs at h' with hd
      · cases h'
        exact ⟨hd.2.1, hd.2.2, Int.ofNat_dvd.1 (of_decide_eq_true hd.1)⟩
    · obtain ⟨pv, -, hpv⟩ := Option.map_eq_some_iff.1 ho
      cases hpv

/-- The sanitised Comp trial on `w` with tail coins `b`, on the stored primes and factor bases. -/
noncomputable def sanT [StatedStepCosts prim.C] (s : ℤ) (b : ℕ → Bool)
    (w : ZMod P.N) : TrialOut PRel :=
  sanOut σ w (tailV prim σ fac (primesB (P := P)) (factorBase σ .one) (factorBase σ .two) s w.val b)

open Classical in
/-- **The blind collector of Steps 3–4 for frozen tail coins `b`** (PDF pp. 47–48): trial `m` on
`w` is `sanT` with coins `b m`; Step 4 is `finish (paperFinisher P) σ`; `R = R_tot`. -/
noncomputable abbrev frozenBlind [StatedStepCosts prim.C] (s : ℤ) (M : ℕ)
    (b : Fin M → ℕ → Bool) : Blind P.N where
  Rel := PRel
  Ω₁ := Option (Fin M)
  ρ := fun o => if o = none then 1 else 0
  ρ_nonneg := fun o => by split_ifs <;> norm_num
  ρ_sum := by simp
  trial := fun o w => match o with
    | none => .reject
    | some i => sanT σ prim fac s (b i) w
  finish := finish (paperFinisher P) σ
  R := Rtot σ

theorem frozenBlind_splitsProper [StatedStepCosts prim.C] (s : ℤ) (M : ℕ) (b : Fin M → ℕ → Bool) :
    (frozenBlind σ prim fac s M b).SplitsProper := by
  intro o w g h
  rcases o with _ | i
  · cases h
  · exact tailV_split_proper σ prim fac _ _ _ (sanOut_split σ h)

/-- The setup of Step 2's good event is good for Step 4 (`Setup.GoodF`). -/
theorem good2_goodF [StatedStepCosts prim.C] {D : SetupData P}
    (hD : Good2 prim P fac D) : D.1.GoodF :=
  ⟨hD.2.1, hD.1, hD.2.2.1, hD.2.2.2.1,
    ⟨hD.2.2.2.2.1.1, hD.2.2.2.2.1.2.1, hD.2.2.2.2.1.2.2.1⟩, hD.2.2.2.2.2.2.2.1,
    hD.2.2.2.2.2.1, hD.2.2.2.2.2.2.1⟩

/-- **Step 4 succeeds on the frozen collector's accepted relations** (PDF p. 48;
`finish_spec_of_accInv`): every accepted relation comes from a sanitised record, so the accepted
list satisfies `AccInv`. -/
theorem frozenBlind_finishSpec (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → ∀ (prim : Primitives) [StatedStepCosts prim.C]
      (fac : ℕ → Comp (List (ℕ × ℕ)))
      (D : SetupData P), Good2 prim P fac D → ∀ (s : ℤ) (M : ℕ) (b : Fin M → ℕ → Bool),
        (frozenBlind D.1 prim fac s M b).FinishSpec := by
  obtain ⟨N₀, h⟩ := finish_spec_of_accInv hC
  refine ⟨N₀, fun P hP hN hB prim _ fac D hD s M b L hlen hacc => ?_⟩
  have : NeZero P.N := ⟨by have := hP.four_le_N; omega⟩
  refine h P hP hN hB (paperFinisher P) (paperFinisher_admissible P) D.1 (good2_goodF prim fac hD)
    L hlen fun x hx => ?_
  obtain ⟨hu, o, ho⟩ := hacc x hx
  rcases o with _ | i
  · cases ho
  obtain ⟨z, a, -, hr, ha, -, hw⟩ := sanOut_accept D.1 ho
  have hw' : ((a.1 : ℕ) : ZMod P.N) = x.1 := by rw [hw, ZMod.natCast_zmod_val]
  refine ⟨hu, ?_, ?_⟩
  · rw [hr, ← hw']; exact ha.2.1
  · rw [hr]; exact ha.2.2

open Classical in
/-- **Per frozen tail coins, at least half of the informative draws split `N`** (PDF p. 48):
`Blind.informative_le_two_success` on `frozenBlind` with trial `m` on coins `b m`. -/
theorem frozen_informative_le (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → Odd P.N → 2 ≤ P.N.primeFactors.card →
    ∀ (prim : Primitives) [StatedStepCosts prim.C]
      (fac : ℕ → Comp (List (ℕ × ℕ))) (D : SetupData P),
      Good2 prim P fac D → ∀ (s : ℤ) (M : ℕ) (b : Fin M → ℕ → Bool),
        (univ.filter fun z : Fin M → Fin (P.N - 1) =>
          (frozenBlind D.1 prim fac s M b).Informative (fun m => some m, z)).card ≤
        2 * (univ.filter fun z : Fin M → Fin (P.N - 1) =>
          ∃ d, (frozenBlind D.1 prim fac s M b).outcome (fun m => some m) z = some d ∧
            Proper P.N d).card := by
  obtain ⟨N₀, h⟩ := frozenBlind_finishSpec hC
  refine ⟨N₀, fun P hP hN hB hodd hk prim _ fac D hD s M b => ?_⟩
  have h1 : 1 < P.N := by have := hP.four_le_N; omega
  exact (frozenBlind D.1 prim fac s M b).informative_le_two_success hodd h1 hk
    (frozenBlind_splitsProper D.1 prim fac s M b) (h P hP hN hB prim fac D hD s M b) _

end PhaseC

end IntegerFactorization
