import IntegerFactorization.Sec6.PhaseAccC
import IntegerFactorization.Sec6.PhaseValuesC
import IntegerFactorization.Sec6.PhaseStep2C

/-!
# Accepted records of the Comp trial: stored parity vector and the unit facts of `Y` (p. 48)

Definition 6.1, Step 3(c) (PDF p. 46): an accepted trial stores "the parity vector `v_m`" of
relation (6.1). Proof of Theorem 1.1, Step 3 (PDF p. 48): Step 4 forms `Y` from the stored
relations, inverting `c_{ι,d}`, `g₁`, `f̃′_ι(c_{ι,d} m_N)` and `c_{ι,d}(a − b m_N)` modulo `N`.

* `pairs_cop_of_relInv2`: every pair `(a, b)` of an accepted relation's side lists is coprime
  (`TreePost`'s `EntryOKSideOne.cop`, `EntryOK.cop`);
* `allOut_trialC_parity`, `aeOut_trialC_accP`: almost surely every accepted record of `trialC`
  run on the stored primes and factor bases has `AccRecordInv` and stored parity vector
  `= Phase.parity` of its relation (`out_parityC`);
* `good2_units`: from Step 2's good event `Good2`, the units `UnitsOK` and `f̃′_ι(c_{ι,d} m_N)`;
* `yok_of_accInv`: hence `YOK` for any list of accepted records with `AccRecordInv`.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open Phase Polynomial

namespace PhaseC

variable {P : Params} {σ : Setup P}

/-- The pairs of an accepted relation are coprime (the descents' `TreePost`: `EntryOKSideOne.cop`
for
the root pair `(a₀, b₀)`, `EntryOK.cop` for every node). -/
theorem pairs_cop_of_relInv2 {r : PRel} (h : RelTreesPost σ r) :
    ∀ ι, ∀ x ∈ sideList r ι, Int.gcd x.1.1 x.1.2 = 1 := by
  intro ι x hx
  unfold sideList at hx
  obtain ⟨t, ht, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨h0, hnodes, -⟩ := h t ht
  rcases List.mem_append.1 hx with hx | hx
  · have hx1 : x.1 = t.2.a0 := by
      by_cases hι : ι = Side.one
      · simp only [hι, ite_true, List.mem_singleton] at hx
        rw [hx]
      · simp [hι] at hx
    rw [hx1]
    exact h0.cop
  · obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hx
    exact (hnodes nd hnd).cop

variable (prim : Primitives) (σ) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- **The stored parity vector is `Phase.parity`** (Definition 6.1, Step 3(c), PDF p. 46), on every
coin sequence: if the trial runs on the stored primes `≤ B` and factor bases and the characters lie
in `I_ch`, an accepted record whose relation has coprime pairs (`RelTreesPost`) stores
`parity σ (accRel a)` (`out_parityC`). -/
theorem allOut_trialC_parity [StatedStepCosts prim.C] (hfac : FacSpec fac P.N) {s : ℤ}
    (hs : s < P.N)
    (hch₁ : ∀ j, σ.ch₁ j ∈ IchV σ.C σ.c₁) (hch₂ : ∀ j, σ.ch₂ j ∈ IchV σ.C σ.c₂) :
    (trialC prim σ fac s (primesB (P := P)) (factorBase σ .one) (factorBase σ .two)).AllOut
      fun o => ∀ z a, o = .accept z a → RelTreesPost σ (accRel a) → a.2.2 = parity σ (accRel a) :=
          by
  intro c v hv z a hza hR2
  subst hza
  rw [out_trialC prim σ fac _ _ _ hfac s hs] at hv
  rcases hd : (drawZC prim (P := P)).out (evens c) with _ | _ | z'
  · rw [hd] at hv; cases hv
  · rw [hd] at hv; cases hv
  rw [hd, Option.bind_some] at hv
  dsimp only at hv
  split_ifs at hv with g1 g2
  · cases hv
  · cases hv
  obtain ⟨o', ho', hset⟩ := Option.map_eq_some_iff.1 hv
  obtain ⟨z'', rfl⟩ : ∃ z'', o' = .accept z'' a := by
    rcases o' with _ | _ | _ | ⟨z'', a'⟩ <;> simp [setZ] at hset
    exact ⟨z'', by rw [hset.2]⟩
  unfold tailV at ho'
  rcases hpre : preV σ s (z' * z' % P.N) with _ | g | ⟨la, lb⟩
  · rw [hpre] at ho'; cases ho'
  · rw [hpre] at ho'; cases ho'
  rw [hpre] at ho'
  dsimp only at ho'
  obtain ⟨o, -, hpost⟩ := Option.bind_eq_some_iff.1 ho'
  rcases o with _ | d | ts
  · cases hpost
  · unfold postV at hpost
    have h' := Option.some.inj hpost
    split at h' <;> cases h'
  unfold postV at hpost
  obtain ⟨pv, hpv, hacc⟩ := Option.map_eq_some_iff.1 hpost
  cases hacc
  have hcop := pairs_cop_of_relInv2 hR2
  rw [show relOf la lb ts = accRel (z' * z' % P.N, ((la, lb), ts), pv) from rfl,
    out_parityC prim σ _ hch₁ hch₂ hcop] at hpv
  exact (Option.some.inj hpv).symm

/-- **Accepted records, almost surely** (Definition 6.1, Step 3(b)–(c), PDF pp. 45–46; used on
PDF p. 48): `AccRecordInv` (`aeOut_trialC_acc`) and the stored parity vector is `parity`
(`allOut_trialC_parity`). -/
theorem aeOut_trialC_accP [StatedStepCosts prim.C] [NeZero P.N] (hP : σ.X.C.P.Spec)
    (hL : LargeN σ.X.C.P.N)
    (hfac : FacSpec fac P.N) (hfacOk : ∀ m, (fac m).Ok) (hTF : TunedFacts σ.X) {s : ℤ}
    (hs : s < P.N) (hch₁ : ∀ j, σ.ch₁ j ∈ IchV σ.C σ.c₁) (hch₂ : ∀ j, σ.ch₂ j ∈ IchV σ.C σ.c₂) :
    (trialC prim σ fac s (primesB (P := P)) (factorBase σ .one) (factorBase σ .two)).AEOut
      fun o => ∀ z a, o = .accept z a → AccRecordInv σ a ∧ a.2.2 = parity σ (accRel a) :=
  ((aeOut_trialC_acc prim σ fac _ _ _ hP hL hfac hfacOk hTF hs).and
    (Comp.aeOut_of_allOut (allOut_trialC_parity σ prim fac hfac hs hch₁ hch₂))).mono
    fun _ h z a hza => ⟨h.1 z a hza, h.2 z a hza (h.1 z a hza).2.2⟩

/-- **The units of `Y` from Step 1's good event** (PDF p. 47: Step 1 produces `(g₀, g₁, f₁, f₂)`
with `gcd(c_{ι,d} f̃′_ι(c_{ι,d} m_N), N) = 1`; `gcd(g₁, N) = 1` is part of `Hyp`; no prime `≤ B`
divides `N`): `UnitsOK` and `f̃′_ι(c_{ι,d} m_N)` a unit modulo `N`. -/
theorem good2_units [StatedStepCosts prim.C] (hB : ∀ p, p.Prime → p ∣ P.N → P.B < p)
    {D : SetupData P}
    (hD : Good2 prim P fac D) :
    UnitsOK D.1 ∧ ∀ ι, IsUnit
      (((derivative (D.1.C.ftil (D.1.X.vec ι))).eval (cdS D.1 ι * (D.1.C.mN : ℤ)) : ℤ) :
        ZMod P.N) := by
  obtain ⟨-, hCH, -, -, hr, -⟩ := hD
  have hN : D.1.C.N = P.N := by rw [PolyCtx.N, D.1.hP]
  have hc1 : Int.gcd (D.1.C.cd D.1.c₁) D.1.C.N = 1 := gcd_left_of_mul hr.1
  have hc2 : Int.gcd (D.1.C.cd D.1.c₂) D.1.C.N = 1 := gcd_right_of_mul hr.1
  have hcop : Nat.Coprime D.1.C.g₁ D.1.C.N :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_left _ _) hCH.1.2.2.2.2.2.2
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact isUnit_of_gcd_one _ (by rw [← hN]; exact hc1)
  · exact isUnit_of_gcd_one _ (by rw [← hN]; exact hc2)
  · exact isUnit_of_gcd_one _ (by rw [← hN, Int.gcd_natCast_natCast]; exact hcop)
  · intro p hp
    have hpB : p.Prime ∧ p ≤ P.B := by
      simp only [primesB, Finset.mem_sort, Finset.mem_filter, Finset.mem_range] at hp
      exact ⟨hp.2, by omega⟩
    refine isUnit_of_gcd_one _ ?_
    rw [Int.gcd_natCast_natCast]
    exact (Nat.Prime.coprime_iff_not_dvd hpB.1).2 fun h => by have := hB p hpB.1 h; omega
  · intro ι
    refine isUnit_of_gcd_one _ ?_
    rw [← hN]
    cases ι
    · exact gcd_right_of_mul hr.2.1
    · exact gcd_right_of_mul hr.2.2.1

/-- **`YOK` for accepted records** (PDF p. 48: "every factor inverted in `Y` is coprime to `N`"):
the setup's units, `f̃′_ι(c_{ι,d} m_N)`, and every `c_{ι,d}(a − b m_N)` of the relations
(`relInv_units_signs` from `RelInv`). -/
theorem yok_of_accInv [NeZero P.N] (hN : 2 ≤ P.N) (hU : UnitsOK σ)
    (hd : ∀ ι, IsUnit
      (((derivative (σ.C.ftil (σ.X.vec ι))).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N))
    (acc : List (ℕ × Acc)) (hacc : ∀ x ∈ acc, AccRecordInv σ x.2) :
    YOK σ ((accList (P := P) acc).map Prod.snd) := by
  refine ⟨hN, hU, hd, fun r hr ι y hy => ?_⟩
  simp only [accList, List.map_map, List.mem_map, Function.comp_apply] at hr
  obtain ⟨x, hx, rfl⟩ := hr
  exact (relInv_units_signs σ hU (hacc x hx).2.1 ι y hy).1

end PhaseC

end IntegerFactorization
