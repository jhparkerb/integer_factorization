module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Tactic.Basify
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic

@[expose] public section

/-!
# Gauss's lemma, mod-`p` form

`irreducible_rat_of_irreducible_mod`: an integer polynomial whose reduction mod a prime `p`
(not dividing the leading coefficient) is irreducible is irreducible over `ℚ`.
-/

namespace IntegerFactorization

open Polynomial

/-- Irreducibility over `ℚ` from irreducibility mod a prime not dividing the leading
coefficient (Gauss's lemma). -/
theorem irreducible_rat_of_irreducible_mod (f : ℤ[X]) (p : ℕ) [hp : Fact p.Prime]
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff)
    (hirr : Irreducible (f.map (Int.castRingHom (ZMod p)))) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hlc
  set c := f.content
  set g := f.primPart
  have hfg : f = C c * g := f.eq_C_content_mul_primPart
  have hc0 : c ≠ 0 := by rwa [Ne, content_eq_zero_iff]
  have hg : g.IsPrimitive := f.isPrimitive_primPart
  have hlcg : f.leadingCoeff = c * g.leadingCoeff := by
    rw [hfg, leadingCoeff_mul, leadingCoeff_C]
  have hpc : ¬ (p : ℤ) ∣ c := fun h => hlc (by rw [hlcg]; exact Dvd.dvd.mul_right h _)
  have hpg : ¬ (p : ℤ) ∣ g.leadingCoeff := fun h => hlc (by rw [hlcg]; exact Dvd.dvd.mul_left h _)
  have hcp : (c : ZMod p) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  -- `ḡ` is irreducible
  have hgbar : Irreducible (g.map (Int.castRingHom (ZMod p))) := by
    have : f.map (Int.castRingHom (ZMod p)) =
        C (c : ZMod p) * g.map (Int.castRingHom (ZMod p)) := by
      rw [hfg, Polynomial.map_mul, map_C]; rfl
    rw [this] at hirr
    exact (irreducible_isUnit_mul (isUnit_C.2 (Ne.isUnit hcp))).1 hirr
  -- `g` is irreducible over `ℤ`
  have hgirr : Irreducible g := by
    refine ⟨fun hu => hgbar.not_isUnit (hu.map (mapRingHom (Int.castRingHom (ZMod p)))),
        fun a b hab => ?_⟩
    have hmap : g.map (Int.castRingHom (ZMod p)) =
        a.map (Int.castRingHom (ZMod p)) * b.map (Int.castRingHom (ZMod p)) := by
      rw [hab, Polynomial.map_mul]
    have hlcab : g.leadingCoeff = a.leadingCoeff * b.leadingCoeff := by
      rw [hab, leadingCoeff_mul]
    have key : ∀ u v : ℤ[X], g = u * v → IsUnit (u.map (Int.castRingHom (ZMod p))) → IsUnit u := by
      intro u v huv hu
      have hlcuv : g.leadingCoeff = u.leadingCoeff * v.leadingCoeff := by
        rw [huv, leadingCoeff_mul]
      have hpu : ¬ (p : ℤ) ∣ u.leadingCoeff :=
        fun h => hpg (by rw [hlcuv]; exact Dvd.dvd.mul_right h _)
      have hne : (Int.castRingHom (ZMod p)) u.leadingCoeff ≠ 0 := by
        simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hpu
      have hdeg : u.natDegree = 0 := by
        rw [← natDegree_map_of_leadingCoeff_ne_zero _ hne]
        exact natDegree_eq_zero_of_isUnit hu
      rw [eq_C_of_natDegree_eq_zero hdeg] at huv ⊢
      have hdvd : C (u.coeff 0) ∣ g := ⟨v, huv⟩
      exact isUnit_C.2 (hg _ hdvd)
    rcases hgbar.isUnit_or_isUnit hmap with h | h
    · exact Or.inl (key a b hab h)
    · exact Or.inr (key b a (by rw [hab, mul_comm]) h)
  have hgQ : Irreducible (g.map (Int.castRingHom ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hg).1 hgirr
  have : f.map (Int.castRingHom ℚ) = C (c : ℚ) * g.map (Int.castRingHom ℚ) := by
    rw [hfg, Polynomial.map_mul, map_C]; rfl
  rw [this]
  exact (irreducible_isUnit_mul (isUnit_C.2 (Ne.isUnit (by exact_mod_cast hc0)))).2 hgQ

end IntegerFactorization
