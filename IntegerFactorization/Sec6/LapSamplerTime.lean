module

public import IntegerFactorization.Sec6.LapSamplerCost

@[expose] public section

/-!
# Lemma 4.2(2): the capped sampler runs in deterministic time (PDF p. 29)

Lemma 4.2(2) (PDF p. 29): "Capping its inner LLL-box rejection loop at `⌈10(L̂₁+1)²⌉` proposals
(and each coordinate uniform draw at `⌈10(L̂₁+1)²⌉` attempts) runs in deterministic
`(ln N)^{O(1)}` time".

The steps are those of `Sec6/LapSamplerCost.lean` (the composition of PDF p. 30), now bounded on
every coin sequence: the deterministic steps by their `DetB` bounds, one capped coordinate draw by
the time clause of §2.1's capped uniform draw (`Primitives.uniformCapped`: `≤ T · C lg K`, at
most `T` attempts), the coordinate draws by `Comp.time_iterate_le`, and the capped loop by
`Comp.time_capLoop_le` (at most `T` proposals).

* `PolyCtx.time_lapSampler_le`: time `≤ 2^20 (C+1)³ (lg N)^(C+16)` on every coin sequence, for
  every context of the law theorems (`P.Spec`, `LargeN N`, `C.Hyp`, `RadiusParams P`).
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp LapCost

/-- **One capped uniform draw takes time `≤ T · C lg K`** on every coin sequence (§2.1, PDF p. 8:
at most `T` attempts; the time clause of `Primitives.uniformCapped`). -/
theorem time_drawU_le (K T : ℕ) (ω : ℕ → Bool) :
    (prim.drawU K T).time ω ≤ ((T * (prim.C * lg K) : ℕ) : ℕ∞) := by
  unfold drawU
  split_ifs with h
  · exact (prim.uniformCapped K T h.1 h.2).2.2.2.2.2 ω
  · simp [Comp.time, Comp.pure]

theorem time_vecPass_le (T : ℕ) {n : ℕ} (K : Fin n → ℕ) {Lk : ℕ} (hK : ∀ i, lg (K i) ≤ Lk)
    (i : Fin n) (s : Option (Fin n → ℕ)) (ω : ℕ → Bool) :
    (prim.vecPass T K i s).time ω ≤ ((T * (prim.C * Lk) : ℕ) : ℕ∞) := by
  rcases s with _ | v
  · simp [vecPass, Comp.time, Comp.pure]
  · have := Comp.time_bind_le (t₂ := 0)
      (f := fun o => Comp.pure (o.map fun a => Function.update v i a))
      (fun ω => prim.time_drawU_le (K i) T ω) (fun _ _ _ ω' => by simp [Comp.time, Comp.pure]) ω
    simp only [vecPass, add_zero] at this ⊢
    exact this.trans (by exact_mod_cast Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hK i)))

/-- **The `n` capped coordinate draws take time `≤ n T C Lk`** on every coin sequence, for
`lg Kᵢ ≤ Lk`. -/
theorem time_drawVec_le (T n : ℕ) (K : Fin n → ℕ) {Lk : ℕ} (hK : ∀ i, lg (K i) ≤ Lk)
    (ω : ℕ → Bool) : (prim.drawVec T n K).time ω ≤ ((n * (T * (prim.C * Lk)) : ℕ) : ℕ∞) := by
  have := Comp.time_iterate_le (prim.vecPass T K) (fun _ => True)
    (fun _ => ((T * (prim.C * Lk) : ℕ) : ℕ∞)) (fun _ _ _ _ _ _ => trivial)
    (fun i s _ ω => prim.time_vecPass_le T K hK i s ω) (List.finRange n) (some fun _ => 0)
    trivial ω
  unfold drawVec
  refine this.trans ?_
  simp

end Primitives

namespace Params

variable (prim : Primitives) (P : Params)

open _root_.IntegerFactorization.Comp Primitives LatDraw LapCost

/-- **One proposal takes time `≤ (d+1) T C (L+4) + T_det`** on every coin sequence: the `d + 1`
capped coordinate draws, then the deterministic part (`detB_propDetC`). -/
theorem time_latProp_le (b A : Fin (P.d + 1) → Fin (P.d + 1) → ℤ) (r : ℕ) (R : Fin (P.d + 1) → ℕ)
    (η : ℤ) {L E : ℕ} (hN1 : 1 ≤ P.N) (hNL : P.N < 2 ^ L) (hR : ∀ i, R i ≤ P.N + 1)
    (hη0 : 0 ≤ η) (hηN : η ≤ P.N) (hr : r < P.N)
    (hb : ∀ j i, (b j i).natAbs < 2 ^ (prim.C * (P.d + 1) ^ 3 * L))
    (hA : ∀ j i, (A j i).natAbs < 2 ^ P.Ba prim.C L) (hE : P.EpropOK prim.C L E) (ω : ℕ → Bool) :
    (latProp prim P (latBoundsV P R η) b A r R).time ω ≤
      (((P.d + 1) * (P.Tel * (prim.C * (L + 4))) + Tdet prim.C (P.d + 1) E : ℕ) : ℕ∞) := by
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
  unfold latProp
  refine (Comp.time_bind_le (t₂ := ((Tdet prim.C (P.d + 1) E : ℕ) : ℕ∞))
    (fun ω => prim.time_drawVec_le P.Tel (P.d + 1) K hK ω) (fun ω o ho ω' => ?_) ω).trans
    (by push_cast; exact le_rfl)
  rcases o with _ | u
  · simp [Comp.time, Comp.pure]
  · have hu := prim.drawVec_inv _ _ K hK ω _ ho
    obtain ⟨o', hd, -⟩ := prim.detB_propDetC P.N b A (c0v P r) _ R u hN1 hNe hb hA hc0 hh
      (fun s => lt_of_lt_of_le (nat_lt_of_bits (hu u rfl s)) (hpow (by omega))) hE hRL
    exact hd.time ω'

/-- The deterministic time of the capped lattice draw. -/
noncomputable abbrev TlatDet (C L E : ℕ) : ℕ :=
  P.Tset C L E + ((P.d + 1) * (3 * (C * E ^ 2)) +
    P.Tel * ((P.d + 1) * (P.Tel * (C * (L + 4))) + Tdet C (P.d + 1) E))

/-- **The capped lattice draw takes time `≤ TlatDet`** on every coin sequence: the set-up, the
bounds of `B_R⁺`, and at most `⌈10(L̂₁+1)²⌉` proposals (`Comp.time_capLoop_le`). -/
theorem time_latDraw_le (m r : ℕ) (R : Fin (P.d + 1) → ℕ) {L E : ℕ}
    (hN1 : 1 ≤ P.N)
    (hNL : P.N < 2 ^ L) (hL1 : 1 ≤ L) (hd : P.d + 1 ≤ L) (hdN : P.d ≤ P.N) (hG : P.G < 2 ^ L)
    (hE10 : 10 * L + 6 ≤ E) (hR : ∀ i, R i ≤ P.N + 1) (hr : r < P.N)
    (hη0 : 0 ≤ etaV P.d P.G) (hηN : etaV P.d P.G ≤ P.N) (hE : P.EpropOK prim.C L E)
    (hEa : P.EadjOK prim.C L E) (ω : ℕ → Bool) :
    (latDraw prim P m r R).time ω ≤ (P.TlatDet prim.C L E : ℕ) := by
  have hlg : lg P.N ≤ L := lg_le_of_lt hNL hL1
  have hηL : (etaV P.d P.G).natAbs < 2 ^ L := by omega
  have hS := P.detB_latSetup prim m hN1 hNL hL1 hd hdN hG hE10 hEa hηL
  unfold latDraw
  refine (Comp.time_bind_le (t₂ := (((P.d + 1) * (3 * (prim.C * E ^ 2)) +
      P.Tel * ((P.d + 1) * (P.Tel * (prim.C * (L + 4))) + Tdet prim.C (P.d + 1) E) : ℕ) : ℕ∞))
    hS.time (fun ω st hst ω' => ?_) ω).trans (by simp only [TlatDet]; push_cast; exact le_rfl)
  rw [hS.out, Option.some.injEq] at hst
  subst hst
  rcases hsv : latSetupV prim P m with _ | ⟨b, A, η⟩
  · simp [Comp.time, Comp.pure]
  · obtain ⟨-, -, rfl⟩ := P.latSetupV_some prim hsv
    have hb := P.latSetupV_b_lt prim hlg hsv
    have hA := P.latSetupV_A_lt prim hNL hlg hsv
    have hBd := P.detB_latBounds prim R (etaV P.d P.G) hNL hR hη0 hηN (E := E) (by omega)
    simp only
    refine (Comp.time_bind_le (t₂ := ((P.Tel * ((P.d + 1) * (P.Tel * (prim.C * (L + 4))) +
        Tdet prim.C (P.d + 1) E) : ℕ) : ℕ∞)) hBd.time (fun ω hK hhK ω'' => ?_) ω').trans
      (by push_cast; exact le_rfl)
    rw [hBd.out, Option.some.injEq] at hhK
    subst hhK
    have := Comp.time_capLoop_le P.Tel
      (P.time_latProp_le prim b A r R _ hN1 hNL hR hη0 hηN hr hb hA hE) ω''
    exact this.trans (by push_cast; exact le_rfl)

end Params

namespace LapCost

/-- The deterministic-time total: radii, `m_N`, `r_N`, the capped lattice draw, with `T` attempts
per coordinate draw. -/
theorem time_arith_det (C L A d p T E : ℕ) (hE : E = 16 * (C + 1) * L ^ 5) (hd : d ≤ L)
    (hp : p ≤ 9 * L) (hT : T ≤ 11 * L ^ 2) (hL : 1 ≤ L) (hA : 1 ≤ A) :
    ((6 * p + 5) * (C * E ^ 2) + (d + 1) * (4 * p + C * E ^ 2)) +
      (3 * (C * E ^ 2) + (7 * (C * E ^ 2) +
      d * (4 * (C * E ^ 2)) + d * (C * E ^ 2) + (((d + 1) * (C * L ^ 3 + C * E ^ 2) +
      C * (d + 1) ^ 6 * L ^ 3 + (Primitives.Taadj C (d + 1) E + (5 * (C * E ^ 2) +
      (d + 2) * (C * E ^ 2) +
      (5 * L + 2) * (3 * (C * E ^ 2))))) + ((d + 1) * (3 * (C * E ^ 2)) +
      T * ((d + 1) * (T * (C * (L + 4))) + ((d + 1) * (C * E ^ 2) + (d + 1) * (C * E ^ 2) +
        (d + 1) * ((d + 1) * (2 * (C * E ^ 2))) + (d + 1) * (4 * (C * E ^ 2)) +
        (d + 1) * ((d + 1) * (2 * (C * E ^ 2)) + C * E ^ 2)))))))
      ≤ 2 ^ 20 * (C + 1) ^ 3 * (L ^ 16 * A) := by
  subst hE
  simp only [Primitives.Taadj]
  have hd1 : d + 1 ≤ L + 1 := by omega
  have hd2 : d + 2 ≤ L + 2 := by omega
  calc _ ≤ ((6 * (9 * L) + 5) * (C * (16 * (C + 1) * L ^ 5) ^ 2) +
      (L + 1) * (4 * (9 * L) + C * (16 * (C + 1) * L ^ 5) ^ 2)) +
      (3 * (C * (16 * (C + 1) * L ^ 5) ^ 2) +
      (7 * (C * (16 * (C + 1) * L ^ 5) ^ 2) + L * (4 * (C * (16 * (C + 1) * L ^ 5) ^ 2)) +
      L * (C * (16 * (C + 1) * L ^ 5) ^ 2) + (((L + 1) * (C * L ^ 3 +
      C * (16 * (C + 1) * L ^ 5) ^ 2) + C * (L + 1) ^ 6 * L ^ 3 +
      ((L + 1) * (2 * ((L + 1) * ((L + 1) * (4 * (C * (16 * (C + 1) * L ^ 5) ^ 2))))) +
        (L + 1) * ((L + 1) * (2 * (C * (16 * (C + 1) * L ^ 5) ^ 2))) +
      (5 * (C * (16 * (C + 1) * L ^ 5) ^ 2) + (L + 2) * (C * (16 * (C + 1) * L ^ 5) ^ 2) +
      (5 * L + 2) * (3 * (C * (16 * (C + 1) * L ^ 5) ^ 2))))) +
      ((L + 1) * (3 * (C * (16 * (C + 1) * L ^ 5) ^ 2)) +
      (11 * L ^ 2) * ((L + 1) * ((11 * L ^ 2) * (C * (L + 4))) +
        ((L + 1) * (C * (16 * (C + 1) * L ^ 5) ^ 2) +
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

end LapCost

namespace PolyCtx

variable (C : PolyCtx) (prim : Primitives)

open _root_.IntegerFactorization.Comp Primitives LatDraw LapCost

/-- **Lemma 4.2(2), the capped sampler's deterministic time** (PDF p. 29: "Capping its inner
LLL-box rejection loop at `⌈10(L̂₁+1)²⌉` proposals (and each coordinate uniform draw at
`⌈10(L̂₁+1)²⌉` attempts) runs in deterministic `(ln N)^{O(1)}` time"), by the composition of
PDF p. 30 with every step bounded on every coin sequence: time `≤ 2^20 (C+1)³ (lg N)^(C+16)`,
given the parameter facts `LapFacts`. -/
theorem time_lapSampler_le_of [StatedStepCosts prim.C] (hf : C.LapFacts) (ω : ℕ → Bool) :
    (C.lapSampler prim).time ω ≤
      ((2 ^ 20 * (prim.C + 1) ^ 3 * lg C.N ^ (prim.C + 16) : ℕ) : ℕ∞) := by
  have hNL : C.N < 2 ^ lg C.N := lt_two_pow_lg _
  have hL1 : 1 ≤ lg C.N := one_le_lg _
  obtain ⟨c1, c2, c3, c4, c5⟩ := lap_conds prim hf
  have hGL : C.P.G < 2 ^ lg C.N := lt_of_le_of_lt hf.GN hNL
  obtain ⟨m₀, hm, -⟩ := C.detB_mNC prim hf.N1 hNL hL1 hf.g0 hf.g1 c1
  obtain ⟨r₀, hr, hrN⟩ := C.detB_rNC prim hf.N1 hNL hf.g0 hf.g1 hf.hb hf.M hf.W c2
  have hz := C.P.detB_zetaComp prim (L := lg C.N) (E := Ebig prim.C (lg C.N))
    (lt_of_le_of_lt hf.Λ hNL) (lt_of_le_of_lt hf.W hNL) (zeta_cond prim.C hf.p hf.L10)
  unfold lapSampler
  refine (Comp.time_bind_le (C.P.time_radiusSampler_le prim hz.time hf.zNonneg hf.z hf.Wp hf.Wc
      (search_cond prim.C hf.p hf.L10))
    (t₂ := (((3 * (prim.C * Ebig prim.C (lg C.N) ^ 2) +
      ((7 * (prim.C * Ebig prim.C (lg C.N) ^ 2) +
        C.d * (4 * (prim.C * Ebig prim.C (lg C.N) ^ 2)) +
        C.d * (prim.C * Ebig prim.C (lg C.N) ^ 2)) +
      C.P.TlatDet prim.C (lg C.N) (Ebig prim.C (lg C.N)))) : ℕ) : ℕ∞))
    (fun ω R hRo ω' => ?_) ω).trans ?_
  · have hR' : ∀ i, R i ≤ C.N + 1 := fun i => (C.P.radiusSampler_inv prim ω R hRo i).trans hf.Wm
    refine (Comp.time_bind_le hm.time (fun ω m hmo ω₁ => ?_) ω').trans
      (by push_cast; exact le_rfl)
    rw [hm.out, Option.some.injEq] at hmo
    subst hmo
    refine (Comp.time_bind_le hr.time (fun ω r hro ω₂ => ?_) ω₁).trans le_rfl
    rw [hr.out, Option.some.injEq] at hro
    subst hro
    exact Params.time_latDraw_le prim C.P _ _ R hf.N1 hNL hL1 hf.dL hf.dN hGL c3 hR' hrN hf.η0
      hf.ηN c4 c5 ω₂
  · have key := time_arith_det prim.C (lg C.N) (lg C.N ^ prim.C) C.d C.P.prec C.P.Tel
      (Ebig prim.C (lg C.N)) rfl (by have := hf.dL; omega) hf.p hf.T hL1
      (Nat.one_le_pow _ _ hL1)
    have hpow : lg C.N ^ (prim.C + 16) = lg C.N ^ 16 * lg C.N ^ prim.C := by ring
    rw [hpow, ← Nat.cast_add]
    exact_mod_cast key

/-- `time_lapSampler_le_of` for a context satisfying Definition 4.1's hypotheses. -/
theorem time_lapSampler_le [StatedStepCosts prim.C] (hP : C.P.Spec) (hL : LargeN C.P.N)
    (hH : C.Hyp) (hR : Params.RadiusParams C.P) (ω : ℕ → Bool) :
    (C.lapSampler prim).time ω ≤
      ((2 ^ 20 * (prim.C + 1) ^ 3 * lg C.N ^ (prim.C + 16) : ℕ) : ℕ∞) :=
  time_lapSampler_le_of C prim (lapFacts hP hL hH hR) ω

end PolyCtx

end IntegerFactorization
