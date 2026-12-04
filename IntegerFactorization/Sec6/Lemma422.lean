module

public import IntegerFactorization.Sec6.LapSamplerU
public import IntegerFactorization.Sec6.LapSamplerTime

@[expose] public section

/-!
# Lemma 4.2(2) (PDF p. 29)

"There is a uniform zero-error Las Vegas Turing machine outputting `c̃ ∈ L̃_N ∩ B̃` with law
`P_alg` obeying `d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)` in expected time and deterministic space
`(ln N)^{O(1)}`. Capping its inner LLL-box rejection loop at `⌈10(L̂₁+1)²⌉` proposals (and each
coordinate uniform draw at `⌈10(L̂₁+1)²⌉` attempts) runs in deterministic `(ln N)^{O(1)}` time and
fails with probability `≤ e^{−5(ln N)²}`."

* `PolyCtx.PalgSamplers`: the conclusion for one context `(N, g₀, g₁, h₀)`. Part (a) is the machine
  `lapSamplerU` (Sec6/LapSamplerU.lean): it halts with probability `1`, outputs only points of
  `L̃_N ∩ B̃`, has law exactly `P_alg`, `d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)` (`Palg_tv`), expected
  time `≤ 2^20 (C+1)³ (lg N)^(C+14)`, and space `≤ 2^20 (C+1)² (lg N)^(C+8)` on every run that
  returns. Part (b) is the capped machine `lapSampler`: it returns on every coin sequence, in time
  `≤ 2^20 (C+1)³ (lg N)^(C+16)` and space `≤ 2^20 (C+1)² (lg N)^(C+8)`, with expected time
  `≤ 2^20 (C+1)³ (lg N)^(C+14)`, every output in `L̃_N ∩ B̃`, timeout probability
  `≤ e^{−5(ln N)²}`, and `Pr_cap[c̃] ≤ P_alg(c̃)`. The capped law given success is in general not
  exactly `P_alg`: the timeout probability depends on the radii `R`, so the capped draw reweights
  the mixture over `R`. The total deficit is the timeout mass (`cap_mass`). The global tails of
  `P_Lap` restricted to `B̃` and to `L̃_N ∩ B̃` (PDF p. 29, `P0_PLap_tails_le`) close the lemma.
* `lemma_4_2_2`: for every large `N` and every `(g₀, g₁, h₀)` satisfying Definition 4.1.

The every-coin-sequence output facts of the capped sampler (`allOut_lapSampler`,
`allOut_lapSampler_InLN`, `allOut_lapSampler_LNBt`) are proved here as well.
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp

/-! ### The capped sampler on every coin sequence: outputs (PDF p. 30) -/

namespace Params

variable (prim : Primitives) (P : Params)

open LatDraw in
/-- **A capped lattice draw accepts only points of `B_R`** (PDF p. 30: "accepting iff
`c̃ ∈ B_R`"): on every coin sequence an output `c̃` has `|c̃ᵢ| ≤ Rᵢ`. -/
theorem allOut_latDraw (m r : ℕ) (R : Fin (P.d + 1) → ℕ) :
    (latDraw prim P m r R).AllOut fun o => ∀ c, o = some c → ∀ i, |c i| ≤ R i := by
  unfold latDraw
  refine Comp.allOut_bind_any fun st => ?_
  rcases st with _ | ⟨b, A, η⟩
  · exact Comp.allOut_pure fun c h => by cases h
  refine Comp.allOut_bind_any fun hK => Comp.allOut_capLoop ?_ _
  unfold latProp
  refine Comp.allOut_bind_any fun o => ?_
  rcases o with _ | u
  · exact Comp.allOut_pure fun c h => by cases h
  intro ω v hv c hc
  subst hc
  rw [Primitives.out_propDetC, Option.some.injEq] at hv
  split_ifs at hv with h
  · cases hv; exact h
  · cases hv

/-- `W_max = max(W_cut, W) = W` for large `N` (`W_cut ≤ W/8`, `Wcut_bounds`). -/
theorem ev_Wm_le : EvParams fun P => P.Wm ≤ P.W :=
  Params.evLargeN.mono fun P hP hL => by
    have := (Params.Wcut_bounds hP hL).2
    show max P.Wcut P.W ≤ P.W
    omega

end Params

namespace PolyCtx

variable (prim : Primitives)

/-- **Lemma 4.2(2)'s sampler on every coin sequence** (PDF p. 30: radii `Rᵢ ≤ W_max`, and the
proposal accepts only `c̃ ∈ B_R`): an output `c̃` has `|c̃ᵢ| ≤ W_max`. -/
theorem allOut_lapSampler [StatedStepCosts prim.C] (C : PolyCtx) :
    (C.lapSampler prim).AllOut fun o => ∀ c, o = some c → ∀ i, |c i| ≤ (C.P.Wm : ℤ) := by
  unfold lapSampler
  intro ω v hv c hc i
  subst hc
  rw [Comp.out_bind] at hv
  obtain ⟨R, hR, hv⟩ := Option.bind_eq_some_iff.1 hv
  have hRi := C.P.radiusSampler_inv prim _ R hR i
  have h := Comp.allOut_bind_any (f := fun m => C.rNC prim >>=ᶜ fun r =>
      Params.latDraw prim C.P m r R) (c := C.mNC prim) (fun m =>
    Comp.allOut_bind_any (c := C.rNC prim) fun r => Params.allOut_latDraw prim C.P m r R)
    _ _ hv c rfl i
  exact h.trans (by exact_mod_cast hRi)

/-- **Lemma 4.2(2)'s sampler outputs only points of `L̃_N`**, on every coin sequence (PDF p. 30:
"compute … `c̃ := c̃₀ + B_lat k ∈ L̃_N`"): under Definition 4.1's hypotheses `m_N` and `r_N` are
computed (`out_mNC`, `out_rNC`), the reduced basis lies in `Λ_{d+1}` (`lat_setup`), and every
proposal lies in the coset of `c̃₀ = (r_N, 0, …, 0)` (`cv_inCoset`). -/
theorem allOut_lapSampler_InLN [StatedStepCosts prim.C] {C : PolyCtx} (hP : C.P.Spec)
    (hL : LargeN C.P.N) (hH : C.Hyp) :
    (C.lapSampler prim).AllOut fun o => ∀ c, o = some c → C.InLN c := by
  obtain ⟨hN, hc1, hc3⟩ := PolyCtx.ctx_facts hP hL hH
  obtain ⟨b, hs, hg⟩ := Params.lat_setup prim C hP hL hH.1
  unfold lapSampler
  refine Comp.allOut_bind_any fun R => ?_
  refine Comp.allOut_det_bind (C.out_mNC prim hN hc1) ?_
  refine Comp.allOut_det_bind (C.out_rNC prim hN hc3) ?_
  unfold Params.latDraw
  refine Comp.allOut_det_bind (Params.out_latSetup prim C.P _) ?_
  rw [hs]
  refine Comp.allOut_bind_any fun hK => Comp.allOut_capLoop ?_ _
  unfold Params.latProp
  refine Comp.allOut_bind_any fun o => ?_
  rcases o with _ | u
  · exact Comp.allOut_pure fun c h => by cases h
  intro ω v hv c hc
  subst hc
  rw [Primitives.out_propDetC, Option.some.injEq] at hv
  split_ifs at hv
  · cases hv
    exact (C.InLN_iff_dvd _).2
      (LatDraw.cv_inCoset C.N _ _ b _ _ hg.mem (Params.c0_coset C) _)
  · cases hv

/-- **Lemma 4.2(2)'s sampler outputs only points of `L̃_N ∩ B̃`**, on every coin sequence, for
`W_max ≤ W` (`allOut_lapSampler`, `allOut_lapSampler_InLN`). -/
theorem allOut_lapSampler_LNBt [StatedStepCosts prim.C] {C : PolyCtx} (hP : C.P.Spec)
    (hL : LargeN C.P.N) (hH : C.Hyp) (hW : C.P.Wm ≤ C.P.W) :
    (C.lapSampler prim).AllOut fun o => ∀ c, o = some c → c ∈ C.LNBt := by
  intro ω v hv c hc
  have hb := allOut_lapSampler prim C ω v hv c hc
  have hW' : (C.P.Wm : ℤ) ≤ C.P.W := by exact_mod_cast hW
  classical
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2
    (abs_le.1 ((hb i).trans hW')), allOut_lapSampler_InLN prim hP hL hH ω v hv c hc⟩

/-- **The conclusion of Lemma 4.2(2)** for one context (PDF p. 29). -/
structure PalgSamplers (prim : Primitives) [StatedStepCosts prim.C] (C : PolyCtx) : Prop where
  /-- (a) The Las Vegas machine is a measurable computation. -/
  lv_meas : (C.lapSamplerU prim).Meas
  /-- (a) "zero-error Las Vegas": it halts with probability `1`. -/
  lv_halts : (C.lapSamplerU prim).outProb (fun _ => True) = 1
  /-- (a) "outputting `c̃ ∈ L̃_N ∩ B̃`", on every run that returns. -/
  lv_out : (C.lapSamplerU prim).AllOut (· ∈ C.LNBt)
  /-- (a) "with law `P_alg`". -/
  lv_law : ∀ c, (C.lapSamplerU prim).outProb (· = c) = ENNReal.ofReal (C.Palg c)
  /-- `P_alg` is a probability law on `L̃_N ∩ B̃`. -/
  palg_nonneg : ∀ c, 0 ≤ C.Palg c
  palg_sum : ∑ c ∈ C.LNBt, C.Palg c = 1
  /-- (a) "`d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)`", event by event on `L̃_N ∩ B̃`. -/
  tv : ∀ S ⊆ C.LNBt, |∑ c ∈ S, C.Palg c - C.P0 C.LNBt S| ≤ L23 C.N (-1 / 2)
  /-- (a) "in expected time `(ln N)^{O(1)}`". -/
  lv_time : (C.lapSamplerU prim).expTime ≤
    ((2 ^ 20 * (prim.C + 1) ^ 3 * lg C.N ^ (prim.C + 14) : ℕ) : ℝ≥0∞)
  /-- (a) "deterministic space `(ln N)^{O(1)}`", on every run that returns. -/
  lv_space : (C.lapSamplerU prim).RSpace
    ((2 ^ 20 * (prim.C + 1) ^ 2 * lg C.N ^ (prim.C + 8) : ℕ) : ℕ∞)
  /-- (b) The capped machine is a measurable computation. -/
  cap_meas : (C.lapSampler prim).Meas
  /-- (b) It returns (an output or a timeout) on every coin sequence. -/
  cap_returns : (C.lapSampler prim).Returns
  /-- (b) "runs in deterministic `(ln N)^{O(1)}` time". -/
  cap_time : ∀ ω, (C.lapSampler prim).time ω ≤
    ((2 ^ 20 * (prim.C + 1) ^ 3 * lg C.N ^ (prim.C + 16) : ℕ) : ℕ∞)
  /-- (b) Its expected time (the count of PDF p. 30). -/
  cap_expTime : (C.lapSampler prim).expTime ≤
    ((2 ^ 20 * (prim.C + 1) ^ 3 * lg C.N ^ (prim.C + 14) : ℕ) : ℝ≥0∞)
  /-- (b) Its space on every coin sequence. -/
  cap_space : ∀ ω, (C.lapSampler prim).space ω ≤
    ((2 ^ 20 * (prim.C + 1) ^ 2 * lg C.N ^ (prim.C + 8) : ℕ) : ℕ∞)
  /-- (b) "fails with probability `≤ e^{−5(ln N)²}`". -/
  cap_fail : (C.lapSampler prim).outProb (· = none) ≤ ENNReal.ofReal (exp (-5 * log C.N ^ 2))
  /-- (b) A successful capped draw is a `P_alg` draw up to the timeout mass. -/
  cap_le : ∀ c, (C.lapSampler prim).outProb (· = some c) ≤ ENNReal.ofReal (C.Palg c)
  cap_mass : (C.lapSampler prim).outProb (· = none) +
    ∑ c ∈ C.LNBt, (C.lapSampler prim).outProb (· = some c) = 1
  /-- (b) Every output lies in `L̃_N ∩ B̃`, on every coin sequence. -/
  cap_out : (C.lapSampler prim).AllOut fun o => ∀ c, o = some c → c ∈ C.LNBt
  /-- The global tails of `P_Lap` (PDF p. 29). -/
  tails : C.P0 C.Bt (C.Bt \ C.Bcore) ≤ L13 C.N (-5 / 2) ∧
    C.P0 C.LNBt (C.Bt \ C.Bcore) ≤ L13 C.N (-5 / 2) ∧
    C.P0 C.LNBt (C.Bt.filter fun c => 8 * C.linf c > 5 * C.P.W) ≤ L13 C.N (-5)

end PolyCtx

/-- **Lemma 4.2(2)** (PDF p. 29), for every sufficiently large `N` and every `(g₀, g₁, h₀)`
satisfying Definition 4.1. -/
theorem lemma_4_2_2 : EvParams fun P => ∀ (prim : Primitives) [StatedStepCosts prim.C]
    (C : PolyCtx), C.P = P → C.Hyp → C.PalgSamplers prim :=
  ((((Params.radius_params.and Params.evLargeN).and Params.lawNum).and Params.ev_Wm_le).and
    P0_PLap_tails_le).mono fun P hP ⟨⟨⟨⟨hR, hL⟩, hN⟩, hW⟩, ht⟩ prim _ C hCP hH => by
      subst hCP
      exact
        { lv_meas := C.meas_lapSamplerU prim
          lv_halts := PolyCtx.halt_lapSamplerU prim hP hL hH hR
          lv_out := PolyCtx.allOut_lapSamplerU prim hP hL hH hW
          lv_law := PolyCtx.outProb_lapSamplerU prim hP hL hH hR
          palg_nonneg := C.Palg_nonneg hR
          palg_sum := PolyCtx.sum_Palg hP hL hH hR
          tv := PolyCtx.Palg_tv hP hL hH hR hN
          lv_time := PolyCtx.expTime_lapSamplerU_le prim hP hL hH hR
          lv_space := C.rspace_lapSamplerU_of prim (PolyCtx.lapFacts hP hL hH hR)
          cap_meas := C.meas_lapSampler prim
          cap_returns := C.returns_lapSampler prim
          cap_time := PolyCtx.time_lapSampler_le C prim hP hL hH hR
          cap_expTime := C.expTime_lapSampler_le prim hP hL hH hR
          cap_space := C.space_lapSampler_le prim hP hL hH hR
          cap_fail := PolyCtx.lapSampler_none_le prim hP hL hH hR
          cap_le := PolyCtx.lapSampler_some_le prim hP hL hH hR
          cap_mass := PolyCtx.lapSampler_mass prim hP hL hH hR
          cap_out := PolyCtx.allOut_lapSampler_LNBt prim hP hL hH hW
          tails := ht C rfl hH }

end IntegerFactorization
