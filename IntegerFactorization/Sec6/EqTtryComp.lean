module

public import IntegerFactorization.Sec6.ParamBComp
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# `E_q` and `T_try(q, κ)` from the §2.1 primitives (Lemma 2.8, PDF pp. 12–13)

The step `eqTtryC` of the capped descent tree (`Sec6/DescentTreeComp.lean`) was charged through
a field of `StatedStepCosts`. This file computes the two quantities from the stored parameter
record `P` and the §2.1 primitives:

* `E_q = 8⌈√q/8 · exp(2Λ̂_{1/3})⌉` (`P.Efun`): `√q` by the binary search on squares
  (`rootFloorC 2`), the scaled exponential by `expScaleCeilC`;
* `T_try(q, κ) = ⌈8/7 · 8(L̂₁+1)³⌈E_q²/(31q)⌉ · exp(−κΛ̂_{1/3})⌉` (`P.TtryQ`): the
  integer quotient and its ceiling by one `divmod` and a conditional `add`, `(L̂₁+1)³` by
  `powC`, the exponent reduced to lowest terms by `reduce2C`, and the scaled exponential by
  `expScaleCeilC`.

The value lemmas identify the results with `P.Efun` and `P.TtryQ`. The cost bounds against the
descent unit `V` and the rewiring of `DescCtx.eqTtryC` remain to be done.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

theorem IsDyadic.den_eq_two_pow {k : ℕ} {q : ℚ} (h : IsDyadic k q) :
    ∃ e : ℕ, q.den = 2 ^ e := by
  have hqa : ((q * 2 ^ k).num : ℚ) = q * 2 ^ k := Rat.intCast_num_of_den_eq_one h
  have hb0 : ((2 : ℤ) ^ k) ≠ 0 := by positivity
  have hq : q = Rat.divInt (q * 2 ^ k).num ((2 : ℤ) ^ k) := by
    rw [Rat.divInt_eq_div]; push_cast; rw [hqa]; field_simp
  have hdInt : ((q.den : ℤ) ∣ ((2 : ℤ) ^ k)) := by
    have h := Rat.den_dvd (q * 2 ^ k).num ((2 : ℤ) ^ k)
    rwa [← hq] at h
  have hdNat : q.den ∣ 2 ^ k := by exact_mod_cast hdInt
  obtain ⟨e, he⟩ | ⟨p, hp, hpdvd, hodd⟩ := Nat.eq_two_pow_or_exists_odd_prime_and_dvd q.den
  · exact ⟨e, he⟩
  · have hp2 : p ∣ 2 ^ k := hpdvd.trans hdNat
    have hp2' : p ∣ 2 := hp.dvd_of_dvd_pow hp2
    have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hp2'
    obtain ⟨m, hm⟩ := hodd
    omega

theorem two_pow_log_den {k : ℕ} {q : ℚ} (h : IsDyadic k q) :
    2 ^ Nat.log 2 q.den = q.den := by
  obtain ⟨e, he⟩ := h.den_eq_two_pow
  rw [he, Nat.log_pow (by norm_num)]

namespace Primitives

variable (prim : Primitives)

/-- `⌈a/b⌉` for naturals, by one `divmod` and a conditional `add`. -/
noncomputable def ceilDivNatC (a b : ℕ) (hb : 0 < b) : Comp ℕ :=
  (prim.divmod (a : ℤ) (b : ℤ) (by exact_mod_cast hb.ne')).run >>=ᶜ fun qr =>
    if qr.2 = 0 then Comp.pure qr.1.toNat
    else (prim.add qr.1 1).run >>=ᶜ fun c => Comp.pure c.toNat

end Primitives

namespace EqTtry

open Primitives FixedPoint
open Real

variable (prim : Primitives)

theorem out_ceilDivNatC (a b : ℕ) (hb : 0 < b) (ω : ℕ → Bool) :
    (prim.ceilDivNatC a b hb).out ω = some (⌈(a : ℚ) / b⌉₊) := by
  rw [FixedPoint.natCeil_natDiv]
  unfold ceilDivNatC
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  have hq : ((a : ℤ) / (b : ℤ)) = ((a / b : ℕ) : ℤ) := (Int.natCast_ediv a b).symm
  have hr : ((a : ℤ) % (b : ℤ)) = ((a % b : ℕ) : ℤ) := (Int.natCast_emod a b).symm
  rw [hq, hr]
  by_cases hd : (b : ℤ) ∣ (a : ℤ)
  · have hd' : b ∣ a := Int.ofNat_dvd.1 hd
    have h0 : a % b = 0 := Nat.dvd_iff_mod_eq_zero.1 hd'
    rw [show ((a % b : ℕ) : ℤ) = 0 by rw [h0]; rfl, if_pos rfl]
    simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq, Int.toNat_natCast]
    have hneg := Int.neg_ediv (a := (a : ℤ)) (b := (b : ℤ))
    have hsign : ((b : ℤ)).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hb)
    have hif : (if (b : ℤ) ∣ (a : ℤ) then (0 : ℤ) else (b : ℤ).sign) = 0 := by
      rw [if_pos hd]
    rw [hneg, hif]
    have hmain : -(-((a : ℤ) / (b : ℤ)) : ℤ) = ((a / b : ℕ) : ℤ) := by
      rw [hq]; ring
    rw [sub_zero, hmain, Int.toNat_natCast]
  · have hd' : ¬ b ∣ a := fun h => hd (Int.ofNat_dvd.2 h)
    have h0 : a % b ≠ 0 := fun h => hd' (Nat.dvd_iff_mod_eq_zero.2 h)
    have hcond : ¬ ((↑(a / b), ↑(a % b)) : ℤ × ℤ).2 = 0 := by
      simp only [Prod.snd]
      exact_mod_cast h0
    rw [if_neg hcond]
    rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
    simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq]
    rw [show ((↑(a / b) + 1 : ℤ)) = ((↑(a / b + 1) : ℕ) : ℤ) by push_cast; ring]
    rw [Int.toNat_natCast]
    have hneg := Int.neg_ediv (a := (a : ℤ)) (b := (b : ℤ))
    have hsign : ((b : ℤ)).sign = 1 := Int.sign_eq_one_of_pos (by exact_mod_cast hb)
    have hif : (if (b : ℤ) ∣ (a : ℤ) then (0 : ℤ) else (b : ℤ).sign) = 1 := by
      rw [if_neg hd, hsign]
    rw [hneg, hif]
    have hmain : -(-((a : ℤ) / (b : ℤ)) - 1) = ((a / b + 1 : ℕ) : ℤ) := by
      rw [hq]; push_cast; ring
    rw [hmain, Int.toNat_natCast]

theorem ok_ceilDivNatC (a b : ℕ) (hb : 0 < b) : (prim.ceilDivNatC a b hb).Ok := by
  unfold ceilDivNatC
  refine Comp.ok_bind (DetCost.ok_run _) fun qr => ?_
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

/-- The scaled exponential `⌈r/(8·2^K) · expDy (P_log+2) (2Λ̂)⌉`, the inner value of `E_q`:
`r = ⌊√(q·4^K)⌋`, and the scaled series `expScaleCeilC` at the reduced denominator of `2Λ̂`. -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow HMul.hMul@Nat rPrec, glue_allow lg rPrec,
  glue_allow expW rPrec, glue_allow expM rPrec, glue_allow Params.Plog rPrec,
  glue_allow HMul.hMul@Rat rExpArg, glue_allow HMul.hMul@Int rExpArg]
noncomputable def eqEighthC (P : Params) (q : ℕ) : Comp ℤ :=
  let K := P.Plog + 4
  let t : ℚ := 2 * P.Λ13h
  let W := expW (P.Plog + 2) t
  let n := expM t + W + 2
  let L := lg P.N + 2 * K + 2
  prim.pow2C K >>=ᶜ fun pK =>
  (prim.mul pK pK).run >>=ᶜ fun p2K =>
  (prim.mul (q : ℤ) p2K).run >>=ᶜ fun q4 =>
  prim.rootFloorC 2 q4 L >>=ᶜ fun r =>
  prim.expScaleCeilC W t.num.toNat t.den n r.toNat (8 * pK.toNat) false

/-- `E_q = 8 · eqEighth`: the multiplication by `8` by §2.1 `mul`. -/
noncomputable def eFunC (P : Params) (q : ℕ) : Comp ℕ :=
  eqEighthC prim P q >>=ᶜ fun e =>
    (prim.mul 8 e).run >>=ᶜ fun E => Comp.pure E.toNat

/-- `T_try(q, κ) = ⌈8/7 · 8(L̂₁+1)³⌈E²/(31q)⌉ · expDy 3 (−κΛ̂)⌉`. `E` is `E_q`, computed above;
`κ` is the rational `2` or `11/4` of Definition 4.5. The ceiling `⌈E²/(31q)⌉` is one `divmod`
and a conditional `add`; `(L̂₁+1)³` is `powC` of `(num+den)/den`; the exponent is reduced by
`reduce2C`; the scaled exponential is `expScaleCeilC`. -/
@[glue_allow HAdd.hAdd@Nat rPrec, glue_allow expW rPrec, glue_allow expM rPrec,
  glue_allow HMul.hMul@Nat rExpArg, glue_allow HMul.hMul@Rat rExpArg,
  glue_allow Neg.neg@Rat rExpArg]
noncomputable def ttryC (P : Params) (q : ℕ) (κ : ℚ) (E : ℕ) : Comp ℕ :=
  if hq0 : q = 0 then Comp.pure 0 else
  let t : ℚ := -(κ * P.Λ13h)
  let W := expW 3 t
  let n := expM t + W + 2
  (prim.mul (E : ℤ) (E : ℤ)).run >>=ᶜ fun E2 =>
  (prim.mul 31 (q : ℤ)).run >>=ᶜ fun q31 =>
  if hq31 : 0 < q31 then
  (prim.ceilDivNatC E2.toNat (31 * q) (by omega)) >>=ᶜ fun c =>
  (prim.add P.L1h.num (P.L1h.den : ℤ)).run >>=ᶜ fun A1 =>
  prim.powC A1 3 >>=ᶜ fun A13 =>
  prim.powC (P.L1h.den : ℤ) 3 >>=ᶜ fun b3 =>
  (prim.mul 64 A13).run >>=ᶜ fun t1 =>
  (prim.mul t1 c).run >>=ᶜ fun an =>
  (prim.mul 7 b3).run >>=ᶜ fun ad =>
  prim.expScaleCeilC W (-t).num.toNat (-t).den n an.toNat ad.toNat true >>=ᶜ fun T =>
  Comp.pure T.toNat
  else Comp.pure 0

/-- **`E_q` and `T_try(q, κ)` from the §2.1 primitives.** -/
noncomputable def eqTtryC (P : Params) (q : ℕ) (κ : ℚ) : Comp (ℕ × ℕ) :=
  eFunC prim P q >>=ᶜ fun E =>
    ttryC prim P q κ E >>=ᶜ fun T => Comp.pure (E, T)



namespace FixedPoint

theorem out_r2Pass (u : Unit) (s : ℤ × ℤ) (ω : ℕ → Bool) :
    (Primitives.r2Pass (prim := prim) u s).out ω = some (r2Step s) := by
  unfold Primitives.r2Pass
  by_cases hz : s.2 = 0
  · rw [dif_pos hz]
    simp [r2Step, hz, Comp.out, Comp.pure]
  · rw [dif_neg hz]
    rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
    by_cases h2 : (s.1 / 2, s.1 % 2).2 = 0
    · rw [if_pos h2]
      rw [Comp.out_bind, Primitives.out_subC prim, Option.bind_some]
      have hmod : s.1 % 2 = 0 := h2
      simp [r2Step, hz, hmod, Comp.out, Comp.pure]
    · rw [if_neg h2]
      have hmod : s.1 % 2 ≠ 0 := h2
      simp [r2Step, hz, hmod, Comp.out, Comp.pure]

theorem out_rfPass (k : ℕ) (A : ℤ) (u : Unit) (s : ℤ × ℤ) (ω : ℕ → Bool) :
    (Primitives.rfPass (prim := prim) k A u s).out ω = some (rfStep k A s) := by
  unfold Primitives.rfPass rfStep
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [Comp.out_bind, Primitives.out_powC prim, Option.bind_some]
  rfl

theorem out_reduce2C (R : ℤ) (P : ℕ) (ω : ℕ → Bool) :
    (Primitives.reduce2C (prim := prim) R P).out ω =
      some ((strip2 R P).1, (((strip2 R P).2 : ℕ) : ℤ)) := by
  unfold Primitives.reduce2C
  rw [Comp.out_iterate_foldl _ (fun _ s => r2Step s) (fun _ s ω => out_r2Pass prim _ s ω)]
  exact congrArg some (foldl_r2Step P R)

theorem out_rootFloorC {k : ℕ} (hk : 1 ≤ k) {A : ℤ} (hA : 0 ≤ A) {L : ℕ}
    (hAL : A < 2 ^ (L * k)) (ω : ℕ → Bool) :
    (Primitives.rootFloorC (prim := prim) k A L).out ω =
      some ((rootFloor k A.toNat : ℕ) : ℤ) := by
  have hfin : RfInv k A L L
      ((List.replicate L ()).foldl (fun s _ => rfStep k A s) (0, (2 : ℤ) ^ L)) := by
    have := foldl_inv (fun _ (s : ℤ × ℤ) => rfStep k A s) (RfInv k A L) L
      (fun i _ s hi hs => hs.step hi) (List.replicate L ()) 0 _
      (by simp) (RfInv.start hk hA hAL)
    simpa using this
  unfold Primitives.rootFloorC
  rw [Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some]
  rw [Comp.out_bind]
  rw [Comp.out_iterate_foldl _ (fun _ s => rfStep k A s) (fun _ s ω => out_rfPass prim k A _ s ω)]
  simp only [Option.bind_some, Comp.out, Comp.pure]
  rw [hfin.final hk]
  rfl

theorem out_expPass (c d : ℤ) (u : Unit) (s : ℤ × ℤ × ℤ × ℤ) (ω : ℕ → Bool) :
    (Primitives.expPass (prim := prim) c d u s).out ω = some (expStep c d s) := by
  unfold Primitives.expPass expStep
  split
  · rfl
  · rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
    rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
    rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
    rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
    rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
    rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
    rfl

theorem out_expSumC (W c d n : ℕ) (hd : 1 ≤ d) (ω : ℕ → Bool) :
    (Primitives.expSumC (prim := prim) W (c : ℤ) (d : ℤ) n).out ω =
      some ((expSum W c d n : ℕ) : ℤ) := by
  unfold Primitives.expSumC
  rw [Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some]
  rw [Comp.out_bind]
  rw [Comp.out_iterate_foldl _ (fun _ s => expStep (c : ℤ) (d : ℤ) s)
    (fun _ s ω => out_expPass prim _ _ _ s ω)]
  have h0 : expState W c d 0 = ((2 : ℤ) ^ W, 1, 0, 0) := by
    simp [expState, expSum]
  rw [show (List.replicate n ()).foldl (fun s _ => expStep (c : ℤ) (d : ℤ) s)
      ((2 : ℤ) ^ W, 1, 0, 0) = expState W c d n by
    rw [← h0]; exact foldl_expPass_state hd n]
  simp only [Option.bind_some, Comp.out, Comp.pure, expState]
  rfl

end FixedPoint


/-- The reduction of `2Λ` by `reduce2C` at the exponent of `Λ`'s denominator. -/
theorem strip2_two_lam {lam : ℚ} (hdy : IsDyadic 30 lam) (h0 : 0 ≤ lam) :
    let e := Nat.log 2 lam.den
    let nj := strip2 (2 * lam.num) e
    ((nj.1 : ℚ) / 2 ^ nj.2) = 2 * lam ∧ nj.1 = (2 * lam).num ∧
      (2 : ℕ) ^ nj.2 = (2 * lam).den := by
  let e := Nat.log 2 lam.den
  let nj := strip2 (2 * lam.num) e
  have hden : (2 : ℚ) ^ e = lam.den := by
    have h := two_pow_log_den hdy
    have he : e = Nat.log 2 lam.den := rfl
    rw [he]
    exact_mod_cast h
  have hspec := strip2_spec e (2 * lam.num)
  have hle := strip2_le e (2 * lam.num)
  have hle' : nj.2 ≤ e := hle
  have hodd := strip2_odd e (2 * lam.num)
  have hnumden := FixedPoint.num_den_of_strip (R := nj.1) (j := nj.2) hodd
  have hratio : ((nj.1 : ℚ) / 2 ^ nj.2) = 2 * lam := by
    have hpow : (2 : ℚ) ^ e = (2 : ℚ) ^ (e - nj.2) * 2 ^ nj.2 := by
      rw [← pow_add]; congr 1; omega
    have hspecQ : ((nj.1 : ℚ) * 2 ^ (e - nj.2)) = ((2 * lam.num : ℤ) : ℚ) := by
      exact_mod_cast hspec
    calc ((nj.1 : ℚ) / 2 ^ nj.2)
        = ((nj.1 : ℚ) * 2 ^ (e - nj.2)) / ((2 : ℚ) ^ (e - nj.2) * 2 ^ nj.2) := by
          field_simp
      _ = ((2 * lam.num : ℤ) : ℚ) / (2 : ℚ) ^ e := by rw [hspecQ, hpow]
      _ = ((2 * lam.num : ℤ) : ℚ) / lam.den := by rw [hden]
      _ = 2 * (((lam.num : ℤ) : ℚ) / lam.den) := by
          push_cast
          field_simp
      _ = 2 * lam := by rw [Rat.num_div_den]
  refine ⟨hratio, ?_, ?_⟩
  · rw [hratio] at hnumden
    exact hnumden.1.symm
  · rw [hratio] at hnumden
    exact hnumden.2.symm

/-- The scaled ceiling `expScaleCeilC` at `neg = false`, for a reduced nonnegative exponent:
it returns `⌈(an/ad)·expDy P t⌉` when `c`, `d`, `W`, `n` are the reduced numerator, denominator,
precision and series length of `t`. -/
theorem out_expScaleCeilC_nonneg {P W c d n an ad : ℕ} {t : ℚ}
    (hW : W = FixedPoint.expW P t) (hc : c = t.num.toNat) (hden : d = t.den)
    (hn : n = FixedPoint.expM t + FixedPoint.expW P t + 2)
    (ht : 0 ≤ t) (had : 0 < ad) (ω : ℕ → Bool) :
    (prim.expScaleCeilC W (c : ℤ) (d : ℤ) n (an : ℤ) (ad : ℤ) false).out ω =
      some ((⌈((an : ℚ) / ad) * FixedPoint.expDy P t⌉₊ : ℕ) : ℤ) := by
  unfold Primitives.expScaleCeilC
  rw [Comp.out_bind, FixedPoint.out_expSumC prim W c d n (by rw [hden]; exact t.den_pos),
    Option.bind_some]
  rw [Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  simp only [Bool.false_eq_true, ite_false]
  have hq0 : ((ad : ℤ) * 2 ^ W) ≠ 0 := by
    exact mul_ne_zero (by exact_mod_cast had.ne') (by positivity)
  rw [dif_neg hq0]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  simp only [Bool.false_eq_true, ite_false, Comp.out, Comp.pure]
  rw [hW, hc, hden, hn]
  have hraw0 : 0 ≤ -(-((an : ℤ) * ((expSumAt P t : ℕ) : ℤ)) /
      ((ad : ℤ) * 2 ^ expW P t)) := by
    have hD : 0 < ((ad : ℤ) * 2 ^ expW P t) := by positivity
    have hnum : -((an : ℤ) * ((expSumAt P t : ℕ) : ℤ)) ≤ 0 := by
      have : (0 : ℤ) ≤ (an : ℤ) * ((expSumAt P t : ℕ) : ℤ) := by positivity
      omega
    have hle : -((an : ℤ) * ((expSumAt P t : ℕ) : ℤ)) / ((ad : ℤ) * 2 ^ expW P t) ≤ 0 := by
      have := Int.ediv_le_ediv hD hnum (c := ((ad : ℤ) * 2 ^ expW P t))
      simpa using this
    omega
  have hceil := FixedPoint.scaleCeil_nonneg P ht an ad
  have hcast : ((⌈((an : ℚ) / ad) * expDy P t⌉₊ : ℕ) : ℤ) =
      -(-((an : ℤ) * ((expSumAt P t : ℕ) : ℤ)) / ((ad : ℤ) * 2 ^ expW P t)) := by
    rw [hceil, Int.toNat_of_nonneg hraw0]
  change some (-(-((an : ℤ) * ((expSum (expW P t) t.num.toNat t.den
      (expM t + expW P t + 2) : ℕ) : ℤ)) / ((ad : ℤ) * 2 ^ expW P t))) =
    some ((⌈((an : ℚ) / ad) * expDy P t⌉₊ : ℕ) : ℤ)
  rw [show expSum (expW P t) t.num.toNat t.den (expM t + expW P t + 2) =
      expSum (expW P t) |t|.num.toNat |t|.den (expM t + expW P t + 2) by
    rw [abs_of_nonneg ht]]
  exact congrArg some hcast.symm

/-- The scaled ceiling `expScaleCeilC` at `neg = true`, for a reduced negative exponent. -/
theorem out_expScaleCeilC_neg {P W c d n an ad : ℕ} {t : ℚ}
    (hW : W = FixedPoint.expW P t) (hc : c = (-t).num.toNat) (hden : d = (-t).den)
    (hn : n = FixedPoint.expM t + FixedPoint.expW P t + 2)
    (ht : ¬ 0 ≤ t) (had : 0 < ad) (ω : ℕ → Bool) :
    (prim.expScaleCeilC W (c : ℤ) (d : ℤ) n (an : ℤ) (ad : ℤ) true).out ω =
      some ((⌈((an : ℚ) / ad) * FixedPoint.expDy P t⌉₊ : ℕ) : ℤ) := by
  unfold Primitives.expScaleCeilC
  rw [Comp.out_bind, FixedPoint.out_expSumC prim W c d n (by rw [hden]; exact t.den_pos),
    Option.bind_some]
  rw [Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  simp only [ite_true]
  have hq0 : ((ad : ℤ) * ((expSum W c d n : ℕ) : ℤ)) ≠ 0 := by
    have hS : (0 : ℤ) < ((expSum W c d n : ℕ) : ℤ) := by
      have : 0 < expSum W c d n := lt_of_lt_of_le (Nat.two_pow_pos W)
        (FixedPoint.two_pow_le_expSum (by omega))
      exact_mod_cast this
    exact mul_ne_zero (by exact_mod_cast had.ne') hS.ne'
  rw [dif_neg hq0]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  simp only [ite_true, Comp.out, Comp.pure]
  rw [hW, hc, hden, hn]
  have hraw0 : 0 ≤ -(-((an : ℤ) * 2 ^ expW P t) /
      ((ad : ℤ) * ((expSumAt P t : ℕ) : ℤ))) := by
    have hS0 : (0 : ℤ) < ((expSumAt P t : ℕ) : ℤ) := by
      have : 0 < expSumAt P t := lt_of_lt_of_le (Nat.two_pow_pos (expW P t))
        (FixedPoint.two_pow_le_expSum (by omega))
      exact_mod_cast this
    have hD : 0 < ((ad : ℤ) * ((expSumAt P t : ℕ) : ℤ)) := mul_pos (by exact_mod_cast had) hS0
    have hnum : -((an : ℤ) * 2 ^ expW P t) ≤ 0 := by
      have : (0 : ℤ) ≤ (an : ℤ) * 2 ^ expW P t := by positivity
      omega
    have hle : -((an : ℤ) * 2 ^ expW P t) / ((ad : ℤ) * ((expSumAt P t : ℕ) : ℤ)) ≤ 0 := by
      have := Int.ediv_le_ediv hD hnum (c := ((ad : ℤ) * ((expSumAt P t : ℕ) : ℤ)))
      simpa using this
    omega
  have hceil := FixedPoint.scaleCeil_neg P ht an ad
  have hcast : ((⌈((an : ℚ) / ad) * expDy P t⌉₊ : ℕ) : ℤ) =
      -(-((an : ℤ) * 2 ^ expW P t) / ((ad : ℤ) * ((expSumAt P t : ℕ) : ℤ))) := by
    rw [hceil, Int.toNat_of_nonneg hraw0]
  change some (-(-((an : ℤ) * 2 ^ expW P t) / ((ad : ℤ) *
    ((expSum (expW P t) (-t).num.toNat (-t).den (expM t + expW P t + 2) : ℕ) : ℤ)))) =
    some ((⌈((an : ℚ) / ad) * expDy P t⌉₊ : ℕ) : ℤ)
  rw [show expSum (expW P t) (-t).num.toNat (-t).den (expM t + expW P t + 2) =
      expSum (expW P t) |t|.num.toNat |t|.den (expM t + expW P t + 2) by
    rw [abs_of_nonpos (le_of_not_ge ht)]]
  exact congrArg some hcast.symm

set_option maxHeartbeats 2000000 in
/-- **The value of `eqEighthC`**: `⌈√q/8 · expDy (P_log+2)(2Λ̂)⌉`, which is `eqEighth`. -/
theorem out_eqEighthC (P : Params) (q : ℕ) (hN : 1 ≤ P.N) (hqN : q ≤ P.N)
    (hΛ0 : 0 ≤ P.Λ13h) (hdy : IsDyadic 30 P.Λ13h) (ω : ℕ → Bool) :
    (eqEighthC prim P q).out ω =
      some ((eqEighth P.Plog P.Λ13h q : ℕ) : ℤ) := by
  let K := P.Plog + 4
  let L := lg P.N + 2 * K + 2
  let t : ℚ := 2 * P.Λ13h
  let W := FixedPoint.expW (P.Plog + 2) t
  let n := FixedPoint.expM t + W + 2
  have hpow : (2 : ℕ) ^ L = 2 ^ (L - 1) * 2 := by
    conv_lhs => rw [show L = (L - 1) + 1 by omega]
    rw [pow_succ]
  have hq4lt : q * 4 ^ K < 2 ^ (2 * L) := by
    have h4 : (4 : ℕ) ^ K = 2 ^ (2 * K) := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    have hqN : q < 2 ^ lg P.N := lt_of_le_of_lt hqN (LapCost.lt_two_pow_lg P.N)
    rw [h4]
    calc q * 2 ^ (2 * K) < 2 ^ lg P.N * 2 ^ (2 * K) := Nat.mul_lt_mul_of_pos_right hqN
          (pow_pos (by norm_num) _)
      _ = 2 ^ (lg P.N + 2 * K) := by rw [← pow_add]
      _ < 2 ^ (2 * L) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  unfold eqEighthC
  dsimp only
  rw [Comp.out_bind, Primitives.out_pow2C prim, Option.bind_some]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  have hAL : ((q : ℤ) * (2 ^ K * 2 ^ K)) < 2 ^ (L * 2) := by
    have h : q * 4 ^ K < 2 ^ (2 * L) := hq4lt
    have h4 : (4 : ℕ) ^ K = 2 ^ K * 2 ^ K := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
    rw [h4] at h
    have : ((q * (2 ^ K * 2 ^ K) : ℕ) : ℤ) < (2 ^ (2 * L) : ℕ) := by exact_mod_cast h
    simpa [mul_assoc, mul_comm, mul_left_comm, two_mul] using this
  rw [Comp.out_bind, FixedPoint.out_rootFloorC prim (by norm_num) (by positivity) hAL,
    Option.bind_some]
  have hsqrt : ((rootFloor 2 (((q : ℤ) * (2 ^ K * 2 ^ K))).toNat : ℕ) : ℤ) =
      (Nat.sqrt (q * 4 ^ K) : ℤ) := by
    rw [FixedPoint.rootFloor_two]
    congr 1
    have hcast : ((q : ℤ) * (2 ^ K * 2 ^ K)) = ((q * 4 ^ K : ℕ) : ℤ) := by
      rw [show (4 : ℕ) ^ K = 2 ^ K * 2 ^ K by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring]
      push_cast
      ring
    rw [hcast, Int.toNat_natCast]
  have hr : ((rootFloor 2 (((q : ℤ) * (2 ^ K * 2 ^ K))).toNat : ℕ)) =
      Nat.sqrt (q * 4 ^ K) := by exact_mod_cast hsqrt
  rw [hr, Int.toNat_natCast]
  have ht0 : 0 ≤ t := by dsimp only [t]; positivity
  have hW' : W = FixedPoint.expW (P.Plog + 2) t := rfl
  have hn' : n = FixedPoint.expM t + FixedPoint.expW (P.Plog + 2) t + 2 := rfl
  have had : 0 < 8 * (2 ^ K) := by positivity
  have hpKtoNat : ((2 : ℤ) ^ (P.Plog + 4)).toNat = 2 ^ (P.Plog + 4) := by
    rw [show ((2 : ℤ) ^ (P.Plog + 4)) = ((2 ^ (P.Plog + 4) : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  rw [hpKtoNat]
  have hstep : (prim.expScaleCeilC (FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h))
      (2 * P.Λ13h).num.toNat (2 * P.Λ13h).den
      (FixedPoint.expM (2 * P.Λ13h) + FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h) + 2)
      (Nat.sqrt (q * 4 ^ K)) (8 * (2 ^ (P.Plog + 4) : ℕ)) false).out
        (odds (odds (odds (odds ω)))) =
      some ((⌈((Nat.sqrt (q * 4 ^ K) : ℚ) / (8 * (2 ^ (P.Plog + 4)) : ℕ)) *
        FixedPoint.expDy (P.Plog + 2) (2 * P.Λ13h)⌉₊ : ℕ) : ℤ) := by
    exact out_expScaleCeilC_nonneg prim (by rfl) (by rfl) (by rfl) (by rfl)
      (by positivity) (by positivity) _
  rw [hstep]
  congr 1
  rw [eqEighth, FixedPoint.sqrtDy_eq_rootFloor, FixedPoint.rootFloor_two]
  congr 1
  rw [show (4 : ℕ) ^ (P.Plog + 4) = 4 ^ P.Plog * 256 by rw [pow_add]; norm_num]
  push_cast
  have hpK : ((2 : ℕ) ^ (P.Plog + 4) : ℚ) ≠ 0 := by positivity
  field_simp

/-- **The value of `eFunC`**: `P.Efun q = 8·eqEighth`. -/
theorem out_eFunC (P : Params) (q : ℕ) (hN : 1 ≤ P.N) (hqN : q ≤ P.N)
    (hΛ0 : 0 ≤ P.Λ13h) (hdy : IsDyadic 30 P.Λ13h) (ω : ℕ → Bool) :
    (eFunC prim P q).out ω = some (P.Efun q) := by
  unfold eFunC
  rw [Comp.out_bind, out_eqEighthC prim P q hN hqN hΛ0 hdy, Option.bind_some]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq]
  rw [show 8 * (eqEighth P.Plog P.Λ13h q : ℤ) = ((8 * eqEighth P.Plog P.Λ13h q : ℕ) : ℤ) by
    push_cast; ring]
  rw [Int.toNat_natCast]
  rfl

set_option maxHeartbeats 2000000 in
/-- **The value of `ttryC`**: `ttryVal P.L1h P.Λ13h E q κ`, i.e. `P.TtryQ q κ` at `E = P.Efun q`
when `κ ∈ {2, 11/4}`. -/
theorem out_ttryC (P : Params) (q : ℕ) (κ : ℚ) (E : ℕ)
    (hq : q ≠ 0) (hE : 0 < E) (hL1 : 0 < P.L1h) (hΛ : 0 < P.Λ13h) (hκ : 0 < κ)
    (ω : ℕ → Bool) :
    (ttryC prim P q κ E).out ω = some (ttryVal P.L1h P.Λ13h E q κ) := by
  unfold ttryC
  rw [dif_neg hq]
  dsimp only
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  have hq31 : (0 : ℤ) < 31 * (q : ℤ) := by
    exact mul_pos (by norm_num) (by exact_mod_cast (Nat.pos_of_ne_zero hq))
  rw [dif_pos hq31]
  have hE2 : (((E : ℤ) * (E : ℤ)).toNat) = E ^ 2 := by
    rw [show (E : ℤ) * (E : ℤ) = ((E ^ 2 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  rw [hE2]
  rw [Comp.out_bind, out_ceilDivNatC prim, Option.bind_some]
  rw [show ((31 * q : ℕ) : ℚ) = 31 * (q : ℚ) by push_cast; ring] at *
  set cval : ℕ := ⌈((E : ℚ) ^ 2 / (31 * q))⌉₊ with hcval
  have hcvalpos : 0 < cval := by
    rw [hcval, Nat.ceil_pos]
    have hqpos : 0 < q := Nat.pos_of_ne_zero hq
    positivity
  set anVal : ℤ := 64 * (P.L1h.num + (P.L1h.den : ℤ)) ^ 3 * (cval : ℤ) with hanVal
  set adVal : ℤ := 7 * (P.L1h.den : ℤ) ^ 3 with hadVal
  -- `(L̂₁+1)^3`
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [Comp.out_bind, Primitives.out_powC prim, Option.bind_some]
  rw [Comp.out_bind, Primitives.out_powC prim, Option.bind_some]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  rw [Comp.out_bind, DetCost.out_run, Option.bind_some]
  -- `an/ad = 8/7 · 8 (L̂₁+1)^3 c`
  have hAn : (0 : ℤ) < anVal := by
    rw [hanVal]
    have hnum : (0 : ℤ) < P.L1h.num + (P.L1h.den : ℤ) := by
      have h1 : 0 < P.L1h.num := Rat.num_pos.2 hL1
      have h2 : 0 < (P.L1h.den : ℤ) := by exact_mod_cast P.L1h.den_pos
      omega
    exact mul_pos (mul_pos (by norm_num) (pow_pos hnum 3)) (by exact_mod_cast hcvalpos)
  have hAd : (0 : ℤ) < adVal := by rw [hadVal]; positivity
  have hanCast : ((anVal.toNat : ℚ)) = (anVal : ℚ) := by
    exact_mod_cast (Int.toNat_of_nonneg hAn.le)
  have hadCast : ((adVal.toNat : ℚ)) = (adVal : ℚ) := by
    exact_mod_cast (Int.toNat_of_nonneg hAd.le)
  have hL1eq : (P.L1h : ℚ) = (P.L1h.num : ℚ) / P.L1h.den :=
    (Rat.num_div_den P.L1h).symm
  have hratio : ((anVal.toNat : ℚ) / (adVal.toNat : ℕ)) =
      8 / 7 * (8 * ((P.L1h : ℚ) + 1) ^ 3 * (cval : ℚ)) := by
    rw [hanCast, hadCast, hanVal, hadVal]
    push_cast
    have hmain : ((64 * ((P.L1h.num : ℚ) + P.L1h.den) ^ 3 * (cval : ℚ)) /
        (7 * (P.L1h.den : ℚ) ^ 3)) =
        8 / 7 * (8 * ((((P.L1h.num : ℚ) + P.L1h.den) / P.L1h.den)) ^ 3 * (cval : ℚ)) := by
      field_simp [P.L1h.den_pos.ne']
      ring
    rw [hmain]
    conv_rhs => rw [hL1eq]
    field_simp
  -- the scaled ceiling
  have ht : ¬ 0 ≤ -(κ * P.Λ13h) := by
    have : (0 : ℚ) < κ * P.Λ13h := mul_pos hκ hΛ
    linarith
  have hW' : FixedPoint.expW 3 (-(κ * P.Λ13h)) = FixedPoint.expW 3 (-(κ * P.Λ13h)) := rfl
  have hn' : FixedPoint.expM (-(κ * P.Λ13h)) + FixedPoint.expW 3 (-(κ * P.Λ13h)) + 2 =
      FixedPoint.expM (-(κ * P.Λ13h)) + FixedPoint.expW 3 (-(κ * P.Λ13h)) + 2 := rfl
  have hadNat : 0 < adVal.toNat := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg hAd.le]
    exact hAd
  have hstep : (prim.expScaleCeilC (FixedPoint.expW 3 (-(κ * P.Λ13h)))
      (-(-(κ * P.Λ13h))).num.toNat (-(-(κ * P.Λ13h))).den
      (FixedPoint.expM (-(κ * P.Λ13h)) + FixedPoint.expW 3 (-(κ * P.Λ13h)) + 2)
      anVal.toNat adVal.toNat true >>=ᶜ fun T => Comp.pure T.toNat).out
        (odds (odds (odds (odds (odds (odds (odds (odds (odds ω))))))))) =
      some (⌈((anVal.toNat : ℚ) / (adVal.toNat : ℕ)) *
        FixedPoint.expDy 3 (-(κ * P.Λ13h))⌉₊) := by
    rw [Comp.out_bind]
    rw [out_expScaleCeilC_neg prim (by rfl) (by rfl) (by rfl) (by rfl) ht hadNat _]
    rw [Option.bind_some]
    simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq]
    rw [Int.toNat_natCast]
  rw [show ((↑(E ^ 2) : ℚ) / (31 * ↑q)) = ((E : ℚ) ^ 2 / (31 * q)) by push_cast; ring]
  rw [← hcval, ← hanVal, ← hadVal]
  rw [hstep]
  rw [ttryVal]
  congr 1
  rw [show (⌈((E : ℚ) ^ 2 / (31 * q))⌉₊ : ℚ) = (cval : ℚ) by rw [← hcval]]
  rw [hratio]

/-- `eqEighthC` is measurable and returns a value on every coin sequence. -/
theorem ok_eqEighthC (P : Params) (q : ℕ) : (eqEighthC prim P q).Ok := by
  unfold eqEighthC
  dsimp only
  refine Comp.ok_bind (Primitives.ok_pow2C prim _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (Primitives.ok_rootFloorC prim _ _ _) fun _ =>
    Primitives.ok_expScaleCeilC prim _ _ _ _ _ _ _

theorem ok_eFunC (P : Params) (q : ℕ) : (eFunC prim P q).Ok := by
  unfold eFunC
  exact Comp.ok_bind (ok_eqEighthC prim P q) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

theorem ok_ttryC (P : Params) (q : ℕ) (κ : ℚ) (E : ℕ) : (ttryC prim P q κ E).Ok := by
  unfold ttryC
  split
  · exact Comp.ok_pure _
  · refine Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => ?_
    split
    · refine Comp.ok_bind (ok_ceilDivNatC prim _ _ _) fun _ =>
        Comp.ok_bind (DetCost.ok_run _) fun _ =>
        Comp.ok_bind (Primitives.ok_powC prim _ _) fun _ =>
        Comp.ok_bind (Primitives.ok_powC prim _ _) fun _ =>
        Comp.ok_bind (DetCost.ok_run _) fun _ =>
        Comp.ok_bind (DetCost.ok_run _) fun _ =>
        Comp.ok_bind (DetCost.ok_run _) fun _ =>
        Comp.ok_bind (Primitives.ok_expScaleCeilC prim _ _ _ _ _ _ _) fun _ => Comp.ok_pure _
    · exact Comp.ok_pure _

theorem ok_eqTtryC (P : Params) (q : ℕ) (κ : ℚ) : (eqTtryC prim P q κ).Ok := by
  unfold eqTtryC
  exact Comp.ok_bind (ok_eFunC prim P q) fun _ =>
    Comp.ok_bind (ok_ttryC prim P q κ _) fun _ => Comp.ok_pure _

/-- **The value of `eqTtryC`**: `(P.Efun q, P.TtryQ q κ)`. -/
theorem out_eqTtryC (P : Params) (q : ℕ) (κ : ℚ) (hN : 1 ≤ P.N) (hqN : q ≤ P.N)
    (hΛ : 0 < P.Λ13h) (hdy : IsDyadic 30 P.Λ13h) (hq : q ≠ 0) (hE : 0 < P.Efun q)
    (hL1 : 0 < P.L1h) (hκ : 0 < κ) (ω : ℕ → Bool) :
    (eqTtryC prim P q κ).out ω = some (P.Efun q, P.TtryQ q κ) := by
  unfold eqTtryC
  rw [Comp.out_bind, out_eFunC prim P q hN hqN hΛ.le hdy, Option.bind_some]
  rw [Comp.out_bind, out_ttryC prim P q κ (P.Efun q) hq hE hL1 hΛ hκ (evens (odds ω)),
    Option.bind_some]
  simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq]
  unfold Params.TtryQ
  rfl

/-! ### Values

The value lemmas below are completed in the rest of this file; they are the identities the
descent's value proofs use. -/

/-! ### The coarse operand bound of the chain -/

/-- The operand bound `B = (C+3)·16ℓ²` of the descent unit `V` (`Sec6/DescentCostBound.lean`'s
`Bop`), of which `2^30 (B+1)²` is the coarse bit bound `E` of every operand of `eqTtryC`. -/
noncomputable def operandB (C ℓ : ℕ) : ℕ := (C + 3) * (16 * ℓ ^ 2)

/-- The coarse operand bound `E ≈ 2^30 (B+1)^2`: every operand of the two `expScaleCeilC` calls
has fewer than `E` bits. -/
noncomputable def operandE (B : ℕ) : ℕ := 2 ^ 30 * (B + 1) ^ 2

/-- `2^42 ℓ⁴ ≤ E`, the slack every bit-count comparison in this file uses. -/
theorem operandE_ge {C ℓ : ℕ} (hC : 1 ≤ C) : (2 : ℕ) ^ 42 * ℓ ^ 4 ≤ operandE (operandB C ℓ) := by
  unfold operandE operandB
  have h1 : 64 * ℓ ^ 2 ≤ (C + 3) * (16 * ℓ ^ 2) := by nlinarith
  calc (2 : ℕ) ^ 42 * ℓ ^ 4 = 2 ^ 30 * (64 * ℓ ^ 2) ^ 2 := by norm_num; ring
    _ ≤ 2 ^ 30 * ((C + 3) * (16 * ℓ ^ 2)) ^ 2 := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left h1 2)
    _ ≤ 2 ^ 30 * ((C + 3) * (16 * ℓ ^ 2) + 1) ^ 2 := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by omega) 2)

/-- The coarse parameter facts the operand chain uses, for large `N` (`coarse_of_spec`). -/
structure Coarse (P : Params) (ℓ : ℕ) : Prop where
  hℓ : 1 ≤ ℓ
  hN : P.N ≤ 2 ^ ℓ
  hPlog : P.Plog ≤ ℓ
  hΛ : (P.Λ13h : ℝ) ≤ ℓ + 1
  hL1 : (P.L1h : ℝ) ≤ ℓ + 1
  hΛ0 : 0 ≤ P.Λ13h
  hL10 : 0 ≤ P.L1h
  hdy : IsDyadic 30 P.Λ13h
  hdyL1 : IsDyadic 30 P.L1h

/-- `Λ_{1/3}(x) ≤ ln x` for `ln x ≥ 1` (local copy, as in `Sec6/DescentCostNum.lean`). -/
theorem Lambda13_le_log_local {x : ℝ} (hx : 1 ≤ log x) (hx0 : 0 < x) :
    Lambda13 x ≤ log x := by
  unfold Lambda13
  have hll0 : 0 ≤ log (log x) := log_nonneg hx
  have hll : log (log x) ≤ log x :=
    (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  calc log x ^ ((1 : ℝ) / 3) * log (log x) ^ ((2 : ℝ) / 3)
      ≤ log x ^ ((1 : ℝ) / 3) * log x ^ ((2 : ℝ) / 3) := by gcongr
    _ = log x := by rw [← rpow_add (by linarith)]; norm_num

/-- The coarse facts hold for a specified parameter record and large `N`. -/
theorem coarse_of_spec {P : Params} (hP : P.Spec) (hL : LargeN P.N) : Coarse P (lg P.N) := by
  have hN1 : (1 : ℝ) ≤ log (P.N : ℝ) := by linarith [hL.logN]
  have hNpos : (0 : ℝ) < P.N := by
    have hN1n : (1 : ℕ) ≤ P.N := by
      have := hP.N_gt
      omega
    exact_mod_cast (show (0 : ℕ) < P.N by omega)
  have hΛ13 : Lambda13 (P.N : ℝ) ≤ log (P.N : ℝ) := Lambda13_le_log_local hN1 hNpos
  have hΛle : (P.Λ13h : ℝ) ≤ lg P.N + 1 := by
    have herr := abs_le.1 hP.Λ13h_err
    have h1 : (P.Λ13h : ℝ) ≤ log (P.N : ℝ) + 1 := by linarith [herr, hΛ13]
    have h2 : log (P.N : ℝ) + 1 ≤ lg P.N + 1 := by
      have := log_le_lg P.N
      exact add_le_add this le_rfl
    linarith
  have hL1le : (P.L1h : ℝ) ≤ lg P.N + 1 := by
    have herr := abs_le.1 hP.L1h_err
    have h1 : (P.L1h : ℝ) ≤ log (P.N : ℝ) + 1 := by linarith [herr]
    have h2 : log (P.N : ℝ) + 1 ≤ lg P.N + 1 := by
      have := log_le_lg P.N
      exact add_le_add this le_rfl
    linarith
  have hPlog : P.Plog ≤ lg P.N := by
    have h1 : (P.Plog : ℝ) ≤ Lambda13 (P.N : ℝ) := Params.Plog_le_lam hP hL
    have h2 : (P.Plog : ℝ) ≤ (lg P.N : ℝ) := by
      linarith [h1, hΛ13, log_le_lg P.N]
    exact (Nat.cast_le (α := ℝ)).1 h2
  have hΛ0 : 0 ≤ P.Λ13h := by
    have herr := (abs_le.1 hP.Λ13h_err).1
    have hΛ : (1 : ℝ) ≤ Lambda13 (P.N : ℝ) := by
      unfold Lambda13
      have hlog1 : (1 : ℝ) ≤ log (P.N : ℝ) := hN1
      have hll : (1 : ℝ) ≤ log (log (P.N : ℝ)) := by
        have h4e : (exp 1 : ℝ) ≤ 10 ^ 4 := by
          have : exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          linarith
        have hle : log (exp 1) ≤ log (log (P.N : ℝ)) :=
          Real.log_le_log (Real.exp_pos _) (h4e.trans hL.logN)
        rwa [Real.log_exp] at hle
      have h1 : (1 : ℝ) ≤ log (P.N : ℝ) ^ ((1 : ℝ) / 3) := one_le_rpow hlog1 (by norm_num)
      have h2 : (1 : ℝ) ≤ log (log (P.N : ℝ)) ^ ((2 : ℝ) / 3) := one_le_rpow hll (by norm_num)
      nlinarith
    have hε : (2⁻¹ : ℝ) ^ 20 < 1 := by norm_num
    have h0 : (0 : ℝ) ≤ P.Λ13h := by
      linarith [herr, (show (1 : ℝ) ≤ Lambda13 (P.N : ℝ) from hΛ), hε]
    exact_mod_cast h0
  have hL10 : 0 ≤ P.L1h := by
    have herr := (abs_le.1 hP.L1h_err).1
    have hε : (2⁻¹ : ℝ) ^ 25 < 1 := by norm_num
    have h0 : (0 : ℝ) ≤ P.L1h := by linarith [herr, hN1, hε]
    exact_mod_cast h0
  refine ⟨show 1 ≤ max 1 P.N.size by omega, le_of_lt (LapCost.lt_two_pow_lg P.N), hPlog,
    hΛle, hL1le, hΛ0, hL10, hP.dyadic.2.2.1, hP.dyadic.1⟩

/-- The numerator of a nonnegative rational `q ≤ r` is at most `q.den · r`. -/
theorem num_le_mul_den {q : ℚ} {r : ℕ} (h0 : 0 ≤ q) (hq : q ≤ r) :
    q.num.natAbs ≤ q.den * r := by
  have hnum0 : (0 : ℤ) ≤ q.num := by
    by_cases hz : q = 0
    · rw [hz]
      norm_num
    · have hq : 0 < q := lt_of_le_of_ne h0 (Ne.symm hz)
      exact (Rat.num_pos.2 hq).le
  have h1 : (q : ℝ) * q.den = (q.num : ℝ) := by
    have h := Rat.mul_den_eq_num q
    exact_mod_cast h
  have h3 : (q.num : ℝ) ≤ (q.den * r : ℕ) := by
    rw [← h1, Nat.cast_mul]
    have hqr : (q : ℝ) ≤ r := by exact_mod_cast hq
    nlinarith [mul_le_mul_of_nonneg_right hqr (Nat.cast_nonneg q.den)]
  have h4 : q.num ≤ (q.den * r : ℤ) := by exact_mod_cast h3
  have h5 : (q.num.natAbs : ℤ) ≤ (q.den * r : ℤ) := by
    rw [Int.natAbs_of_nonneg hnum0]
    exact h4
  exact_mod_cast h5

/-- The denominator of a product is at most the product of the denominators. -/
theorem den_mul_le {a b : ℚ} : (a * b).den ≤ a.den * b.den := by
  have h := Rat.den_mul_den_eq_den_mul_gcd a b
  have hg : 0 < ((a.num * b.num).natAbs.gcd (a.den * b.den)) :=
    Nat.gcd_pos_of_pos_right (a.num * b.num).natAbs (mul_pos a.den_pos b.den_pos)
  calc (a * b).den ≤ (a * b).den * ((a.num * b.num).natAbs.gcd (a.den * b.den)) :=
        Nat.le_mul_of_pos_right ((a * b).den) hg
    _ = a.den * b.den := h.symm

/-- The numerator of a nonnegative product is at most the product of the numerators. -/
theorem num_mul_le {a b : ℚ} (h : 0 ≤ a * b) : (a * b).num ≤ a.num * b.num := by
  by_cases hz : a * b = 0
  · rw [hz]
    rcases mul_eq_zero.mp hz with ha | hb
    · rw [ha]
      simp
    · rw [hb]
      simp
  · have hnum0 : 0 < (a * b).num := Rat.num_pos.2 (lt_of_le_of_ne h (Ne.symm hz))
    have h1 := Rat.num_mul_num_eq_num_mul_gcd a b
    have hg : 0 < ((a.num * b.num).natAbs.gcd (a.den * b.den)) :=
      Nat.gcd_pos_of_pos_right (a.num * b.num).natAbs (mul_pos a.den_pos b.den_pos)
    calc (a * b).num ≤ (a * b).num * ↑((a.num * b.num).natAbs.gcd (a.den * b.den)) := by
          have hg1 : (1 : ℤ) ≤ ((a.num * b.num).natAbs.gcd (a.den * b.den) : ℤ) := by
            exact_mod_cast (Nat.succ_le_of_lt hg)
          calc (a * b).num = (a * b).num * 1 := by rw [mul_one]
            _ ≤ (a * b).num * ↑((a.num * b.num).natAbs.gcd (a.den * b.den)) :=
                mul_le_mul_of_nonneg_left hg1 (le_of_lt hnum0)
      _ = a.num * b.num := h1.symm

/-- A dyadic of scale `2^{-k}` has denominator at most `2^k`. -/
theorem dyadic_den_le {k : ℕ} {q : ℚ} (h : IsDyadic k q) : q.den ≤ 2 ^ k := by
  have hqa : ((q * 2 ^ k).num : ℚ) = q * 2 ^ k := Rat.intCast_num_of_den_eq_one h
  have hb0 : ((2 : ℤ) ^ k) ≠ 0 := by positivity
  have hq : q = Rat.divInt (q * 2 ^ k).num ((2 : ℤ) ^ k) := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [hqa]
    field_simp
  have hdInt : ((q.den : ℤ) ∣ ((2 : ℤ) ^ k)) := by
    have h := Rat.den_dvd (q * 2 ^ k).num ((2 : ℤ) ^ k)
    rwa [← hq] at h
  have hdNat : q.den ∣ 2 ^ k := by exact_mod_cast hdInt
  exact Nat.le_of_dvd (pow_pos (by norm_num) k) hdNat

/-- A nonnegative dyadic of scale `2^{-k}` with value `≤ r` has numerator `≤ 2^k r`. -/
theorem dyadic_num_le {k : ℕ} {q : ℚ} (h : IsDyadic k q) (h0 : 0 ≤ q) {r : ℕ}
    (hq : q ≤ r) : q.num.natAbs ≤ 2 ^ k * r :=
  (num_le_mul_den h0 hq).trans (Nat.mul_le_mul_right r (dyadic_den_le h))

/-- Every quadratic bit count `a ℓ² + b ℓ + c` with small coefficients is below the operand
bound `E = 2^30 (B+1)²`. -/
theorem quartic_lt_operandE {C ℓ : ℕ} (hC : 1 ≤ C) (hℓ : 1 ≤ ℓ) {a b c : ℕ}
    (ha : a ≤ 500) (hb : b ≤ 700) (hc : c ≤ 1500) :
    a * ℓ ^ 2 + b * ℓ + c < operandE (operandB C ℓ) := by
  have h1 : ℓ ≤ ℓ ^ 4 := by simpa using (Nat.pow_le_pow_right hℓ (by norm_num : 1 ≤ 4))
  have h2 : ℓ ^ 2 ≤ ℓ ^ 4 := by simpa using (Nat.pow_le_pow_right hℓ (by norm_num : 2 ≤ 4))
  have h3 : a * ℓ ^ 2 + b * ℓ + c ≤ (a + b + c) * ℓ ^ 4 := by nlinarith
  have h4 : (a + b + c) * ℓ ^ 4 < 2 ^ 42 * ℓ ^ 4 :=
    Nat.mul_lt_mul_of_pos_right (by nlinarith : a + b + c < 2 ^ 42) (pow_pos (by omega) 4)
  exact h3.trans_lt (h4.trans_le (operandE_ge hC))

/-- Every linear bit count `a ℓ + b` with small coefficients is below the operand bound. -/
theorem linear_lt_operandE {C ℓ : ℕ} (hC : 1 ≤ C) (hℓ : 1 ≤ ℓ) {a b : ℕ}
    (ha : a ≤ 10 ^ 5) (hb : b ≤ 10 ^ 5) : a * ℓ + b < operandE (operandB C ℓ) := by
  have h1 : ℓ ≤ ℓ ^ 4 := by simpa using (Nat.pow_le_pow_right hℓ (by norm_num : 1 ≤ 4))
  have h2 : a * ℓ + b ≤ (a + b) * ℓ ^ 4 := by nlinarith
  have h3 : (a + b) * ℓ ^ 4 < 2 ^ 42 * ℓ ^ 4 :=
    Nat.mul_lt_mul_of_pos_right (by nlinarith : a + b < 2 ^ 42) (pow_pos (by omega) 4)
  exact h2.trans_lt (h3.trans_le (operandE_ge hC))

/-! ### The coarse bounds of the two calls -/

/-- The scaled series exponent `W` of `eqEighthC`. -/
noncomputable def eqW (P : Params) : ℕ := FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h)

/-- The series length `n` of `eqEighthC`. -/
noncomputable def eqN (P : Params) : ℕ := FixedPoint.expM (2 * P.Λ13h) + eqW P + 2

/-- The reduced numerator `c` of `eqEighthC`. -/
noncomputable def eqC (P : Params) : ℕ := (2 * P.Λ13h).num.toNat

/-- The reduced denominator `d` of `eqEighthC`. -/
noncomputable def eqD (P : Params) : ℕ := (2 * P.Λ13h).den

/-- The exponent `t` of `ttryC`. -/
noncomputable def ttT (P : Params) (κ : ℚ) : ℚ := -(κ * P.Λ13h)

/-- The scaled series exponent `W` of `ttryC`. -/
noncomputable def ttW (P : Params) (κ : ℚ) : ℕ := FixedPoint.expW 3 (ttT P κ)

/-- The series length `n` of `ttryC`. -/
noncomputable def ttN (P : Params) (κ : ℚ) : ℕ := FixedPoint.expM (ttT P κ) + ttW P κ + 2

/-- The reduced numerator `c` of `ttryC`. -/
noncomputable def ttC (P : Params) (κ : ℚ) : ℕ := (-ttT P κ).num.toNat

/-- The reduced denominator `d` of `ttryC`. -/
noncomputable def ttD (P : Params) (κ : ℚ) : ℕ := (-ttT P κ).den

/-- The scaled numerator `an` of `ttryC` as an integer. -/
noncomputable def ttAnZ (P : Params) (q E : ℕ) : ℤ :=
  64 * (P.L1h.num + (P.L1h.den : ℤ)) ^ 3 * (⌈(E : ℚ) ^ 2 / (31 * q)⌉₊ : ℤ)

/-- The scaled numerator `an` of `ttryC`. -/
noncomputable def ttAn (P : Params) (q E : ℕ) : ℕ := (ttAnZ P q E).toNat

/-- The scaled denominator `ad` of `ttryC`. -/
noncomputable def ttAd (P : Params) : ℕ := 7 * P.L1h.den ^ 3

variable {P : Params} {ℓ : ℕ}

/-- `expM (2Λ̂) ≤ 4ℓ + 5` from the coarse facts. -/
theorem eqM_le (h : Coarse P ℓ) : FixedPoint.expM (2 * P.Λ13h) ≤ 4 * ℓ + 5 := by
  unfold FixedPoint.expM
  have hq : (2 * |2 * P.Λ13h| : ℚ) = 4 * P.Λ13h := by
    rw [abs_of_nonneg]
    · ring
    · nlinarith [h.hΛ0]
  rw [hq]
  have hle : (4 * P.Λ13h : ℚ) ≤ 4 * (ℓ + 1) := by
    have h1 : (P.Λ13h : ℚ) ≤ ℓ + 1 := by exact_mod_cast h.hΛ
    nlinarith
  exact Nat.ceil_le.2 (hle.trans (by push_cast; nlinarith))

/-- `expM (-κΛ̂) ≤ 8ℓ + 9` from the coarse facts, for `κ ≤ 4`, `κ ≥ 0`. -/
theorem ttM_le (h : Coarse P ℓ) {κ : ℚ} (hκle : (κ : ℝ) ≤ 4) (hκ0 : 0 ≤ κ) :
    FixedPoint.expM (ttT P κ) ≤ 8 * ℓ + 9 := by
  unfold FixedPoint.expM ttT
  have hq : (2 * |-(κ * P.Λ13h)| : ℚ) = 2 * (κ * P.Λ13h) := by
    rw [abs_of_nonpos]
    · ring
    · nlinarith [hκ0, h.hΛ0]
  rw [hq]
  have hle : (2 * (κ * P.Λ13h) : ℚ) ≤ 8 * (ℓ + 1) := by
    have h1 : (κ * P.Λ13h : ℚ) ≤ 4 * (ℓ + 1) := by
      have hΛ1 : (P.Λ13h : ℚ) ≤ ℓ + 1 := by exact_mod_cast h.hΛ
      nlinarith [mul_le_mul_of_nonneg_right (by exact_mod_cast hκle : (κ : ℚ) ≤ 4) (by nlinarith
          [h.hΛ0] : (0 : ℚ) ≤ P.Λ13h), hΛ1]
    nlinarith
  exact Nat.ceil_le.2 (hle.trans (by push_cast; nlinarith))

/-- `W ≤ 6ℓ + 18` for `eqEighthC`. -/
theorem eqW_le (h : Coarse P ℓ) : eqW P ≤ 6 * ℓ + 18 := by
  unfold eqW FixedPoint.expW
  nlinarith [eqM_le h, h.hPlog]

/-- `n ≤ 10ℓ + 25` for `eqEighthC`. -/
theorem eqN_le (h : Coarse P ℓ) : eqN P ≤ 10 * ℓ + 25 := by
  unfold eqN
  nlinarith [eqM_le h, eqW_le h]

/-- `W ≤ 8ℓ + 23` for `ttryC`, for `κ ≤ 4`, `κ ≥ 0`. -/
theorem ttW_le (h : Coarse P ℓ) {κ : ℚ} (hκle : (κ : ℝ) ≤ 4) (hκ0 : 0 ≤ κ) :
    ttW P κ ≤ 8 * ℓ + 23 := by
  unfold ttW FixedPoint.expW
  nlinarith [ttM_le h hκle hκ0]

/-- `n ≤ 16ℓ + 34` for `ttryC`, for `κ ≤ 4`, `κ ≥ 0`. -/
theorem ttN_le (h : Coarse P ℓ) {κ : ℚ} (hκle : (κ : ℝ) ≤ 4) (hκ0 : 0 ≤ κ) :
    ttN P κ ≤ 16 * ℓ + 34 := by
  unfold ttN
  nlinarith [ttM_le h hκle hκ0, ttW_le h hκle hκ0]

/-- `c ≤ 2^31 (ℓ+1)` for `eqEighthC`. -/
theorem eqC_le (h : Coarse P ℓ) : eqC P ≤ 2 ^ 31 * (ℓ + 1) := by
  unfold eqC
  have hnum0 : 0 ≤ (2 * P.Λ13h).num := by
    by_cases hz : 2 * P.Λ13h = 0
    · rw [hz]
      norm_num
    · have hq : 0 < 2 * P.Λ13h := lt_of_le_of_ne (by nlinarith [h.hΛ0]) (Ne.symm hz)
      exact (Rat.num_pos.2 hq).le
  have h1 : (2 * P.Λ13h).num.natAbs ≤ (2 * P.Λ13h).den * (2 * (ℓ + 1)) :=
    num_le_mul_den (by nlinarith [h.hΛ0] : (0 : ℚ) ≤ 2 * P.Λ13h)
      (by
        have hΛ1 : (P.Λ13h : ℚ) ≤ (ℓ + 1 : ℕ) := by
          exact_mod_cast (show (P.Λ13h : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) by
            simpa [Nat.cast_add] using h.hΛ)
        have h1 := mul_le_mul_of_nonneg_left hΛ1 (by norm_num : (0 : ℚ) ≤ 2)
        simpa [Nat.cast_mul] using h1)
  have h2 : (2 * P.Λ13h).den ≤ 2 ^ 30 := by
    calc (2 * P.Λ13h).den ≤ (2 : ℚ).den * P.Λ13h.den := den_mul_le
      _ = P.Λ13h.den := by norm_num
      _ ≤ 2 ^ 30 := dyadic_den_le h.hdy
  have htn : ((2 * P.Λ13h).num.toNat : ℤ) = (2 * P.Λ13h).num := Int.toNat_of_nonneg hnum0
  have hna : ((2 * P.Λ13h).num.natAbs : ℤ) = (2 * P.Λ13h).num := Int.natAbs_of_nonneg hnum0
  have hle : (2 * P.Λ13h).num.toNat ≤ 2 ^ 30 * (2 * (ℓ + 1)) := by
    have hz : (2 * P.Λ13h).num.natAbs ≤ 2 ^ 30 * (2 * (ℓ + 1)) :=
      h1.trans (Nat.mul_le_mul h2 le_rfl)
    have h1' : ((2 * P.Λ13h).num.toNat : ℤ) ≤ ((2 ^ 30 * (2 * (ℓ + 1)) : ℕ) : ℤ) := by
      have hz' : ((2 * P.Λ13h).num.natAbs : ℤ) ≤ ((2 ^ 30 * (2 * (ℓ + 1)) : ℕ) : ℤ) := by
        exact_mod_cast hz
      nlinarith [htn, hna, hz']
    exact_mod_cast h1'
  exact hle.trans (by nlinarith : 2 ^ 30 * (2 * (ℓ + 1)) ≤ 2 ^ 31 * (ℓ + 1))

/-- `d ≤ 2^30` for `eqEighthC`. -/
theorem eqD_le (h : Coarse P ℓ) : eqD P ≤ 2 ^ 30 := by
  unfold eqD
  calc (2 * P.Λ13h).den ≤ (2 : ℚ).den * P.Λ13h.den := den_mul_le
    _ = P.Λ13h.den := by norm_num
    _ ≤ 2 ^ 30 := dyadic_den_le h.hdy

/-- `c ≤ 2^34 (ℓ+1)` for `ttryC`, for `κ.num ≤ 11`, `κ.den ≤ 4`, `κ ≥ 0`. -/
theorem ttC_le (h : Coarse P ℓ) {κ : ℚ} (hκnum : κ.num.natAbs ≤ 11) (hκden : κ.den ≤ 4)
    (hκ0 : 0 ≤ κ) (hκle : (κ : ℝ) ≤ 4) : ttC P κ ≤ 2 ^ 34 * (ℓ + 1) := by
  unfold ttC ttT
  rw [neg_neg]
  set t : ℚ := κ * P.Λ13h with ht
  have ht0 : 0 ≤ t := by
    rw [ht]
    nlinarith [hκ0, h.hΛ0]
  have hnum0 : 0 ≤ t.num := by
    by_cases hz : t = 0
    · rw [hz]
      norm_num
    · have hq : 0 < t := lt_of_le_of_ne ht0 (Ne.symm hz)
      exact (Rat.num_pos.2 hq).le
  have h1 : t.num.natAbs ≤ t.den * (4 * (ℓ + 1)) :=
    num_le_mul_den ht0
      (by
        have hκleQ : (κ : ℚ) ≤ 4 := by exact_mod_cast hκle
        have hΛ1 : (P.Λ13h : ℚ) ≤ (ℓ + 1 : ℕ) := by
          exact_mod_cast (show (P.Λ13h : ℝ) ≤ ((ℓ + 1 : ℕ) : ℝ) by
            simpa [Nat.cast_add] using h.hΛ)
        have hprod : t ≤ (4 * (ℓ + 1) : ℕ) := by
          rw [ht]
          have h1' := mul_le_mul_of_nonneg_right hκleQ h.hΛ0
          have h2' := mul_le_mul_of_nonneg_left hΛ1 (by norm_num : (0 : ℚ) ≤ 4)
          have h3' : κ * P.Λ13h ≤ 4 * ((ℓ + 1 : ℕ) : ℚ) := h1'.trans h2'
          simpa [Nat.cast_mul] using h3'
        exact hprod)
  have h2 : t.den ≤ 2 ^ 32 := by
    rw [ht]
    calc (κ * P.Λ13h).den ≤ κ.den * P.Λ13h.den := den_mul_le
      _ ≤ 4 * 2 ^ 30 := Nat.mul_le_mul hκden (dyadic_den_le h.hdy)
      _ = 2 ^ 32 := by norm_num
  have htn : (t.num.toNat : ℤ) = t.num := Int.toNat_of_nonneg hnum0
  have hna : (t.num.natAbs : ℤ) = t.num := Int.natAbs_of_nonneg hnum0
  have hle : t.num.toNat ≤ 2 ^ 32 * (4 * (ℓ + 1)) := by
    have hz : t.num.natAbs ≤ 2 ^ 32 * (4 * (ℓ + 1)) :=
      h1.trans (Nat.mul_le_mul h2 le_rfl)
    have htn : (t.num.toNat : ℤ) = t.num := Int.toNat_of_nonneg hnum0
    have hna : (t.num.natAbs : ℤ) = t.num := Int.natAbs_of_nonneg hnum0
    omega
  exact hle.trans (by
    rw [← mul_assoc]
    rw [show (2 : ℕ) ^ 32 * 4 = 2 ^ 34 by norm_num [pow_succ]])

/-- `d ≤ 2^32` for `ttryC`, for `κ.den ≤ 4`. -/
theorem ttD_le (h : Coarse P ℓ) {κ : ℚ} (hκden : κ.den ≤ 4) : ttD P κ ≤ 2 ^ 32 := by
  unfold ttD ttT
  rw [neg_neg]
  calc (κ * P.Λ13h).den ≤ κ.den * P.Λ13h.den := den_mul_le
    _ ≤ 4 * 2 ^ 30 := Nat.mul_le_mul hκden (dyadic_den_le h.hdy)
    _ = 2 ^ 32 := by norm_num

/-- `an ≤ 2^(5ℓ+102)` for `ttryC`, for `0 < q` and `E ≤ 2^ℓ`. -/
theorem ttAn_le (h : Coarse P ℓ) (q E : ℕ) (hq : 0 < q) (hE : E ≤ 2 ^ ℓ) :
    ttAn P q E ≤ 2 ^ (5 * ℓ + 102) := by
  unfold ttAn
  have hc : ⌈(E : ℚ) ^ 2 / (31 * q)⌉₊ ≤ E ^ 2 := by
    have h1 : (E : ℚ) ^ 2 / (31 * q) ≤ (E ^ 2 : ℕ) := by
      have hq1 : (1 : ℚ) ≤ 31 * q := by
        have : (1 : ℚ) ≤ q := by exact_mod_cast hq
        nlinarith
      have h2 : (0 : ℚ) < 31 * q := by nlinarith
      rw [div_le_iff₀ h2]
      push_cast
      nlinarith [hq1, sq_nonneg (E : ℚ)]
    exact Nat.ceil_le.2 h1
  have hA1 : P.L1h.num + (P.L1h.den : ℤ) ≤ (2 ^ 31 * (ℓ + 1) : ℤ) := by
    have hnum0 : 0 ≤ P.L1h.num := by
      by_cases hz : P.L1h = 0
      · rw [hz]
        norm_num
      · exact (Rat.num_pos.2 (lt_of_le_of_ne h.hL10 (Ne.symm hz))).le
    have hL1' : (P.L1h : ℚ) ≤ (ℓ + 1 : ℕ) := by
      exact_mod_cast h.hL1
    have hnumNat : P.L1h.num.natAbs ≤ 2 ^ 30 * (ℓ + 1) :=
      dyadic_num_le (k := 30) (q := P.L1h) (r := ℓ + 1) h.hdyL1 h.hL10 hL1'
    have hnum : (P.L1h.num : ℤ) ≤ (2 ^ 30 * (ℓ + 1) : ℤ) := by
      have h1 : (P.L1h.num.natAbs : ℤ) ≤ (2 ^ 30 * (ℓ + 1) : ℤ) := by exact_mod_cast hnumNat
      rw [Int.natAbs_of_nonneg hnum0] at h1
      exact h1
    have hden : (P.L1h.den : ℤ) ≤ (2 ^ 30 : ℤ) := by
      exact_mod_cast (dyadic_den_le h.hdyL1)
    nlinarith
  have hA10 : 0 ≤ P.L1h.num + (P.L1h.den : ℤ) := by
    have hnum : 0 ≤ P.L1h.num := by
      by_cases hz : P.L1h = 0
      · rw [hz]
        norm_num
      · exact (Rat.num_pos.2 (lt_of_le_of_ne h.hL10 (Ne.symm hz))).le
    positivity
  have hval : ttAnZ P q E ≤ (2 ^ (5 * ℓ + 102) : ℤ) := by
    unfold ttAnZ
    calc 64 * (P.L1h.num + (P.L1h.den : ℤ)) ^ 3 * (⌈(E : ℚ) ^ 2 / (31 * q)⌉₊ : ℤ)
        ≤ 64 * (2 ^ 31 * (ℓ + 1) : ℤ) ^ 3 * (E ^ 2 : ℤ) := by
          have hA13 : (P.L1h.num + (P.L1h.den : ℤ)) ^ 3 ≤ (2 ^ 31 * (ℓ + 1) : ℤ) ^ 3 := by
            exact pow_le_pow_left₀ hA10 hA1 3
          have hcZ : (⌈(E : ℚ) ^ 2 / (31 * q)⌉₊ : ℤ) ≤ (E ^ 2 : ℤ) := by
            exact_mod_cast hc
          have h1 := mul_le_mul hA13 hcZ (by positivity : (0 : ℤ) ≤ (⌈(E : ℚ) ^ 2 / (31 * q)⌉₊ : ℤ))
            (by positivity : (0 : ℤ) ≤ (2 ^ 31 * (ℓ + 1) : ℤ) ^ 3)
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℤ) ≤ 64)
      _ ≤ 64 * (2 ^ 31 * (2 ^ (ℓ + 1) : ℤ)) ^ 3 * ((2 ^ ℓ : ℤ) ^ 2) := by
          have h1 : (2 ^ 31 * (ℓ + 1) : ℤ) ≤ 2 ^ 31 * (2 ^ (ℓ + 1) : ℤ) := by
            have hb : (ℓ + 1 : ℕ) ≤ 2 ^ (ℓ + 1) := (Nat.lt_two_pow_self (n := ℓ + 1)).le
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (by positivity : (0 : ℤ) ≤ 2 ^
                31)
          have h2 : (E ^ 2 : ℤ) ≤ ((2 ^ ℓ : ℤ) ^ 2) := by
            have hE2 : (E : ℤ) ^ 2 ≤ (2 ^ ℓ : ℤ) ^ 2 :=
              pow_le_pow_left₀ (by positivity : (0 : ℤ) ≤ E) (by exact_mod_cast hE) 2
            simpa using hE2
          have h13 : (2 ^ 31 * (ℓ + 1) : ℤ) ^ 3 ≤ (2 ^ 31 * (2 ^ (ℓ + 1) : ℤ)) ^ 3 := by
            exact pow_le_pow_left₀ (by positivity : (0 : ℤ) ≤ 2 ^ 31 * (ℓ + 1)) h1 3
          have h3 := mul_le_mul h13 h2 (by positivity : (0 : ℤ) ≤ (E ^ 2 : ℤ))
            (by positivity : (0 : ℤ) ≤ (2 ^ 31 * (2 ^ (ℓ + 1) : ℤ)) ^ 3)
          simpa [mul_assoc] using mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℤ) ≤ 64)
      _ ≤ (2 ^ (5 * ℓ + 102) : ℤ) := by
          have hpow : 64 * (2 ^ 31 * (2 ^ (ℓ + 1) : ℤ)) ^ 3 * ((2 ^ ℓ : ℤ) ^ 2) =
              (2 : ℤ) ^ (5 * ℓ + 102) := by
            rw [show (2 : ℤ) ^ 31 * (2 : ℤ) ^ (ℓ + 1) = (2 : ℤ) ^ (ℓ + 32) by
              rw [← pow_add]
              congr 1
              omega]
            rw [← pow_mul, ← pow_mul]
            rw [show (64 : ℤ) = (2 : ℤ) ^ 6 by norm_num]
            rw [← pow_add, ← pow_add]
            congr 1
            ring
          rw [hpow]
  have hval0 : 0 ≤ ttAnZ P q E := by
    unfold ttAnZ
    positivity
  rw [show ttAnZ P q E = ((ttAnZ P q E).natAbs : ℤ) by rw [Int.natAbs_of_nonneg hval0]]
  have hle : (ttAnZ P q E).natAbs ≤ 2 ^ (5 * ℓ + 102) := by
    have h1 : ((ttAnZ P q E).natAbs : ℤ) ≤ (2 ^ (5 * ℓ + 102) : ℤ) := by
      rw [Int.natAbs_of_nonneg hval0]
      exact hval
    exact_mod_cast h1
  exact hle

/-- `ad ≤ 2^93` for `ttryC`. -/
theorem ttAd_le (h : Coarse P ℓ) : ttAd P ≤ 2 ^ 93 := by
  unfold ttAd
  calc 7 * P.L1h.den ^ 3 ≤ 7 * (2 ^ 30) ^ 3 := by
        gcongr
        exact dyadic_den_le h.hdyL1
    _ = 7 * 2 ^ 90 := by norm_num [pow_mul]
    _ ≤ 2 ^ 93 := by norm_num

/-! ### `ExpBound` and `ScaleBound` at the coarse operand bound -/

/-- The bit bound of the series numerator of `eqEighthC`. -/
noncomputable def eqNumBits (ℓ : ℕ) : ℕ := (6 * ℓ + 18) + (10 * ℓ + 26) * (ℓ + 33) + (ℓ + 6)

/-- The bit bound of the series denominator of `eqEighthC`. -/
noncomputable def eqDenBits (ℓ : ℕ) : ℕ :=
  31 * (10 * ℓ + 26) + (ℓ + 6) * (10 * ℓ + 26) + (ℓ + 6)

/-- The bit bound of the series numerator of `ttryC`. -/
noncomputable def ttNumBits (ℓ : ℕ) : ℕ :=
  (8 * ℓ + 23) + (16 * ℓ + 35) * (ℓ + 36) + (ℓ + 7)

/-- The bit bound of the series denominator of `ttryC`. -/
noncomputable def ttDenBits (ℓ : ℕ) : ℕ :=
  33 * (16 * ℓ + 35) + (ℓ + 7) * (16 * ℓ + 35) + (ℓ + 7)

/-- `2^(ℓ+6) = 64 · 2^ℓ`. -/
theorem two_pow_add_six (ℓ : ℕ) : 2 ^ (ℓ + 6) = 64 * 2 ^ ℓ := by
  rw [pow_add]
  norm_num
  ring

/-- `2^(ℓ+7) = 128 · 2^ℓ`. -/
theorem two_pow_add_seven (ℓ : ℕ) : 2 ^ (ℓ + 7) = 128 * 2 ^ ℓ := by
  rw [pow_add]
  norm_num
  ring

/-- `2^k (ℓ+1) + 1 ≤ 2^(ℓ+k+2)`. -/
theorem two_pow_k_mul_succ_add_one_le {k ℓ : ℕ} (hk : 2 ≤ k) :
    2 ^ k * (ℓ + 1) + 1 ≤ 2 ^ (ℓ + k + 2) := by
  have h1 : 2 ^ k * (ℓ + 1) < 2 ^ k * 2 ^ (ℓ + 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self (n := ℓ + 1)) (by positivity : 0 < 2 ^ k)
  have h2 : 2 ^ k * 2 ^ (ℓ + 1) = 2 ^ (ℓ + k + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have h3 : 2 ^ (ℓ + k + 1) + 1 ≤ 2 ^ (ℓ + k + 2) := by
    have hx : 1 ≤ 2 ^ (ℓ + k + 1) := Nat.one_le_two_pow (n := ℓ + k + 1)
    calc 2 ^ (ℓ + k + 1) + 1 ≤ 2 ^ (ℓ + k + 1) + 2 ^ (ℓ + k + 1) := Nat.add_le_add_left hx _
      _ = 2 ^ (ℓ + k + 1) * 2 := by ring
      _ = 2 ^ (ℓ + k + 2) := by rw [← pow_succ]
  omega

/-- `10ℓ + 26 ≤ 2^(ℓ+6)`. -/
theorem ten_mul_add_le_two_pow_six (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 10 * ℓ + 26 ≤ 2 ^ (ℓ + 6) := by
  have h2l : ℓ ≤ 2 ^ ℓ := (Nat.lt_two_pow_self (n := ℓ)).le
  calc 10 * ℓ + 26 ≤ 64 * ℓ := by nlinarith [hℓ]
    _ ≤ 64 * 2 ^ ℓ := Nat.mul_le_mul_left 64 h2l
    _ = 2 ^ (ℓ + 6) := (two_pow_add_six ℓ).symm

/-- `16ℓ + 35 ≤ 2^(ℓ+7)`. -/
theorem sixteen_mul_add_le_two_pow_seven (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 16 * ℓ + 35 ≤ 2 ^ (ℓ + 7) := by
  have h2l : ℓ ≤ 2 ^ ℓ := (Nat.lt_two_pow_self (n := ℓ)).le
  calc 16 * ℓ + 35 ≤ 128 * ℓ := by nlinarith [hℓ]
    _ ≤ 128 * 2 ^ ℓ := Nat.mul_le_mul_left 128 h2l
    _ = 2 ^ (ℓ + 7) := (two_pow_add_seven ℓ).symm

set_option maxHeartbeats 4000000 in
/-- The series numerator of `eqEighthC` is below `2^eqNumBits`. -/
theorem eqNum_lt (h : Coarse P ℓ) :
    2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1) < 2 ^ eqNumBits ℓ := by
  set W := eqW P
  set n := eqN P
  have hc1 : eqC P + 1 ≤ 2 ^ (ℓ + 33) := by
    exact le_trans (Nat.add_le_add_right (eqC_le h) 1)
      (two_pow_k_mul_succ_add_one_le (k := 31) (ℓ := ℓ) (by norm_num))
  have hn1 : eqN P + 1 ≤ 2 ^ (ℓ + 6) := by
    exact le_trans (Nat.add_le_add_right (eqN_le h) 1) (ten_mul_add_le_two_pow_six ℓ h.hℓ)
  have hWb : 2 ^ eqW P ≤ 2 ^ (6 * ℓ + 18) := Nat.pow_le_pow_right (n := 2) (by norm_num) (eqW_le h)
  have hcb : (eqC P + 1) ^ eqN P ≤ 2 ^ ((ℓ + 33) * eqN P) :=
    FixedPoint.pow_le_two_pow hc1 (eqN P)
  have hxyz : (6 * ℓ + 18) + (ℓ + 33) * eqN P + (ℓ + 6) < eqNumBits ℓ := by
    unfold eqNumBits
    have hNlt : eqN P < 10 * ℓ + 26 := lt_of_le_of_lt (eqN_le h) (by omega : 10 * ℓ + 25 < 10 * ℓ +
        26)
    have h1 := mul_lt_mul_of_pos_left hNlt (by omega : 0 < ℓ + 33)
    have h2 : (6 * ℓ + 18) + (ℓ + 33) * eqN P + (ℓ + 6) <
        (6 * ℓ + 18) + (10 * ℓ + 26) * (ℓ + 33) + (ℓ + 6) := by
      simpa [mul_comm] using Nat.add_lt_add_right (Nat.add_lt_add_left h1 (6 * ℓ + 18)) (ℓ + 6)
    exact h2
  simpa only [W, n, eqW, eqN] using
    mul_lt_two_pow₃ (a := 2 ^ eqW P) (b := (eqC P + 1) ^ eqN P) (c := eqN P + 1)
      (x := 6 * ℓ + 18) (y := (ℓ + 33) * eqN P) (z := ℓ + 6) (E := eqNumBits ℓ)
      hWb hcb hn1 hxyz

set_option maxHeartbeats 4000000 in
/-- The series denominator of `eqEighthC` is below `2^eqDenBits`. -/
theorem eqDen_lt (h : Coarse P ℓ) :
    (eqD P + 1) ^ eqN P * (eqN P).factorial * (eqN P + 1) < 2 ^ eqDenBits ℓ := by
  have hn1 : eqN P + 1 ≤ 2 ^ (ℓ + 6) := by
    exact le_trans (Nat.add_le_add_right (eqN_le h) 1) (ten_mul_add_le_two_pow_six ℓ h.hℓ)
  have hd1 : eqD P + 1 ≤ 2 ^ 31 := by
    have h1 := eqD_le h
    have h2 : (2 : ℕ) ^ 30 + 1 ≤ 2 ^ 31 := by norm_num
    omega
  have hdb : (eqD P + 1) ^ eqN P ≤ 2 ^ (31 * eqN P) :=
    FixedPoint.pow_le_two_pow hd1 (eqN P)
  have hnb2 : eqN P ≤ 2 ^ (ℓ + 6) := le_trans (Nat.le_succ _) hn1
  have hfb : (eqN P).factorial ≤ 2 ^ ((ℓ + 6) * eqN P) := by
    calc (eqN P).factorial ≤ eqN P ^ eqN P := Nat.factorial_le_pow _
      _ ≤ 2 ^ ((ℓ + 6) * eqN P) := FixedPoint.pow_le_two_pow hnb2 (eqN P)
  have hxyz : 31 * eqN P + (ℓ + 6) * eqN P + (ℓ + 6) < eqDenBits ℓ := by
    unfold eqDenBits
    have hNlt : eqN P < 10 * ℓ + 26 := lt_of_le_of_lt (eqN_le h) (by omega : 10 * ℓ + 25 < 10 * ℓ +
        26)
    have h1 := mul_lt_mul_of_pos_left hNlt (by norm_num : 0 < 31)
    have h2 := mul_lt_mul_of_pos_left hNlt (by omega : 0 < ℓ + 6)
    have h3 : 31 * eqN P + (ℓ + 6) * eqN P < 31 * (10 * ℓ + 26) + (ℓ + 6) * (10 * ℓ + 26) :=
      add_lt_add h1 h2
    have h4 : 31 * eqN P + (ℓ + 6) * eqN P + (ℓ + 6) <
        31 * (10 * ℓ + 26) + (ℓ + 6) * (10 * ℓ + 26) + (ℓ + 6) :=
      Nat.add_lt_add_right h3 (ℓ + 6)
    exact h4
  exact mul_lt_two_pow₃ (a := (eqD P + 1) ^ eqN P) (b := (eqN P).factorial) (c := eqN P + 1)
    (x := 31 * eqN P) (y := (ℓ + 6) * eqN P) (z := ℓ + 6) (E := eqDenBits ℓ)
    hdb hfb hn1 hxyz

set_option maxHeartbeats 4000000 in
/-- The series numerator of `ttryC` is below `2^ttNumBits`, for `κ.num ≤ 11`, `κ.den ≤ 4`,
`κ ≥ 0`, `κ ≤ 4`. -/
theorem ttNum_lt (h : Coarse P ℓ) {κ : ℚ} (hκnum : κ.num.natAbs ≤ 11) (hκden : κ.den ≤ 4)
    (hκ0 : 0 ≤ κ) (hκle : (κ : ℝ) ≤ 4) :
    2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1) < 2 ^ ttNumBits ℓ := by
  have hc1 : ttC P κ + 1 ≤ 2 ^ (ℓ + 36) := by
    exact le_trans (Nat.add_le_add_right (ttC_le h hκnum hκden hκ0 hκle) 1)
      (two_pow_k_mul_succ_add_one_le (k := 34) (ℓ := ℓ) (by norm_num))
  have hn1 : ttN P κ + 1 ≤ 2 ^ (ℓ + 7) := by
    exact le_trans (Nat.add_le_add_right (ttN_le h hκle hκ0) 1)
      (sixteen_mul_add_le_two_pow_seven ℓ h.hℓ)
  have hWb : 2 ^ ttW P κ ≤ 2 ^ (8 * ℓ + 23) := Nat.pow_le_pow_right (n := 2) (by norm_num) (ttW_le
      h hκle hκ0)
  have hcb : (ttC P κ + 1) ^ ttN P κ ≤ 2 ^ ((ℓ + 36) * ttN P κ) :=
    FixedPoint.pow_le_two_pow hc1 (ttN P κ)
  have hxyz : (8 * ℓ + 23) + (ℓ + 36) * ttN P κ + (ℓ + 7) < ttNumBits ℓ := by
    unfold ttNumBits
    have hNlt : ttN P κ < 16 * ℓ + 35 := lt_of_le_of_lt (ttN_le h hκle hκ0) (by omega : 16 * ℓ + 34
        < 16 * ℓ + 35)
    have h1 := mul_lt_mul_of_pos_left hNlt (by omega : 0 < ℓ + 36)
    have h2 : (8 * ℓ + 23) + (ℓ + 36) * ttN P κ + (ℓ + 7) <
        (8 * ℓ + 23) + (16 * ℓ + 35) * (ℓ + 36) + (ℓ + 7) := by
      simpa [mul_comm] using Nat.add_lt_add_right (Nat.add_lt_add_left h1 (8 * ℓ + 23)) (ℓ + 7)
    exact h2
  exact mul_lt_two_pow₃ (a := 2 ^ ttW P κ) (b := (ttC P κ + 1) ^ ttN P κ) (c := ttN P κ + 1)
    (x := 8 * ℓ + 23) (y := (ℓ + 36) * ttN P κ) (z := ℓ + 7) (E := ttNumBits ℓ)
    hWb hcb hn1 hxyz

set_option maxHeartbeats 4000000 in
/-- The series denominator of `ttryC` is below `2^ttDenBits`. -/
theorem ttDen_lt (h : Coarse P ℓ) {κ : ℚ} (hκden : κ.den ≤ 4) (hκ0 : 0 ≤ κ)
    (hκle : (κ : ℝ) ≤ 4) :
    (ttD P κ + 1) ^ ttN P κ * (ttN P κ).factorial * (ttN P κ + 1) < 2 ^ ttDenBits ℓ := by
  have hn1 : ttN P κ + 1 ≤ 2 ^ (ℓ + 7) := by
    exact le_trans (Nat.add_le_add_right (ttN_le h hκle hκ0) 1)
      (sixteen_mul_add_le_two_pow_seven ℓ h.hℓ)
  have hd1 : ttD P κ + 1 ≤ 2 ^ 33 := by
    have h1 := ttD_le h hκden
    have h2 : (2 : ℕ) ^ 32 + 1 ≤ 2 ^ 33 := by norm_num
    omega
  have hdb : (ttD P κ + 1) ^ ttN P κ ≤ 2 ^ (33 * ttN P κ) :=
    FixedPoint.pow_le_two_pow hd1 (ttN P κ)
  have hnb2 : ttN P κ ≤ 2 ^ (ℓ + 7) := le_trans (Nat.le_succ _) hn1
  have hfb : (ttN P κ).factorial ≤ 2 ^ ((ℓ + 7) * ttN P κ) := by
    calc (ttN P κ).factorial ≤ ttN P κ ^ ttN P κ := Nat.factorial_le_pow _
      _ ≤ 2 ^ ((ℓ + 7) * ttN P κ) := FixedPoint.pow_le_two_pow hnb2 (ttN P κ)
  have hxyz : 33 * ttN P κ + (ℓ + 7) * ttN P κ + (ℓ + 7) < ttDenBits ℓ := by
    unfold ttDenBits
    have hNlt : ttN P κ < 16 * ℓ + 35 := lt_of_le_of_lt (ttN_le h hκle hκ0) (by omega : 16 * ℓ + 34
        < 16 * ℓ + 35)
    have h1 := mul_lt_mul_of_pos_left hNlt (by norm_num : 0 < 33)
    have h2 := mul_lt_mul_of_pos_left hNlt (by omega : 0 < ℓ + 7)
    have h3 : 33 * ttN P κ + (ℓ + 7) * ttN P κ < 33 * (16 * ℓ + 35) + (ℓ + 7) * (16 * ℓ + 35) :=
      add_lt_add h1 h2
    have h4 : 33 * ttN P κ + (ℓ + 7) * ttN P κ + (ℓ + 7) <
        33 * (16 * ℓ + 35) + (ℓ + 7) * (16 * ℓ + 35) + (ℓ + 7) :=
      Nat.add_lt_add_right h3 (ℓ + 7)
    exact h4
  exact mul_lt_two_pow₃ (a := (ttD P κ + 1) ^ ttN P κ) (b := (ttN P κ).factorial) (c := ttN P κ + 1)
    (x := 33 * ttN P κ) (y := (ℓ + 7) * ttN P κ) (z := ℓ + 7) (E := ttDenBits ℓ)
    hdb hfb hn1 hxyz

set_option maxHeartbeats 4000000 in
/-- **`ExpBound` of `eqEighthC`** at the coarse operand bound `E = 2^30 (B+1)²`. -/
theorem expBound_eqEighth_coarse {C : ℕ} (hC : 1 ≤ C) (h : Coarse P ℓ) :
    Primitives.ExpBound (eqW P) (eqC P) (eqD P) (eqN P) (operandE (operandB C ℓ)) := by
  set E := operandE (operandB C ℓ) with hE
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold eqD
    exact (2 * P.Λ13h).den_pos
  · have h1 : eqW P + 2 ≤ 6 * ℓ + 20 := by nlinarith [eqW_le h]
    have hlin : 6 * ℓ + 20 < operandE (operandB C ℓ) :=
      linear_lt_operandE hC h.hℓ (a := 6) (b := 20) (by norm_num) (by norm_num)
    exact le_trans h1 (le_of_lt (by simpa only [← hE] using hlin))
  · have h1 : eqC P < 2 ^ (ℓ + 32) := by
      have h2 : eqC P ≤ 2 ^ 31 * (ℓ + 1) := eqC_le h
      have h3 : 2 ^ 31 * (ℓ + 1) < 2 ^ 31 * 2 ^ (ℓ + 1) :=
        Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self (n := ℓ + 1)) (by norm_num : 0 < 2 ^ 31)
      have h4 : 2 ^ 31 * 2 ^ (ℓ + 1) = 2 ^ (ℓ + 32) := by rw [← pow_add]; congr 1; omega
      exact lt_of_lt_of_le (lt_of_le_of_lt h2 h3) h4.le
    have hElt : ℓ + 32 < E := by
      have hlin : 1 * ℓ + 32 < operandE (operandB C ℓ) :=
        linear_lt_operandE hC h.hℓ (a := 1) (b := 32) (by norm_num) (by norm_num)
      simpa only [one_mul, ← hE] using hlin
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_of_lt hElt))
  · have h1 : eqD P ≤ 2 ^ 30 := eqD_le h
    have hElt : 30 < E := by
      have hlin : 0 * ℓ + 30 < operandE (operandB C ℓ) :=
        linear_lt_operandE hC h.hℓ (a := 0) (b := 30) (by norm_num) (by norm_num)
      simpa only [zero_mul, zero_add, ← hE] using hlin
    exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) hElt)
  · have h1 : 2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1) < 2 ^ eqNumBits ℓ := eqNum_lt h
    have h2 : eqNumBits ℓ < E := by
      have h1 : eqNumBits ℓ = 10 * ℓ ^ 2 + 363 * ℓ + 882 := by unfold eqNumBits; ring
      rw [h1]
      simpa only [← hE] using quartic_lt_operandE hC h.hℓ (a := 10) (b := 363) (c := 882) (by
          norm_num) (by norm_num) (by norm_num)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_of_lt h2))
  · have h1 : (eqD P + 1) ^ eqN P * (eqN P).factorial * (eqN P + 1) < 2 ^ eqDenBits ℓ := eqDen_lt h
    have h2 : eqDenBits ℓ < E := by
      have h1 : eqDenBits ℓ = 10 * ℓ ^ 2 + 397 * ℓ + 968 := by unfold eqDenBits; ring
      rw [h1]
      simpa only [← hE] using quartic_lt_operandE hC h.hℓ (a := 10) (b := 397) (c := 968) (by
          norm_num) (by norm_num) (by norm_num)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_of_lt h2))


set_option maxHeartbeats 8000000 in
/-- **`ScaleBound` of `eqEighthC`** at the coarse operand bound `E = 2^30 (B+1)²`. -/
theorem scaleBound_eqEighth_coarse {C : ℕ} (hC : 1 ≤ C) (h : Coarse P ℓ) (q : ℕ)
    (hq : q ≤ P.N) :
    Primitives.ScaleBound (eqW P) (eqC P) (eqD P) (eqN P) (operandE (operandB C ℓ))
      (Nat.sqrt (q * 4 ^ (P.Plog + 4))) (8 * 2 ^ (P.Plog + 4)) := by
  set E := operandE (operandB C ℓ) with hE
  have han : Nat.sqrt (q * 4 ^ (P.Plog + 4)) ≤ 2 ^ (3 * ℓ + 8) := by
    have hPlog : P.Plog ≤ ℓ := h.hPlog
    have hpow : 4 ^ (P.Plog + 4) ≤ 4 ^ (ℓ + 4) := Nat.pow_le_pow_right (n := 4) (by norm_num) (by
        omega)
    have h1 : Nat.sqrt (q * 4 ^ (P.Plog + 4)) ≤ q * 4 ^ (P.Plog + 4) := Nat.sqrt_le_self _
    have h2 : q * 4 ^ (P.Plog + 4) ≤ 2 ^ ℓ * 4 ^ (P.Plog + 4) :=
      Nat.mul_le_mul_right (4 ^ (P.Plog + 4)) (le_trans hq h.hN)
    have h3 : 2 ^ ℓ * 4 ^ (P.Plog + 4) ≤ 2 ^ ℓ * 4 ^ (ℓ + 4) := Nat.mul_le_mul_left (2 ^ ℓ) hpow
    have h4 : 2 ^ ℓ * 4 ^ (ℓ + 4) = 2 ^ (3 * ℓ + 8) := by
      calc 2 ^ ℓ * 4 ^ (ℓ + 4) = 2 ^ ℓ * (2 ^ 2) ^ (ℓ + 4) := by norm_num
        _ = 2 ^ ℓ * 2 ^ (2 * (ℓ + 4)) := by rw [pow_mul]
        _ = 2 ^ (ℓ + 2 * (ℓ + 4)) := by rw [pow_add]
        _ = 2 ^ (3 * ℓ + 8) := by congr 1; ring
    exact le_trans (le_trans (le_trans h1 h2) h3) h4.le
  have had : 8 * 2 ^ (P.Plog + 4) ≤ 2 ^ (ℓ + 7) := by
    have hPlog : P.Plog ≤ ℓ := h.hPlog
    have hpow : 2 ^ (P.Plog + 4) ≤ 2 ^ (ℓ + 4) := Nat.pow_le_pow_right (n := 2) (by norm_num) (by
        omega)
    have h1 : 8 * 2 ^ (P.Plog + 4) ≤ 8 * 2 ^ (ℓ + 4) := Nat.mul_le_mul_left 8 hpow
    have h2 : 8 * 2 ^ (ℓ + 4) = 2 ^ (ℓ + 7) := by
      calc 8 * 2 ^ (ℓ + 4) = 2 ^ 3 * 2 ^ (ℓ + 4) := by norm_num
        _ = 2 ^ (3 + (ℓ + 4)) := (pow_add 2 3 (ℓ + 4)).symm
        _ = 2 ^ (ℓ + 7) := by congr 1; omega
    exact le_trans h1 h2.le
  have hprod : 2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1) < 2 ^ eqNumBits ℓ := eqNum_lt h
  have hsum : FixedPoint.expSum (eqW P) (eqC P) (eqD P) (eqN P) + 2 ^ eqW P ≤
      2 * (2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1)) := by
    have h1 := Primitives.expSum_le (eqW P) (eqC P) (eqD P) (eqN P)
    have h2 : 2 ^ eqW P ≤ 2 ^ eqW P * (eqC P + 1) ^ eqN P := by
      exact Nat.le_mul_of_pos_right (2 ^ eqW P) (pow_pos (by omega) _)
    have h3 : eqN P * (2 ^ eqW P * (eqC P + 1) ^ eqN P) ≤
        2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1) := by
      have hle : eqN P ≤ eqN P + 1 := Nat.le_succ _
      have h0 : 0 ≤ 2 ^ eqW P * (eqC P + 1) ^ eqN P := by positivity
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hle h0
    have h4 : FixedPoint.expSum (eqW P) (eqC P) (eqD P) (eqN P) ≤
        2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1) := h1.trans h3
    have h5 : 2 ^ eqW P ≤ 2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1) := by
      calc 2 ^ eqW P ≤ 2 ^ eqW P * (eqC P + 1) ^ eqN P := h2
        _ ≤ 2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1) := by
          exact Nat.le_mul_of_pos_right (2 ^ eqW P * (eqC P + 1) ^ eqN P) (by omega : 0 < eqN P + 1)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact expBound_eqEighth_coarse hC h
  · unfold eqN
    omega
  · exact Nat.succ_le_of_lt (by positivity : 0 < 8 * 2 ^ (P.Plog + 4))
  · have hlin : 3 * ℓ + 8 < operandE (operandB C ℓ) :=
      linear_lt_operandE hC h.hℓ (a := 3) (b := 8) (by norm_num) (by norm_num)
    have hElt : 3 * ℓ + 8 < E := by simpa only [← hE] using hlin
    exact lt_of_le_of_lt han (Nat.pow_lt_pow_right (by norm_num) hElt)
  · have hlin : ℓ + 7 < operandE (operandB C ℓ) := by
      simpa [one_mul] using linear_lt_operandE hC h.hℓ (a := 1) (b := 7) (by norm_num) (by norm_num)
    have hElt : ℓ + 7 < E := by simpa only [← hE] using hlin
    exact lt_of_le_of_lt had (Nat.pow_lt_pow_right (by norm_num) hElt)
  · have hle : Nat.sqrt (q * 4 ^ (P.Plog + 4)) *
        (FixedPoint.expSum (eqW P) (eqC P) (eqD P) (eqN P) + 2 ^ eqW P) ≤
        2 ^ (3 * ℓ + 8) * (2 * (2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1))) :=
      Nat.mul_le_mul han hsum
    have hlt : 2 ^ (3 * ℓ + 8) * (2 * (2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1))) <
        2 ^ E := by
      have h1 : 2 * (2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1)) <
          2 * 2 ^ eqNumBits ℓ := Nat.mul_lt_mul_of_pos_left hprod (by norm_num : 0 < 2)
      have h2 : 2 * 2 ^ eqNumBits ℓ = 2 ^ (eqNumBits ℓ + 1) := by
        rw [pow_succ]
        ring
      have h1' : 2 ^ (3 * ℓ + 8) * (2 * (2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1))) <
          2 ^ (3 * ℓ + 8) * (2 * 2 ^ eqNumBits ℓ) :=
        Nat.mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 ^ (3 * ℓ + 8))
      rw [h2] at h1'
      rw [← pow_add] at h1'
      have hbig : (3 * ℓ + 8) + (eqNumBits ℓ + 1) < E := by
        have h1 : eqNumBits ℓ = 10 * ℓ ^ 2 + 363 * ℓ + 882 := by unfold eqNumBits; ring
        have h2 : (3 * ℓ + 8) + (eqNumBits ℓ + 1) = 10 * ℓ ^ 2 + 366 * ℓ + 891 := by
          rw [h1]
          ring
        rw [h2]
        simpa only [← hE] using quartic_lt_operandE hC h.hℓ (a := 10) (b := 366) (c := 891)
          (by norm_num) (by norm_num) (by norm_num)
      exact lt_of_lt_of_le h1' (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_of_lt hbig))
    exact lt_of_le_of_lt hle hlt
  · have hle : 8 * 2 ^ (P.Plog + 4) *
        (FixedPoint.expSum (eqW P) (eqC P) (eqD P) (eqN P) + 2 ^ eqW P) ≤
        2 ^ (ℓ + 7) * (2 * (2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1))) :=
      Nat.mul_le_mul had hsum
    have hlt : 2 ^ (ℓ + 7) * (2 * (2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1))) <
        2 ^ E := by
      have h1 : 2 * (2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1)) <
          2 * 2 ^ eqNumBits ℓ := Nat.mul_lt_mul_of_pos_left hprod (by norm_num : 0 < 2)
      have h2 : 2 * 2 ^ eqNumBits ℓ = 2 ^ (eqNumBits ℓ + 1) := by
        rw [pow_succ]
        ring
      have h1' : 2 ^ (ℓ + 7) * (2 * (2 ^ eqW P * (eqC P + 1) ^ eqN P * (eqN P + 1))) <
          2 ^ (ℓ + 7) * (2 * 2 ^ eqNumBits ℓ) :=
        Nat.mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 ^ (ℓ + 7))
      rw [h2] at h1'
      rw [← pow_add] at h1'
      have hbig : (ℓ + 7) + (eqNumBits ℓ + 1) < E := by
        have h1 : eqNumBits ℓ = 10 * ℓ ^ 2 + 363 * ℓ + 882 := by unfold eqNumBits; ring
        have h2 : (ℓ + 7) + (eqNumBits ℓ + 1) = 10 * ℓ ^ 2 + 364 * ℓ + 890 := by
          rw [h1]
          ring
        rw [h2]
        simpa only [← hE] using quartic_lt_operandE hC h.hℓ (a := 10) (b := 364) (c := 890)
          (by norm_num) (by norm_num) (by norm_num)
      exact lt_of_lt_of_le h1' (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_of_lt hbig))
    exact lt_of_le_of_lt hle hlt

set_option maxHeartbeats 8000000 in
/-- **`ScaleBound` of `ttryC`** at the coarse operand bound `E = 2^30 (B+1)²`, for `κ.num ≤ 11`,
`κ.den ≤ 4`, `κ ≥ 0`, `κ ≤ 4`, `0 < q` and the trial-window value `E ≤ 2^ℓ`. -/
theorem scaleBound_ttry_coarse {C : ℕ} (hC : 1 ≤ C) (h : Coarse P ℓ) (q E : ℕ) (κ : ℚ)
    (hq : 0 < q) (hE : E ≤ 2 ^ ℓ) (hκnum : κ.num.natAbs ≤ 11) (hκden : κ.den ≤ 4)
    (hκ0 : 0 ≤ κ) (hκle : (κ : ℝ) ≤ 4) :
    Primitives.ScaleBound (ttW P κ) (ttC P κ) (ttD P κ) (ttN P κ) (operandE (operandB C ℓ))
      (ttAn P q E) (ttAd P) := by
  set Eb := operandE (operandB C ℓ) with hEb
  have han : ttAn P q E ≤ 2 ^ (5 * ℓ + 102) := ttAn_le h q E hq hE
  have had : ttAd P ≤ 2 ^ 93 := ttAd_le h
  have hprod : 2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1) < 2 ^ ttNumBits ℓ :=
    ttNum_lt h hκnum hκden hκ0 hκle
  have hsum : FixedPoint.expSum (ttW P κ) (ttC P κ) (ttD P κ) (ttN P κ) + 2 ^ ttW P κ ≤
      2 * (2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1)) := by
    have h1 := Primitives.expSum_le (ttW P κ) (ttC P κ) (ttD P κ) (ttN P κ)
    have h2 : 2 ^ ttW P κ ≤ 2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ := by
      exact Nat.le_mul_of_pos_right (2 ^ ttW P κ) (pow_pos (by omega) _)
    have h3 : ttN P κ * (2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ) ≤
        2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1) := by
      have hle : ttN P κ ≤ ttN P κ + 1 := Nat.le_succ _
      have h0 : 0 ≤ 2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ := by positivity
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hle h0
    have h4 : FixedPoint.expSum (ttW P κ) (ttC P κ) (ttD P κ) (ttN P κ) ≤
        2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1) := h1.trans h3
    have h5 : 2 ^ ttW P κ ≤ 2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1) := by
      calc 2 ^ ttW P κ ≤ 2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ := h2
        _ ≤ 2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1) := by
          exact Nat.le_mul_of_pos_right (2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ) (by omega : 0 < ttN
              P κ + 1)
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hE1 : Primitives.ExpBound (ttW P κ) (ttC P κ) (ttD P κ) (ttN P κ)
        (operandE (operandB C ℓ)) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold ttD ttT
        rw [neg_neg]
        exact (κ * P.Λ13h).den_pos
      · have h1 : ttW P κ + 2 ≤ 8 * ℓ + 25 := by
          have hw := ttW_le h hκle hκ0
          omega
        exact le_trans h1 (le_of_lt (by
          simpa only [← hEb] using linear_lt_operandE hC h.hℓ (a := 8) (b := 25) (by norm_num) (by
              norm_num)))
      · have h1 : ttC P κ < 2 ^ (ℓ + 35) := by
          have h2 : ttC P κ ≤ 2 ^ 34 * (ℓ + 1) := ttC_le h hκnum hκden hκ0 hκle
          have h3 : 2 ^ 34 * (ℓ + 1) < 2 ^ 34 * 2 ^ (ℓ + 1) :=
            Nat.mul_lt_mul_of_pos_left (Nat.lt_two_pow_self (n := ℓ + 1)) (by norm_num : 0 < 2 ^ 34)
          have h4 : 2 ^ 34 * 2 ^ (ℓ + 1) = 2 ^ (ℓ + 35) := by rw [← pow_add]; congr 1; omega
          exact lt_of_lt_of_le (lt_of_le_of_lt h2 h3) h4.le
        have hElt : ℓ + 35 < Eb := by
          simpa [one_mul, ← hEb] using linear_lt_operandE hC h.hℓ (a := 1) (b := 35) (by norm_num)
              (by norm_num)
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_of_lt hElt))
      · have h1 : ttD P κ ≤ 2 ^ 32 := ttD_le h hκden
        have hElt : 32 < Eb := by
          simpa [zero_mul, zero_add, ← hEb] using linear_lt_operandE hC h.hℓ (a := 0) (b := 32) (by
              norm_num) (by norm_num)
        exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) hElt)
      · have h1 : 2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1) < 2 ^ ttNumBits ℓ := hprod
        have h2 : ttNumBits ℓ < Eb := by
          have h1 : ttNumBits ℓ = 16 * ℓ ^ 2 + 620 * ℓ + 1290 := by unfold ttNumBits; ring
          rw [h1]
          simpa only [← hEb] using quartic_lt_operandE hC h.hℓ (a := 16) (b := 620) (c := 1290)
            (by norm_num) (by norm_num) (by norm_num)
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_of_lt h2))
      · have h1 : (ttD P κ + 1) ^ ttN P κ * (ttN P κ).factorial * (ttN P κ + 1) <
            2 ^ ttDenBits ℓ := ttDen_lt h hκden hκ0 hκle
        have h2 : ttDenBits ℓ < Eb := by
          have h1 : ttDenBits ℓ = 16 * ℓ ^ 2 + 676 * ℓ + 1407 := by unfold ttDenBits; ring
          rw [h1]
          simpa only [← hEb] using quartic_lt_operandE hC h.hℓ (a := 16) (b := 676) (c := 1407)
            (by norm_num) (by norm_num) (by norm_num)
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_of_lt h2))
    exact hE1
  · unfold ttN
    omega
  · unfold ttAd
    exact Nat.succ_le_of_lt (by positivity : 0 < 7 * P.L1h.den ^ 3)
  · have hlin : 5 * ℓ + 102 < operandE (operandB C ℓ) :=
      linear_lt_operandE hC h.hℓ (a := 5) (b := 102) (by norm_num) (by norm_num)
    have hElt : 5 * ℓ + 102 < Eb := by simpa only [← hEb] using hlin
    exact lt_of_le_of_lt han (Nat.pow_lt_pow_right (by norm_num) hElt)
  · have hlin : 93 < operandE (operandB C ℓ) := by
      simpa [zero_mul, zero_add] using linear_lt_operandE hC h.hℓ (a := 0) (b := 93) (by norm_num)
          (by norm_num)
    have hElt : 93 < Eb := by simpa only [← hEb] using hlin
    exact lt_of_le_of_lt had (Nat.pow_lt_pow_right (by norm_num) hElt)
  · have hle : ttAn P q E *
        (FixedPoint.expSum (ttW P κ) (ttC P κ) (ttD P κ) (ttN P κ) + 2 ^ ttW P κ) ≤
        2 ^ (5 * ℓ + 102) * (2 * (2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1))) :=
      Nat.mul_le_mul han hsum
    have hlt : 2 ^ (5 * ℓ + 102) * (2 * (2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1))) <
        2 ^ Eb := by
      have h1 : 2 * (2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1)) <
          2 * 2 ^ ttNumBits ℓ := Nat.mul_lt_mul_of_pos_left hprod (by norm_num : 0 < 2)
      have h2 : 2 * 2 ^ ttNumBits ℓ = 2 ^ (ttNumBits ℓ + 1) := by
        rw [pow_succ]
        ring
      have h1' : 2 ^ (5 * ℓ + 102) * (2 * (2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1))) <
          2 ^ (5 * ℓ + 102) * (2 * 2 ^ ttNumBits ℓ) :=
        Nat.mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 ^ (5 * ℓ + 102))
      rw [h2] at h1'
      rw [← pow_add] at h1'
      have hbig : (5 * ℓ + 102) + (ttNumBits ℓ + 1) < Eb := by
        have h1 : ttNumBits ℓ = 16 * ℓ ^ 2 + 620 * ℓ + 1290 := by unfold ttNumBits; ring
        have h2 : (5 * ℓ + 102) + (ttNumBits ℓ + 1) = 16 * ℓ ^ 2 + 625 * ℓ + 1393 := by
          rw [h1]
          ring
        rw [h2]
        simpa only [← hEb] using quartic_lt_operandE hC h.hℓ (a := 16) (b := 625) (c := 1393)
          (by norm_num) (by norm_num) (by norm_num)
      exact lt_of_lt_of_le h1' (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_of_lt hbig))
    exact lt_of_le_of_lt hle hlt
  · have hle : ttAd P *
        (FixedPoint.expSum (ttW P κ) (ttC P κ) (ttD P κ) (ttN P κ) + 2 ^ ttW P κ) ≤
        2 ^ 93 * (2 * (2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1))) :=
      Nat.mul_le_mul had hsum
    have hlt : 2 ^ 93 * (2 * (2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1))) <
        2 ^ Eb := by
      have h1 : 2 * (2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1)) <
          2 * 2 ^ ttNumBits ℓ := Nat.mul_lt_mul_of_pos_left hprod (by norm_num : 0 < 2)
      have h2 : 2 * 2 ^ ttNumBits ℓ = 2 ^ (ttNumBits ℓ + 1) := by
        rw [pow_succ]
        ring
      have h1' : 2 ^ 93 * (2 * (2 ^ ttW P κ * (ttC P κ + 1) ^ ttN P κ * (ttN P κ + 1))) <
          2 ^ 93 * (2 * 2 ^ ttNumBits ℓ) :=
        Nat.mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 ^ 93)
      rw [h2] at h1'
      rw [← pow_add] at h1'
      have hbig : 93 + (ttNumBits ℓ + 1) < Eb := by
        have h1 : ttNumBits ℓ = 16 * ℓ ^ 2 + 620 * ℓ + 1290 := by unfold ttNumBits; ring
        have h2 : 93 + (ttNumBits ℓ + 1) = 16 * ℓ ^ 2 + 620 * ℓ + 1384 := by
          rw [h1]
          ring
        rw [h2]
        simpa only [← hEb] using quartic_lt_operandE hC h.hℓ (a := 16) (b := 620) (c := 1384)
          (by norm_num) (by norm_num) (by norm_num)
      exact lt_of_lt_of_le h1' (Nat.pow_le_pow_right (n := 2) (by norm_num) (le_of_lt hbig))
    exact lt_of_le_of_lt hle hlt

/-! ### The `DetB` cost bounds -/

/-- The time coefficient of `eqEighthC` (units `C·E²`). -/
noncomputable def eqEighthTimeCoeff (P : Params) : ℕ :=
  (P.Plog + 4) + 2 + 5 * (lg P.N + 2 * (P.Plog + 4) + 2) +
    (2 * eqW P + 6 * eqN P + 3) + 1

/-- The time coefficient of `ttryC` (units `C·E²`). -/
noncomputable def ttryTimeCoeff (P : Params) (κ : ℚ) : ℕ :=
  14 + (2 * ttW P κ + 6 * ttN P κ + 3)

/-- The time coefficient of `eqTtryC` (units `C·E²`). -/
noncomputable def eqTtryTimeCoeff (P : Params) (κ : ℚ) : ℕ :=
  eqEighthTimeCoeff P + ttryTimeCoeff P κ + 1

/-- `⌈a/b⌉` by `divmod` and a conditional `add`, in time `2·C·E²`, space `5(E+1)+C·E`. -/
theorem detB_ceilDivNatC {a b E : ℕ} (hb0 : 0 < b) (hE : 2 ≤ E) (ha : (a : ℤ).natAbs < 2 ^ E)
    (hb : (b : ℤ).natAbs < 2 ^ E) :
    IntegerFactorization.Comp.DetB (ceilDivNatC prim a b hb0) ((⌈(a : ℚ) / b⌉₊ : ℕ))
      (2 * (prim.C * E ^ 2)) (5 * (E + 1) + prim.C * E) := by
  unfold ceilDivNatC
  by_cases hz : ((a : ℤ) / (b : ℤ), (a : ℤ) % (b : ℤ)).2 = 0
  · have hdet : IntegerFactorization.Comp.DetB (ceilDivNatC prim a b hb0)
        (((a : ℤ) / (b : ℤ)).toNat)
        (2 * (prim.C * E ^ 2)) (5 * (E + 1) + prim.C * E) := by
      unfold ceilDivNatC
      refine (prim.detB_divmod (by omega : (b : ℤ) ≠ 0) (by omega) ha hb).bind_le
        (t₂ := prim.C * E ^ 2) (s₂ := 0) ?_ ?_ ?_
      · dsimp only
        rw [if_pos hz]
        exact (IntegerFactorization.Comp.detB_pure (((a : ℤ) / (b : ℤ)).toNat)).mono
          (Nat.zero_le _) (Nat.zero_le _)
      · ring_nf; rfl
      · have h1 : ((a : ℤ) / (b : ℤ)).natAbs < 2 ^ E :=
          lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) ha
        have h2 : ((a : ℤ) % (b : ℤ)).natAbs < 2 ^ E := by
          have he := Int.emod_lt (a : ℤ) (by omega : (b : ℤ) ≠ 0)
          have hn := Int.emod_nonneg (a : ℤ) (by omega : (b : ℤ) ≠ 0)
          have h2' : ((a : ℤ) % (b : ℤ)).natAbs < (b : ℤ).natAbs := by
            have h2'' : (((a : ℤ) % (b : ℤ)).natAbs : ℤ) = (a : ℤ) % (b : ℤ) :=
                Int.natAbs_of_nonneg hn
            have h2''' : (((a : ℤ) % (b : ℤ)).natAbs : ℤ) < ((b : ℤ).natAbs : ℤ) := by
              rw [h2'']
              exact he
            exact_mod_cast h2'''
          exact lt_of_lt_of_le h2' hb.le
        have b1 := LapCost.bits_int_le h1
        have b2 := LapCost.bits_int_le h2
        change max (prim.C * E)
          (Sized.bits ((a : ℤ) / (b : ℤ)) + Sized.bits ((a : ℤ) % (b : ℤ)) + 0)
            ≤ 5 * (E + 1) + prim.C * E
        omega
    exact IntegerFactorization.Comp.DetB.of_out hdet (fun ω => out_ceilDivNatC prim a b hb0 ω)
  · have hdet : IntegerFactorization.Comp.DetB (ceilDivNatC prim a b hb0)
        (((a : ℤ) / (b : ℤ) + 1).toNat)
        (2 * (prim.C * E ^ 2)) (5 * (E + 1) + prim.C * E) := by
      unfold ceilDivNatC
      refine (prim.detB_divmod (by omega : (b : ℤ) ≠ 0) (by omega) ha hb).bind_le
        (t₂ := prim.C * E ^ 2) (s₂ := 3 * (E + 1) + prim.C * E) ?_ ?_ ?_
      · dsimp only
        rw [if_neg hz]
        refine (prim.detB_add (by omega : 1 ≤ E) (by
            exact lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) ha)
            (by
              have hE0 : E ≠ 0 := by omega
              exact Nat.one_lt_two_pow hE0)).bind_le
          (t₂ := 0) (s₂ := E + 1)
          ((IntegerFactorization.Comp.detB_pure (((a : ℤ) / (b : ℤ) + 1).toNat)).mono
            (Nat.zero_le _) (Nat.zero_le _)) ?_ ?_
        · exact (Nat.add_zero (prim.C * E ^ 2)).le
        · have hb' : Sized.bits ((a : ℤ) / (b : ℤ) + 1) ≤ 2 * E := by
            show (((a : ℤ) / (b : ℤ) + 1).natAbs).size + 1 ≤ 2 * E
            have h1 : ((a : ℤ) / (b : ℤ) + 1).natAbs ≤ 2 ^ E := by
              have h2 : ((a : ℤ) / (b : ℤ)).natAbs < 2 ^ E :=
                lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) ha
              have h2' : ((a : ℤ) / (b : ℤ)).natAbs + 1 ≤ 2 ^ E := by omega
              have h3 : ((a : ℤ) / (b : ℤ) + 1).natAbs ≤ ((a : ℤ) / (b : ℤ)).natAbs + 1 :=
                Int.natAbs_add_le _ _
              exact le_trans h3 h2'
            have h1' : ((a : ℤ) / (b : ℤ) + 1).natAbs < 2 ^ (E + 1) :=
              lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) (by omega))
            have h4 : (((a : ℤ) / (b : ℤ) + 1).natAbs).size ≤ E + 1 := Nat.size_le.2 h1'
            exact le_trans (Nat.add_le_add_right h4 1) (by omega : E + 2 ≤ 2 * E)
          change max (prim.C * E) (Sized.bits ((a : ℤ) / (b : ℤ) + 1) + (E + 1))
            ≤ 3 * (E + 1) + prim.C * E
          omega
      · ring_nf; rfl
      · have h1 : ((a : ℤ) / (b : ℤ)).natAbs < 2 ^ E :=
          lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) ha
        have h2 : ((a : ℤ) % (b : ℤ)).natAbs < 2 ^ E := by
          have he := Int.emod_lt (a : ℤ) (by omega : (b : ℤ) ≠ 0)
          have hn := Int.emod_nonneg (a : ℤ) (by omega : (b : ℤ) ≠ 0)
          have h2' : ((a : ℤ) % (b : ℤ)).natAbs < (b : ℤ).natAbs := by
            have h2'' : (((a : ℤ) % (b : ℤ)).natAbs : ℤ) = (a : ℤ) % (b : ℤ) :=
                Int.natAbs_of_nonneg hn
            have h2''' : (((a : ℤ) % (b : ℤ)).natAbs : ℤ) < ((b : ℤ).natAbs : ℤ) := by
              rw [h2'']
              exact he
            exact_mod_cast h2'''
          exact lt_of_lt_of_le h2' hb.le
        have b1 := LapCost.bits_int_le h1
        have b2 := LapCost.bits_int_le h2
        change max (prim.C * E)
          (Sized.bits ((a : ℤ) / (b : ℤ)) + Sized.bits ((a : ℤ) % (b : ℤ)) +
            (3 * (E + 1) + prim.C * E)) ≤ 5 * (E + 1) + prim.C * E
        omega
    exact IntegerFactorization.Comp.DetB.of_out hdet (fun ω => out_ceilDivNatC prim a b hb0 ω)

/-- The raw value of `eqEighthC`: the scaled ceiling expression. -/
noncomputable def eqEighthRaw (P : Params) (q : ℕ) : ℤ :=
  -((-( ((Nat.sqrt (q * 4 ^ (P.Plog + 4)) : ℕ) : ℤ) *
      ((FixedPoint.expSum (FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h))
        (2 * P.Λ13h).num.toNat (2 * P.Λ13h).den
        (FixedPoint.expM (2 * P.Λ13h) + FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h) + 2) : ℕ) : ℤ) ))
            /
    (((8 * 2 ^ (P.Plog + 4) : ℕ) : ℤ) * ((2 : ℤ) ^ FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h))))

lemma coeff_id5L {c K L : ℕ} (h : K + 2 + 5 * L ≤ c) :
    c - (K + 2 + 5 * L) + 5 * L = c - (K + 2) := by omega

lemma coeff_id1a {c K : ℕ} (h : K + 2 ≤ c) : c - (K + 2) + 1 = c - (K + 1) := by omega

lemma coeff_id1b {c K : ℕ} (h : K + 1 ≤ c) : c - (K + 1) + 1 = c - K := by omega

lemma coeff_idK {c K : ℕ} (h : K ≤ c) : c - K + K = c := by omega

/-- `⌈X/Y⌉` for `0 ≤ X < 2^E`, `0 < Y` stays below `2^E`. -/
lemma natAbs_negceil_lt {X Y : ℤ} {E : ℕ} (hX : 0 ≤ X) (hY : 0 < Y) (h : X < 2 ^ E) :
    (-((-X) / Y)).natAbs < 2 ^ E := by
  have h1 : -X ≤ (-X) / Y := Int.le_ediv_of_mul_le hY (by nlinarith)
  have h2 : (-X) / Y ≤ 0 := by
    rw [Int.ediv_le_iff_le_mul hY]; omega
  have h3 : ((2 : ℤ) ^ E) = ((2 ^ E : ℕ) : ℤ) := by push_cast; ring
  omega

set_option maxHeartbeats 8000000 in
/-- The chain of `eqEighthC` with its raw value `eqEighthRaw`. -/
theorem detB_eqEighthRaw {E : ℕ} (hE : 4 ≤ E) (P : Params) (q : ℕ)
    (hN : 1 ≤ P.N) (hqN : q ≤ P.N) (hΛ0 : 0 ≤ P.Λ13h) (hdy : IsDyadic 30 P.Λ13h)
    (hK : P.Plog + 8 ≤ E) (h2K : 2 * P.Plog + 10 ≤ E) (hq : q < 2 ^ E)
    (hL : (lg P.N + 2 * (P.Plog + 4) + 3) * 2 + 1 ≤ E)
    (hAL : ((q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4))) <
      2 ^ ((lg P.N + 2 * (P.Plog + 4) + 2) * 2))
    (hb : Primitives.ScaleBound (FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h)) (2 * P.Λ13h).num.toNat
      (2 * P.Λ13h).den (FixedPoint.expM (2 * P.Λ13h) + FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h) +
          2) E
      (Nat.sqrt (q * 4 ^ (P.Plog + 4))) (8 * 2 ^ (P.Plog + 4))) :
    IntegerFactorization.Comp.DetB (eqEighthC prim P q) (eqEighthRaw P q)
      (eqEighthTimeCoeff P * (prim.C * E ^ 2)) (30 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have hpK : ((2 : ℤ) ^ (P.Plog + 4)).natAbs < 2 ^ E := by
    rw [Primitives.two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hp2K : ((2 : ℤ) ^ (P.Plog + 4) * 2 ^ (P.Plog + 4)).natAbs < 2 ^ E := by
    rw [Int.natAbs_mul, Primitives.two_pow_natAbs, ← pow_add]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hqE : (q : ℤ).natAbs < 2 ^ E := by simpa using hq
  have hq4 : ((q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4))).natAbs < 2 ^ E := by
    have h0 : (0 : ℤ) ≤ (q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4)) := by positivity
    have : ((((q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4))).natAbs : ℕ) : ℤ) < ((2 ^ E : ℕ) : ℤ)
        := by
      rw [Int.natAbs_of_nonneg h0]; push_cast
      exact lt_of_lt_of_le hAL (pow_le_pow_right₀ (by norm_num) (by omega))
    exact_mod_cast this
  have hsqrtE : ((Nat.sqrt (q * 4 ^ (P.Plog + 4)) : ℕ) : ℤ).natAbs < 2 ^ E := by
    simpa using hb.anE
  have hsqrt : ((rootFloor 2 (((q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4)))).toNat : ℕ) : ℤ) =
      (Nat.sqrt (q * 4 ^ (P.Plog + 4)) : ℤ) := by
    rw [FixedPoint.rootFloor_two]
    congr 1
    have hcast : ((q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4))) = ((q * 4 ^ (P.Plog + 4) : ℕ) :
        ℤ) := by
      rw [show (4 : ℕ) ^ (P.Plog + 4) = 2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4) by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring]
      push_cast
      ring
    rw [hcast, Int.toNat_natCast]
  have hr : ((rootFloor 2 (((q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4)))).toNat : ℕ)) =
      Nat.sqrt (q * 4 ^ (P.Plog + 4)) := by exact_mod_cast hsqrt
  have hrE : ((rootFloor 2 (((q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4)))).toNat : ℕ) :
      ℤ).natAbs < 2 ^ E := by
    rw [hsqrt]; exact hsqrtE
  have hpKtoNat : ((2 : ℤ) ^ (P.Plog + 4)).toNat = 2 ^ (P.Plog + 4) := by
    rw [show ((2 : ℤ) ^ (P.Plog + 4)) = ((2 ^ (P.Plog + 4) : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  unfold eqEighthC
  refine (prim.detB_pow2C (E := E) (P.Plog + 4) (by omega)).bind_le
    (t₂ := (1 + 1 + 5 * (lg P.N + 2 * (P.Plog + 4) + 2) + (2 * eqW P + 6 * eqN P + 3)) * (prim.C *
        E ^ 2))
    (s₂ := 15 * (E + 1) + prim.C * E) ?_ ?_ ?_
  · try dsimp only
    refine (prim.detB_mul hE1 hpK hpK).bind_le
      (t₂ := (1 + 5 * (lg P.N + 2 * (P.Plog + 4) + 2) + (2 * eqW P + 6 * eqN P + 3)) * (prim.C * E
          ^ 2))
      (s₂ := 14 * (E + 1) + prim.C * E) ?_ ?_ ?_
    · try dsimp only
      refine (prim.detB_mul hE1 hqE hp2K).bind_le
        (t₂ := (5 * (lg P.N + 2 * (P.Plog + 4) + 2) + (2 * eqW P + 6 * eqN P + 3)) * (prim.C * E ^
            2))
        (s₂ := 13 * (E + 1) + prim.C * E) ?_ ?_ ?_
      · try dsimp only
        refine (prim.detB_rootFloorC (k := 2) (by norm_num) (by positivity) hAL (by omega)).bind_le
          (t₂ := (2 * eqW P + 6 * eqN P + 3) * (prim.C * E ^ 2))
          (s₂ := 12 * (E + 1) + prim.C * E) ?_ ?_ ?_
        · try dsimp only
          rw [hr, Int.toNat_natCast, hpKtoNat]
          exact prim.detB_expScaleCeilC hb false
        · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
        · have := LapCost.bits_int_le hrE; omega
      · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
      · have := LapCost.bits_int_le hq4; omega
    · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
    · have := LapCost.bits_int_le hp2K; omega
  · unfold eqEighthTimeCoeff; nlinarith [Nat.zero_le (prim.C * E ^ 2)]
  · have := LapCost.bits_int_le hpK; omega
set_option maxHeartbeats 8000000 in
/-- **`eqEighthC`**: value `eqEighth`, time `eqEighthTimeCoeff · C·E²`, space `30(E+1)+C·E`. -/
theorem detB_eqEighthC {E : ℕ} (hE : 4 ≤ E) (P : Params) (q : ℕ)
    (hN : 1 ≤ P.N) (hqN : q ≤ P.N) (hΛ0 : 0 ≤ P.Λ13h) (hdy : IsDyadic 30 P.Λ13h)
    (hK : P.Plog + 8 ≤ E) (h2K : 2 * P.Plog + 10 ≤ E) (hq : q < 2 ^ E)
    (hL : (lg P.N + 2 * (P.Plog + 4) + 3) * 2 + 1 ≤ E)
    (hAL : ((q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4))) <
      2 ^ ((lg P.N + 2 * (P.Plog + 4) + 2) * 2))
    (hb : Primitives.ScaleBound (FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h)) (2 * P.Λ13h).num.toNat
      (2 * P.Λ13h).den (FixedPoint.expM (2 * P.Λ13h) + FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h) +
          2) E
      (Nat.sqrt (q * 4 ^ (P.Plog + 4))) (8 * 2 ^ (P.Plog + 4))) :
    IntegerFactorization.Comp.DetB (eqEighthC prim P q) ((eqEighth P.Plog P.Λ13h q : ℕ) : ℤ)
      (eqEighthTimeCoeff P * (prim.C * E ^ 2)) (30 * (E + 1) + prim.C * E) := by
  exact IntegerFactorization.Comp.DetB.of_out
    (detB_eqEighthRaw prim hE P q hN hqN hΛ0 hdy hK h2K hq hL hAL hb)
    (fun ω => out_eqEighthC prim P q hN hqN hΛ0 hdy ω)

set_option maxHeartbeats 8000000 in
/-- The value `eqEighth` is below `2^E` under the operand bounds. -/
theorem eqEighth_lt_two_pow (prim : Primitives) {E : ℕ} (hE : 4 ≤ E) (P : Params) (q : ℕ)
    (hN : 1 ≤ P.N) (hqN : q ≤ P.N) (hΛ0 : 0 ≤ P.Λ13h) (hdy : IsDyadic 30 P.Λ13h)
    (hK : P.Plog + 8 ≤ E) (h2K : 2 * P.Plog + 10 ≤ E) (hq : q < 2 ^ E)
    (hL : (lg P.N + 2 * (P.Plog + 4) + 3) * 2 + 1 ≤ E)
    (hAL : ((q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4))) <
      2 ^ ((lg P.N + 2 * (P.Plog + 4) + 2) * 2))
    (hb : Primitives.ScaleBound (FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h)) (2 * P.Λ13h).num.toNat
      (2 * P.Λ13h).den (FixedPoint.expM (2 * P.Λ13h) + FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h) +
          2) E
      (Nat.sqrt (q * 4 ^ (P.Plog + 4))) (8 * 2 ^ (P.Plog + 4))) :
    ((eqEighth P.Plog P.Λ13h q : ℕ) : ℤ).natAbs < 2 ^ E := by
  have hraw := detB_eqEighthRaw prim hE P q hN hqN hΛ0 hdy hK h2K hq hL hAL hb
  have heq : eqEighthRaw P q = ((eqEighth P.Plog P.Λ13h q : ℕ) : ℤ) :=
    Option.some.inj ((hraw.out fun _ => false).symm.trans
      (out_eqEighthC prim P q hN hqN hΛ0 hdy _))
  rw [← heq]
  unfold eqEighthRaw
  have hnum := hb.num
  have hX : ((Nat.sqrt (q * 4 ^ (P.Plog + 4)) : ℕ) : ℤ) *
      ((FixedPoint.expSum (FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h))
        (2 * P.Λ13h).num.toNat (2 * P.Λ13h).den
        (FixedPoint.expM (2 * P.Λ13h) + FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h) + 2) : ℕ) : ℤ)
      < 2 ^ E := by
    have h1 := lt_of_le_of_lt
      (Nat.mul_le_mul_left (Nat.sqrt (q * 4 ^ (P.Plog + 4))) (Nat.le_add_right
        (FixedPoint.expSum (FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h))
          (2 * P.Λ13h).num.toNat (2 * P.Λ13h).den
          (FixedPoint.expM (2 * P.Λ13h) + FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h) + 2))
        (2 ^ FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h)))) hnum
    exact_mod_cast h1
  exact natAbs_negceil_lt (by positivity) (by positivity) hX

set_option maxHeartbeats 8000000 in
/-- **`eFunC`**: value `P.Efun q`, time `(eqEighthTimeCoeff+1) · C·E²`, space `30(E+1)+C·E`. -/
theorem detB_eFunC {E : ℕ} (hE : 4 ≤ E) (P : Params) (q : ℕ)
    (hN : 1 ≤ P.N) (hqN : q ≤ P.N) (hΛ0 : 0 ≤ P.Λ13h) (hdy : IsDyadic 30 P.Λ13h)
    (hK : P.Plog + 8 ≤ E) (h2K : 2 * P.Plog + 10 ≤ E) (hq : q < 2 ^ E)
    (hL : (lg P.N + 2 * (P.Plog + 4) + 3) * 2 + 1 ≤ E)
    (hAL : ((q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4))) <
      2 ^ ((lg P.N + 2 * (P.Plog + 4) + 2) * 2))
    (hb : Primitives.ScaleBound (FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h)) (2 * P.Λ13h).num.toNat
      (2 * P.Λ13h).den (FixedPoint.expM (2 * P.Λ13h) + FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h) +
          2) E
      (Nat.sqrt (q * 4 ^ (P.Plog + 4))) (8 * 2 ^ (P.Plog + 4))) :
    IntegerFactorization.Comp.DetB (eFunC prim P q) (P.Efun q)
      ((eqEighthTimeCoeff P + 1) * (prim.C * E ^ 2)) (30 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have hc := detB_eqEighthC prim hE P q hN hqN hΛ0 hdy hK h2K hq hL hAL hb
  have he := eqEighth_lt_two_pow prim hE P q hN hqN hΛ0 hdy hK h2K hq hL hAL hb
  have h8 : ((8 : ℤ)).natAbs < 2 ^ E := by
    have : (2 : ℕ) ^ 4 ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE
    show 8 < 2 ^ E
    omega
  have h8e : ((8 : ℤ) * ((eqEighth P.Plog P.Λ13h q : ℕ) : ℤ)).natAbs < 2 ^ (E + 3) := by
    rw [Int.natAbs_mul, pow_add]
    have : ((8 : ℤ)).natAbs = 8 := rfl
    rw [this]
    omega
  refine IntegerFactorization.Comp.DetB.of_out
    (v := ((8 : ℤ) * ((eqEighth P.Plog P.Λ13h q : ℕ) : ℤ)).toNat) ?_
    (fun ω => out_eFunC prim P q hN hqN hΛ0 hdy ω)
  unfold eFunC
  refine hc.bind_le (t₂ := prim.C * E ^ 2) (s₂ := 2 * (E + 1) + prim.C * E) ?_ ?_ ?_
  · refine (prim.detB_mul hE1 h8 he).bind_le (t₂ := 0) (s₂ := 0)
      (IntegerFactorization.Comp.detB_pure _) ?_ ?_
    · omega
    · have := LapCost.bits_int_le h8e
      omega
  · unfold eqEighthTimeCoeff
    nlinarith [Nat.zero_le (prim.C * E ^ 2)]
  · have := LapCost.bits_int_le he
    omega
set_option maxHeartbeats 8000000 in
/-- **`ttryC`**: value `ttryVal`, time `ttryTimeCoeff · C·E²`, space `40(E+1)+C·E`. The hypothesis
`31 q < 2^E` is the operand bound the `ceilDivNatC` divisor `31 q` needs, exactly as the sibling
`detB_*` theorems carry the operand bounds their primitive steps need. -/
theorem detB_ttryC {E : ℕ} (hE : 5 ≤ E) (P : Params) (q : ℕ) (κ : ℚ) (Eval : ℕ)
    (hq0 : q ≠ 0) (h31 : 31 * q < 2 ^ E) (hEval : 0 < Eval) (hL1 : 0 < P.L1h) (hΛ : 0 < P.Λ13h) (hκ
        : 0 < κ)
    (hE2 : (((Eval : ℤ) * (Eval : ℤ)).toNat) = Eval ^ 2)
    (hEvalE : (Eval : ℤ).natAbs < 2 ^ E)
    (hEval2 : ((Eval : ℤ) * (Eval : ℤ)).natAbs < 2 ^ E)
    (hqE : (q : ℤ).natAbs < 2 ^ E)
    (hA1 : (P.L1h.num + (P.L1h.den : ℤ)).natAbs < 2 ^ E)
    (hden : (P.L1h.den : ℤ).natAbs < 2 ^ E)
    (hc : ((⌈(Eval : ℚ) ^ 2 / (31 * q)⌉₊ : ℕ) : ℤ).natAbs < 2 ^ E)
    (h64 : (64 * (P.L1h.num + (P.L1h.den : ℤ)) ^ 3).natAbs < 2 ^ E)
    (han : (64 * (P.L1h.num + (P.L1h.den : ℤ)) ^ 3 * (⌈(Eval : ℚ) ^ 2 / (31 * q)⌉₊ : ℤ)).natAbs < 2
        ^ E)
    (had : (7 * (P.L1h.den : ℤ) ^ 3).natAbs < 2 ^ E)
    (hpowA1 : ∀ j ≤ 3, ((P.L1h.num + (P.L1h.den : ℤ)) ^ j).natAbs < 2 ^ E)
    (hpowden : ∀ j ≤ 3, ((P.L1h.den : ℤ) ^ j).natAbs < 2 ^ E)
    (hb : Primitives.ScaleBound (ttW P κ) (ttC P κ) (ttD P κ) (ttN P κ) E (ttAn P q Eval) (ttAd P))
        :
    IntegerFactorization.Comp.DetB (ttryC prim P q κ Eval) (ttryVal P.L1h P.Λ13h Eval q κ)
      (ttryTimeCoeff P κ * (prim.C * E ^ 2)) (40 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have hE5 : (2 : ℕ) ^ 5 ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hE
  have hnum0 : 0 < P.L1h.num := Rat.num_pos.2 hL1
  have hden0 : (0 : ℤ) < (P.L1h.den : ℤ) := by exact_mod_cast P.L1h.den_pos
  have hnumE : P.L1h.num.natAbs < 2 ^ E := by omega
  have hA1pos : (1 : ℤ) ≤ P.L1h.num + (P.L1h.den : ℤ) := by omega
  have hA13pos : (1 : ℤ) ≤ (P.L1h.num + (P.L1h.den : ℤ)) ^ 3 := one_le_pow₀ hA1pos
  have h64E : (64 : ℤ).natAbs < 2 ^ E := by
    have h := h64
    show 64 < 2 ^ E
    omega
  have h7E : (7 : ℤ).natAbs < 2 ^ E := by show 7 < 2 ^ E; omega
  have h31E : (31 : ℤ).natAbs < 2 ^ E := by show 31 < 2 ^ E; omega
  have hqz : ((31 : ℤ) * (q : ℤ)).natAbs < 2 ^ E := by
    have : ((31 : ℤ) * (q : ℤ)) = ((31 * q : ℕ) : ℤ) := by push_cast; ring
    rw [this, Int.natAbs_natCast]; exact h31
  have hqpos : (0 : ℤ) < 31 * (q : ℤ) := by
    have : 0 < q := Nat.pos_of_ne_zero hq0
    omega
  have hcn : ⌈(Eval : ℚ) ^ 2 / (31 * q)⌉₊ < 2 ^ E := by simpa using hc
  have hEsq : ((Eval ^ 2 : ℕ) : ℤ).natAbs < 2 ^ E := by
    rw [Int.natAbs_natCast]
    have : ((Eval : ℤ) * (Eval : ℤ)).natAbs = Eval ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; ring
    rw [← this]; exact hEval2
  have h31n : (((31 * q : ℕ) : ℤ)).natAbs < 2 ^ E := by
    rw [Int.natAbs_natCast]; exact h31
  have hcv : ⌈((Eval ^ 2 : ℕ) : ℚ) / ((31 * q : ℕ) : ℚ)⌉₊ = ⌈(Eval : ℚ) ^ 2 / (31 * q)⌉₊ := by
    push_cast; rfl
  have hceil := (detB_ceilDivNatC prim (a := Eval ^ 2) (b := 31 * q) (by omega) (by omega)
    hEsq h31n).of_eq hcv
  have hadnat : (7 * (P.L1h.den : ℤ) ^ 3).toNat = ttAd P := by
    unfold ttAd
    rw [show (7 * (P.L1h.den : ℤ) ^ 3) = ((7 * P.L1h.den ^ 3 : ℕ) : ℤ) by push_cast; ring]
    exact Int.toNat_natCast _
  have hfits := hb.fits true
  obtain ⟨-, -, -, -, -, hanX, hadY, hY0⟩ := hfits
  simp only [↓reduceIte] at hanX hadY hY0
  refine IntegerFactorization.Comp.DetB.of_out
    (v := (-((-(((ttAn P q Eval : ℕ) : ℤ) * (2 : ℤ) ^ ttW P κ)) /
      (((ttAd P : ℕ) : ℤ) * ((FixedPoint.expSum (ttW P κ) (ttC P κ) (ttD P κ) (ttN P κ) : ℕ) :
          ℤ)))).toNat)
    ?_ (fun ω => out_ttryC prim P q κ Eval hq0 hEval hL1 hΛ hκ ω)
  unfold ttryC
  rw [dif_neg hq0]
  refine (prim.detB_mul hE1 hEvalE hEvalE).bind_le
    (t₂ := (13 + (2 * ttW P κ + 6 * ttN P κ + 3)) * (prim.C * E ^ 2))
    (s₂ := 20 * (E + 1) + prim.C * E) ?_ ?_ ?_
  · try dsimp only
    refine (prim.detB_mul hE1 h31E hqE).bind_le
      (t₂ := (12 + (2 * ttW P κ + 6 * ttN P κ + 3)) * (prim.C * E ^ 2))
      (s₂ := 19 * (E + 1) + prim.C * E) ?_ ?_ ?_
    · try dsimp only
      rw [dif_pos hqpos, hE2]
      refine hceil.bind_le
        (t₂ := (10 + (2 * ttW P κ + 6 * ttN P κ + 3)) * (prim.C * E ^ 2))
        (s₂ := 18 * (E + 1) + prim.C * E) ?_ ?_ ?_
      · try dsimp only
        refine (prim.detB_add hE1 hnumE hden).bind_le
          (t₂ := (9 + (2 * ttW P κ + 6 * ttN P κ + 3)) * (prim.C * E ^ 2))
          (s₂ := 17 * (E + 1) + prim.C * E) ?_ ?_ ?_
        · try dsimp only
          refine (prim.detB_powC _ 3 hE1 hA1 hpowA1).bind_le
            (t₂ := (6 + (2 * ttW P κ + 6 * ttN P κ + 3)) * (prim.C * E ^ 2))
            (s₂ := 16 * (E + 1) + prim.C * E) ?_ ?_ ?_
          · try dsimp only
            refine (prim.detB_powC _ 3 hE1 hden hpowden).bind_le
              (t₂ := (3 + (2 * ttW P κ + 6 * ttN P κ + 3)) * (prim.C * E ^ 2))
              (s₂ := 15 * (E + 1) + prim.C * E) ?_ ?_ ?_
            · try dsimp only
              refine (prim.detB_mul hE1 h64E (hpowA1 3 le_rfl)).bind_le
                (t₂ := (2 + (2 * ttW P κ + 6 * ttN P κ + 3)) * (prim.C * E ^ 2))
                (s₂ := 14 * (E + 1) + prim.C * E) ?_ ?_ ?_
              · try dsimp only
                refine (prim.detB_mul hE1 h64 hc).bind_le
                  (t₂ := (1 + (2 * ttW P κ + 6 * ttN P κ + 3)) * (prim.C * E ^ 2))
                  (s₂ := 13 * (E + 1) + prim.C * E) ?_ ?_ ?_
                · try dsimp only
                  refine (prim.detB_mul hE1 h7E (hpowden 3 le_rfl)).bind_le
                    (t₂ := (2 * ttW P κ + 6 * ttN P κ + 3) * (prim.C * E ^ 2))
                    (s₂ := 12 * (E + 1) + prim.C * E) ?_ ?_ ?_
                  · try dsimp only
                    rw [hadnat]
                    refine (prim.detB_expScaleCeilC hb true).bind_le (t₂ := 0) (s₂ := 0)
                      (IntegerFactorization.Comp.detB_pure _) ?_ ?_
                    · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
                    · have hXlt : ((ttAn P q Eval : ℕ) : ℤ) * 2 ^ ttW P κ < 2 ^ E := by
                        have h0 : (0 : ℤ) ≤ ((ttAn P q Eval : ℕ) : ℤ) * 2 ^ ttW P κ := by positivity
                        have h1 : ((((ttAn P q Eval : ℕ) : ℤ) * 2 ^ ttW P κ).natAbs : ℤ) < ((2 ^ E
                            : ℕ) : ℤ) := by
                          exact_mod_cast hanX
                        rw [Int.natAbs_of_nonneg h0] at h1
                        exact_mod_cast h1
                      have hTb := natAbs_negceil_lt (by positivity) hY0 hXlt
                      have := LapCost.bits_int_le hTb
                      simp only [↓reduceIte]
                      omega
                  · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
                  · have := LapCost.bits_int_le had; omega
                · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
                · have := LapCost.bits_int_le han; omega
              · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
              · have := LapCost.bits_int_le h64; omega
            · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
            · have := LapCost.bits_int_le (hpowden 3 le_rfl); omega
          · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
          · have := LapCost.bits_int_le (hpowA1 3 le_rfl); omega
        · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
        · have := LapCost.bits_int_le hA1; omega
      · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
      · have := LapCost.bits_nat_le hcn; omega
    · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
    · have := LapCost.bits_int_le hqz; omega
  · unfold ttryTimeCoeff
    nlinarith [Nat.zero_le (prim.C * E ^ 2)]
  · have := LapCost.bits_int_le hEval2; omega

set_option maxHeartbeats 8000000 in
/-- **`eqTtryC`**: value `(P.Efun q, P.TtryQ q κ)`, time `eqTtryTimeCoeff · C·E²`,
space `42(E+1)+C·E`. -/
theorem detB_eqTtryC {E : ℕ} (hE : 5 ≤ E) (P : Params) (q : ℕ) (κ : ℚ)
    (hN : 1 ≤ P.N) (hqN : q ≤ P.N) (hΛ0 : 0 ≤ P.Λ13h) (hdy : IsDyadic 30 P.Λ13h)
    (hK : P.Plog + 8 ≤ E) (h2K : 2 * P.Plog + 10 ≤ E) (hq : q < 2 ^ E)
    (hL : (lg P.N + 2 * (P.Plog + 4) + 3) * 2 + 1 ≤ E)
    (hAL : ((q : ℤ) * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4))) <
      2 ^ ((lg P.N + 2 * (P.Plog + 4) + 2) * 2))
    (hbE : Primitives.ScaleBound (FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h)) (2 * P.Λ13h).num.toNat
      (2 * P.Λ13h).den (FixedPoint.expM (2 * P.Λ13h) + FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h) +
          2) E
      (Nat.sqrt (q * 4 ^ (P.Plog + 4))) (8 * 2 ^ (P.Plog + 4)))
    (hq0 : q ≠ 0) (hEfun : 0 < P.Efun q) (hL1 : 0 < P.L1h) (hΛ : 0 < P.Λ13h) (hκ : 0 < κ)
    (hEfunE : P.Efun q < 2 ^ E) (hTE : P.TtryQ q κ < 2 ^ E)
    (hT2 : (((P.Efun q : ℤ) * (P.Efun q : ℤ)).toNat) = P.Efun q ^ 2)
    (hEfun2 : ((P.Efun q : ℤ) * (P.Efun q : ℤ)).natAbs < 2 ^ E)
    (hA1 : (P.L1h.num + (P.L1h.den : ℤ)).natAbs < 2 ^ E)
    (hden : (P.L1h.den : ℤ).natAbs < 2 ^ E)
    (hc : ((⌈(P.Efun q : ℚ) ^ 2 / (31 * q)⌉₊ : ℕ) : ℤ).natAbs < 2 ^ E)
    (h64 : (64 * (P.L1h.num + (P.L1h.den : ℤ)) ^ 3).natAbs < 2 ^ E)
    (han : (64 * (P.L1h.num + (P.L1h.den : ℤ)) ^ 3 * (⌈(P.Efun q : ℚ) ^ 2 / (31 * q)⌉₊ : ℤ)).natAbs
        < 2 ^ E)
    (had : (7 * (P.L1h.den : ℤ) ^ 3).natAbs < 2 ^ E)
    (hpowA1 : ∀ j ≤ 3, ((P.L1h.num + (P.L1h.den : ℤ)) ^ j).natAbs < 2 ^ E)
    (hpowden : ∀ j ≤ 3, ((P.L1h.den : ℤ) ^ j).natAbs < 2 ^ E)
    (hTb : Primitives.ScaleBound (ttW P κ) (ttC P κ) (ttD P κ) (ttN P κ) E (ttAn P q (P.Efun q))
        (ttAd P)) :
    IntegerFactorization.Comp.DetB (eqTtryC prim P q κ) (P.Efun q, P.TtryQ q κ)
      (eqTtryTimeCoeff P κ * (prim.C * E ^ 2)) (42 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by omega
  have hhd := detB_eFunC prim (E := E) (by omega) P q hN hqN hΛ.le hdy hK h2K hq hL hAL hbE
  have h31 : 31 * q < 2 ^ E := by
    have h16 : (16 : ℤ) ≤ 2 ^ (P.Plog + 4) := by
      calc (16 : ℤ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (P.Plog + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h256 : (256 : ℤ) ≤ 2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4) := by nlinarith
    have hq0' : (0 : ℤ) ≤ q := by positivity
    have h1 : ((31 : ℤ) * q) ≤ q * (2 ^ (P.Plog + 4) * 2 ^ (P.Plog + 4)) := by nlinarith
    have h2 : (2 : ℤ) ^ ((lg P.N + 2 * (P.Plog + 4) + 2) * 2) ≤ 2 ^ E :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have : ((31 * q : ℕ) : ℤ) < ((2 ^ E : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hEfunZ : ((P.Efun q : ℕ) : ℤ).natAbs < 2 ^ E := by simpa using hEfunE
  have hqE : (q : ℤ).natAbs < 2 ^ E := by simpa using hq
  have htt := detB_ttryC prim (E := E) hE P q κ (P.Efun q) hq0 h31 hEfun hL1 hΛ hκ hT2
    hEfunZ hEfun2 hqE hA1 hden hc h64 han had hpowA1 hpowden hTb
  have hTv : ttryVal P.L1h P.Λ13h (P.Efun q) q κ < 2 ^ E := by
    unfold Params.TtryQ at hTE; exact hTE
  refine IntegerFactorization.Comp.DetB.of_out
    (v := (P.Efun q, ttryVal P.L1h P.Λ13h (P.Efun q) q κ)) ?_
    (fun ω => out_eqTtryC prim P q κ hN hqN hΛ hdy hq0 hEfun hL1 hκ ω)
  unfold eqTtryC
  refine hhd.bind_le (t₂ := ttryTimeCoeff P κ * (prim.C * E ^ 2))
    (s₂ := 41 * (E + 1) + prim.C * E) ?_ ?_ ?_
  · try dsimp only
    refine htt.bind_le (t₂ := 0) (s₂ := 0) (IntegerFactorization.Comp.detB_pure _) ?_ ?_
    · nlinarith [Nat.zero_le (prim.C * E ^ 2)]
    · have := LapCost.bits_nat_le hTv; omega
  · unfold eqTtryTimeCoeff
    nlinarith [Nat.zero_le (prim.C * E ^ 2)]
  · have := LapCost.bits_nat_le hEfunE; omega
/-! ### The unit counts of the descent -/

/-- The time of `eqTtryC` in units `V`: `800(ℓ+1)·2⁶⁴(B+1)²` for `B = (C+3)·16ℓ²`. -/
noncomputable def unitTime (C ℓ : ℕ) : ℕ :=
  800 * (ℓ + 1) * (2 ^ 64 * ((C + 3) * (16 * ℓ ^ 2) + 1) ^ 2)

/-- The space of `eqTtryC` in units `V`: `85·E` for `E = 2^30(B+1)²`, `B = (C+3)·16ℓ²`. -/
noncomputable def unitSpace (C ℓ : ℕ) : ℕ :=
  85 * operandE (operandB C ℓ)

end EqTtry

theorem Params.Efun_pos {P : Params} {q : ℕ} (hq : 1 ≤ q) : 0 < P.Efun q := by
  have hs : (0 : ℚ) < sqrtDy (P.Plog + 4) q := by
    unfold sqrtDy
    have : 0 < Nat.sqrt (q * 4 ^ (P.Plog + 4)) :=
      Nat.sqrt_pos.2 (Nat.mul_pos hq ((by positivity)))
    positivity
  have he : (0 : ℚ) < FixedPoint.expDy (P.Plog + 2) (2 * P.Λ13h) := by
    unfold FixedPoint.expDy
    split
    · have : 0 < FixedPoint.expSum (FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h))
          |2 * P.Λ13h|.num.toNat |2 * P.Λ13h|.den
          (FixedPoint.expM (2 * P.Λ13h) + FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h) + 2) :=
        lt_of_lt_of_le (Nat.two_pow_pos _) (FixedPoint.two_pow_le_expSum (by omega))
      positivity
    · have : 0 < FixedPoint.expSum (FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h))
          |2 * P.Λ13h|.num.toNat |2 * P.Λ13h|.den
          (FixedPoint.expM (2 * P.Λ13h) + FixedPoint.expW (P.Plog + 2) (2 * P.Λ13h) + 2) :=
        lt_of_lt_of_le (Nat.two_pow_pos _) (FixedPoint.two_pow_le_expSum (by omega))
      positivity
  have : 0 < eqEighth P.Plog P.Λ13h q := Nat.ceil_pos.2 (mul_pos (div_pos hs (by norm_num)) he)
  unfold Params.Efun
  omega

namespace DescCtx

variable (X : DescCtx) (prim : Primitives)

/-- `E_q` and `T_try(q, κ)` from the §2.1 primitives (Lemma 2.8; `κ` is the rational `2` or
`11/4` of Definition 4.5, `Params.TtryQ`). -/
noncomputable def eqTtryC (q : ℕ) (κ : ℚ) : Comp (ℕ × ℕ) :=
  EqTtry.eqTtryC prim X.C.P q κ

theorem ok_eqTtryC (q : ℕ) (κ : ℚ) : (X.eqTtryC prim q κ).Ok := by
  unfold eqTtryC
  exact EqTtry.ok_eqTtryC prim X.C.P q κ

theorem out_eqTtryC (q : ℕ) (κ : ℚ) (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hqN : q ≤ X.C.N) (hq : q ≠ 0) (hE : 0 < X.C.P.Efun q) (hκ : 0 < κ) (ω : ℕ → Bool) :
    (X.eqTtryC prim q κ).out ω = some (X.C.P.Efun q, X.C.P.TtryQ q κ) := by
  unfold eqTtryC
  have hN : 1 ≤ X.C.P.N := by have := hP.four_le_N; omega
  have hL1 : 0 < X.C.P.L1h := by
    have h := (abs_le.1 hP.L1h_err).1
    have h2 : (2⁻¹ : ℝ) ^ 25 ≤ 1 := by norm_num
    have : (0:ℝ) < (X.C.P.L1h:ℝ) := by nlinarith [hL.logN]
    exact_mod_cast this
  have hΛ : 0 < X.C.P.Λ13h := by
    have h := (abs_le.1 hP.Λ13h_err).1
    have : (0:ℝ) < (X.C.P.Λ13h:ℝ) := by nlinarith [hL.lam]
    exact_mod_cast this
  exact EqTtry.out_eqTtryC prim X.C.P q κ hN hqN hΛ hP.dyadic.2.2.1 hq hE hL1 hκ ω

end DescCtx

end IntegerFactorization
