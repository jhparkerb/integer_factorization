module

public import IntegerFactorization.Sec6.CharCost
public import IntegerFactorization.Sec6.CharStep2
public import IntegerFactorization.Sec6.LapSamplerCost

@[expose] public section

/-!
# Expected time and space of the capped `I_ch` sampler and of the `L_ch` draws (Lemma 5.1(3))

Proof of Lemma 5.1(3) (PDF p. 42): "Each sample therefore needs expected `O(d ln x_ch)
≤ L_N(1/3, 0.6)` proposals, giving total expected time `≤ L_N(1/3, 7)`". The count is by the
expected number of proposals, not by the cap `⌈exp(2Λ̂_{1/3})⌉` (the cap times the cost of a
proposal would give `L_N(1/3, 8)`).

* `Comp.expTime_capLoop_props`: the capped loop's expected time is at most `E[proposal]` times
  `∑_{k<T} rᵏ`, the expected number of proposals (`r` = probability of a rejection; the `k`-th
  proposal runs only after `k` rejections, on fresh coins).
* `Comp.ebnd_capLoop`: the same with the space of the loop (state + one proposal).
* `Primitives.chDraw_props_le`: for the `I_ch` sampler, `∑_{k<T_out} rᵏ ≤ 16 d ln x_ch` (from
  `1 − r ≥ |I_ch| q q′ ≥ |I_ch|/(4Kd)` and `|I_ch| ≥ x_ch/(4 ln x_ch)`).
* `Comp.ebnd_iidDraw`: `L` i.i.d. draws, expected time `L · E[draw]`, space the list of draws
  plus one draw.
-/

namespace IntegerFactorization

open Polynomial MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp
open FlPoly

theorem lg_two_pow (k : ℕ) : lg (2 ^ k) = k + 1 := by
  unfold lg; rw [Nat.size_pow]; omega

namespace Comp

variable {α : Type}

open Classical in
/-- The passes of the capped loop from a state: from `some none` (no proposal accepted yet) the
expected time is `≤ t ∑_{k<T} rᵏ`, from a finished state it is `0`. -/
theorem expTime_iterate_capPass_le [Sized α] {prop : Comp (Option (Option α))} (hp : prop.Meas)
    {t : ℝ≥0∞} (ht : prop.expTime ≤ t) :
    ∀ (T : ℕ) (s : Option (Option α)),
      (iterate (capPass prop) (List.replicate T ()) s).expTime ≤
        if s = some none then
          t * ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k else 0
  | 0, s => by rw [List.replicate_zero, iterate_nil, expTime_pure]; exact zero_le
  | T + 1, s => by
    classical
    rw [List.replicate_succ, expTime_iterate_cons _ (meas_capPass hp)]
    have ih := expTime_iterate_capPass_le hp ht T
    rcases s with _ | _ | a
    · -- a timeout is kept at no cost
      rw [show capPass prop () none = pure none from rfl, expTime_pure, zero_add]
      simp only [if_neg (show (none : Option (Option α)) ≠ some none by simp)]
      refine le_of_le_of_eq (lintegral_mono (g := fun _ => 0) fun ω => ?_) lintegral_zero
      simp only [pure, Option.elim_some]
      simpa using ih none
    · rw [show capPass prop () (some none) = prop from rfl, if_pos rfl]
      calc prop.expTime + ∫⁻ ω, (prop ω).elim 0
            (fun p => (iterate (capPass prop) (List.replicate T ()) p.1).expTime) ∂coinMeasure
          ≤ t + ∫⁻ ω, (prop.out ω).elim 0
            (fun v => if v = some none then
              t * ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k else 0)
              ∂coinMeasure := by
            refine add_le_add ht ?_
            rw [lintegral_elim_fst prop
              (fun v => (iterate (capPass prop) (List.replicate T ()) v).expTime)]
            refine lintegral_mono fun ω => ?_
            rcases prop.out ω with _ | v
            · exact le_rfl
            · exact ih v
        _ = t + t * ∑ k ∈ Finset.range T,
              prop.outProb (· = some none) ^ k * prop.outProb (· = some none) := by
            rw [lintegral_out_ite hp, mul_assoc, Finset.sum_mul]
        _ = t * ∑ k ∈ Finset.range (T + 1), prop.outProb (· = some none) ^ k := by
            rw [Finset.sum_range_succ', pow_zero, mul_add, mul_one, add_comm]
            congr 1
            simp only [pow_succ]
    · rw [show capPass prop () (some (some a)) = pure (some (some a)) from rfl, expTime_pure,
        zero_add]
      simp only [if_neg (show (some (some a) : Option (Option α)) ≠ some none by simp)]
      refine le_of_le_of_eq (lintegral_mono (g := fun _ => 0) fun ω => ?_) lintegral_zero
      simp only [pure, Option.elim_some]
      simpa using ih (some (some a))

/-- **The capped loop's expected time by the expected number of proposals** (PDF p. 42: "Each
sample therefore needs expected `O(d ln x_ch)` proposals"): `E[capLoop T prop] ≤ E[prop] ·
∑_{k<T} rᵏ`, `∑_{k<T} rᵏ` being the expected number of proposals run (`r` = probability that a
proposal is rejected). -/
theorem expTime_capLoop_props [Sized α] (T : ℕ) {prop : Comp (Option (Option α))}
    (hp : prop.Meas) {t : ℝ≥0∞} (ht : prop.expTime ≤ t) :
    (capLoop T prop).expTime ≤ t * ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k := by
  rw [capLoop, expTime_bind (meas_iterate _ (meas_capPass hp) _ _) fun _ => meas_pure _]
  simp only [expTime_pure]
  have h0 : ∀ ω, ((iterate (capPass prop) (List.replicate T ()) (some none)) ω).elim 0
      (fun p => (0 : ℝ≥0∞)) = 0 := fun ω => by
    rcases iterate (capPass prop) (List.replicate T ()) (some none) ω <;> rfl
  simp only [h0, lintegral_zero, add_zero]
  simpa using expTime_iterate_capPass_le hp ht T (some none)

/-- **The capped loop with its space**: a proposal with expected time `≤ e`, space `≤ sp` and
results of `≤ B` bits (`B ≥ 2`); the loop's state is one result, overwritten by each proposal. -/
theorem ebnd_capLoop [Sized α] (T : ℕ) {prop : Comp (Option (Option α))} {e : ℝ≥0∞} {sp B : ℕ}
    (hp : prop.EBnd e sp (fun o => Sized.bits o ≤ B)) (hB : 2 ≤ B) :
    (capLoop T prop).EBnd (e * ∑ k ∈ Finset.range T, prop.outProb (· = some none) ^ k) (B + sp)
      (fun o => Sized.bits o ≤ B) := by
  have hloop := ebnd_iterate (step := capPass prop) (meas_capPass hp.1) (fun _ => True)
    (fun _ s => Sized.bits s ≤ B) (fun _ => e) (B + sp) T (fun zs x s _ _ hs => by
      refine ⟨sp, Nat.add_le_add_right hs _, ?_⟩
      rcases s with _ | _ | a
      · exact (ebnd_pure (Q := fun s => Sized.bits s ≤ B) hs).mono zero_le (Nat.zero_le _)
          fun _ h => h
      · exact hp
      · exact (ebnd_pure (Q := fun s => Sized.bits s ≤ B) hs).mono zero_le (Nat.zero_le _)
          fun _ h => h)
    (List.replicate T ()) [] (some none) (fun _ _ => trivial) (by simp)
    (by show 1 + (1 + 0) ≤ B; omega)
  refine ⟨meas_capLoop hp.1 T, expTime_capLoop_props T hp.1 hp.2.1, fun ω => ?_⟩
  have hb := (hloop.bind (fun _ => meas_pure _) (b := B) (e₂ := 0) (s₂ := 0)
    (R := fun o : Option α => Sized.bits o ≤ B) fun s hs => ⟨hs,
      ebnd_pure (Q := fun o : Option α => Sized.bits o ≤ B) (a := s.join) (by
      rcases s with _ | _ | a
      · exact hs
      · show 1 + 0 ≤ B; omega
      · show 1 + Sized.bits a ≤ B
        have : 1 + (1 + Sized.bits a) ≤ B := hs
        omega)⟩).2.2 ω
  obtain ⟨x, k, h1, h2, h3⟩ := hb
  exact ⟨x, k, h1, h2, h3.trans (by exact_mod_cast max_le le_rfl (by omega))⟩

/-- **`L` i.i.d. draws** (`iidDraw`, Definition 6.1 Step 2, PDF p. 45) from a capped sampler of
expected time `≤ e`, space `≤ sp`, samples of `≤ B` bits: expected time `≤ L e`, space
`≤ 2 + L B + sp + B + 1` (the list of draws so far, plus one draw). -/
theorem ebnd_iidDraw {s : Comp (Option α)} [Sized α] {e : ℝ≥0∞} {sp B : ℕ}
    (hs : s.EBnd e sp (fun o => ∀ a, o = some a → Sized.bits a ≤ B)) (L : ℕ) :
    (iidDraw s L).EBnd (L * e) (2 + L * B + (sp + (1 + B))) (fun _ => True) := by
  set I : List Unit → Option (List α) → Prop := fun zs st =>
    st = none ∨ ∃ l, st = some l ∧ l.length = zs.length ∧ ∀ a ∈ l, Sized.bits a ≤ B
  have hbits : ∀ zs st, zs.length < L + 1 → I zs st → Sized.bits st ≤ 2 + L * B := by
    rintro zs st hz (rfl | ⟨l, rfl, hl, hb⟩)
    · show 1 + 0 ≤ _; omega
    · have := List.sum_le_length_nsmul (l.map Sized.bits) B (by
        intro y hy; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; exact hb a ha)
      simp only [List.length_map, smul_eq_mul] at this
      show 1 + ((l.map Sized.bits).sum + 1) ≤ _
      have : l.length * B ≤ L * B := Nat.mul_le_mul_right _ (by omega)
      omega
  have hloop := ebnd_iterate (step := iidPass s) (meas_iidPass hs.1) (fun _ => True) I
    (fun _ => e) (2 + L * B + (sp + (1 + B))) L (fun zs x st _ hz hI => by
      refine ⟨sp + (1 + B), Nat.add_le_add_right (hbits zs st (by omega) hI) _, ?_⟩
      rcases hI with rfl | ⟨l, rfl, hl, hb⟩
      · exact (ebnd_pure (Q := I (x :: zs)) (Or.inl rfl)).mono zero_le (Nat.zero_le _)
          fun _ h => h
      · refine (hs.bind (fun _ => meas_pure _) (b := 1 + B) (e₂ := 0) (s₂ := 0)
          (R := I (x :: zs)) fun o ho => ⟨?_, ebnd_pure ?_⟩).mono (by simp)
          (max_le (by omega) (by omega)) fun _ h => h
        · rcases o with _ | a
          · show 1 + 0 ≤ _; omega
          · show 1 + Sized.bits a ≤ _; have := ho a rfl; omega
        · rcases o with _ | a
          · exact Or.inl rfl
          · refine Or.inr ⟨l ++ [a], rfl, by simp [hl], fun b hb' => ?_⟩
            rcases List.mem_append.1 hb' with h | h
            · exact hb b h
            · simp at h; subst h; exact ho _ rfl)
    (List.replicate L ()) [] (some []) (fun _ _ => trivial) (by simp)
    (Or.inr ⟨[], rfl, rfl, by simp⟩)
  unfold iidDraw
  refine (hloop.bind (fun _ => meas_pure _) (b := 2 + L * B) (e₂ := 0) (s₂ := 0)
    fun st hst => ⟨hbits _ st (by simp) hst, ebnd_pure trivial⟩).mono ?_ (max_le le_rfl (by omega))
    fun _ h => h
  simp

/-- A deterministic bound is an expected-cost bound. -/
theorem DetB.ebnd {α : Type} [Sized α] {c : Comp α} {v : α} {t s : ℕ} (h : DetB c v t s)
    (hm : c.Meas) : c.EBnd (t : ℝ≥0∞) s (· = v) :=
  ⟨hm, (expTime_le_of_time_le h.time).trans (by simp), fun ω => by
    obtain ⟨q, hq, -, hqs⟩ := h.eq_some ω
    exact ⟨v, q, hq, rfl, hqs⟩⟩

end Comp

namespace Primitives

variable (prim : Primitives)

/-- A member `(ℓ, s)` of `I_ch` (`s < ℓ ≤ x_ch`) is stored in `≤ 2 lg x_ch + 2` bits. -/
theorem bits_IchF_le {N xch : ℕ} {f : ℤ[X]} {x : ℕ × ℕ} (hx : x ∈ IchF N xch f) :
    Sized.bits x ≤ 2 * lg xch + 2 := by
  unfold IchF at hx
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Finset.mem_range] at hx
  have h1 : x.1.size ≤ lg xch := (Nat.size_le_size hx.1.1.2).trans (le_max_right _ _)
  have h2 : x.2.size ≤ lg xch := (Nat.size_le_size hx.1.2.le).trans (le_max_right _ _)
  show (x.1.size + 1) + (x.2.size + 1) ≤ _
  omega

/-- **The bounds of the character draw** (`chBoundsC`): `2^{K_ch − 1}` by `pow2C` and its
successor by `add`, on `E = K_ch + 2` bits: time `≤ E · C E²`, space `≤ 2E + 2 + C E`. -/
theorem detB_chBoundsC (P : Params) :
    Comp.DetB (prim.chBoundsC P)
      (2 ^ (P.Kch - 1), (if P.Kch = 0 then 0 else 2 ^ (P.Kch - 1)) + 1)
      ((P.Kch + 2) * (prim.C * (P.Kch + 2) ^ 2)) (2 * (P.Kch + 2) + 2 + prim.C * (P.Kch + 2)) := by
  set E := P.Kch + 2 with hE
  have hk : P.Kch - 1 + 2 ≤ E := by omega
  have hpow : ((2 : ℤ) ^ (P.Kch - 1)).natAbs < 2 ^ E := by
    rw [Int.natAbs_pow]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h0 : ((if P.Kch = 0 then 0 else (2 : ℤ) ^ (P.Kch - 1))).natAbs < 2 ^ E := by
    split_ifs
    · simp
    · exact hpow
  have h1 : ((1 : ℤ)).natAbs < 2 ^ E := by
    simpa using Nat.one_lt_two_pow (show E ≠ 0 by omega)
  have hsum : ((if P.Kch = 0 then 0 else (2 : ℤ) ^ (P.Kch - 1)) + 1).natAbs < 2 ^ E := by
    split_ifs
    · simpa using Nat.one_lt_two_pow (show E ≠ 0 by omega)
    · have h2 : (2 : ℕ) ^ (P.Kch - 1) + 1 < 2 ^ E := by
        have : 2 ^ E = 4 * 2 ^ P.Kch := by rw [hE]; ring
        have h3 : 2 ^ (P.Kch - 1) ≤ 2 ^ P.Kch := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 : 1 ≤ 2 ^ P.Kch := Nat.one_le_two_pow
        omega
      have : ((2 : ℤ) ^ (P.Kch - 1) + 1).natAbs = 2 ^ (P.Kch - 1) + 1 := by
        have : ((2 : ℤ) ^ (P.Kch - 1) + 1) = (((2 ^ (P.Kch - 1) + 1 : ℕ)) : ℤ) := by push_cast; ring
        rw [this, Int.natAbs_natCast]
      rw [this]; exact h2
  have hpw := prim.detB_pow2C (P.Kch - 1) hk
  have hadd := prim.detB_add (a := if P.Kch = 0 then 0 else 2 ^ (P.Kch - 1)) (b := 1)
    (by omega) h0 h1
  have hb := LapCost.bits_int_le hpow
  have hb2 := LapCost.bits_int_le hsum
  have hinner := hadd.bind
    (f := fun hp : ℤ => (Comp.pure ((2 : ℤ) ^ (P.Kch - 1), hp) : Comp (ℤ × ℤ)))
    (w := (2 ^ (P.Kch - 1), (if P.Kch = 0 then 0 else 2 ^ (P.Kch - 1)) + 1)) (Comp.detB_pure _)
  have hall := hpw.bind
    (f := fun h : ℤ => (prim.add (if P.Kch = 0 then 0 else h) 1).run >>=ᶜ fun hp =>
      (Comp.pure (h, hp) : Comp (ℤ × ℤ))) hinner
  unfold chBoundsC
  refine hall.mono ?_ ?_
  · have : (P.Kch - 1) * (prim.C * E ^ 2) + (prim.C * E ^ 2 + 0) ≤ E * (prim.C * E ^ 2) := by
      have : (P.Kch - 1 + 1) * (prim.C * E ^ 2) ≤ E * (prim.C * E ^ 2) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
    exact this
  · have e1 : Sized.bits (hpw.out |> fun _ => (2 : ℤ) ^ (P.Kch - 1)) ≤ E + 1 := hb
    have e2 : Sized.bits (((if P.Kch = 0 then 0 else (2 : ℤ) ^ (P.Kch - 1)) + 1 : ℤ)) ≤ E + 1 := hb2
    show max _ (Sized.bits ((2 : ℤ) ^ (P.Kch - 1)) + max _ _) ≤ _
    omega

/-- **The capped `I_ch` sampler at the bounds** (Lemma 5.1(3), PDF pp. 41–42): expected time
`≤ E[proposal] · ∑_{k<T_out} rᵏ` (the expected number of proposals), space `≤ 2 lg x_ch + 4 + S`
(one result and one proposal), samples of `≤ 2 lg x_ch + 2` bits; for a proposal of expected time
`≤ e` and space `≤ S` (`ebnd_chProp`). -/
theorem ebnd_chDrawAt (P : Params) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    {e : ℝ≥0∞} {S : ℕ} (hp : (prim.chPropAt P (Tcz P) (repZ f)).EBnd e S (fun _ => True)) :
    (prim.chDrawAt P f).EBnd (e * ∑ k ∈ Finset.range (P.Tout),
        (prim.chPropAt P (Tcz P) (repZ f)).outProb (· = some none) ^ k)
      (2 * lg P.xch + 4 + S) (fun o => ∀ x, o = some x → Sized.bits x ≤ 2 * lg P.xch + 2) := by
  have hp' := (hp.and_out (fun ω o h => prim.chProp_out P (Tcz P) f hf hdeg ω o h)).mono le_rfl
    le_rfl (Q' := fun o => Sized.bits o ≤ 2 * lg P.xch + 4) fun o h => by
      rcases h.2 with rfl | rfl | ⟨x, hx, rfl⟩
      · show 1 + 0 ≤ _; omega
      · show 1 + (1 + 0) ≤ _; omega
      · show 1 + (1 + Sized.bits x) ≤ _; have := bits_IchF_le hx; omega
  unfold chDrawAt
  exact ((Comp.ebnd_capLoop (P.Tout) hp' (by omega)).and_out fun ω o h =>
    prim.chDrawAt_out P f hf hdeg ω o h).mono le_rfl le_rfl
    fun o h x hx => by
      rcases h.2 with rfl | ⟨y, hy, rfl⟩
      · cases hx
      · cases hx; exact bits_IchF_le hy

/-- **The capped `I_ch` sampler** (Lemma 5.1(3), PDF pp. 41–42): the bounds (`chBoundsC`, time
`≤ (lg x_ch + 1) · C (lg x_ch + 1)²`) and then the loop of `ebnd_chDrawAt`; space `≤ 2(lg x_ch + 1)
+ 2 + C (lg x_ch + 1)` for the bounds plus the loop's `2 lg x_ch + 4 + S`. -/
theorem ebnd_chDraw (P : Params) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    {e : ℝ≥0∞} {S : ℕ} (hp : (prim.chPropAt P (Tcz P) (repZ f)).EBnd e S (fun _ => True)) :
    (prim.chDraw P f).EBnd (((lg P.xch + 1) * (prim.C * (lg P.xch + 1) ^ 2) : ℕ) +
        e * ∑ k ∈ Finset.range (P.Tout),
          (prim.chPropAt P (Tcz P) (repZ f)).outProb (· = some none) ^ k)
      (2 * (lg P.xch + 1) + 2 + prim.C * (lg P.xch + 1) + (2 * lg P.xch + 4 + S))
      (fun o => ∀ x, o = some x → Sized.bits x ≤ 2 * lg P.xch + 2) := by
  have hlg : lg P.xch = P.Kch + 1 := lg_two_pow _
  have hB := detB_chBoundsC prim P
  have hE := hB.ebnd (prim.mh_chBoundsC P).1
  have hD := prim.ebnd_chDrawAt P f hf hdeg hp
  obtain ⟨h1, h2⟩ := chBounds_toNat P
  have hbits : Sized.bits ((2 : ℤ) ^ (P.Kch - 1),
      (if P.Kch = 0 then (0 : ℤ) else 2 ^ (P.Kch - 1)) + 1) ≤ 2 * (P.Kch + 2) + 2 := by
    have hpow : ((2 : ℤ) ^ (P.Kch - 1)).natAbs < 2 ^ (P.Kch + 2) := by
      rw [Int.natAbs_pow]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have hsum : ((if P.Kch = 0 then (0 : ℤ) else 2 ^ (P.Kch - 1)) + 1).natAbs <
        2 ^ (P.Kch + 2) := by
      split_ifs
      · simpa using Nat.one_lt_two_pow (show P.Kch + 2 ≠ 0 by omega)
      · have h3 : 2 ^ (P.Kch - 1) ≤ 2 ^ P.Kch := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4 : 1 ≤ 2 ^ P.Kch := Nat.one_le_two_pow
        have h5 : ((2 : ℤ) ^ (P.Kch - 1) + 1) = (((2 ^ (P.Kch - 1) + 1 : ℕ)) : ℤ) := by
          push_cast; ring
        rw [h5, Int.natAbs_natCast]
        have : 2 ^ (P.Kch + 2) = 4 * 2 ^ P.Kch := by ring
        omega
    have e1 := LapCost.bits_int_le hpow
    have e2 := LapCost.bits_int_le hsum
    show Sized.bits ((2 : ℤ) ^ (P.Kch - 1)) +
      Sized.bits ((if P.Kch = 0 then (0 : ℤ) else 2 ^ (P.Kch - 1)) + 1) ≤ _
    omega
  unfold chDraw
  have := hE.bind (f := fun b : ℤ × ℤ => Comp.capLoop (P.Tout)
      (prim.chProp P (Tcz P) (repZ f) b.1.toNat b.2.toNat))
    (fun _ => Comp.meas_capLoop (prim.meas_chProp P _ _ _ _) _) (b := 2 * (P.Kch + 2) + 2)
    (fun x hx => by
      subst hx
      refine ⟨hbits, ?_⟩
      simp only [h1, h2]
      exact hD)
  refine this.mono ?_ ?_ fun o h => h
  · rw [hlg]
  · rw [hlg, show P.Kch + 1 + 1 = P.Kch + 2 from rfl]; omega

/-- **The expected number of proposals of the `I_ch` sampler is `≤ 16 d ln x_ch`** (PDF p. 42:
"Each sample therefore needs expected `O(d ln x_ch)` […] proposals"): `∑_{k<T_out} rᵏ ≤
1/(1 − r) ≤ 1/(|I_ch| q q′) ≤ 4Kd/|I_ch| ≤ 16 d ln x_ch` (`K ≤ x_ch`, `|I_ch| ≥
x_ch/(4 ln x_ch)`). -/
theorem chDraw_props_le (hC : ClassicalInputs) : EvParams fun P =>
    ∀ (F : FormField) (_ : F.Hyp), CertHyp P F → ∀ prim : Primitives,
      ∑ k ∈ Finset.range (P.Tout),
          (prim.chPropAt P (Tcz P) (repZ F.ftil)).outProb (· = some none) ^ k ≤
        ENNReal.ofReal (16 * P.d * Real.log P.xch) := by
  refine ((xch_div_four_log_le_card_Ich hC).and char_field_facts).mono
    fun P _ hall F hF hH prim => ?_
  obtain ⟨hI, hfacts⟩ := hall
  obtain ⟨hf, hdeg, hdd, hK, hd, h1, hx20⟩ := hfacts F hF hH
  have hIge := hI F hF hH
  rw [Ich_eq_IchF F hF] at hIge
  set I := IchF P.N P.xch F.ftil
  set r := (prim.chPropAt P (Tcz P) (repZ F.ftil)).outProb (· = some none)
  set q := prim.chQ P hK h1
  set q' := prim.chQk P hd h1
  have hrc := prim.chProp_reject_add_le P (Tcz P) F.ftil hf hdeg hdd hK hd h1
  have hqt : q * q' ≠ ⊤ := ENNReal.mul_ne_top (prim.q_ne_top _ _ hK h1) (prim.q_ne_top _ _ hd h1)
  have hct : (I.card : ℝ≥0∞) * (q * q') ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hqt
  have hgeo : ∑ k ∈ Finset.range (P.Tout), r ^ k ≤ (1 - r)⁻¹ :=
    (Summable.sum_le_tsum _ (fun _ _ => zero_le) ENNReal.summable).trans_eq
      (ENNReal.tsum_geometric r)
  have h1r : (I.card : ℝ≥0∞) * (q * q') ≤ 1 - r :=
    ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one) hrc
  -- `|I| q q′ ≥ 1/(16 d ln x_ch)`
  have hx : (20 : ℝ) ≤ P.xch := by exact_mod_cast hx20
  have hlx : 0 < Real.log (P.xch : ℝ) := Real.log_pos (by linarith)
  have hK0 : (0 : ℝ) < ((P.xch - P.xch / 2 : ℕ) : ℝ) := by exact_mod_cast hK
  have hd0 : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hKx : ((P.xch - P.xch / 2 : ℕ) : ℝ) ≤ P.xch := by exact_mod_cast Nat.sub_le _ _
  have hqK := prim.toReal_q_ge _ _ hK h1
  have hqd := prim.toReal_q_ge _ _ hd h1
  have hreal : 1 / (16 * P.d * Real.log P.xch) ≤ (I.card : ℝ) * (q.toReal * q'.toReal) := by
    have hI0 : (0 : ℝ) ≤ I.card := Nat.cast_nonneg _
    calc 1 / (16 * P.d * Real.log P.xch)
        = ((P.xch : ℝ) / (4 * Real.log P.xch)) / (4 * P.xch * P.d) := by
          field_simp; ring
      _ ≤ (I.card : ℝ) / (4 * ((P.xch - P.xch / 2 : ℕ) : ℝ) * P.d) := by
          gcongr
      _ = (I.card : ℝ) * (1 / (2 * ((P.xch - P.xch / 2 : ℕ) : ℝ)) * (1 / (2 * (P.d : ℝ)))) := by
          field_simp; ring
      _ ≤ (I.card : ℝ) * (q.toReal * q'.toReal) := by
          gcongr
          · exact hqK
          · exact hqd
  have hlow : ENNReal.ofReal (1 / (16 * P.d * Real.log P.xch)) ≤ (I.card : ℝ≥0∞) * (q * q') := by
    rw [← ENNReal.ofReal_toReal hct, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
    exact ENNReal.ofReal_le_ofReal hreal
  have hpos : 0 < 16 * (P.d : ℝ) * Real.log P.xch := by positivity
  calc ∑ k ∈ Finset.range (P.Tout), r ^ k ≤ (1 - r)⁻¹ := hgeo
    _ ≤ ((I.card : ℝ≥0∞) * (q * q'))⁻¹ := ENNReal.inv_le_inv.2 h1r
    _ ≤ (ENNReal.ofReal (1 / (16 * P.d * Real.log P.xch)))⁻¹ := ENNReal.inv_le_inv.2 hlow
    _ = ENNReal.ofReal (16 * P.d * Real.log P.xch) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos hpos, inv_inv]

end Primitives

end IntegerFactorization
