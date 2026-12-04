module

public import IntegerFactorization.Sec6.CharSampler
public import IntegerFactorization.Sec6.CharTuple
public import IntegerFactorization.Sec5.IchLower

@[expose] public section

/-!
# The law of the capped `I_ch(ι)` sampler (Lemma 5.1(3), PDF pp. 41–42, 45)

Lemma 5.1(3) (PDF p. 41): "Sampling `L_ch := 4⌈(L̂₁+1)²⌉ + 40` i.i.d. uniform elements
`(ℓ_{ι,j}, s_{ι,j}) ∈ I_ch(ι)` […] (capping outer proposals at `⌈exp(2Λ̂_{1/3})⌉` and
Cantor–Zassenhaus splits at `⌈20d(L̂₁+1)²⌉` couples identically to the uncapped sampler off
probability `≤ L_N(1/3, −1)`)." Proof (PDF p. 42): "To sample uniformly from `I_ch(ι)`, draw
`ℓ ∼ Unif((½x_ch, x_ch] ∩ ℤ)` and `k ∼ Unif({1, …, d})`. Certify `ℓ` prime deterministically by
AKS […], and verify `ℓ ∤ 2N` and `gcd(f̃_ι, f̃′_ι) = 1` in `𝔽_ℓ[X]` (equivalently `ℓ ∤ Δ̃_ι`).
Compute `g(X) := gcd(X^ℓ − X, f̃_ι(X))` […] and factor `g(X) = ∏(X − s_m)`
(`0 ≤ s₁ < ⋯ < s_{r_ℓ} < ℓ`) by Cantor–Zassenhaus […]. Output `(ℓ, s_k)` if `k ≤ r_ℓ`."

Each `(ℓ, s) ∈ I_ch` is output by exactly one pair of draws `(ℓ, k)` (`k` the position of `s`
among the sorted roots), so one proposal accepts `(ℓ, s)` with probability at most `q q′`
(`q`, `q′` the probabilities of one value of each capped draw), and is rejected with
probability at most `(K d − |I_ch|) q q′ ≤ 1 − |I_ch| q q′`. By `Comp.capLoop_some`, the capped
sampler outputs `(ℓ, s)` with probability `≤ q q′ / (1 − r) ≤ 1/|I_ch|` (`chDraw_some_le`); its
outputs lie in `I_ch` (`chDraw_mass`: `Pr[timeout] + ∑_{x ∈ I_ch} Pr[x] = 1`). These are the two
facts the coupling bound `iid_pair_cert_ge` takes ("couples identically to the uncapped sampler
off probability" `Pr[timeout]`).

`I_ch` is read from `f̃` (`IchF`), equal to `FormField.Ich` when `f̃ = F.ftil` (`Ich_eq_IchF`).
-/

namespace IntegerFactorization

open Polynomial MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp
open FlPoly

/-! ### `I_ch` read from `f̃`, the roots and their positions -/

open Classical in
/-- `I_ch = {(ℓ, s) : ℓ prime, x_ch/2 < ℓ ≤ x_ch, ℓ ∤ 2N disc(f̃), s < ℓ, f̃(s) ≡ 0 (mod ℓ)}`
(PDF p. 41) read from `f̃`. -/
noncomputable def IchF (N xch : ℕ) (f : ℤ[X]) : Finset (ℕ × ℕ) :=
  (Finset.Ioc (xch / 2) xch ×ˢ Finset.range xch).filter fun ls =>
    ls.2 < ls.1 ∧ ls.1.Prime ∧ ¬ (ls.1 : ℤ) ∣ 2 * N * f.discr ∧ (ls.1 : ℤ) ∣ f.eval (ls.2 : ℤ)

theorem Ich_eq_IchF (F : FormField) (hF : F.Hyp) (N xch : ℕ) :
    F.Ich N xch = IchF N xch F.ftil := by
  classical
  have hdisc : discTilde F.θ = F.ftil.discr := by
    unfold discTilde; rw [hF.2.2.2.2.2]
  ext x
  simp only [FormField.Ich, IchF, Finset.mem_filter, hdisc]

/-- The roots of `f̃ mod ℓ` in `𝔽_ℓ`. -/
noncomputable def rootsF (f : ℤ[X]) (ℓ : ℕ) [Fact ℓ.Prime] : Finset (ZMod ℓ) :=
  (Finset.univ : Finset (ZMod ℓ)).filter fun a => (f.map (Int.castRingHom (ZMod ℓ))).eval a = 0

/-- The position of `s` among the sorted roots `s₁ < ⋯ < s_r` of `f̃ mod ℓ` (`0` if `ℓ` is not
prime). -/
noncomputable def rootIdx (f : ℤ[X]) (ℓ s : ℕ) : ℕ :=
  if h : ℓ.Prime then haveI := Fact.mk h; (czTarget (rootsF f ℓ)).idxOf s else 0

section Roots

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem czTarget_nodup (R : Finset (ZMod p)) : (czTarget R).Nodup := Finset.sort_nodup _ _

omit [Fact p.Prime] in
theorem mem_czTarget (R : Finset (ZMod p)) (s : ℕ) :
    s ∈ czTarget R ↔ ∃ a ∈ R, a.val = s := by
  simp [czTarget]

theorem length_czTarget (R : Finset (ZMod p)) : (czTarget R).length = R.card := by
  rw [czTarget, Finset.length_sort, Finset.card_image_of_injective _ (ZMod.val_injective p)]

theorem rootIdx_eq (f : ℤ[X]) (k : ℕ) (hk : k < (czTarget (rootsF f p)).length) :
    rootIdx f p (czTarget (rootsF f p))[k] = k := by
  unfold rootIdx
  rw [dif_pos (Fact.out : p.Prime)]
  exact (czTarget_nodup _).idxOf_getElem k hk

end Roots

/-! ### Reading outputs through binds -/

namespace Comp

theorem out_bind_of_out {α β : Type} [Sized α] {c : Comp α} {v : α} (hc : ∀ ω, c.out ω = some v)
    (f : α → Comp β) (ω : ℕ → Bool) : (c >>=ᶜ f).out ω = (f v).out (odds ω) := by
  rw [Comp.out_bind, hc]; rfl

end Comp

/-! ### One prime `ℓ`: the steps after AKS -/

namespace Primitives

variable (prim : Primitives)

/-- `gcd(f̃ mod ℓ, X^ℓ mod f̃ − X) = gcd(X^ℓ − X, f̃ mod ℓ) = ∏_{s ∈ R}(X − s)`. -/
theorem gcd_powmod_eq (f : ℤ[X]) (ℓ : ℕ) [Fact ℓ.Prime] :
    gcd (f.map (Int.castRingHom (ZMod ℓ)))
        ((X : (ZMod ℓ)[X]) ^ ℓ % f.map (Int.castRingHom (ZMod ℓ)) - X) =
      prodLin (rootsF f ℓ) := by
  set fb := f.map (Int.castRingHom (ZMod ℓ))
  have hd := EuclideanDomain.div_add_mod ((X : (ZMod ℓ)[X]) ^ ℓ) fb
  have e : (X : (ZMod ℓ)[X]) ^ ℓ % fb - X = (X ^ ℓ - X) + (-(X ^ ℓ / fb)) * fb := by
    linear_combination hd
  rw [e, gcd_add_mul_eq, gcd_comm]
  have h := SamplerAlgebra.gcd_X_pow_card_sub_X fb
  rw [ZMod.card] at h
  rw [h]
  rfl

/-- `rep X = [0, 1]`. -/
theorem rep_X (ℓ : ℕ) [Fact ℓ.Prime] : rep ℓ (X : (ZMod ℓ)[X]) = [0, 1] := by
  have h := rep_X_add_C (p := ℓ) (u := 0) ⟨le_rfl, by exact_mod_cast (Fact.out : ℓ.Prime).pos⟩
  simpa using h

theorem half_toNat (ℓ : ℕ) (h : 1 ≤ ℓ) : (((ℓ : ℤ) - 1) / 2).toNat = (ℓ - 1) / 2 := by
  have : ((ℓ : ℤ) - 1) / 2 = (((ℓ - 1) / 2 : ℕ) : ℤ) := by omega
  rw [this, Int.toNat_natCast]

/-- **The steps after AKS, on every coin sequence** (PDF p. 42): for a prime `ℓ`, either the
tests `ℓ ∤ 2N`, `gcd(f̃, f̃′) = 1` fail and the proposal is rejected, or they pass and the result
is a Cantor–Zassenhaus timeout, or `(ℓ, s_k)` (`k < r_ℓ`, `s_k` the `k`-th sorted root), or a
rejection (`k ≥ r_ℓ`). -/
theorem chPrime_out (P : Params) (Tcz : ℕ) (f : ℤ[X]) (ℓ : ℕ) [Fact ℓ.Prime] (k : ℕ)
    (ω : ℕ → Bool) (o : Option (Option (ℕ × ℕ)))
    (h : (prim.chPrime P Tcz (repZ f) ℓ k).out ω = some o) :
    (o = some none ∧ ¬ (gcd (f.map (Int.castRingHom (ZMod ℓ)))
        (derivative (f.map (Int.castRingHom (ZMod ℓ)))) = 1 ∧ ¬ (ℓ : ℤ) ∣ 2 * P.N)) ∨
    ((gcd (f.map (Int.castRingHom (ZMod ℓ)))
        (derivative (f.map (Int.castRingHom (ZMod ℓ)))) = 1 ∧ ¬ (ℓ : ℤ) ∣ 2 * P.N) ∧
      (o = none ∨
        (∃ hk : k < (czTarget (rootsF f ℓ)).length,
          o = some (some (ℓ, (czTarget (rootsF f ℓ))[k]))) ∨
        ((czTarget (rootsF f ℓ)).length ≤ k ∧ o = some none))) := by
  set fb := f.map (Int.castRingHom (ZMod ℓ))
  have hℓ : 1 ≤ ℓ := (Fact.out : ℓ.Prime).one_lt.le
  unfold chPrime at h
  rw [Comp.out_bind_of_out (DetCost.out_run _), Comp.out_bind_of_out (DetCost.out_run _)] at h
  try dsimp only at h
  by_cases hr : 2 * (P.N : ℤ) % ℓ = 0
  · rw [if_pos hr] at h
    simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
    exact Or.inl ⟨h.symm, fun hc => hc.2 (Int.dvd_of_emod_eq_zero hr)⟩
  rw [if_neg hr] at h
  have hdv : ¬ (ℓ : ℤ) ∣ 2 * P.N := fun hd => hr (Int.emod_eq_zero_of_dvd hd)
  rw [Comp.out_bind_of_out (prim.detVal_flRedC_repZ f).out,
    Comp.out_bind_of_out (prim.detVal_flDerivC fb).out,
    Comp.out_bind_of_out (prim.detVal_flGcdC _ _).out] at h
  by_cases hg : gcd fb (derivative fb) = 1
  · rw [if_neg (by rw [hg, rep_one]; exact not_not.2 rfl)] at h
    rw [← rep_X ℓ, Comp.out_bind_of_out (prim.detVal_flPowModC _ _ _).out,
      Comp.out_bind_of_out (prim.detVal_flSubC _ _).out,
      Comp.out_bind_of_out (prim.detVal_flGcdC _ _).out,
      Comp.out_bind_of_out (prim.out_subC _ _),
      Comp.out_bind_of_out (DetCost.out_run _)] at h
    try dsimp only at h
    rw [gcd_powmod_eq, half_toNat ℓ hℓ, Comp.out_bind] at h
    refine Or.inr ⟨⟨hg, hdv⟩, ?_⟩
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    rcases prim.czRootsC_out P.Tel ((ℓ - 1) / 2) Tcz (rootsF f ℓ) (evens _) with e | e <;>
      simp only [prl] at e <;> rw [e, Option.some.injEq] at ha <;> subst ha <;>
      simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
    · exact Or.inl h.symm
    · split_ifs at h with hk
      · exact Or.inr (Or.inl ⟨hk, h.symm⟩)
      · exact Or.inr (Or.inr ⟨not_lt.1 hk, h.symm⟩)
  · rw [if_pos (fun e => hg (rep_inj (e.trans rep_one.symm)))] at h
    simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
    exact Or.inl ⟨h.symm, fun hc => hg hc.1⟩

/-- `(ℓ, s_k) ∈ I_ch` for a prime `ℓ ∈ (x_ch/2, x_ch]` passing the tests `gcd(f̃, f̃′) = 1`,
`ℓ ∤ 2N` (PDF p. 42: "equivalently `ℓ ∤ Δ̃_ι`", `coprime_mod_iff_not_dvd_discr`). -/
theorem mem_IchF_of (N xch : ℕ) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree) (ℓ : ℕ)
    [Fact ℓ.Prime] (hlo : xch / 2 < ℓ) (hhi : ℓ ≤ xch)
    (hg : gcd (f.map (Int.castRingHom (ZMod ℓ)))
      (derivative (f.map (Int.castRingHom (ZMod ℓ)))) = 1)
    (hdv : ¬ (ℓ : ℤ) ∣ 2 * N) (k : ℕ) (hk : k < (czTarget (rootsF f ℓ)).length) :
    (ℓ, (czTarget (rootsF f ℓ))[k]) ∈ IchF N xch f := by
  classical
  have hmem : (czTarget (rootsF f ℓ))[k] ∈ czTarget (rootsF f ℓ) := List.getElem_mem hk
  obtain ⟨a, ha, hav⟩ := (mem_czTarget _ _).1 hmem
  have hsl : (czTarget (rootsF f ℓ))[k] < ℓ := hav ▸ ZMod.val_lt a
  have hpr : ℓ.Prime := Fact.out
  have hdisc := (SamplerAlgebra.coprime_mod_iff_not_dvd_discr hf hdeg ℓ).1 hg
  have hroot : (f.map (Int.castRingHom (ZMod ℓ))).eval a = 0 := (Finset.mem_filter.1 ha).2
  unfold IchF
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_product.2 ⟨Finset.mem_Ioc.2 ⟨hlo, hhi⟩, Finset.mem_range.2 (by omega)⟩, hsl,
    hpr, ?_, ?_⟩
  · intro hd
    rcases (Nat.prime_iff_prime_int.1 hpr).dvd_or_dvd hd with h | h
    · exact hdv h
    · exact hdisc h
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have ha' : a = (((czTarget (rootsF f ℓ))[k] : ℤ) : ZMod ℓ) := by
      rw [Int.cast_natCast, ← hav, ZMod.natCast_zmod_val]
    rw [ha', Polynomial.eval_intCast_map] at hroot
    simpa using hroot

/-- **The proposal after the draws, on every coin sequence** (PDF p. 42): a timeout, a rejection,
or some `(ℓ, s) ∈ I_ch` with `ℓ = ⌊x_ch/2⌋ + 1 + v` and `s` the `k`-th sorted root. -/
theorem chBody_out (P : Params) (Tcz : ℕ) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (v k : ℕ) (ω : ℕ → Bool) (o : Option (Option (ℕ × ℕ)))
    (h : (prim.chBodyAt P Tcz (repZ f) v k).out ω = some o) :
    o = none ∨ o = some none ∨ ∃ x ∈ IchF P.N P.xch f, o = some (some x) ∧
      x.1 = P.xch / 2 + 1 + v ∧ rootIdx f x.1 x.2 = k := by
  unfold chBodyAt chBody at h
  split_ifs at h with hin
  · rw [Comp.out_bind_of_out (DetCost.out_run _)] at h
    try dsimp only at h
    have hl : (((P.xch / 2 + 1 : ℕ) : ℤ) + (v : ℤ)).toNat = P.xch / 2 + 1 + v := by omega
    by_cases h2 : 2 ≤ (((P.xch / 2 + 1 : ℕ) : ℤ) + (v : ℤ)).toNat
    swap
    · rw [dif_neg h2] at h
      simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
      exact Or.inr (Or.inl h.symm)
    rw [dif_pos h2, Comp.out_bind_of_out (DetCost.out_runSpec _)] at h
    try dsimp only at h
    by_cases hpr : ((((P.xch / 2 + 1 : ℕ) : ℤ) + (v : ℤ)).toNat).Prime
    · rw [dif_pos (by simpa using hpr)] at h
      have := Fact.mk hpr
      rcases prim.chPrime_out P Tcz f _ k _ o h with ⟨rfl, -⟩ | ⟨⟨hg, hdv⟩, rfl | ⟨hk, rfl⟩ |
        ⟨-, rfl⟩⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨_, mem_IchF_of P.N P.xch f hf hdeg _ (by rw [hl]; omega)
          (by rw [hl]; omega) hg hdv k hk, rfl, hl, rootIdx_eq f k hk⟩)
      · exact Or.inr (Or.inl rfl)
    · rw [dif_neg (by simpa using hpr)] at h
      simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
      exact Or.inr (Or.inl h.symm)
  · simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
    exact Or.inl h.symm

/-- The facts about a member `(ℓ, s)` of `I_ch` the sampler uses. -/
theorem IchF_facts (N xch d : ℕ) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (hdd : f.natDegree ≤ d) {x : ℕ × ℕ} (hx : x ∈ IchF N xch f) :
    ∃ hpr : x.1.Prime, xch / 2 < x.1 ∧ x.1 ≤ xch ∧ ¬ (x.1 : ℤ) ∣ 2 * N ∧
      (haveI := Fact.mk hpr; gcd (f.map (Int.castRingHom (ZMod x.1)))
        (derivative (f.map (Int.castRingHom (ZMod x.1)))) = 1 ∧ x.2 ∈ czTarget (rootsF f x.1) ∧
        rootIdx f x.1 x.2 = (czTarget (rootsF f x.1)).idxOf x.2 ∧
        (czTarget (rootsF f x.1)).length ≤ d) := by
  classical
  obtain ⟨ℓ, s⟩ := x
  unfold IchF at hx
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hx
  obtain ⟨⟨⟨hlo, hhi⟩, -⟩, hsl, hpr, hnd, hev⟩ := hx
  have := Fact.mk hpr
  have hnd' : ¬ (ℓ : ℤ) ∣ 2 * N := fun h => hnd (dvd_mul_of_dvd_left h _)
  have hdisc : ¬ (ℓ : ℤ) ∣ f.discr := fun h => hnd (dvd_mul_of_dvd_right h _)
  refine ⟨hpr, hlo, hhi, hnd', (SamplerAlgebra.coprime_mod_iff_not_dvd_discr hf hdeg ℓ).2 hdisc,
    ?_, ?_, ?_⟩
  · refine (mem_czTarget _ _).2 ⟨(s : ZMod ℓ), Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
      ZMod.val_cast_of_lt hsl⟩
    have h := Polynomial.eval_intCast_map (Int.castRingHom (ZMod ℓ)) f (s : ℤ)
    rw [Int.cast_natCast] at h
    rw [h, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hev
  · show rootIdx f ℓ s = _
    unfold rootIdx; rw [dif_pos hpr]
  · rw [length_czTarget]
    set fb := f.map (Int.castRingHom (ZMod ℓ))
    have hfb : fb ≠ 0 := (hf.map _).ne_zero
    have hsub : rootsF f ℓ ⊆ fb.roots.toFinset := fun a ha => by
      rw [Multiset.mem_toFinset, mem_roots hfb]
      exact (Finset.mem_filter.1 ha).2
    calc (rootsF f ℓ).card ≤ fb.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card fb.roots := Multiset.toFinset_card_le _
      _ ≤ fb.natDegree := card_roots' fb
      _ = f.natDegree := hf.natDegree_map _
      _ ≤ d := hdd

/-- **The draws `(ℓ − ⌊x_ch/2⌋ − 1, position of s)` give `(ℓ, s)` or a timeout** (PDF p. 42), for
`(ℓ, s) ∈ I_ch`. -/
theorem chBody_pair (P : Params) (Tcz : ℕ) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (hdd : f.natDegree ≤ P.d) (x : ℕ × ℕ) (hx : x ∈ IchF P.N P.xch f) (v k : ℕ)
    (hv : P.xch / 2 + 1 + v = x.1) (hkx : k = rootIdx f x.1 x.2) (ω : ℕ → Bool)
    (o : Option (Option (ℕ × ℕ)))
    (h : (prim.chBodyAt P Tcz (repZ f) v k).out ω = some o) :
    o = none ∨ o = some (some x) := by
  obtain ⟨ℓ, s⟩ := x
  have hl : (((P.xch / 2 + 1 : ℕ) : ℤ) + (v : ℤ)).toNat = ℓ := by simp only at hv; omega
  have hl2 : (((P.xch / 2 + 1 : ℕ) : ℤ) + (v : ℤ)).toNat = P.xch / 2 + 1 + v := by omega
  subst hl hkx
  obtain ⟨hpr, hlo, hhi, hdv, hrest⟩ := IchF_facts P.N P.xch P.d f hf hdeg hdd hx
  have := Fact.mk hpr
  obtain ⟨hg, hsT, hidx, hlen⟩ := hrest
  simp only at hpr hlo hhi hdv hg hsT hidx hlen ⊢
  have hk : rootIdx f (((P.xch / 2 + 1 : ℕ) : ℤ) + (v : ℤ)).toNat s <
      (czTarget (rootsF f (((P.xch / 2 + 1 : ℕ) : ℤ) + (v : ℤ)).toNat)).length := by
    rw [hidx]; exact List.idxOf_lt_length_iff.2 hsT
  have hvK : v < P.xch - P.xch / 2 := by rw [hl2] at hhi; omega
  unfold chBodyAt chBody at h
  rw [if_pos ⟨hvK, lt_of_lt_of_le hk hlen⟩, Comp.out_bind_of_out (DetCost.out_run _)] at h
  try dsimp only at h
  rw [dif_pos hpr.two_le, Comp.out_bind_of_out (DetCost.out_runSpec _)] at h
  try dsimp only at h
  rw [dif_pos (by simpa using hpr)] at h
  rcases prim.chPrime_out P Tcz f _ _ _ o h with ⟨-, hc⟩ | ⟨-, rfl | ⟨hk', rfl⟩ | ⟨hk', -⟩⟩
  · exact absurd ⟨hg, hdv⟩ hc
  · exact Or.inl rfl
  · refine Or.inr ?_
    have e : ∀ (j : ℕ) (hj : j < (czTarget (rootsF f (((P.xch / 2 + 1 : ℕ) : ℤ) +
        (v : ℤ)).toNat)).length), j = (czTarget (rootsF f (((P.xch / 2 + 1 : ℕ) : ℤ) +
        (v : ℤ)).toNat)).idxOf s →
        (czTarget (rootsF f (((P.xch / 2 + 1 : ℕ) : ℤ) + (v : ℤ)).toNat))[j] = s := by
      rintro j hj rfl; exact List.getElem_idxOf hj
    rw [e _ hk' hidx]
  · omega

/-- **The proposal, on every coin sequence**: a timeout, a rejection, or a member of `I_ch`. -/
theorem chProp_out (P : Params) (Tcz : ℕ) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (ω : ℕ → Bool) (o : Option (Option (ℕ × ℕ)))
    (h : (prim.chPropAt P Tcz (repZ f)).out ω = some o) :
    o = none ∨ o = some none ∨ ∃ x ∈ IchF P.N P.xch f, o = some (some x) := by
  unfold chPropAt chProp at h
  rw [Comp.out_bind] at h
  obtain ⟨ov, -, h⟩ := Option.bind_eq_some_iff.1 h
  rw [Comp.out_bind] at h
  obtain ⟨ok, -, h⟩ := Option.bind_eq_some_iff.1 h
  rcases ov with _ | v <;> rcases ok with _ | k
  · simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
    exact Or.inl h.symm
  · simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
    exact Or.inl h.symm
  · simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
    exact Or.inl h.symm
  try dsimp only at h
  rcases prim.chBody_out P Tcz f hf hdeg v k _ o h with h | h | ⟨x, hx, h, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨x, hx, h⟩)

/-- **The capped sampler's outputs lie in `I_ch`** (on every coin sequence: a timeout or a member
of `I_ch`). -/
theorem chDrawAt_out (P : Params) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (ω : ℕ → Bool) (o : Option (ℕ × ℕ)) (h : (prim.chDrawAt P f).out ω = some o) :
    o = none ∨ ∃ x ∈ IchF P.N P.xch f, o = some x := by
  unfold chDrawAt Comp.capLoop at h
  rw [Comp.out_bind] at h
  obtain ⟨st, hst, h⟩ := Option.bind_eq_some_iff.1 h
  simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h
  have hI := Comp.out_iterate_inv (Comp.capPass (prim.chPropAt P (Tcz P) (repZ f)))
    (fun s => s = none ∨ s = some none ∨ ∃ x ∈ IchF P.N P.xch f, s = some (some x))
    (fun u s hs ω' s' h' => ?_) _ _ (Or.inr (Or.inl rfl)) _ _ hst
  · rcases hI with rfl | rfl | ⟨x, hx, rfl⟩
    · exact Or.inl h.symm
    · exact Or.inl h.symm
    · exact Or.inr ⟨x, hx, h.symm⟩
  · rcases hs with rfl | rfl | ⟨x, hx, rfl⟩
    · simp only [Comp.capPass, Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h'
      exact Or.inl h'.symm
    · exact prim.chProp_out P _ f hf hdeg ω' s' h'
    · simp only [Comp.capPass, Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at h'
      exact Or.inr (Or.inr ⟨x, hx, h'.symm⟩)

/-- The same for the draw with its bounds. -/
theorem chDraw_out (P : Params) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (ω : ℕ → Bool) (o : Option (ℕ × ℕ)) (h : (prim.chDraw P f).out ω = some o) :
    o = none ∨ ∃ x ∈ IchF P.N P.xch f, o = some x := by
  rw [prim.out_chDraw] at h
  exact prim.chDrawAt_out P f hf hdeg _ o h

end Primitives

namespace Comp

variable {α : Type}

open Classical in
/-- A computation whose outputs all equal `a`: `Pr[Q] ≤ 1_{Q a}`. -/
theorem outProb_le_ind {c : Comp α} (a : α) (h : ∀ ω o, c.out ω = some o → o = a)
    (Q : α → Prop) : c.outProb Q ≤ if Q a then 1 else 0 := by
  split_ifs with hq
  · exact prob_le_one
  · exact le_of_eq (Comp.outProb_eq_zero_of_never fun ω o ho hQ => hq (h ω o ho ▸ hQ))

/-- **Total mass**: a computation returning a value on every coin sequence, whose outputs lie in the
finite set `s` puts mass `1` on `s`. -/
theorem sum_outProb_eq_one_of_out [DecidableEq α] {c : Comp α} (hc : c.Meas) (hh : c.Returns)
    (s : Finset α) (hs : ∀ ω o, c.out ω = some o → o ∈ s) :
    ∑ v ∈ s, c.outProb (· = v) = 1 := by
  have hU : (⋃ v ∈ s, {ω | c.out ω = some v}) = Set.univ := by
    refine Set.eq_univ_of_forall fun ω => ?_
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (hh ω)
    have ho : c.out ω = some p.1 := by simp [Comp.out, hp]
    exact Set.mem_biUnion (hs ω _ ho) ho
  have hA := measure_biUnion_finset (μ := coinMeasure) (s := s)
    (f := fun v => {ω | c.out ω = some v}) (fun a _ b _ hab => ?_)
    (fun v _ => measurableSet_out_eq hc v)
  · rw [hU, measure_univ] at hA
    simpa [Comp.outProb] using hA.symm
  · rw [Function.onFun, Set.disjoint_left]
    intro ω ha hb
    simp only [Set.mem_setOf_eq] at ha hb
    rw [ha] at hb; exact hab (Option.some.inj hb)

end Comp


/-! ### The proposal's law and the capped sampler's law -/

namespace Primitives

variable (prim : Primitives)

/-- One value's probability `q = (1 − f)/K` of the capped draw of `v`, `K = x_ch − ⌊x_ch/2⌋`. -/
noncomputable def chQ (P : Params) (hK : 1 ≤ P.xch - P.xch / 2) (h1 : 1 ≤ P.Tel) : ℝ≥0∞ :=
  (1 - failProb (prim.uniformCapped (P.xch - P.xch / 2) P.Tel hK h1).1) /
    ((P.xch - P.xch / 2 : ℕ) : ℝ≥0∞)

/-- One value's probability `q′ = (1 − f′)/d` of the capped draw of `k`. -/
noncomputable def chQk (P : Params) (hd : 1 ≤ P.d) (h1 : 1 ≤ P.Tel) : ℝ≥0∞ :=
  (1 - failProb (prim.uniformCapped P.d P.Tel hd h1).1) / (P.d : ℝ≥0∞)

theorem one_sub_fail_ne_zero (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    1 - failProb (prim.uniformCapped K T hK hT).1 ≠ 0 := by
  have h : failProb (prim.uniformCapped K T hK hT).1 < 1 :=
    (prim.uniformCapped K T hK hT).2.2.1.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
  exact (tsub_pos_iff_lt.2 h).ne'

theorem q_ne_zero (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    (1 - failProb (prim.uniformCapped K T hK hT).1) / (K : ℝ≥0∞) ≠ 0 :=
  (ENNReal.div_pos_iff.2 ⟨prim.one_sub_fail_ne_zero K T hK hT, ENNReal.natCast_ne_top _⟩).ne'

theorem q_ne_top (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    (1 - failProb (prim.uniformCapped K T hK hT).1) / (K : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.div_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
    (by exact_mod_cast (show K ≠ 0 by omega))

theorem K_mul_q (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    (K : ℝ≥0∞) * ((1 - failProb (prim.uniformCapped K T hK hT).1) / (K : ℝ≥0∞)) =
      1 - failProb (prim.uniformCapped K T hK hT).1 :=
  ENNReal.mul_div_cancel (by exact_mod_cast (show K ≠ 0 by omega)) (ENNReal.natCast_ne_top _)

open Classical in
/-- **The proposal's law through the two draws**: `Pr[Q] ≤ 1_{Q none} f + ∑_v (1_{Q none} f′ +
∑_k Pr[body(v, k) ∈ Q] q′) q` (a timed-out draw gives `none`). -/
theorem outProb_chProp_le (P : Params) (Tcz : ℕ) (ft : List ℤ) (hK : 1 ≤ P.xch - P.xch / 2)
    (hd : 1 ≤ P.d) (h1 : 1 ≤ P.Tel) (Q : Option (Option (ℕ × ℕ)) → Prop) :
    (prim.chPropAt P Tcz ft).outProb Q ≤
      (if Q none then 1 else 0) * failProb (prim.uniformCapped (P.xch - P.xch / 2) P.Tel hK h1).1 +
        ∑ v ∈ Finset.range (P.xch - P.xch / 2),
          ((if Q none then 1 else 0) * failProb (prim.uniformCapped P.d P.Tel hd h1).1 +
            ∑ k ∈ Finset.range P.d, (prim.chBodyAt P Tcz ft v k).outProb Q * prim.chQk P hd h1) *
          prim.chQ P hK h1 := by
  unfold chPropAt chProp
  rw [prim.outProb_drawU_bind _ _ hK h1 ?hm1]
  case hm1 =>
    intro ov
    refine Comp.meas_bind (prim.meas_drawU P.d P.Tel) fun ok => ?_
    rcases ov with _ | v <;> rcases ok with _ | k
    · exact Comp.meas_pure _
    · exact Comp.meas_pure _
    · exact Comp.meas_pure _
    · exact (prim.mh_chBody P Tcz ft _ _ v k).1
  refine add_le_add (mul_le_mul_left ?_ _) (Finset.sum_le_sum fun v _ => mul_le_mul_left ?_ _)
  · refine Comp.outProb_le_ind none (fun ω o h => ?_) Q
    rw [Comp.out_bind] at h
    obtain ⟨ok, -, h⟩ := Option.bind_eq_some_iff.1 h
    rcases ok with _ | k <;>
      simpa only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq, eq_comm] using h
  · rw [prim.outProb_drawU_bind _ _ hd h1 ?hm2]
    case hm2 =>
      intro ok
      rcases ok with _ | k
      · exact Comp.meas_pure _
      · exact (prim.mh_chBody P Tcz ft _ _ v k).1
    refine add_le_add (mul_le_mul_left ?_ _) le_rfl
    refine Comp.outProb_le_ind none (fun ω o h => ?_) Q
    simpa only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq, eq_comm] using h

theorem sum_ind_mul_le (s : Finset ℕ) (b : ℕ) (c : ℝ≥0∞) :
    ∑ k ∈ s, (if k = b then 1 else 0) * c ≤ c := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact zero_le

/-- **A proposal accepts `(ℓ, s)` with probability `≤ q q′`** (PDF p. 42: only the draws `ℓ` and
`k` = the position of `s` among the sorted roots output `(ℓ, s)`). -/
theorem chProp_accept_le (P : Params) (Tcz : ℕ) (f : ℤ[X]) (hf : f.Monic)
    (hdeg : 0 < f.natDegree) (hK : 1 ≤ P.xch - P.xch / 2) (hd : 1 ≤ P.d) (h1 : 1 ≤ P.Tel)
    (x : ℕ × ℕ) :
    (prim.chPropAt P Tcz (repZ f)).outProb (· = some (some x)) ≤
      prim.chQ P hK h1 * prim.chQk P hd h1 := by
  classical
  refine (prim.outProb_chProp_le P Tcz (repZ f) hK hd h1 _).trans ?_
  simp only [show ¬ ((none : Option (Option (ℕ × ℕ))) = some (some x)) from nofun, if_false,
    zero_mul, zero_add]
  have hb : ∀ v k, (prim.chBodyAt P Tcz (repZ f) v k).outProb (· = some (some x)) ≤
      (if v = x.1 - (P.xch / 2 + 1) then 1 else 0) *
        (if k = rootIdx f x.1 x.2 then 1 else 0) := by
    intro v k
    by_cases hvk : v = x.1 - (P.xch / 2 + 1) ∧ k = rootIdx f x.1 x.2
    · rw [if_pos hvk.1, if_pos hvk.2, one_mul]; exact prob_le_one
    · refine le_of_eq_of_le (Comp.outProb_eq_zero_of_never fun ω o ho hq => ?_) zero_le
      subst hq
      rcases prim.chBody_out P Tcz f hf hdeg v k ω _ ho with h | h | ⟨y, hy, h, h1', h2'⟩
      · cases h
      · cases h
      · cases h
        exact hvk ⟨by omega, h2'.symm⟩
  set q := prim.chQ P hK h1
  set q' := prim.chQk P hd h1
  calc ∑ v ∈ Finset.range (P.xch - P.xch / 2), (∑ k ∈ Finset.range P.d,
        (prim.chBodyAt P Tcz (repZ f) v k).outProb (· = some (some x)) * q') * q
      ≤ ∑ v ∈ Finset.range (P.xch - P.xch / 2),
          (if v = x.1 - (P.xch / 2 + 1) then 1 else 0) * (q' * q) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [← mul_assoc]
        refine mul_le_mul_left ?_ _
        calc ∑ k ∈ Finset.range P.d,
              (prim.chBodyAt P Tcz (repZ f) v k).outProb (· = some (some x)) * q'
            ≤ ∑ k ∈ Finset.range P.d, (if v = x.1 - (P.xch / 2 + 1) then 1 else 0) *
                ((if k = rootIdx f x.1 x.2 then 1 else 0) * q') := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [← mul_assoc]
              exact mul_le_mul_left (hb v k) _
          _ = (if v = x.1 - (P.xch / 2 + 1) then 1 else 0) *
                ∑ k ∈ Finset.range P.d, (if k = rootIdx f x.1 x.2 then 1 else 0) * q' := by
              rw [Finset.mul_sum]
          _ ≤ (if v = x.1 - (P.xch / 2 + 1) then 1 else 0) * q' :=
              mul_le_mul_right (sum_ind_mul_le _ _ _) _
    _ ≤ q' * q := sum_ind_mul_le _ _ _
    _ = q * q' := mul_comm _ _

/-- **A proposal is rejected with probability `≤ 1 − |I_ch| q q′`** (PDF p. 42): the pairs of
draws `(ℓ − ⌊x_ch/2⌋ − 1, position of s)`, `(ℓ, s) ∈ I_ch`, are `|I_ch|` distinct pairs never
rejected; the `K d` pairs have total probability `K q · d q′ ≤ 1`. -/
theorem chProp_reject_add_le (P : Params) (Tcz : ℕ) (f : ℤ[X]) (hf : f.Monic)
    (hdeg : 0 < f.natDegree) (hdd : f.natDegree ≤ P.d) (hK : 1 ≤ P.xch - P.xch / 2)
    (hd : 1 ≤ P.d) (h1 : 1 ≤ P.Tel) :
    (prim.chPropAt P Tcz (repZ f)).outProb (· = some none) +
      (IchF P.N P.xch f).card * (prim.chQ P hK h1 * prim.chQk P hd h1) ≤ 1 := by
  classical
  set I := IchF P.N P.xch f
  set q := prim.chQ P hK h1
  set q' := prim.chQk P hd h1
  set pr : ℕ × ℕ → ℕ × ℕ := fun x => (x.1 - (P.xch / 2 + 1), rootIdx f x.1 x.2)
  set S := I.image pr
  set A := Finset.range (P.xch - P.xch / 2) ×ˢ Finset.range P.d
  have hSA : S ⊆ A := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨hpr, hlo, hhi, -, hrest⟩ := IchF_facts P.N P.xch P.d f hf hdeg hdd hx
    have := Fact.mk hpr
    obtain ⟨-, hsT, hidx, hlen⟩ := hrest
    have hk : rootIdx f x.1 x.2 < P.d := by
      rw [hidx]; exact lt_of_lt_of_le (List.idxOf_lt_length_iff.2 hsT) hlen
    exact Finset.mem_product.2 ⟨Finset.mem_range.2
      (show x.1 - (P.xch / 2 + 1) < P.xch - P.xch / 2 by omega), Finset.mem_range.2 hk⟩
  have hcard : S.card = I.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    obtain ⟨a, s⟩ := x
    obtain ⟨b, t⟩ := y
    obtain ⟨hpa, hloa, -, -, hra⟩ := IchF_facts P.N P.xch P.d f hf hdeg hdd hx
    obtain ⟨hpb, hlob, -, -, hrb⟩ := IchF_facts P.N P.xch P.d f hf hdeg hdd hy
    simp only [pr, Prod.mk.injEq] at hxy hloa hlob
    have hab : a = b := by omega
    subst hab
    have := Fact.mk hpa
    obtain ⟨-, hsT, hidx, -⟩ := hra
    obtain ⟨-, htT, hidy, -⟩ := hrb
    have e : (czTarget (rootsF f a)).idxOf s = (czTarget (rootsF f a)).idxOf t := by
      rw [← hidx, ← hidy]; exact hxy.2
    rw [List.idxOf_inj hsT] at e
    exact Prod.ext rfl e
  have hb : ∀ v k, (prim.chBodyAt P Tcz (repZ f) v k).outProb (· = some none) ≤
      if (v, k) ∈ S then 0 else 1 := by
    intro v k
    split_ifs with hS
    · obtain ⟨x, hx, hpx⟩ := Finset.mem_image.1 hS
      simp only [pr, Prod.mk.injEq] at hpx
      obtain ⟨-, hlo, -⟩ := IchF_facts P.N P.xch P.d f hf hdeg hdd hx
      refine le_of_eq (Comp.outProb_eq_zero_of_never fun ω o ho hq => ?_)
      subst hq
      rcases prim.chBody_pair P Tcz f hf hdeg hdd x hx v k (by omega) hpx.2.symm ω _ ho with
        h | h <;> cases h
    · exact prob_le_one
  have hr := prim.outProb_chProp_le P Tcz (repZ f) hK hd h1 (· = some none)
  simp only [show ¬ ((none : Option (Option (ℕ × ℕ))) = some none) from nofun, if_false,
    zero_mul, zero_add] at hr
  have hsum : ∑ v ∈ Finset.range (P.xch - P.xch / 2), (∑ k ∈ Finset.range P.d,
        (prim.chBodyAt P Tcz (repZ f) v k).outProb (· = some none) * q') * q ≤
      ∑ p ∈ A, (if p ∈ S then 0 else 1) * (q * q') := by
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    calc (prim.chBodyAt P Tcz (repZ f) v k).outProb (· = some none) * q' * q
        = (prim.chBodyAt P Tcz (repZ f) v k).outProb (· = some none) * (q * q') := by ring
      _ ≤ _ := mul_le_mul_left (hb v k) _
  have hS : (I.card : ℝ≥0∞) * (q * q') = ∑ p ∈ A, (if p ∈ S then 1 else 0) * (q * q') := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hSA,
      Finset.sum_const, nsmul_eq_mul, hcard]
  have hA : ∑ p ∈ A, (q * q') ≤ 1 := by
    rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range, nsmul_eq_mul,
      Nat.cast_mul]
    calc ((P.xch - P.xch / 2 : ℕ) : ℝ≥0∞) * (P.d : ℝ≥0∞) * (q * q')
        = (((P.xch - P.xch / 2 : ℕ) : ℝ≥0∞) * q) * ((P.d : ℝ≥0∞) * q') := by ring
      _ = (1 - failProb (prim.uniformCapped (P.xch - P.xch / 2) P.Tel hK h1).1) *
          (1 - failProb (prim.uniformCapped P.d P.Tel hd h1).1) := by
        rw [show ((P.xch - P.xch / 2 : ℕ) : ℝ≥0∞) * q = _ from prim.K_mul_q _ _ hK h1,
          show (P.d : ℝ≥0∞) * q' = _ from prim.K_mul_q _ _ hd h1]
      _ ≤ 1 * 1 := mul_le_mul' tsub_le_self tsub_le_self
      _ = 1 := one_mul 1
  calc (prim.chPropAt P Tcz (repZ f)).outProb (· = some none) + I.card * (q * q')
      ≤ ∑ p ∈ A, (if p ∈ S then 0 else 1) * (q * q') +
          ∑ p ∈ A, (if p ∈ S then 1 else 0) * (q * q') := by
        rw [← hS]; exact add_le_add (hr.trans hsum) le_rfl
    _ = ∑ p ∈ A, (q * q') := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
    _ ≤ 1 := hA

/-- **Given an output, the capped sampler is at most uniform on `I_ch`** (Lemma 5.1(3), PDF
pp. 41–42): `Pr[chDraw = (ℓ, s)] = Pr[accept (ℓ, s)] ∑_{j < T} rʲ ≤ q q′ / (1 − r) ≤ 1/|I_ch|`
for every `(ℓ, s) ∈ I_ch` (`Comp.capLoop_some`). -/
theorem chDraw_some_le (P : Params) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (hdd : f.natDegree ≤ P.d) (hK : 1 ≤ P.xch - P.xch / 2) (hd : 1 ≤ P.d) (h1 : 1 ≤ P.Tel)
    (x : ℕ × ℕ) (hx : x ∈ IchF P.N P.xch f) :
    (prim.chDraw P f).outProb (· = some x) ≤ ((IchF P.N P.xch f).card : ℝ≥0∞)⁻¹ := by
  have hm := prim.meas_chPropAt P (Tcz P) (repZ f)
  rw [prim.outProb_chDraw]
  unfold chDrawAt
  rw [Comp.capLoop_some _ hm]
  set r := (prim.chPropAt P (Tcz P) (repZ f)).outProb (· = some none)
  set c := prim.chQ P hK h1 * prim.chQk P hd h1
  have ha := prim.chProp_accept_le P (Tcz P) f hf hdeg hK hd h1 x
  have hrc := prim.chProp_reject_add_le P (Tcz P) f hf hdeg hdd hK hd h1
  have hc0 : c ≠ 0 := mul_ne_zero (prim.q_ne_zero _ _ hK h1) (prim.q_ne_zero _ _ hd h1)
  have hct : c ≠ ⊤ := ENNReal.mul_ne_top (prim.q_ne_top _ _ hK h1) (prim.q_ne_top _ _ hd h1)
  have hI0 : ((IchF P.N P.xch f).card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨x, hx⟩).ne'
  have hgeo : ∑ k ∈ Finset.range (P.Tout), r ^ k ≤ (1 - r)⁻¹ :=
    (ENNReal.sum_le_tsum _).trans_eq (ENNReal.tsum_geometric r)
  have h1r : ((IchF P.N P.xch f).card : ℝ≥0∞) * c ≤ 1 - r :=
    ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one) hrc
  calc (prim.chPropAt P (Tcz P) (repZ f)).outProb (· = some (some x)) *
        ∑ k ∈ Finset.range (P.Tout), r ^ k
      ≤ c * (((IchF P.N P.xch f).card : ℝ≥0∞) * c)⁻¹ :=
        mul_le_mul' ha (hgeo.trans (ENNReal.inv_le_inv.2 h1r))
    _ = ((IchF P.N P.xch f).card : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl hI0) (Or.inl (ENNReal.natCast_ne_top _)), mul_left_comm,
          ENNReal.mul_inv_cancel hc0 hct, mul_one]

/-- **The mass identity**: the capped sampler times out or outputs a member of `I_ch`,
`Pr[timeout] + ∑_{x ∈ I_ch} Pr[x] = 1`. -/
theorem chDraw_mass (P : Params) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree) :
    (prim.chDraw P f).outProb (· = none) +
      ∑ x ∈ IchF P.N P.xch f, (prim.chDraw P f).outProb (· = some x) = 1 := by
  classical
  have h := Comp.sum_outProb_eq_one_of_out (prim.meas_chDraw P f) (prim.returns_chDraw P f)
    (insert none ((IchF P.N P.xch f).image some)) (fun ω o ho => ?_)
  · rwa [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at h
  · rcases prim.chDraw_out P f hf hdeg ω o ho with rfl | ⟨x, hx, rfl⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)

/-- **The law in the form the coupling bound takes** (`iid_pair_cert_ge`): with
`p(x) = Pr[chDraw = x]` and `f = Pr[timeout]` (reals), `p ≥ 0`, `p(x) ≤ 1/|I_ch|` on `I_ch`,
`f ≥ 0`, and `f + ∑_{x ∈ I_ch} p(x) = 1`. -/
theorem chDraw_real (P : Params) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (hdd : f.natDegree ≤ P.d) (hK : 1 ≤ P.xch - P.xch / 2) (hd : 1 ≤ P.d) (h1 : 1 ≤ P.Tel) :
    (∀ x ∈ IchF P.N P.xch f, ((prim.chDraw P f).outProb (· = some x)).toReal ≤
        1 / (IchF P.N P.xch f).card) ∧
      ((prim.chDraw P f).outProb (· = none)).toReal +
        ∑ x ∈ IchF P.N P.xch f, ((prim.chDraw P f).outProb (· = some x)).toReal = 1 := by
  refine ⟨fun x hx => ?_, ?_⟩
  · have hI0 : ((IchF P.N P.xch f).card : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.2 ⟨x, hx⟩).ne'
    have h := ENNReal.toReal_mono (ENNReal.inv_ne_top.2 hI0)
      (prim.chDraw_some_le P f hf hdeg hdd hK hd h1 x hx)
    rwa [ENNReal.toReal_inv, ENNReal.toReal_natCast, ← one_div] at h
  · have h := congrArg ENNReal.toReal (prim.chDraw_mass P f hf hdeg)
    set A := (prim.chDraw P f).outProb (· = none)
    set B := ∑ x ∈ IchF P.N P.xch f, (prim.chDraw P f).outProb (· = some x)
    have hA : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    have hB : B ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun x _ => ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
    rw [ENNReal.toReal_add hA hB, ENNReal.toReal_one] at h
    rw [← h]; congr 1
    exact (ENNReal.toReal_sum fun x _ => ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one).symm

end Primitives


/-! ### The timeout of the capped sampler (PDF pp. 41–42, 45)

"capping outer proposals at `⌈exp(2Λ̂_{1/3})⌉` and Cantor–Zassenhaus splits at `⌈20d(L̂₁+1)²⌉`"
(PDF p. 41); "Each sample therefore needs expected `O(d ln x_ch)` proposals, giving […] capped
timeout probability `≤ L_N(1/3, −1)`" (PDF p. 42). A proposal times out when one of its two
elementary draws does (probability `< 2^{−T_el}` each, §2.1, PDF p. 8) or the Cantor–Zassenhaus
cap is reached (`czRootsC_none_le`, `|R| ≤ d`); the outer cap is reached with probability
`≤ (1 − |I_ch| q q′)^{T_out}` (`chProp_reject_add_le`). `Comp.capLoop_none_le` gives
`Pr[timeout] ≤ T_out · t + r^{T_out}` (`chDraw_none_le`, `chDraw_none_real`). -/

namespace Comp

variable {α : Type}

/-- A deterministic first part: the bind's probability of `Q` is at most the continuation's at
the value (no measurability needed for an upper bound; the odd coins are fair coins). -/
theorem outProb_bind_det_le {β : Type} [Sized α] {c : Comp α} {v : α}
    (hv : ∀ ω, c.out ω = some v) (f : α → Comp β) (Q : β → Prop) :
    (c >>=ᶜ f).outProb Q ≤ (f v).outProb Q := by
  have hS : {ω | ∃ x, (c >>=ᶜ f).out ω = some x ∧ Q x} =
      odds ⁻¹' {ω | ∃ x, (f v).out ω = some x ∧ Q x} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Comp.out_bind, hv, Option.bind_some]
  have hmap : coinMeasure.map odds = coinMeasure := by
    have h : odds = Prod.snd ∘ coinSplit := rfl
    rw [h, ← Measure.map_map measurable_snd measurePreserving_coinSplit.measurable,
      measurePreserving_coinSplit.map_eq, Measure.map_snd_prod, measure_univ, one_smul]
  unfold Comp.outProb
  rw [hS]
  calc _ ≤ coinMeasure.map odds {ω | ∃ x, (f v).out ω = some x ∧ Q x} :=
        Measure.le_map_apply measurable_odds.aemeasurable _
    _ = _ := by rw [hmap]

theorem outProb_mono {c : Comp α} {Q Q' : α → Prop} (h : ∀ a, Q a → Q' a) :
    c.outProb Q ≤ c.outProb Q' :=
  measure_mono fun _ ⟨v, hv, hq⟩ => ⟨v, hv, h v hq⟩

end Comp

namespace Primitives

variable (prim : Primitives)

/-- The number of roots of `f̃ mod ℓ` is at most `deg f̃` (`r_ℓ ≤ d`, PDF p. 42). -/
theorem card_rootsF_le (f : ℤ[X]) (hf : f.Monic) (ℓ : ℕ) [Fact ℓ.Prime] :
    (rootsF f ℓ).card ≤ f.natDegree := by
  classical
  set fb := f.map (Int.castRingHom (ZMod ℓ))
  have hfb : fb ≠ 0 := (hf.map _).ne_zero
  have hsub : rootsF f ℓ ⊆ fb.roots.toFinset := fun a ha => by
    rw [Multiset.mem_toFinset, mem_roots hfb]
    exact (Finset.mem_filter.1 ha).2
  calc (rootsF f ℓ).card ≤ fb.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card fb.roots := Multiset.toFinset_card_le _
    _ ≤ fb.natDegree := card_roots' fb
    _ = f.natDegree := hf.natDegree_map _

/-- The Cantor–Zassenhaus timeout bound `2^d (7/8)^{T_cz} + T_cz 2^{−T}` (`czRootsC_none_le`). -/
noncomputable def czB (d Tcz T : ℕ) : ℝ≥0∞ :=
  2 ^ d * (7 * 8⁻¹ : ℝ≥0∞) ^ Tcz + Tcz * (2⁻¹ : ℝ≥0∞) ^ T

/-- **The steps after AKS time out with probability `≤ 2^d (7/8)^{T_cz} + T_cz 2^{−T_el}`**: only
the Cantor–Zassenhaus root finding of `g = ∏_{s ∈ R}(X − s)` can time out (`|R| ≤ d`, `ℓ > 9`). -/
theorem chPrime_none_le (P : Params) (Tcz : ℕ) (f : ℤ[X]) (hf : f.Monic)
    (hdd : f.natDegree ≤ P.d) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : 9 < ℓ) (hT : 2 ≤ P.Tel) (k : ℕ) :
    (prim.chPrime P Tcz (repZ f) ℓ k).outProb (· = none) ≤ czB P.d Tcz P.Tel := by
  classical
  have hℓ1 : 1 ≤ ℓ := by omega
  unfold chPrime
  refine (Comp.outProb_bind_det_le (DetCost.out_run _) _ _).trans ?_
  refine (Comp.outProb_bind_det_le (DetCost.out_run _) _ _).trans ?_
  try dsimp only
  split_ifs with hr
  · simp [Comp.outProb_pure]
  refine (Comp.outProb_bind_det_le (prim.detVal_flRedC_repZ f).out _ _).trans ?_
  refine (Comp.outProb_bind_det_le (prim.detVal_flDerivC _).out _ _).trans ?_
  refine (Comp.outProb_bind_det_le (prim.detVal_flGcdC _ _).out _ _).trans ?_
  try dsimp only
  split_ifs with hg
  · simp [Comp.outProb_pure]
  rw [← rep_X ℓ]
  refine (Comp.outProb_bind_det_le (prim.detVal_flPowModC _ _ _).out _ _).trans ?_
  refine (Comp.outProb_bind_det_le (prim.detVal_flSubC _ _).out _ _).trans ?_
  refine (Comp.outProb_bind_det_le (prim.detVal_flGcdC _ _).out _ _).trans ?_
  refine (Comp.outProb_bind_det_le (prim.out_subC _ _) _ _).trans ?_
  refine (Comp.outProb_bind_det_le (DetCost.out_run _) _ _).trans ?_
  try dsimp only
  rw [gcd_powmod_eq, half_toNat ℓ hℓ1, Comp.outProb_bind_pure (prim.meas_czRootsC _ _ _ _)]
  refine (Comp.outProb_mono fun a ha => ?_).trans
    ((prim.czRootsC_none_le P.Tel Tcz hT hℓ (rootsF f ℓ)).trans ?_)
  · rcases a with _ | srt
    · rfl
    · simp at ha
  · unfold czB
    gcongr
    · norm_num
    · exact (card_rootsF_le f hf ℓ).trans hdd

/-- **A proposal's body times out with probability `≤ 2^d (7/8)^{T_cz} + T_cz 2^{−T_el}`** (for
draws in range; `ℓ > ⌊x_ch/2⌋ ≥ 9`). -/
theorem chBody_none_le (P : Params) (Tcz : ℕ) (f : ℤ[X]) (hf : f.Monic)
    (hdd : f.natDegree ≤ P.d) (h9 : 9 ≤ P.xch / 2) (hT : 2 ≤ P.Tel) (v k : ℕ)
    (hin : v < P.xch - P.xch / 2 ∧ k < P.d) :
    (prim.chBodyAt P Tcz (repZ f) v k).outProb (· = none) ≤ czB P.d Tcz P.Tel := by
  classical
  unfold chBodyAt chBody
  rw [if_pos hin]
  refine (Comp.outProb_bind_det_le (DetCost.out_run _) _ _).trans ?_
  try dsimp only
  have hl : (((P.xch / 2 + 1 : ℕ) : ℤ) + (v : ℤ)).toNat = P.xch / 2 + 1 + v := by omega
  by_cases h2 : 2 ≤ (((P.xch / 2 + 1 : ℕ) : ℤ) + (v : ℤ)).toNat
  · rw [dif_pos h2]
    refine (Comp.outProb_bind_det_le (DetCost.out_runSpec _) _ _).trans ?_
    beta_reduce
    by_cases hpr : ((((P.xch / 2 + 1 : ℕ) : ℤ) + (v : ℤ)).toNat).Prime
    · rw [dif_pos (by simpa using hpr)]
      have := Fact.mk hpr
      exact prim.chPrime_none_le P Tcz f hf hdd _ (by rw [hl]; omega) hT k
    · rw [dif_neg (by simpa using hpr), Comp.outProb_pure]
      simp
  · rw [dif_neg h2, Comp.outProb_pure]
    simp

/-- **A proposal times out with probability `≤ 2 · 2^{−T_el} + 2^d (7/8)^{T_cz} + T_cz 2^{−T_el}`**:
one of the two elementary draws (`< 2^{−T_el}` each, §2.1) or the Cantor–Zassenhaus cap. -/
theorem chProp_none_le (P : Params) (Tcz : ℕ) (f : ℤ[X]) (hf : f.Monic)
    (hdd : f.natDegree ≤ P.d) (hK : 1 ≤ P.xch - P.xch / 2) (hd : 1 ≤ P.d) (h1 : 1 ≤ P.Tel)
    (h9 : 9 ≤ P.xch / 2) (hT : 2 ≤ P.Tel) :
    (prim.chPropAt P Tcz (repZ f)).outProb (· = none) ≤
      2 * (2⁻¹ : ℝ≥0∞) ^ P.Tel + czB P.d Tcz P.Tel := by
  classical
  refine (prim.outProb_chProp_le P Tcz (repZ f) hK hd h1 _).trans ?_
  simp only [if_true, one_mul]
  set fK := failProb (prim.uniformCapped (P.xch - P.xch / 2) P.Tel hK h1).1
  set fD := failProb (prim.uniformCapped P.d P.Tel hd h1).1
  set B := czB P.d Tcz P.Tel
  have hfK : fK ≤ 2⁻¹ ^ P.Tel := (prim.uniformCapped _ _ hK h1).2.2.1.le
  have hfD : fD ≤ 2⁻¹ ^ P.Tel := (prim.uniformCapped _ _ hd h1).2.2.1.le
  have hin : ∀ v ∈ Finset.range (P.xch - P.xch / 2), ∑ k ∈ Finset.range P.d,
      (prim.chBodyAt P Tcz (repZ f) v k).outProb (· = none) * prim.chQk P hd h1 ≤ B := by
    intro v hv
    calc ∑ k ∈ Finset.range P.d,
          (prim.chBodyAt P Tcz (repZ f) v k).outProb (· = none) * prim.chQk P hd h1
        ≤ ∑ _k ∈ Finset.range P.d, B * prim.chQk P hd h1 :=
          Finset.sum_le_sum fun k hk => mul_le_mul_left (prim.chBody_none_le P Tcz f hf hdd h9
            hT v k ⟨Finset.mem_range.1 hv, Finset.mem_range.1 hk⟩) _
      _ = B * ((P.d : ℝ≥0∞) * prim.chQk P hd h1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ = B * (1 - fD) := by rw [chQk, prim.K_mul_q]
      _ ≤ B * 1 := mul_le_mul_right tsub_le_self _
      _ = B := mul_one B
  calc fK + ∑ v ∈ Finset.range (P.xch - P.xch / 2), (fD + ∑ k ∈ Finset.range P.d,
        (prim.chBodyAt P Tcz (repZ f) v k).outProb (· = none) * prim.chQk P hd h1) *
          prim.chQ P hK h1
      ≤ fK + ∑ _v ∈ Finset.range (P.xch - P.xch / 2), (fD + B) * prim.chQ P hK h1 := by
        gcongr with v hv
        exact hin v hv
    _ = fK + (fD + B) * (((P.xch - P.xch / 2 : ℕ) : ℝ≥0∞) * prim.chQ P hK h1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ = fK + (fD + B) * (1 - fK) := by rw [chQ, prim.K_mul_q]
    _ ≤ fK + (fD + B) * 1 := by gcongr; exact tsub_le_self
    _ ≤ 2⁻¹ ^ P.Tel + (2⁻¹ ^ P.Tel + B) * 1 := by gcongr
    _ = 2 * 2⁻¹ ^ P.Tel + B := by ring

/-- **Timeout of the capped sampler** (Lemma 5.1(3), PDF pp. 41–42, 45; `Comp.capLoop_none_le`):
`Pr[timeout] ≤ T_out (2 · 2^{−T_el} + 2^d (7/8)^{T_cz} + T_cz 2^{−T_el}) +
(1 − |I_ch| q q′)^{T_out}`. -/
theorem chDraw_none_le (P : Params) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (hdd : f.natDegree ≤ P.d) (hK : 1 ≤ P.xch - P.xch / 2) (hd : 1 ≤ P.d) (h1 : 1 ≤ P.Tel)
    (h9 : 9 ≤ P.xch / 2) (hT : 2 ≤ P.Tel) :
    (prim.chDraw P f).outProb (· = none) ≤
      P.Tout * (2 * (2⁻¹ : ℝ≥0∞) ^ P.Tel + czB P.d (Tcz P) P.Tel) +
        (1 - (IchF P.N P.xch f).card * (prim.chQ P hK h1 * prim.chQk P hd h1)) ^ P.Tout := by
  rw [prim.outProb_chDraw]
  unfold chDrawAt
  refine (Comp.capLoop_none_le _ (prim.meas_chPropAt _ _ _)).trans ?_
  gcongr
  · exact prim.chProp_none_le P (Tcz P) f hf hdd hK hd h1 h9 hT
  · refine ENNReal.le_sub_of_add_le_right (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top (prim.q_ne_top _ _ hK h1) (prim.q_ne_top _ _ hd h1))) ?_
    exact prim.chProp_reject_add_le P (Tcz P) f hf hdeg hdd hK hd h1

theorem toReal_two_inv_pow (T : ℕ) : ((2⁻¹ : ℝ≥0∞) ^ T).toReal = (1 / 2 : ℝ) ^ T := by
  rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

/-- `q ≥ 1/(2K)` in reals (`f < 2^{−T} ≤ 1/2`). -/
theorem toReal_q_ge (K T : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) :
    1 / (2 * (K : ℝ)) ≤ ((1 - failProb (prim.uniformCapped K T hK hT).1) / (K : ℝ≥0∞)).toReal := by
  set fl := failProb (prim.uniformCapped K T hK hT).1
  have hf : fl ≤ 2⁻¹ := (prim.uniformCapped K T hK hT).2.2.1.le.trans
    (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
  have hft : fl ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hf
  have hfr : fl.toReal ≤ 1 / 2 := by
    have := ENNReal.toReal_mono (by norm_num) hf
    rwa [ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← one_div] at this
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rw [ENNReal.toReal_div, ENNReal.toReal_sub_of_le (hf.trans (by norm_num)) ENNReal.one_ne_top,
    ENNReal.toReal_one, ENNReal.toReal_natCast, div_le_div_iff₀ (by positivity) hK0]
  nlinarith

/-- **The timeout bound in reals**: `Pr[timeout] ≤ T_out (2 · 2^{−T_el} + 2^d (7/8)^{T_cz} +
T_cz 2^{−T_el}) + (1 − |I_ch| / (4 K d))^{T_out}`, `K = x_ch − ⌊x_ch/2⌋`, and
`|I_ch| / (4 K d) ≤ 1`. -/
theorem chDraw_none_real (P : Params) (f : ℤ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree)
    (hdd : f.natDegree ≤ P.d) (hK : 1 ≤ P.xch - P.xch / 2) (hd : 1 ≤ P.d)
    (h9 : 9 ≤ P.xch / 2) (hT : 2 ≤ P.Tel) :
    ((prim.chDraw P f).outProb (· = none)).toReal ≤
      P.Tout * (2 * (1 / 2 : ℝ) ^ P.Tel + (2 ^ P.d * (7 / 8 : ℝ) ^ Tcz P +
        Tcz P * (1 / 2 : ℝ) ^ P.Tel)) +
        (1 - (IchF P.N P.xch f).card / (4 * ((P.xch - P.xch / 2 : ℕ) : ℝ) * P.d)) ^ P.Tout ∧
      (IchF P.N P.xch f).card / (4 * ((P.xch - P.xch / 2 : ℕ) : ℝ) * P.d) ≤ 1 := by
  have h1 : 1 ≤ P.Tel := by omega
  have hm := prim.meas_chPropAt P (Tcz P) (repZ f)
  set t := (prim.chPropAt P (Tcz P) (repZ f)).outProb (· = none)
  set r := (prim.chPropAt P (Tcz P) (repZ f)).outProb (· = some none)
  set q := prim.chQ P hK h1
  set q' := prim.chQk P hd h1
  have hF : ((prim.chDraw P f).outProb (· = none)).toReal ≤
      P.Tout * t.toReal + r.toReal ^ P.Tout := by
    rw [prim.outProb_chDraw]
    have h := Comp.capLoop_none_le (P.Tout) hm
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top _) (Comp.outProb_ne_top _ _),
      ENNReal.pow_ne_top (Comp.outProb_ne_top _ _)⟩) h
    rwa [ENNReal.toReal_add (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (Comp.outProb_ne_top _ _)) (ENNReal.pow_ne_top (Comp.outProb_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow] at h'
  have ht : t.toReal ≤ 2 * (1 / 2 : ℝ) ^ P.Tel + (2 ^ P.d * (7 / 8 : ℝ) ^ Tcz P +
      Tcz P * (1 / 2 : ℝ) ^ P.Tel) := by
    have h := prim.chProp_none_le P (Tcz P) f hf hdd hK hd h1 h9 hT
    have hB : czB P.d (Tcz P) P.Tel ≠ ⊤ := by unfold czB; finiteness
    have h' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨by finiteness, hB⟩) h
    rw [ENNReal.toReal_add (by finiteness) hB, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      toReal_two_inv_pow] at h'
    refine h'.trans_eq ?_
    unfold czB
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, ENNReal.toReal_natCast,
      toReal_two_inv_pow]
    norm_num
  have hr : r.toReal + (IchF P.N P.xch f).card * (q.toReal * q'.toReal) ≤ 1 := by
    have h := prim.chProp_reject_add_le P (Tcz P) f hf hdeg hdd hK hd h1
    have hq : q * q' ≠ ⊤ := ENNReal.mul_ne_top (prim.q_ne_top _ _ hK h1) (prim.q_ne_top _ _ hd h1)
    have h' := ENNReal.toReal_mono ENNReal.one_ne_top h
    rwa [ENNReal.toReal_add (Comp.outProb_ne_top _ _) (ENNReal.mul_ne_top
      (ENNReal.natCast_ne_top _) hq), ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_one] at h'
  have hqK := prim.toReal_q_ge _ _ hK h1
  have hqd := prim.toReal_q_ge _ _ hd h1
  have hK0 : (0 : ℝ) < ((P.xch - P.xch / 2 : ℕ) : ℝ) := by exact_mod_cast hK
  have hd0 : (0 : ℝ) < (P.d : ℝ) := by exact_mod_cast hd
  have hqq : (IchF P.N P.xch f).card / (4 * ((P.xch - P.xch / 2 : ℕ) : ℝ) * P.d) ≤
      (IchF P.N P.xch f).card * (q.toReal * q'.toReal) := by
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc (4 * ((P.xch - P.xch / 2 : ℕ) : ℝ) * P.d)⁻¹
        = 1 / (2 * ((P.xch - P.xch / 2 : ℕ) : ℝ)) * (1 / (2 * (P.d : ℝ))) := by
          field_simp; ring
      _ ≤ q.toReal * q'.toReal := mul_le_mul hqK hqd (by positivity) ENNReal.toReal_nonneg
  have hr0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  exact ⟨hF.trans (add_le_add (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
    (pow_le_pow_left₀ hr0 (by linarith) _)), by linarith⟩

end Primitives

end IntegerFactorization
