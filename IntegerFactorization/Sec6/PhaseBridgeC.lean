module

public import IntegerFactorization.Sec6.PhaseCleanC
public import IntegerFactorization.Sec6.PassCoinsC

@[expose] public section

/-!
# Step 3 over `Comp`: the collection is the frozen blind collector (PDF pp. 47–48)

Proof of Theorem 1.1, Step 3 (PDF p. 47): "View the `M_cap` independent capped draws
`z_1, …, z_{M_cap}` … as pre-sampled"; (p. 48) "Because `Factor` has zero error, its returned
factorizations depend solely on `w_m`". Here the Comp phase's Steps 3–5 (`restC`) are matched with
the blind collector `frozenBlind` (Sec6/PhaseBlindC.lean) for the trials' tail coins:

* `out_restC`: the value of Steps 3–5 is the loop's passes (`runSeq`) on the coins
  `evens (odds^[k] (loopCoins ω))`, then the final check and Steps 4–5 (`finRest`);
* `measurePreserving_drawTail`: the trials' draw coins `a_k` and tail coins `b_k` are independent
  fair coin sequences (`(a, b) ∼ (⊗ coin) ⊗ (⊗ coin)`);
* `out_trialC_pass`: a trial whose draw gives `z_m` splits at `gcd(z_m, N)` if that is not `1`, and
  is otherwise the trial on `w_m = z_m² mod N` with its tail coins (`tailV`);
* `bridge_scan`, `restC_split_of_frozen`: if every draw gives `z_m` and the tail coins are clean
  (`TailClean`) on every unit, then whenever the frozen collector's outcome on `z` is a proper
  divisor `d`, the Comp phase's Steps 3–5 return `split d`.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp
open Phase

namespace PhaseC

variable (prim : Primitives) {P : Params} (fac : ℕ → Comp (List (ℕ × ℕ)))

/-! ### The coins of the trials inside `restC` -/

/-- The coins of Step 3's loop inside `restC` (`restC = bindDC step3C _`,
`step3C = sqrtHalfC >>= (loop >>= final)`). -/
def loopCoins (ω : ℕ → Bool) : ℕ → Bool := evens (odds (evens ω))

/-- The coins of trial `k`: pass `k` of the loop reads `evens (odds^[k] ·)` of the loop's coins
(`out_iterate_runSeq`), and its trial the even part of those (`collectPass`). -/
def trialCoins (ω : ℕ → Bool) (k : ℕ) : ℕ → Bool := evens (evens (odds^[k] (loopCoins ω)))

/-- The draw coins `a_k` (of `z_k`) and the tail coins `b_k` of the trials `k < M`. -/
def drawTail (M : ℕ) (ω : ℕ → Bool) : (Fin M → ℕ → Bool) × (Fin M → ℕ → Bool) :=
  (fun k => evens (trialCoins ω k), fun k => odds^[3] (trialCoins ω k))

theorem measurePreserving_evens : MeasurePreserving evens coinMeasure coinMeasure :=
  ⟨measurable_evens, Comp.map_evens⟩

theorem measurePreserving_odds_iterate (k : ℕ) :
    MeasurePreserving (odds^[k]) coinMeasure coinMeasure :=
  ⟨Comp.measurable_odds_iterate k, Comp.map_odds_iterate k⟩

theorem measurePreserving_loopCoins : MeasurePreserving loopCoins coinMeasure coinMeasure :=
  measurePreserving_evens.comp ((measurePreserving_odds_iterate 1).comp measurePreserving_evens)

/-- A trial's draw coins and tail coins are independent fair coin sequences. -/
theorem measurePreserving_trialDrawTail :
    MeasurePreserving (fun c => (evens (evens c), odds^[3] (evens c))) coinMeasure
      (coinMeasure.prod coinMeasure) := by
  have h := ((MeasurePreserving.id coinMeasure).prod (measurePreserving_odds_iterate 2)).comp
    (measurePreserving_coinSplit.comp measurePreserving_evens)
  convert h using 1
  funext c
  simp only [Function.comp_apply, coinSplit, Prod.map_apply, id_eq, Prod.mk.injEq, true_and]
  exact Function.iterate_succ_apply odds 2 (evens c)

/-- **The trials' draw coins and tail coins** (PDF p. 47: the trials are independent, the draws
`z_m` independent of the rest): `ω ↦ ((a_k)_k, (b_k)_k)` is measure preserving to
`(⊗_k coin) ⊗ (⊗_k coin)`. -/
theorem measurePreserving_drawTail (M : ℕ) :
    MeasurePreserving (drawTail M) coinMeasure
      ((Measure.pi fun _ : Fin M => coinMeasure).prod
        (Measure.pi fun _ : Fin M => coinMeasure)) := by
  have h1 := (Comp.measurePreserving_passCoins M).comp measurePreserving_loopCoins
  have h2 := measurePreserving_pi (fun _ : Fin M => coinMeasure)
    (fun _ : Fin M => coinMeasure.prod coinMeasure) fun _ => measurePreserving_trialDrawTail
  have h3 := measurePreserving_arrowProdEquivProdArrow (ℕ → Bool) (ℕ → Bool) (Fin M)
    (fun _ => coinMeasure) (fun _ => coinMeasure)
  exact (h3.comp h2).comp h1

/-! ### The value of Steps 3–5 -/

/-- Step 3's final check ("If fewer than `R_tot` trials are accepted after `m = M_cap`, restart")
and Steps 4–5, on the loop's final state. -/
noncomputable def finRest [StatedStepCosts prim.C] (D : SetupData P) : LSt → Comp (DOut Bool)
  | .ok (zs, acc) => if acc.length < D.2.1.1 then Comp.pure .fail else step45C prim D zs acc
  | .fail => Comp.pure .fail
  | .split g => Comp.pure (.split g)

/-- **The value of Steps 3–5**: the loop's passes on the coins `evens (odds^[k] (loopCoins ω))`,
then `finRest`. -/
theorem out_restC [StatedStepCosts prim.C] (D : SetupData P) (ω : ℕ → Bool) :
    (restC prim P fac D).out ω =
      (Comp.runSeq (collectPass prim D.1 fac (D.1.X.C.P.sqrtHalf : ℤ) D.2.2.1 D.2.2.2.1 D.2.2.2.2
        D.2.1.1) (List.range D.2.1.2) (.ok ([], []))
          fun k => evens (odds^[k] (loopCoins ω))).bind fun st =>
        (finRest prim D st).out (odds ω) := by
  unfold restC Comp.bindDC step3C
  rw [Comp.out_bind, Comp.out_bind, DescCtx.out_sqrtHalfC, Option.bind_some, Comp.out_bind,
    Comp.out_iterate_runSeq]
  simp only [loopCoins]
  rcases Comp.runSeq _ _ _ _ with _ | st
  · rfl
  · rw [Option.bind_some, Option.bind_some]
    rcases st with _ | g | ⟨zs, acc⟩
    · rfl
    · rfl
    · dsimp only
      by_cases h : acc.length < D.2.1.1
      · simp only [h, ↓reduceIte, finRest]; rfl
      · simp only [h, ↓reduceIte, finRest]; rfl

/-! ### The runs of the loop on stopped states -/

theorem runSeq_collect_split [StatedStepCosts prim.C] (s : ℤ) (ps : List ℕ)
    (fb₁ fb₂ : List (ℕ × ℕ)) (R : ℕ) (σ : Setup P)
    (g : ℕ) : ∀ (xs : List ℕ) (cs : ℕ → ℕ → Bool),
      Comp.runSeq (collectPass prim σ fac s ps fb₁ fb₂ R) xs (.split g) cs = some (.split g)
  | [], _ => rfl
  | x :: xs, cs => by
    rw [Comp.runSeq]
    exact runSeq_collect_split s ps fb₁ fb₂ R σ g xs _

theorem runSeq_collect_full [StatedStepCosts prim.C] (s : ℤ) (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ))
    (R : ℕ) (σ : Setup P)
    (zs : List ℕ) (acc : List (ℕ × Acc)) (hR : R ≤ acc.length) :
    ∀ (xs : List ℕ) (cs : ℕ → ℕ → Bool),
      Comp.runSeq (collectPass prim σ fac s ps fb₁ fb₂ R) xs (.ok (zs, acc)) cs =
        some (.ok (zs, acc))
  | [], _ => rfl
  | x :: xs, cs => by
    rw [Comp.runSeq]
    simp only [collectPass, hR, ↓reduceIte]
    exact runSeq_collect_full s ps fb₁ fb₂ R σ zs acc hR xs _

/-! ### One trial whose draw gives `z_m` -/

variable (σ : Setup P)

theorem gcd_mod_eq (a N : ℕ) : Nat.gcd (a % N) N = Nat.gcd a N := by
  exact (Nat.gcd_rec N a).symm.trans (Nat.gcd_comm N a)

/-- `w_m = z_m² mod N` is a unit exactly when `z_m` is. -/
theorem gcd_sq_ne_one_iff (z N : ℕ) : Nat.gcd (z * z % N) N ≠ 1 ↔ Nat.gcd z N ≠ 1 := by
  rw [gcd_mod_eq]
  have : Nat.Coprime (z * z) N ↔ Nat.Coprime z N := by rw [Nat.coprime_mul_iff_left, and_self]
  exact not_congr this

/-- **A trial whose draw gives `z ∈ {1, …, N − 1}`** (Definition 6.1, Step 3(a), PDF p. 45): it
splits at `gcd(z, N)` unless that is `1` (then `1 < gcd(z, N) < N`); otherwise it is the trial on
`w = z² mod N` with the tail coins `odds^[3] c` (`tailV`), `z` stored as the tag. -/
theorem out_trialC_pass [StatedStepCosts prim.C] (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ))
    (hfac : FacSpec fac P.N) {s : ℤ}
    (hs : s < P.N) {c : ℕ → Bool} {z : ℕ} (hz1 : 1 ≤ z) (hzN : z < P.N)
    (hd : (drawZC prim (P := P)).out (evens c) = some (some z)) :
    (trialC prim σ fac s ps fb₁ fb₂).out c =
      if Nat.gcd z P.N = 1 then (tailV prim σ fac ps fb₁ fb₂ s (z * z % P.N) (odds^[3] c)).map
        (setZ z) else some (.split (Nat.gcd z P.N)) := by
  rw [out_trialC prim σ fac ps fb₁ fb₂ hfac s hs c, hd, Option.bind_some]
  have hg0 : 0 < Nat.gcd z P.N := Nat.gcd_pos_of_pos_left _ hz1
  have hgz : Nat.gcd z P.N ≤ z := Nat.le_of_dvd hz1 (Nat.gcd_dvd_left _ _)
  dsimp only
  by_cases h1 : Nat.gcd z P.N = 1
  · simp only [h1, lt_irrefl, false_and, ↓reduceIte]
  · have h2 : 1 < Nat.gcd z P.N ∧ Nat.gcd z P.N < P.N := ⟨by omega, by omega⟩
    simp only [h1, h2, and_self, ↓reduceIte]

/-! ### The bridge: the Comp loop against the frozen collector's `scan` -/

variable {s : ℤ} {M : ℕ} (C : Fin M → ℕ → Bool) (z : Fin M → Fin (P.N - 1))

/-- The frozen collector of the trials with coins `C k` (tail coins `odds^[3] (C k)`). -/
noncomputable abbrev fzB
    [StatedStepCosts prim.C] : Blind P.N := frozenBlind σ prim fac s M fun k => odds^[3] (C k)

/-- `w_m = z_m²` in `ZMod N`. -/
noncomputable abbrev wOf (m : Fin M) : ZMod P.N := ((Blind.zval z m : ℕ) : ZMod P.N) ^ 2

/-- One pass of the Comp loop on the stored primes and factor bases, with `R = R_tot`. -/
noncomputable abbrev stepS [StatedStepCosts prim.C] : ℕ → LSt → Comp LSt :=
  collectPass prim σ fac s (primesB (P := P)) (factorBase σ .one) (factorBase σ .two) (Rtot σ)

/-- The invariant between the Comp loop's accepted records `accC` and the collector's accepted
pairs `acc`, after the trials `pre`. -/
def BInv [StatedStepCosts prim.C] (pre : List (Fin M)) (accC : List (ℕ × Acc))
    (acc : List (Fin M × PRel)) : Prop :=
  accList (P := P) accC = acc.map (fun y => (wOf z y.1, y.2)) ∧
  accC.map Prod.fst = acc.map (fun y => y.1.val) ∧
  (∀ x ∈ accC, AccRecordInv σ x.2 ∧ x.2.2.2 = parity σ (accRel x.2)) ∧
  (∀ y ∈ acc, IsUnit (wOf z y.1) ∧ (fzB prim fac σ (s := s) C).trial (some y.1) (wOf z y.1) =
    .accept y.2) ∧
  (acc.map Prod.fst).Sublist pre

open Classical in
/-- What the Comp loop returns when the frozen collector's `scan` returns `r`. -/
def BridgeOK (r : BOut P.N M) (o : Option LSt) : Prop :=
  match r with
  | .split d => o = some (.split d)
  | .nonunit m => o = some (.split (Nat.gcd (Blind.zval z m) P.N))
  | .rel T Y => ∃ zs accC, o = some (.ok (zs, accC)) ∧ Rtot σ ≤ accC.length ∧
      (∀ x ∈ accC, AccRecordInv σ x.2 ∧ x.2.2.2 = parity σ (accRel x.2)) ∧
      step45V σ zs (accC.map Prod.fst) (accList (P := P) accC) =
        if 1 < Nat.gcd ((∏ m ∈ T, (Blind.zval z m : ZMod P.N)) - Y).val P.N ∧
          Nat.gcd ((∏ m ∈ T, (Blind.zval z m : ZMod P.N)) - Y).val P.N < P.N
        then .split (Nat.gcd ((∏ m ∈ T, (Blind.zval z m : ZMod P.N)) - Y).val P.N) else .fail
  | .fail => True

theorem getD_map_of_prefix {pre ms : List (Fin M)} (h : pre ++ ms = List.finRange M) {m : Fin M}
    (hm : m ∈ pre) {β : Type} (f : Fin M → β) (d : β) : (pre.map f).getD m.val d = f m := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have h1 : (pre ++ ms)[i]'(by simp; omega) = pre[i] := List.getElem_append_left hi
  have h2 : (pre[i]).val = i := by
    have : (List.finRange M)[i]'(by rw [← h]; simp; omega) = pre[i] := by
      rw [← h1]; congr 1; simp [h]
    rw [← this, List.getElem_finRange]
    rfl
  rw [h2, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map]

theorem nodup_of_prefix {pre ms : List (Fin M)} (h : pre ++ ms = List.finRange M) : pre.Nodup :=
  (List.nodup_finRange M).sublist (h ▸ List.sublist_append_left pre ms)

/-- **The bridge, by induction over the trials** (PDF pp. 47–48): started after the trials `pre`
with the invariant `BInv`, the Comp loop's passes on the trials `ms` end as `BridgeOK` says of the
frozen collector's `scan` over `ms`, provided every draw gives `z_m` and the tail coins are clean
on every unit (`TailClean`). -/
theorem bridge_scan [StatedStepCosts prim.C] (hs : s < P.N) (hfac : FacSpec fac P.N)
    (hfacOk : ∀ m, (fac m).Ok)
    (hdraw : ∀ k, (drawZC prim (P := P)).out (evens (C k)) = some (some (Blind.zval z k)))
    (hclean : ∀ k (w : ZMod P.N), IsUnit w → TailClean prim σ fac s w (odds^[3] (C k)))
    (hfin : (fzB prim fac σ (s := s) C).FinishSpec) :
    ∀ (ms pre : List (Fin M)) (acc : List (Fin M × PRel)) (accC : List (ℕ × Acc))
      (cs : ℕ → ℕ → Bool), pre ++ ms = List.finRange M →
      BInv prim fac σ (s := s) C z pre accC acc → acc.length < Rtot σ →
      (∀ i (h : i < ms.length), evens (cs i) = C ms[i]) →
      BridgeOK σ z ((fzB prim fac σ (s := s) C).scan (fun m => some m) (wOf z) ms acc)
        (Comp.runSeq (stepS prim fac σ (s := s)) (ms.map Fin.val)
          (.ok (pre.map (Blind.zval z), accC)) cs) := by
  classical
  intro ms
  induction ms with
  | nil => intro pre acc accC cs _ _ _ _; exact trivial
  | cons m ms ih =>
    intro pre acc accC cs hpre hinv hlt hcs
    obtain ⟨hL, hF, hA, hU, hsub⟩ := hinv
    have hlen : accC.length = acc.length := by
      have := congrArg List.length hF; simpa using this
    have hzm := (z m).isLt
    have hz1 : 1 ≤ Blind.zval z m := Nat.succ_pos _
    have hzN : Blind.zval z m < P.N := by simp only [Blind.zval]; omega
    have : NeZero P.N := ⟨by omega⟩
    have hc0 : evens (cs 0) = C m := hcs 0 (by simp)
    have hcs' : ∀ i (h : i < ms.length), evens ((fun k => cs (k + 1)) i) = C ms[i] :=
      fun i h => hcs (i + 1) (by simp; omega)
    have hpre' : (pre ++ [m]) ++ ms = List.finRange M := by simpa using hpre
    have hwv : (wOf z m).val = Blind.zval z m * Blind.zval z m % P.N := by
      simp only [wOf]
      rw [← Nat.cast_pow, ZMod.val_natCast, sq]
    have hpass := out_trialC_pass prim fac σ (primesB (P := P)) (factorBase σ .one)
      (factorBase σ .two) hfac hs hz1 hzN (hdraw m)
    have hRR : (fzB prim fac σ (s := s) C).R = Rtot σ := rfl
    rw [List.map_cons, Comp.runSeq]
    simp only [stepS, collectPass, show ¬ (Rtot σ ≤ accC.length) by omega, ↓reduceIte]
    rw [Comp.out_bind, hc0, hpass]
    simp only [Blind.scan]
    by_cases hg : Nat.gcd (Blind.zval z m) P.N = 1
    · have hgw : ¬ (Nat.gcd (wOf z m).val P.N ≠ 1) := by
        rw [hwv]; exact fun h => (gcd_sq_ne_one_iff _ _).1 h hg
      have hu : IsUnit (wOf z m) := Blind.isUnit_of_gcd_val (not_not.1 hgw)
      rw [if_neg hgw, if_pos hg]
      obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 (tailV_isSome prim σ fac (primesB (P := P))
        (factorBase σ .one) (factorBase σ .two) hfacOk s (Blind.zval z m * Blind.zval z m % P.N)
        (odds^[3] (C m)))
      have hcl := hclean m (wOf z m) hu
      have ho' : tailS prim σ fac s (wOf z m).val (odds^[3] (C m)) = some o := by
        rw [hwv]; exact ho
      have htr : sanT σ prim fac s (odds^[3] (C m)) (wOf z m) = sanOut σ (wOf z m) (some o) := by
        show sanOut σ _ (tailS prim σ fac s (wOf z m).val (odds^[3] (C m))) = _
        rw [ho']
      rw [htr, ho, Option.map_some, Option.bind_some]
      rcases o with _ | g | z' | ⟨z', a⟩
      · exact absurd ho (tailV_ne_restart prim σ fac _ _ _ s _ _)
      · simp only [sanOut, setZ, Primitives.out_pure, Option.bind_some]
        exact runSeq_collect_split prim fac s _ _ _ _ σ g _ _
      · simp only [sanOut, setZ, Primitives.out_pure, Option.bind_some]
        have := ih (pre ++ [m]) acc accC (fun k => cs (k + 1)) hpre'
          ⟨hL, hF, hA, hU, hsub.trans (List.sublist_append_left _ _)⟩ hlt hcs'
        rw [List.map_append, List.map_singleton] at this
        exact this
      · obtain ⟨hinvA, hpar, hw⟩ := hcl z' a ho'
        have hsan : sanOut σ (wOf z m) (some (.accept z' a)) = .accept (accRel a) := by
          simp only [sanOut, hinvA, hpar, hw, and_self, ↓reduceIte]
        rw [hsan]
        simp only [setZ, Primitives.out_pure, Option.bind_some]
        have hwa : ((a.1 : ℕ) : ZMod P.N) = wOf z m := by rw [hw, ZMod.natCast_zmod_val]
        set accC' := accC ++ [(m.val, a)] with haccC'
        have hL' : accList (P := P) accC' =
            (acc ++ [(m, accRel a)]).map (fun y => (wOf z y.1, y.2)) := by
          unfold accList at hL ⊢
          rw [List.map_append, List.map_append, hL]
          simp [hwa]
        have hF' : accC'.map Prod.fst = (acc ++ [(m, accRel a)]).map (fun y => y.1.val) := by
          rw [List.map_append, List.map_append, hF]; rfl
        have hA' : ∀ x ∈ accC', AccRecordInv σ x.2 ∧ x.2.2.2 = parity σ (accRel x.2) := by
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hA x hx
          · rcases List.mem_singleton.1 hx with rfl
            exact ⟨hinvA, hpar⟩
        have hU' : ∀ y ∈ (acc ++ [(m, accRel a)]), IsUnit (wOf z y.1) ∧
            (fzB prim fac σ (s := s) C).trial (some y.1) (wOf z y.1) = .accept y.2 := by
          intro y hy
          rcases List.mem_append.1 hy with hy | hy
          · exact hU y hy
          · rcases List.mem_singleton.1 hy with rfl
            exact ⟨hu, htr.trans hsan⟩
        have hsub' : ((acc ++ [(m, accRel a)]).map Prod.fst).Sublist (pre ++ [m]) := by
          rw [List.map_append]
          exact hsub.append (List.Sublist.refl _)
        have hlen' : accC'.length = (acc ++ [(m, accRel a)]).length := by
          have := congrArg List.length hF'; simpa using this
        have hzs : pre.map (Blind.zval z) ++ [Blind.zval z m] =
            (pre ++ [m]).map (Blind.zval z) := by
          rw [List.map_append, List.map_singleton]
        rw [hzs]
        have hlenC : accC'.length = acc.length + 1 := by simp [haccC', hlen]
        split_ifs with hR
        · have hRn : acc.length + 1 = Rtot σ := by
            have := hR; simp only [List.length_append, List.length_singleton] at this; exact this
          split
          case h_2 => exact trivial
          rename_i T Y hfm
          refine ⟨_, accC', runSeq_collect_full prim fac s _ _ _ _ σ _ accC' (by omega) _ _,
            by omega, hA', ?_⟩
          obtain ⟨T', Y', hTY, -, hTR, -, -⟩ := hfin
            ((acc ++ [(m, accRel a)]).map fun x => (wOf z x.1, x.2))
            (by simp only [List.length_map, List.length_append, List.length_singleton]; exact hRn)
            (by
              intro x hx
              obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
              exact ⟨(hU' y hy).1, some y.1, (hU' y hy).2⟩)
          have hTY' : (some (T', Y') : Option (Finset ℕ × ZMod P.N)) = some (T, Y) :=
            hTY.symm.trans hfm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hTY')
          have hfm' : finish (paperFinisher P) σ (accList (P := P) accC') = some (T', Y') := by
            rw [hL']; exact hfm
          unfold step45V
          rw [hfm']
          have hTR' : ∀ i ∈ T', i < (acc ++ [(m, accRel a)]).length := fun i hi => by
            simp only [List.length_append, List.length_singleton]; rw [hRn]; exact hTR i hi
          have hnd : ((acc ++ [(m, accRel a)]).map Prod.fst).Nodup :=
            (nodup_of_prefix hpre').sublist hsub'
          have hZ : ∏ i ∈ T', (((pre ++ [m]).map (Blind.zval z)).getD
              ((accC'.map Prod.fst).getD i 0) 0 : ZMod P.N) =
              ∏ m' ∈ (T'.filter (· < (acc ++ [(m, accRel a)]).length)).image
                (fun i => ((acc ++ [(m, accRel a)]).getD i (m, accRel a)).1),
                (Blind.zval z m' : ZMod P.N) := by
            rw [Finset.filter_true_of_mem hTR', Finset.prod_image]
            · refine Finset.prod_congr rfl fun i hi => ?_
              have hi' := hTR' i hi
              have e1 : ((acc ++ [(m, accRel a)]).map (fun y => y.1.val)).getD i 0 =
                  ((acc ++ [(m, accRel a)])[i]'hi').1.val := by
                rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map]
              rw [hF', e1, List.getD_eq_getElem _ _ hi']
              have hmem : (acc ++ [(m, accRel a)])[i].1 ∈ pre ++ [m] :=
                hsub'.subset (List.mem_map.2 ⟨(acc ++ [(m, accRel a)])[i], List.getElem_mem _, rfl⟩)
              rw [getD_map_of_prefix hpre' hmem]
            · intro i hi j hj hij
              have hi' := hTR' i hi
              have hj' := hTR' j hj
              simp only [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
              have : ((acc ++ [(m, accRel a)]).map Prod.fst)[i]'(by simpa using hi') =
                  ((acc ++ [(m, accRel a)]).map Prod.fst)[j]'(by simpa using hj') := by
                rw [List.getElem_map, List.getElem_map]; exact hij
              exact (List.Nodup.getElem_inj_iff hnd).1 this
          dsimp only
          rw [hZ]
        · have hlt' : (acc ++ [(m, accRel a)]).length < Rtot σ := by
            have hR' := hR
            simp only [List.length_append, List.length_singleton] at hR' ⊢
            have : acc.length + 1 ≤ Rtot σ := hlt
            exact lt_of_le_of_ne this hR'
          exact ih (pre ++ [m]) (acc ++ [(m, accRel a)]) accC' (fun k => cs (k + 1)) hpre'
            ⟨hL', hF', hA', hU', hsub'⟩ hlt' hcs'
    · have hgw : Nat.gcd (wOf z m).val P.N ≠ 1 := by rw [hwv]; exact (gcd_sq_ne_one_iff _ _).2 hg
      rw [if_pos hgw, if_neg hg]
      simp only [Primitives.out_pure, Option.bind_some]
      exact runSeq_collect_split prim fac s _ _ _ _ σ _ _ _

/-- The phase's output from the collector's run `r` (`Blind.outcome`). -/
def bOutVal (r : BOut P.N M) : Option ℕ :=
  match r with
  | .split d => some d
  | .nonunit m => some (Nat.gcd (Blind.zval z m) P.N)
  | .rel T Y => some (Nat.gcd ((∏ m ∈ T, (Blind.zval z m : ZMod P.N)) - Y).val P.N)
  | .fail => none

theorem outcome_eq_bOutVal (B : Blind P.N) (ω : Fin M → B.Ω₁) :
    B.outcome ω z = bOutVal z (B.run ω (wOf z)) := by
  unfold Blind.outcome bOutVal
  rw [show (fun m => ((Blind.zval z m : ℕ) : ZMod P.N) ^ 2) = wOf z from rfl]
  rcases B.run ω (wOf z) with _ | _ | _ | _ <;> rfl

open Polynomial in
/-- From `BridgeOK` to the value of Steps 3–5: if the collector's run `r` gives a proper divisor
`d`, the Comp phase's Steps 3–5 return `split d`. -/
theorem restC_of_bridgeOK [StatedStepCosts prim.C] (hN2 : 2 ≤ P.N) (hUo : UnitsOK σ)
    (hdU : ∀ ι, IsUnit
      (((derivative (σ.C.ftil (σ.X.vec ι))).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N))
    (ω : ℕ → Bool) (cs : ℕ → ℕ → Bool) (r : BOut P.N M)
    (hbr : BridgeOK σ z r
      (Comp.runSeq (stepS prim fac σ (s := s)) (List.range M) (.ok ([], [])) cs))
    {d : ℕ} (hd : bOutVal z r = some d) (hp : Proper P.N d) :
    ((Comp.runSeq (stepS prim fac σ (s := s)) (List.range M) (.ok ([], [])) cs).bind fun st =>
      (finRest prim (σ, (Rtot σ, M), (primesB (P := P), factorBase σ .one,
        factorBase σ .two)) st).out ω) = some (.split d) := by
  have hNe : NeZero P.N := ⟨by omega⟩
  rcases r with d' | m' | ⟨T, Y⟩ | -
  · obtain rfl := Option.some.inj hd
    change _ = some (DOut.split d') at hbr
    rw [hbr, Option.bind_some]
    rfl
  · obtain rfl := Option.some.inj hd
    change _ = some (DOut.split _) at hbr
    rw [hbr, Option.bind_some]
    rfl
  · obtain ⟨zs, accC, hrun, hlen, hA, h45⟩ := hbr
    have hdd := Option.some.inj hd
    rw [hrun, Option.bind_some]
    unfold finRest
    dsimp only
    rw [if_neg (by omega), out_step45C prim (σ, (Rtot σ, M), (primesB (P := P),
      factorBase σ .one, factorBase σ .two)) zs accC (by simp [Rtot]) rfl
      (fun x hx => (hA x hx).2) (yok_of_accInv σ hN2 hUo hdU accC fun x hx => (hA x hx).1)]
    dsimp only
    rw [h45, hdd, if_pos ⟨hp.1, hp.2.1⟩]
  · cases hd

open Polynomial in
/-- **The bridge** (PDF pp. 47–48): on coins `ω` whose trials' draws give `z` and whose tail coins
are clean on every unit, if the frozen collector's outcome on `z` is a proper divisor `d`, the Comp
phase's Steps 3–5 return `split d`. -/
theorem restC_split_of_frozen [StatedStepCosts prim.C] (M : ℕ) (hfac : FacSpec fac P.N)
    (hfacOk : ∀ m, (fac m).Ok)
    (hN2 : 2 ≤ P.N) (hUo : UnitsOK σ)
    (hdU : ∀ ι, IsUnit
      (((derivative (σ.C.ftil (σ.X.vec ι))).eval (cdS σ ι * (σ.C.mN : ℤ)) : ℤ) : ZMod P.N))
    (ω : ℕ → Bool) (z : Fin M → Fin (P.N - 1))
    (hdraw : ∀ k : Fin M, (drawZC prim (P := P)).out (evens (trialCoins ω k)) =
      some (some (Blind.zval z k)))
    (hclean : ∀ (k : Fin M) (w : ZMod P.N), IsUnit w →
      TailClean prim σ fac (σ.X.C.P.sqrtHalf : ℤ) w (odds^[3] (trialCoins ω k)))
    (hfin : (fzB prim fac σ (s := (σ.X.C.P.sqrtHalf : ℤ))
      (fun k : Fin M => trialCoins ω k)).FinishSpec)
    {d : ℕ} (hd : (fzB prim fac σ (s := (σ.X.C.P.sqrtHalf : ℤ))
      (fun k : Fin M => trialCoins ω k)).outcome (fun m => some m) z = some d)
    (hp : Proper P.N d) :
    (restC prim P fac (σ, (Rtot σ, M), (primesB (P := P), factorBase σ .one,
      factorBase σ .two))).out ω = some (.split d) := by
  have hs : (σ.X.C.P.sqrtHalf : ℤ) < P.N := by
    have : σ.X.C.P = P := σ.hP
    rw [this]
    have : P.sqrtHalf < P.N := lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.sqrt_lt_self (by omega))
    exact_mod_cast this
  have hbr := bridge_scan prim fac σ (s := (σ.X.C.P.sqrtHalf : ℤ)) (fun k : Fin M => trialCoins ω k)
    z hs hfac hfacOk hdraw hclean hfin (List.finRange M) [] [] []
    (fun k => evens (odds^[k] (loopCoins ω))) (by simp)
    ⟨rfl, rfl, by simp, by simp, by simp⟩ (by simp [Rtot]) (fun i h => by
      rw [List.getElem_finRange]
      rfl)
  simp only [List.map_nil] at hbr
  rw [List.map_coe_finRange_eq_range] at hbr
  rw [outcome_eq_bOutVal] at hd
  rw [out_restC]
  exact restC_of_bridgeOK prim fac σ z hN2 hUo hdU (odds ω) _ _ hbr hd hp
end PhaseC

end IntegerFactorization
