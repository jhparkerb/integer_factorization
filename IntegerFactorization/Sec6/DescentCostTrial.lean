module

public import IntegerFactorization.Sec6.DescentCostNumDef
public import IntegerFactorization.Sec6.WeightCost

@[expose] public section

/-!
# The counted cost of one trial of `DescentTree` (Definition 4.5, PDF pp. 38–39; PDF p. 49)

Step 4 of the proof of Theorem 1.1 (PDF p. 49) counts, per trial, "calling `Factor` on at most
`r + 3 ≤ ln ln N` integers in `[2, N^{1/10}]`"; everything else a trial does is a bounded number
of §2.1 primitives on integers of `O((ln N)²)` bits, the capped draws, and the steps charged
`(ln N)^{O(1)}` (`E_q`, `T_try`, the tuned parameters, `w̃`). Here each of those is one unit `V`
(`DescCtx.Sz`: `V` dominates one §2.1 step on operands below `2^B`, `B ≥ 16 (C+3) (lg N)²`, and
the stated `(ln N)^{O(1)}` charges), and the counts are:
* `facChecksC` (the three checks on `Δ′_t` from its factorization): `facA (lg N) |H|` units;
* `ancCheckC` (one ancestor `t`): `ancA (lg N) |H|` units and one `Factor` call;
* `nodeTrialC`: `T_box + 9d + 30 + |H| · ancA (lg N) |H|` units and `|H| + 2` `Factor` calls
  (`cst_nodeTrialC`);
* `rootTrialC`: `T_box + 9d + 20` units and two `Factor` calls (`cst_rootTrialC`).
-/

namespace IntegerFactorization

open Real LapCost
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace DescCtx

open _root_.IntegerFactorization.Comp Primitives

variable (X : DescCtx) (prim : Primitives) {B V : ℕ} {S₂ : ℝ≥0∞} {T : ℕ∞}

/-- The unit `V` and the operand bound `B` for the descent of `X`: one §2.1 step on operands
below `2^B` (`UnitOK`), `B ≥ 16 (C+3) (lg N)²`, the steps charged by the paper's stated costs
(`(ln N)^{O(1)}`: `C (lg N)^C`), and the time of the steps of Lemma 3.6(2) computed by §2.1
arithmetic (the non-skewness test `≤ 6075 C (lg N)³`, `DescCtx.detB_nonSkewC`; one box proposal
`≤ 194 C (lg N)²`, `DescCtx.expTime_boxPropC_le`); their space follows (`Sz.nonSkewSpace_le`,
`Sz.boxSpace_le`), and the time of `w̃` from a factorization
(`(3 lg N + 3) · C W²`, `W = wtOpBits (lg N)`, `detB_wtC`). -/
structure Sz (B V : ℕ) : Prop where
  unit : prim.UnitOK B V
  big : (prim.C + 3) * (16 * lg X.C.N ^ 2) ≤ B
  pl : prim.C * lg X.C.N ^ prim.C ≤ V
  ns : 6075 * (prim.C * lg X.C.N ^ 3) ≤ V
  bx : 194 * (prim.C * lg X.C.N ^ 2) ≤ V
  wtTime : (3 * lg X.C.N + 3) * (prim.C * wtOpBits (lg X.C.N) ^ 2) ≤ V

variable {X prim}

/-- The space `(8C + 100) lg N` of the non-skewness test (`DescCtx.detB_nonSkewC`) is one unit. -/
theorem Sz.nonSkewSpace_le (h : X.Sz prim B V) : (8 * prim.C + 100) * lg X.C.N ≤ V := by
  have hC := prim.one_le_C
  have h1 : lg X.C.N ≤ prim.C * lg X.C.N := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : prim.C * lg X.C.N ≤ prim.C * lg X.C.N ^ 3 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  have e : (8 * prim.C + 100) * lg X.C.N = 8 * (prim.C * lg X.C.N) + 100 * lg X.C.N := by ring
  have := h.ns
  omega

/-- The space `(4C + 46) lg N` of one box proposal (`DescCtx.space_boxPropC_le`) is one unit. -/
theorem Sz.boxSpace_le (h : X.Sz prim B V) : (4 * prim.C + 46) * lg X.C.N ≤ V := by
  have hC := prim.one_le_C
  have h1 : lg X.C.N ≤ prim.C * lg X.C.N := Nat.le_mul_of_pos_left _ (by omega)
  have h2 : prim.C * lg X.C.N ≤ prim.C * lg X.C.N ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  have e : (4 * prim.C + 46) * lg X.C.N = 4 * (prim.C * lg X.C.N) + 46 * lg X.C.N := by ring
  have := h.bx
  omega

theorem Sz.one_le_V (h : X.Sz prim B V) : 1 ≤ V := by
  have := h.unit.space; omega

theorem Sz.lgN_le (h : X.Sz prim B V) : 16 * lg X.C.N ^ 2 ≤ B :=
  le_trans (Nat.le_mul_of_pos_left _ (by omega)) h.big

/-! ### Sizes -/

/-- `x ≤ N^k`, `k ≤ 16 lg N`: below `2^B`. -/
theorem Sz.lt_of_le_pow (h : X.Sz prim B V) {x k : ℕ} (hx : x ≤ X.C.N ^ k)
    (hk : k ≤ 16 * lg X.C.N) : x < 2 ^ B := by
  have hN := lt_two_pow_lg X.C.N
  have hB1 := h.unit.one_le
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp only [pow_zero] at hx
    exact lt_of_le_of_lt hx (Nat.one_lt_two_pow (by omega))
  have h1 : X.C.N ^ k < 2 ^ (lg X.C.N * k) := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left hN (by omega)
  have h2 : lg X.C.N * k ≤ B := by
    have := h.lgN_le
    have h3 : lg X.C.N * k ≤ lg X.C.N * (16 * lg X.C.N) := Nat.mul_le_mul_left _ hk
    nlinarith
  calc x ≤ X.C.N ^ k := hx
    _ < 2 ^ (lg X.C.N * k) := h1
    _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) h2

theorem Sz.int_lt_of_le_pow (h : X.Sz prim B V) {x : ℤ} {k : ℕ} (hx : x.natAbs ≤ X.C.N ^ k)
    (hk : k ≤ 16 * lg X.C.N) : x.natAbs < 2 ^ B := h.lt_of_le_pow hx hk

theorem Sz.int_lt_of_le_N (h : X.Sz prim B V) {x : ℤ} (hx : x.natAbs ≤ X.C.N) :
    x.natAbs < 2 ^ B :=
  h.lt_of_le_pow (k := 1) (by simpa using hx) (by have := one_le_lg X.C.N; omega)

/-! ### The factorization returned by `Factor` -/

theorem two_pow_card_le {m : ℕ} (hm : 0 < m) : 2 ^ m.primeFactors.card ≤ m := by
  calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.prod_le_prod fun p hp =>
          (Nat.mem_primeFactors.1 hp).1.two_le
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

/-- `|facList m| ≤ log₂ m < lg N` for `1 ≤ m ≤ N`. -/
theorem facList_length_le {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) : (facList m).length ≤ lg N := by
  rw [length_facList]
  have h1 := two_pow_card_le (show 0 < m by omega)
  have h2 := lt_two_pow_lg N
  have : 2 ^ m.primeFactors.card < 2 ^ lg N := by omega
  exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this).le

/-- An entry `(p, e)` of `facList m`: `p` prime, `p^e ≤ m`. -/
theorem mem_facList_le {m : ℕ} (hm : 1 ≤ m) {pe : ℕ × ℕ} (h : pe ∈ facList m) :
    pe.1.Prime ∧ 1 ≤ pe.2 ∧ pe.1 ^ pe.2 ≤ m := by
  obtain ⟨h1, h2⟩ := mem_facList.1 h
  have hp := Nat.prime_of_mem_primeFactors h1
  refine ⟨hp, ?_, ?_⟩
  · rw [h2]; exact (Nat.Prime.dvd_iff_one_le_factorization hp (by omega)).1
      (Nat.dvd_of_mem_primeFactors h1)
  · rw [h2]; exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m pe.1)

theorem mem_facList_exp_lt {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) {pe : ℕ × ℕ}
    (h : pe ∈ facList m) : pe.2 < lg N ∧ pe.1 ≤ N := by
  obtain ⟨hp, he, hpe⟩ := mem_facList_le hm h
  have h2 : 2 ^ pe.2 ≤ pe.1 ^ pe.2 := Nat.pow_le_pow_left hp.two_le _
  have h3 := lt_two_pow_lg N
  have h4 : 2 ^ pe.2 < 2 ^ lg N := by omega
  refine ⟨(Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h4, ?_⟩
  calc pe.1 = pe.1 ^ 1 := (pow_one _).symm
    _ ≤ pe.1 ^ pe.2 := Nat.pow_le_pow_right hp.pos he
    _ ≤ N := hpe.trans hmN

/-! ### `e_{H₀}(p)` -/

/-- **`e_{H₀}(p)` by multiplication** (`eH0C`): at most `lg N` passes of one §2.1 `mul` each on
operands `≤ N`, for `p ≤ N` and `H₀ ≤ N`. -/
theorem cst_eH0C (hS : X.Sz prim B V) {p : ℕ} (hpN : p ≤ X.C.N) (hH0 : X.C.P.H0 ≤ X.C.N) :
    (X.eH0C prim p).Cst V S₂ T (lg X.C.N) 0 2 (· = X.C.P.eH0 p) := by
  have h := hS.unit
  have hsp := h.space
  refine Cst.of_allOut (Comp.allOut_of_out (X.out_eH0C prim p)) ?_
  unfold eH0C
  split
  · exact cst_pure_any trivial
  · next hp =>
    push Not at hp
    have hN1 : 1 ≤ X.C.N := by omega
    have hlt : ∀ {x : ℕ}, x ≤ X.C.N → x < 2 ^ B := fun hx =>
      hS.lt_of_le_pow (k := 1) (by simpa using hx) (by have := one_le_lg X.C.N; omega)
    set I : ℕ × ℤ × Bool → Prop := fun s =>
      1 ≤ s.2.1 ∧ s.2.1 ≤ (max 1 X.C.P.H0 : ℕ) ∧ (s.1 : ℤ) < s.2.1 with hI
    have hxN : ∀ s, I s → s.2.1.natAbs ≤ X.C.N := fun s hs => by
      obtain ⟨h1, h2, -⟩ := hs
      have : (max 1 X.C.P.H0 : ℕ) ≤ X.C.N := max_le hN1 hH0
      omega
    have hb : ∀ s, I s → Sized.bits s ≤ 1 * V := fun s hs => by
      have hx := hxN s hs
      have he : s.1 ≤ X.C.N := by obtain ⟨-, -, h3⟩ := hs; omega
      have b1 := bits_nat_le (hlt he)
      have b2 := bits_int_le (hlt hx)
      show Sized.bits s.1 + (Sized.bits s.2.1 + Sized.bits s.2.2) ≤ 1 * V
      have : Sized.bits s.2.2 = 1 := rfl
      omega
    have hit := cst_iterate (V := V) (S₂ := S₂) (T := T) (step := X.eH0Pass prim p) I
      (a := 1) (k := 0) (n := 1) (m := 1) hb (fun _ s hs => by
        unfold eH0Pass
        split
        · exact cst_pure_any hs
        · have hx := hxN s hs
          have hpB : ((p : ℕ) : ℤ).natAbs < 2 ^ B := by simpa using hlt hpN
          have hprod : (s.2.1 * (p : ℤ)).natAbs ≤ X.C.N ^ 2 := by
            rw [Int.natAbs_mul, Int.natAbs_natCast, sq]; exact Nat.mul_le_mul hx hpN
          refine ((prim.cst_mul h (hlt hx) hpB).bind_det (m := 1) (a₂ := 0) (k₂ := 0) (n₂ := 0)
            (h.bits_int (hS.int_lt_of_le_pow hprod (by have := one_le_lg X.C.N; omega)))
            (cst_ite (fun hle => cst_pure_any ?_) fun _ =>
              cst_pure_any (show I (s.1, s.2.1, true) from hs))).mono (by omega)
            le_rfl (by omega) fun _ h => h
          obtain ⟨h1, -, h3⟩ := hs
          have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp
          refine ⟨by nlinarith, le_trans hle (by exact_mod_cast le_max_right _ _), ?_⟩
          push_cast
          nlinarith) (List.range X.C.P.H0.size) (0, 1, false)
      ⟨le_rfl, by show (1 : ℤ) ≤ ((max 1 X.C.P.H0 : ℕ) : ℤ); exact_mod_cast le_max_left _ _,
        by norm_num⟩
    have hsz : X.C.P.H0.size ≤ lg X.C.N :=
      (Nat.size_le_size hH0).trans (le_max_right _ _)
    refine (hit.bind (m := 1) (a₂ := 0) (k₂ := 0) (n₂ := 0) (R := fun _ => True) hb
      (fun _ _ => cst_pure_any trivial)).mono (by simp; omega) (by simp) (by omega)
      fun _ _ => trivial

/-! ### The checks on `Δ′_t` (Definition 4.5(2), second bullet) -/

/-- The count of `facChecksC` with `|H| = h`, `L = lg N`. -/
def facA (L h : ℕ) : ℕ := 1 + L * (2 * L + 1) + L * ((h + 1) * (h * 4) + 1) + L * (2 * L + 2)

/-- **The three checks on `Δ′_t` from its factorization**: `facA (lg N) |H|` units. -/
theorem cst_facChecksC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (H : List HEntry) (e : HEntry)
    {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ X.C.N) (he1 : e.2.1.natAbs ≤ X.C.N ^ 2)
    (he2 : e.2.2.natAbs ≤ X.C.N ^ 2)
    (hH : ∀ e' ∈ H, e'.1.1.natAbs ≤ X.C.N ∧ e'.1.2.natAbs ≤ X.C.N) (hH0 : X.C.P.H0 ≤ X.C.N) :
    (X.facChecksC prim H e (facList m)).Cst V S₂ T (facA (lg X.C.N) H.length) 0 9
      fun _ => True := by
  have h := hS.unit
  have hsp := h.space
  have hL1 := one_le_lg X.C.N
  set L := lg X.C.N with hLdef
  have hN1 : 1 ≤ X.C.N := by
    by_contra h0; push Not at h0
    have : X.C.N = 0 := by omega
    rw [this] at hmN; omega
  have hlen : (facList m).length ≤ L := facList_length_le hm1 hmN
  have hA1 : (facList m).length * (2 * L + 1) ≤ L * (2 * L + 1) := Nat.mul_le_mul_right _ hlen
  have hent := fun pe (hpe : pe ∈ facList m) => mem_facList_exp_lt hm1 hmN hpe
  have hent' := fun pe (hpe : pe ∈ facList m) => mem_facList_le hm1 hpe
  -- the products are at most `N^{|fd|}`
  have hMB : X.C.N ^ (facList m).length < 2 ^ B :=
    hS.lt_of_le_pow le_rfl (by omega)
  have hY : (e.2.1 * e.2.2).natAbs ≤ X.C.N ^ 4 := by
    rw [Int.natAbs_mul, show 4 = 2 + 2 from rfl, pow_add]; exact Nat.mul_le_mul he1 he2
  have hYB : (e.2.1 * e.2.2).natAbs < 2 ^ B := hS.lt_of_le_pow hY (by omega)
  unfold facChecksC
  refine (prim.cst_mul h (hS.int_lt_of_le_pow he1 (by omega))
    (hS.int_lt_of_le_pow he2 (by omega))).bind_det_sub
    (m := 1) (h.bits_int hYB) ?_ (by unfold facA; omega) (by omega) (by omega)
  -- the first product: `∏ p^{min(e, v_p(Y))}`
  have ht1 : ∀ pe ∈ facList m, (prim.vcapC pe.1 pe.2 (e.2.1 * e.2.2) 0 >>=ᶜ fun k =>
      prim.powC pe.1 k).Cst V S₂ T (2 * L) 0 2 fun t => t.natAbs ≤ X.C.N := by
    intro pe hpe
    obtain ⟨hpL, hpN⟩ := hent pe hpe
    obtain ⟨hp, -, hpm⟩ := hent' pe hpe
    have hpB : ((pe.1 : ℕ) : ℤ).natAbs < 2 ^ B := hS.int_lt_of_le_N (by simpa using hpN)
    have he2 : pe.2 ≤ X.C.N := by
      have := Nat.lt_two_pow_self (n := pe.2)
      have := Nat.pow_le_pow_left hp.two_le pe.2
      omega
    have hkB : 0 + pe.2 < 2 ^ B := hS.lt_of_le_pow (k := 1) (by simpa using he2)
      (by have := one_le_lg X.C.N; omega)
    refine ((cst_vcapC prim h hpB hYB pe.2 0 hkB).bind (m := 1) (a₂ := pe.2) (k₂ := 0)
      (n₂ := 1) (fun k hk => h.bits_int (show ((k : ℕ) : ℤ).natAbs < 2 ^ B by simp; omega))
      (fun k hk => ?_)).mono (by omega) (by simp) (by omega) fun _ h => h
    have hpow : ∀ j ≤ k, (((pe.1 : ℕ) : ℤ) ^ j).natAbs ≤ X.C.N := fun j hj => by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.pow_le_pow_right hp.pos (by omega)).trans (hpm.trans hmN)
    refine ((prim.cst_powC h _ k fun j hj => hS.int_lt_of_le_N (hpow j hj)).mono (by omega)
      le_rfl le_rfl fun t ht => ?_)
    rw [ht]; exact hpow k le_rfl
  have hP1 := cst_prodC prim (V := V) (S₂ := S₂) (T := T) h _ (facList m) hN1 hMB ht1
  refine hP1.bind_sub (m := 1) (fun G hG => h.bits_int (lt_of_le_of_lt hG hMB)) (fun G hG => ?_)
    (by unfold facA; omega) (by simp) (by omega) (by omega)
  refine cst_ite_pure (fun _ => ?_) trivial
  -- the second product: the primes dividing some cross term
  have ht2 : ∀ pe ∈ facList m, (Comp.anyPairC (fun e₁ e₂ => crossC prim e₁ e₂ >>=ᶜ fun D =>
      prim.dvdC pe.1 D) H >>=ᶜ fun t => if t then Comp.pure (pe.1 : ℤ) else Comp.pure 1).Cst
      V S₂ T ((H.length + 1) * (H.length * 4)) 0 5 fun t => t.natAbs ≤ X.C.N := by
    intro pe hpe
    obtain ⟨-, hpN⟩ := hent pe hpe
    have hpB : ((pe.1 : ℕ) : ℤ).natAbs < 2 ^ B := hS.int_lt_of_le_N (by simpa using hpN)
    have hE : 2 * L + 1 ≤ B := by have := hS.lgN_le; nlinarith
    have htest : ∀ e₁ ∈ H, ∀ e₂ ∈ H, (crossC prim e₁ e₂ >>=ᶜ fun D => prim.dvdC pe.1 D).Cst
        V S₂ T 4 0 3 fun _ => True := by
      intro e₁ he₁ e₂ he₂
      have l := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) =>
        (show x.natAbs < 2 ^ L from lt_of_le_of_lt hx (lt_two_pow_lg X.C.N))
      refine ((cst_crossC prim h hE (l _ (hH e₁ he₁).1) (l _ (hH e₁ he₁).2) (l _ (hH e₂ he₂).1)
        (l _ (hH e₂ he₂).2)).bind (m := 1) (a₂ := 1) (k₂ := 0) (n₂ := 1) (R := fun _ => True)
        (fun D hD => h.bits_int (natAbs_mono hD hE)) (fun D hD => ?_)).mono (by omega)
        (by simp) (by omega) fun _ _ => trivial
      exact (prim.cst_dvdC h hpB (natAbs_mono hD hE)).weaken fun _ _ => trivial
    have hap := cst_anyPairC (V := V) (S₂ := S₂) (T := T) hS.one_le_V H htest
    refine (hap.bind (m := 1) (a₂ := 0) (k₂ := 0) (n₂ := 0) (R := fun t => t.natAbs ≤ X.C.N)
      (fun _ _ => by show 1 ≤ 1 * V; omega) (fun t _ => ?_)).mono (by simp) (by simp) (by omega)
      fun _ h => h
    exact cst_ite (fun _ => cst_pure_any (by simpa using hpN)) fun _ => cst_pure_any
        (by simp; omega)
  have hP2 := cst_prodC prim (V := V) (S₂ := S₂) (T := T) h _ (facList m) hN1 hMB ht2
  have hA2 : (facList m).length * ((H.length + 1) * (H.length * 4) + 1) ≤
      L * ((H.length + 1) * (H.length * 4) + 1) := Nat.mul_le_mul_right _ hlen
  refine hP2.bind_sub (m := 1) (fun R hR => h.bits_int (lt_of_le_of_lt hR hMB))
    (fun R hR => ?_) (by unfold facA; omega) (by simp) (by omega) (by omega)
  refine cst_ite_pure (fun _ => ?_) trivial
  -- the third product: the high prime powers (the square `p²` is one `mul`)
  have ht3 : ∀ pe ∈ facList m, ((prim.mul (pe.1 : ℤ) (pe.1 : ℤ)).run >>=ᶜ fun p2 =>
      if p2 ≤ (X.C.P.H0 : ℤ) ∧ (2 : ℤ) ≤ (pe.2 : ℤ) then
      X.eH0C prim pe.1 >>=ᶜ fun eh =>
        prim.powC pe.1 (if (pe.2 : ℤ) ≤ (eh : ℤ) then pe.2 else eh)
      else Comp.pure 1).Cst V S₂ T (2 * L + 1) 0 3 fun t => t.natAbs ≤ X.C.N := by
    intro pe hpe
    obtain ⟨hpL, hpN⟩ := hent pe hpe
    obtain ⟨hp, -, hpm⟩ := hent' pe hpe
    have hpB : ((pe.1 : ℕ) : ℤ).natAbs < 2 ^ B := hS.int_lt_of_le_N (by simpa using hpN)
    have hp2 : (((pe.1 : ℕ) : ℤ) * ((pe.1 : ℕ) : ℤ)).natAbs ≤ X.C.N ^ 2 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, sq]; exact Nat.mul_le_mul hpN hpN
    refine (prim.cst_mul h hpB hpB).bind_det_sub (m := 1)
      (h.bits_int (hS.int_lt_of_le_pow hp2 (by omega))) ?_ (by omega) (by omega) (by omega)
    refine cst_ite (fun _ => ?_) fun _ => cst_pure_any (by simp; omega)
    refine ((X.cst_eH0C hS hpN hH0).bind_det (m := 1)
      (a₂ := L) (k₂ := 0) (n₂ := 1) ?_ ?_).mono (by omega) le_rfl (by omega)
      fun _ h => h
    · have h1 : X.C.P.eH0 pe.1 ≤ X.C.N := (Nat.findGreatest_le _).trans hH0
      have := bits_nat_le (hS.lt_of_le_pow (k := 1) (by simpa using h1)
        (by have := one_le_lg X.C.N; omega))
      omega
    set k := (if (pe.2 : ℤ) ≤ ((X.C.P.eH0 pe.1 : ℕ) : ℤ) then pe.2 else X.C.P.eH0 pe.1) with hk
    have hke : k ≤ pe.2 := by
      rw [hk]; split_ifs with h1
      · exact le_rfl
      · push Not at h1; omega
    have hpow : ∀ j ≤ k, (((pe.1 : ℕ) : ℤ) ^ j).natAbs ≤ X.C.N := fun j hj => by
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      exact (Nat.pow_le_pow_right hp.pos (by omega)).trans (hpm.trans hmN)
    exact (prim.cst_powC h _ k fun j hj => hS.int_lt_of_le_N (hpow j hj)).mono (by omega)
      le_rfl le_rfl fun t ht => by rw [ht]; exact hpow k le_rfl
  have hP3 := cst_prodC prim (V := V) (S₂ := S₂) (T := T) h _ (facList m) hN1 hMB ht3
  have hA3 : (facList m).length * (2 * L + 1 + 1) ≤ L * (2 * L + 2) :=
    Nat.mul_le_mul hlen (by omega)
  refine hP3.bind_sub (m := 1) (fun K hK => h.bits_int (lt_of_le_of_lt hK hMB))
    (fun K hK => cst_pure_any trivial) (by unfold facA; omega) (by simp) (by omega) (by omega)

/-! ### `FactorPos` and one ancestor check -/

/-- What the count of `DescentTree` uses about the recursive `Factor` on a range of arguments
(the predicate Rg): on every argument `m` in the range, `Factor(m)` is measurable and returns a
value on every coin sequence, returns `facList m` (zero error), has expected time `≤ S₂` and
worst-case space `≤ T`. Nothing is assumed about `Factor` off the range. -/
structure FacOn (fac : ℕ → Comp (List (ℕ × ℕ))) (Rg : ℕ → Prop) (S₂ : ℝ≥0∞) (T : ℕ∞) :
    Prop where
  ok : ∀ m, Rg m → (fac m).Ok
  out : ∀ m, Rg m → (fac m).AllOut (· = facList m)
  time : ∀ m, Rg m → (fac m).expTime ≤ S₂
  space : ∀ m, Rg m → (fac m).worstSpace ≤ T

/-- The range on which `FacOn` is assumed (the predicate Rg) covers every argument the count
meets: either all of `[2, ½√N]` (the range checks of Definition 4.5 put every argument there), or
all of `[2, N^{1/10}]` together with the proposition P that puts the argument below `N^{1/10}`
(the size estimates `Tenth` of the proof of Lemma 4.6(1)). -/
def RgOK (N : ℕ) (Rg : ℕ → Prop) (P : Prop) : Prop :=
  (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ √(N : ℝ) / 2 → Rg m) ∨
    (P ∧ ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10) → Rg m)

theorem RgOK.mono {N : ℕ} {Rg : ℕ → Prop} {P P' : Prop} (h : RgOK N Rg P) (f : P → P') :
    RgOK N Rg P' := h.imp id fun h => ⟨f h.1, h.2⟩

/-- **`FactorPos(m)`** (PDF p. 38) for `1 ≤ m ≤ ⌊½√N⌋`, the argument in the range of `FacOn`
(`RgOK`): one `Factor` call (expected time `≤ S₂`, space `≤ T`), returning `facList m` (zero
error). -/
theorem cst_factorPosC {fac : ℕ → Comp (List (ℕ × ℕ))} {N : ℕ} {Rg : ℕ → Prop}
    (hfac : FacOn fac Rg S₂ T) {m : ℤ} (h1 : 1 ≤ m)
    (h2 : RgOK N Rg ((m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10)))
    (h3 : m ≤ ((Nat.sqrt N / 2 : ℕ) : ℤ)) :
    (factorPosC fac m).Cst V S₂ T 0 1 0 (· = facList m.toNat) := by
  unfold factorPosC
  split
  · next hm => subst hm; exact cst_pure_any (by simp [facList_one])
  · next hm =>
    have hm2 : 2 ≤ m.toNat := by omega
    have hmR : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    have hsq : ((m.toNat : ℕ) : ℝ) ≤ √(N : ℝ) / 2 := by
      have e1 : m.toNat ≤ Nat.sqrt N / 2 := by omega
      have e2 : ((Nat.sqrt N / 2 : ℕ) : ℝ) ≤ (Nat.sqrt N : ℝ) / 2 := Nat.cast_div_le
      have e3 : (Nat.sqrt N : ℝ) ≤ √(N : ℝ) := Real.nat_sqrt_le_real_sqrt
      calc ((m.toNat : ℕ) : ℝ) ≤ ((Nat.sqrt N / 2 : ℕ) : ℝ) := by exact_mod_cast e1
        _ ≤ _ := by linarith
    have hR : Rg m.toNat := by
      rcases h2 with h2 | ⟨h10, h2⟩
      · exact h2 _ hm2 hsq
      · exact h2 _ hm2 (by rw [hmR]; exact h10)
    exact (cst_fac (hfac.ok _ hR) (hfac.time _ hR)
      (hfac.space _ hR) (hfac.out _ hR)).mono (by simp) le_rfl le_rfl fun _ h => h

/-- A factorization `facList m`, `1 ≤ m ≤ N`, fits in one unit. -/
theorem Sz.bits_facList (hS : X.Sz prim B V) {m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ X.C.N) :
    Sized.bits (facList m) ≤ 1 * V := by
  have hsp := hS.unit.space
  have hL := hS.lgN_le
  have hlen := facList_length_le hm1 hmN
  have hb : ∀ pe ∈ facList m, Sized.bits pe ≤ 2 * lg X.C.N + 2 := fun pe hpe => by
    obtain ⟨h1, h2⟩ := mem_facList_exp_lt hm1 hmN hpe
    have e1 := bits_nat_le (lt_of_le_of_lt h2 (lt_two_pow_lg X.C.N))
    have e2 := bits_nat_le (lt_of_lt_of_le h1 (Nat.lt_two_pow_self).le)
    show Sized.bits pe.1 + Sized.bits pe.2 ≤ _
    omega
  have := bits_list_le hb
  have h3 : (facList m).length * (2 * lg X.C.N + 2) ≤ lg X.C.N * (2 * lg X.C.N + 2) :=
    Nat.mul_le_mul_right _ hlen
  have h4 : 1 ≤ lg X.C.N := one_le_lg _
  nlinarith

/-- The count of `ancCheckC` with `|H| = h`, `L = lg N`. -/
def ancA (L h : ℕ) : ℕ := 5 + (2 * L + 2) + facA L h

/-- **One ancestor check of the second bullet** (Definition 4.5(2)): `Δ_t`, its range, the
products `a*_t E_q` and `M_wed Δ_t` (two `mul`) compared, `Δ′_t = Δ_t/q^{v_q(Δ_t)}`,
`FactorPos(Δ′_t)` (one `Factor` call, `Δ′_t ≤ Δ_t ≤ E²_{Q₀} ≤
N^{1/10}`, PDF p. 40) and the checks from its factorization. -/
theorem cst_ancCheckC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num)
    {fac : ℕ → Comp (List (ℕ × ℕ))}
    {Rg : ℕ → Prop} (hfac : FacOn fac Rg S₂ T) (hT : RgOK X.C.N Rg X.Tenth) {q : ℕ}
    (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0) (E : ℤ) (hE : 0 ≤ E ∧ E ≤ X.C.P.Q0) (H : List HEntry)
    (w : ℤ × ℤ) (e : HEntry)
    (hw : 0 ≤ w.1 ∧ w.1 ≤ X.C.P.Q0 ∧ 0 ≤ w.2 ∧ w.2 ≤ X.C.P.Q0)
    (he : 0 ≤ e.1.1 ∧ e.1.1 ≤ X.C.P.Q0 ∧ 0 ≤ e.1.2 ∧ e.1.2 ≤ X.C.P.Q0)
    (hey : e.2.1.natAbs ≤ X.C.N ^ 2 ∧ e.2.2.natAbs ≤ X.C.N ^ 2)
    (hH : ∀ e' ∈ H, e'.1.1.natAbs ≤ X.C.N ∧ e'.1.2.natAbs ≤ X.C.N) :
    (X.ancCheckC prim fac (X.C.P.sqrtHalf : ℤ) q E H w e).Cst V S₂ T
      (ancA (lg X.C.N) H.length) 1 18 fun _ => True := by
  have h := hS.unit
  have hsp := h.space
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  obtain ⟨w1, w2, w3, w4⟩ := hw
  obtain ⟨e1, e2, e3, e4⟩ := he
  have hQ2 : (X.C.P.Q0 * X.C.P.Q0 : ℕ) ≤ X.C.N ^ 2 := by rw [sq]; exact Nat.mul_le_mul hQN hQN
  have hx : (e.1.2 * w.1).natAbs ≤ X.C.P.Q0 * X.C.P.Q0 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  have hy : (e.1.1 * w.2).natAbs ≤ X.C.P.Q0 * X.C.P.Q0 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  have hx0 : 0 ≤ e.1.2 * w.1 := mul_nonneg e3 w1
  have hy0 : 0 ≤ e.1.1 * w.2 := mul_nonneg e1 w3
  have hD : (e.1.2 * w.1 - e.1.1 * w.2).natAbs ≤ X.C.P.Q0 * X.C.P.Q0 := by omega
  have l := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) => hS.int_lt_of_le_N hx
  have lQ := fun (x : ℤ) (hx : x.natAbs ≤ X.C.P.Q0 * X.C.P.Q0) =>
    hS.int_lt_of_le_pow (k := 2) (hx.trans hQ2) (by have := one_le_lg X.C.N; omega)
  unfold ancCheckC
  refine (prim.cst_mul h (l _ (by omega)) (l _ (by omega))).bind_det_sub (m := 1)
    (h.bits_int (lQ _ hx)) ?_ (by unfold ancA; omega) (by omega) (by omega)
  refine (prim.cst_mul h (l _ (by omega)) (l _ (by omega))).bind_det_sub (m := 1)
    (h.bits_int (lQ _ hy)) ?_ (by unfold ancA; omega) (by omega) (by omega)
  refine (prim.cst_subC h (lQ _ hx) (lQ _ hy)).bind_det_sub (m := 1)
    (h.bits_int (lQ _ hD)) ?_ (by unfold ancA; omega) (by omega) (by omega)
  set D := e.1.2 * w.1 - e.1.1 * w.2 with hDdef
  have hΔ : (|D|).natAbs ≤ X.C.P.Q0 * X.C.P.Q0 := by rw [Int.natAbs_abs]; exact hD
  refine (cst_pure (V := V) (S₂ := S₂) (T := T) (Q := (· = |D|)) rfl).bind_det_sub (m := 1)
    (h.bits_int (lQ _ hΔ)) ?_ (by omega)
    (by omega) (by omega)
  unfold rangeC
  refine (cst_pure (V := V) (S₂ := S₂) (T := T)
    (Q := (· = decide (1 ≤ |D| ∧ |D| ≤ (X.C.P.sqrtHalf : ℤ)))) rfl).bind_det_sub (m := 1)
    (by show 1 ≤ 1 * V; omega) ?_ (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun hr => ?_) trivial
  have hr' := of_decide_eq_true hr
  -- the products `a*_t E_q ≤ Q₀²` and `M_wed Δ_t ≤ N Q₀² ≤ N³`, compared
  have hMw := hX.Mwed_le
  have haE : (e.1.1 * E).natAbs ≤ X.C.P.Q0 * X.C.P.Q0 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul (by omega) (by omega)
  have hmΔ : ((X.C.P.Mwed : ℤ) * |D|).natAbs ≤ X.C.N ^ 3 := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, pow_succ, mul_comm (X.C.N ^ 2)]
    exact Nat.mul_le_mul hMw (hΔ.trans hQ2)
  refine (prim.cst_mul h (l _ (by omega)) (l _ (by omega))).bind_det_sub (m := 1)
    (h.bits_int (lQ _ haE)) ?_ (by unfold ancA; omega) (by omega) (by omega)
  refine (prim.cst_mul h (l _ (by simpa using hMw)) (lQ _ hΔ)).bind_det_sub (m := 1)
    (h.bits_int (hS.int_lt_of_le_pow hmΔ (by have := one_le_lg X.C.N; omega))) ?_
    (by unfold ancA; omega) (by omega) (by omega)
  refine cst_ite_pure (fun _ => ?_) trivial
  have hqB : ((q : ℕ) : ℤ).natAbs < 2 ^ B := l _ (by simp; omega)
  have hΔB := lQ _ hΔ
  have hst := cst_stripC prim (V := V) (S₂ := S₂) (T := T) h (q := (q : ℤ))
    (by have := hX.B_ge; omega) hqB (|D|).toNat hr'.1 hΔB
  have hsz : (|D|).toNat.size ≤ 2 * lg X.C.N := by
    refine Nat.size_le.2 (lt_of_le_of_lt (show (|D|).toNat ≤ X.C.N ^ 2 by omega) ?_)
    rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left (lt_two_pow_lg _) (by norm_num)
  refine (hst.bind (m := 1) (a₂ := facA (lg X.C.N) H.length) (k₂ := 1) (n₂ := 10)
    (R := fun _ => True) (fun y hy => h.bits_int (by omega)) (fun Δ' hΔ' => ?_)).mono
    (by unfold ancA; omega) (by simp) (by omega) fun _ h => h
  obtain ⟨hΔ1, hΔ2⟩ := hΔ'
  have hΔ10 : (Δ' : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10) := by
    have : Δ' ≤ ((X.C.P.Q0 * X.C.P.Q0 : ℕ) : ℤ) := by
      have := abs_nonneg D; omega
    calc (Δ' : ℝ) ≤ ((X.C.P.Q0 * X.C.P.Q0 : ℕ) : ℝ) := by exact_mod_cast this
      _ ≤ _ := hX.Q0sq
  have hfp := cst_factorPosC (V := V) hfac hΔ1 (hT.mono fun _ => hΔ10) (by
    show Δ' ≤ ((Nat.sqrt X.C.P.N / 2 : ℕ) : ℤ)
    have := hr'.2; unfold Params.sqrtHalf at this; omega)
  have hΔN : Δ'.toNat ≤ X.C.N := by
    have : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
      unfold Params.sqrtHalf
      exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
    have := hr'.2; omega
  refine (hfp.bind (m := 1) (a₂ := facA (lg X.C.N) H.length) (k₂ := 0) (n₂ := 9)
    (R := fun _ => True) (fun fd hfd => hfd ▸ hS.bits_facList (by omega) hΔN)
    (fun fd hfd => ?_)).mono (by simp) (by simp) (by omega) fun _ h => h
  subst hfd
  exact X.cst_facChecksC hS H e (by omega) hΔN hey.1 hey.2 hH hX.H0_le

/-! ### Sizes of the values a node trial forms -/

theorem rat_den_div_le (a : ℤ) {b : ℕ} (hb : 0 < b) : ((a : ℚ) / (b : ℚ)).den ≤ b := by
  have : ((a : ℚ) / (b : ℚ)) = Rat.divInt a b := by rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [this]
  have := Rat.den_dvd a b
  exact Int.le_of_dvd (by omega) this |> fun h => by exact_mod_cast h

/-- `w̃_{y,u}(n) = w_{y,u}(n)/(4u)!` has denominator `≤ 2^{16u²}`. -/
theorem wt_den_le (y u : ℕ) (n : ℤ) : (wt y u n).den ≤ 2 ^ (16 * u ^ 2) := by
  have h1 : (wt y u n).den ≤ (4 * u).factorial := by
    unfold wt
    split
    · simpa using rat_den_div_le (weight y u n.toNat : ℤ) (Nat.factorial_pos (4 * u))
    · simp only [Rat.den_zero]; exact Nat.factorial_pos _
  have h2 : (4 * u).factorial ≤ (4 * u) ^ (4 * u) := Nat.factorial_le_pow _
  have h3 : (4 * u) ^ (4 * u) ≤ (2 ^ (4 * u)) ^ (4 * u) :=
    Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _
  have h4 : (2 ^ (4 * u)) ^ (4 * u) = 2 ^ (16 * u ^ 2) := by rw [← pow_mul]; ring_nf
  omega

/-- `0 ≤ w̃ ≤ 1` (`u ≥ 10`, `y ≥ 2^{100}`): the numerator is at most the denominator. -/
theorem wt_num_le {y u : ℕ} (hy : 2 ^ 100 ≤ y) (hu : 10 ≤ u) (n : ℤ) :
    (wt y u n).num.toNat ≤ (wt y u n).den := by
  have h1 := wt_le_one hy hu n
  have h0 := wt_nonneg y u n
  set x := wt y u n
  have hn : 0 ≤ x.num := Rat.num_nonneg.2 h0
  have e : (x.num : ℚ) = x * x.den := by
    have := Rat.num_div_den x
    have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_pos.ne'
    field_simp at this ⊢; linarith
  have : (x.num : ℚ) ≤ x.den := by
    rw [e]; have : (0 : ℚ) ≤ x.den := by positivity
    nlinarith
  have : x.num ≤ (x.den : ℤ) := by exact_mod_cast this
  omega

/-- The coefficients of `f_ι` are at most `M + 6W + 4` (`c̃ ∈ B̃`, `h̄ᵢ < 3`). -/
theorem cf_natAbs_le (hC : ∀ i, X.C.hbar i < 3) (hc : ∀ ι, X.vec ι ∈ X.C.Bt)
    (hM : 1 ≤ X.C.P.M) (ι : Side) (i : ℕ) :
    (X.cf ι i).natAbs ≤ X.C.P.M + 6 * X.C.P.W + 4 := by
  unfold cf
  split
  · next hi =>
    have hci := Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (hc ι) ⟨i, hi⟩)
    unfold PolyCtx.coeff PolyCtx.cbar
    split
    · have := hC ((⟨i, hi⟩ : Fin (X.C.d + 1)) : ℕ); omega
    · omega
  · simp

/-- `|f_ι(a, b)| ≤ (d + 1) (M + 6W + 4) Q^d` for `|a|, |b| ≤ Q`. -/
theorem fs_natAbs_le (hC : ∀ i, X.C.hbar i < 3)
    (hc : ∀ ι, X.vec ι ∈ X.C.Bt) (hM : 1 ≤ X.C.P.M)
    (ι : Side) {w : ℤ × ℤ} {Q : ℕ}
    (h1 : w.1.natAbs ≤ Q) (h2 : w.2.natAbs ≤ Q) :
    (X.fs ι w).natAbs ≤ (X.C.d + 1) * (X.C.P.M + 6 * X.C.P.W + 4) * Q ^ X.C.d := by
  unfold fs PolyCtx.f
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ i : Fin (X.C.d + 1), (X.C.coeff (X.vec ι) i * w.1 ^ (i : ℕ) * w.2 ^ (X.C.d - i)).natAbs
      ≤ ∑ _i : Fin (X.C.d + 1), (X.C.P.M + 6 * X.C.P.W + 4) * Q ^ X.C.d := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, mul_assoc]
        refine Nat.mul_le_mul ?_ ?_
        · have := X.cf_natAbs_le hC hc hM ι i
          unfold cf at this; simpa [i.isLt] using this
        · calc w.1.natAbs ^ (i : ℕ) * w.2.natAbs ^ (X.C.d - i) ≤ Q ^ (i : ℕ) * Q ^ (X.C.d - i) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)
            _ = Q ^ X.C.d := by rw [← pow_add]; congr 1; have := i.2; omega
    _ = _ := by simp; ring

theorem Sz.nat_lt_B (hS : X.Sz prim B V) {x : ℕ} (hx : x ≤ X.C.N) : x < 2 ^ B :=
  hS.lt_of_le_pow (k := 1) (by simpa using hx) (by have := one_le_lg X.C.N; omega)

/-- A tuned pair `(u₀, y*)` fits in one unit. -/
theorem Sz.bits_tuned (hS : X.Sz prim B V) (hX : X.Num) {Y : ℚ} (k : ℕ) (hY : Y.den ≤ X.C.N) :
    Sized.bits (X.C.P.tuned Y k) ≤ 1 * V := by
  obtain ⟨h1, h2⟩ := hX.tuned_le Y k hY
  have hsp := hS.unit.space
  have hN := lt_two_pow_lg X.C.N
  have hlB : lg X.C.N ≤ B := by
    have := hS.lgN_le; have := one_le_lg X.C.N; nlinarith
  have e1 := bits_nat_le (lt_of_le_of_lt h1 (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_right (by norm_num) hlB)))
  have e2 := bits_nat_le (hS.nat_lt_B h2)
  show Sized.bits (X.C.P.tuned Y k).1 + Sized.bits (X.C.P.tuned Y k).2 ≤ 1 * V
  omega

/-- The weight fraction of an in-range tuned pair: both parts below `2^{16 (lg N)² + 1}`. -/
theorem wt_parts_lt {y u : ℕ} (hy : 2 ^ 100 ≤ y) (hu : 10 ≤ u) {L : ℕ} (huL : u ≤ L) (n : ℤ) :
    (wt y u n).num.toNat < 2 ^ (16 * L ^ 2 + 1) ∧ (wt y u n).den < 2 ^ (16 * L ^ 2 + 1) := by
  have h1 := wt_den_le y u n
  have h2 := wt_num_le hy hu n
  have h3 : 2 ^ (16 * u ^ 2) ≤ 2 ^ (16 * L ^ 2) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left huL 2))
  have h4 : 2 ^ (16 * L ^ 2) < 2 ^ (16 * L ^ 2 + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

/-- `w̃_{y,u}(m)` from the factorization `facList m`, `1 ≤ m ≤ N`, `u ≤ lg N` (Lemma 3.5(1)):
one unit of time and of space (`detB_wtC`, `Sz.wtTime`), returning `w̃_{y,u}(m)`. -/
theorem cst_wtC (hS : X.Sz prim B V) {y u : ℕ} (hy : 2 ^ 100 ≤ y) (hu : 10 ≤ u)
    (huL : u ≤ lg X.C.N) {fl : List (ℕ × ℕ)} {m : ℕ} (hfl : fl = facList m) (hm1 : 1 ≤ m)
    (hmN : m ≤ X.C.N) :
    (prim.wtC y u fl).Cst V S₂ T 1 0 1
      (· = ((wt y u (facVal fl)).num.toNat, (wt y u (facVal fl)).den)) := by
  subst hfl
  have hN := lt_two_pow_lg X.C.N
  have hL1 : 1 ≤ lg X.C.N := one_le_lg X.C.N
  have hR : ((facList m).map fun x => x.1 ^ x.2).prod < 2 ^ lg X.C.N := by
    have h := facVal_facList hm1
    unfold facVal at h
    have h' : ((facList m).map fun x => x.1 ^ x.2).prod = m := by exact_mod_cast h
    omega
  have hd := prim.detB_wtC hL1 y huL (fun x hx =>
    ⟨(mem_facList_le hm1 hx).1.two_le, (mem_facList_le hm1 hx).2.1⟩) hR
  rw [wtFrac_facList (le_trans (by norm_num) hy) (by omega) hm1] at hd
  rw [facVal_facList hm1]
  have hWB : wtOpBits (lg X.C.N) ≤ B := by
    have := hS.lgN_le; unfold wtOpBits; nlinarith
  have hsp := hS.unit.space
  have hCW : prim.C * wtOpBits (lg X.C.N) ≤ prim.C * B := Nat.mul_le_mul_left _ hWB
  exact DetB.cst (prim.meas_wtC _ _ _) hd (by rw [one_mul]; exact hS.wtTime) (by linarith)

/-- The ancestors' entries: pairs in `[0, Q₀]²`, values `|y*| ≤ N`. -/
def HOK (H : List HEntry) : Prop :=
  ∀ e ∈ H, (0 ≤ e.1.1 ∧ e.1.1 ≤ X.C.P.Q0 ∧ 0 ≤ e.1.2 ∧ e.1.2 ≤ X.C.P.Q0) ∧
    e.2.1.natAbs ≤ X.C.N ^ 2 ∧ e.2.2.natAbs ≤ X.C.N ^ 2

/-- What an accepted node trial carries (Definition 4.5(2)): `a ∈ B_q` (the box test),
`gcd(a, b) = 1`, `f_ι(a)`, `C_{ι′} = f_{ι′}(a)`, `C_ι = f_ι(a)/q` in `[1, s]`, and their
factorizations. -/
def NodeAccOK (s : ℤ) (ι : Side) (q : ℕ) (a : NodeAccTuple) : Prop :=
  boxTest (X.C.P.Efun q) a.1.1 ∧ Int.gcd a.1.1.1 a.1.1.2 = 1 ∧
    a.1.2.1 = X.fs ι a.1.1 ∧ a.1.2.2.1 = X.fs ι.other a.1.1 ∧ a.1.2.2.2 = X.fs ι a.1.1 / q ∧
    (1 ≤ a.1.2.2.2 ∧ a.1.2.2.2 ≤ s) ∧ (1 ≤ a.1.2.2.1 ∧ a.1.2.2.1 ≤ s) ∧
    a.2.1 = facList a.1.2.2.2.toNat ∧ a.2.2 = facList a.1.2.2.1.toNat

/-- The trial loop's state invariant: accepted payloads satisfy `P`, proper splits are `< N`. -/
def TrialInv {α : Type} (N : ℕ) (P : α → Prop) (s : TrialStep α) : Prop :=
  (∀ a, s = .accept a → P a) ∧ ∀ g, s = .split g → g < N

theorem trialInv_skip {α : Type} {N : ℕ} {P : α → Prop} : TrialInv N P .skip := by
  unfold TrialInv; constructor <;> intro _ h <;> cases h

theorem trialInv_fail {α : Type} {N : ℕ} {P : α → Prop} : TrialInv N P .fail := by
  unfold TrialInv; constructor <;> intro _ h <;> cases h

/-! ### One trial of `AlgNode` -/

theorem gcd_le_of_ne {a b : ℤ} (ha : a ≠ 0) : Int.gcd a b ≤ a.natAbs :=
  Nat.le_of_dvd (Int.natAbs_pos.2 ha) (Nat.gcd_dvd_left _ _)

theorem tuned_den_le {M : ℤ} {q N : ℕ} (hq : 0 < q) (hqN : q ≤ N) :
    (((M : ℚ) / ((q : ℤ) : ℚ))).den ≤ N := by
  rw [Int.cast_natCast]; exact (rat_den_div_le M hq).trans hqN

variable (X prim) in
/-- The end of a node trial after the tuned test (Definition 4.5(2), third bullet):
`FactorPos(C_ι)`, `FactorPos(C_{ι′})`, the weights and the exact `Bernoulli(p_acc)` coin. -/
noncomputable def nodeCoinC [StatedStepCosts prim.C] (fac : ℕ → Comp (List (ℕ × ℕ))) (w : ℤ × ℤ)
    (fι Co C : ℤ)
    (t₁ t₂ : ℕ × ℕ) : Comp (TrialStep NodeAccTuple) :=
  factorPosC fac C >>=ᶜ fun fS => factorPosC fac Co >>=ᶜ fun fO =>
  prim.wtC t₁.2 t₁.1 fS >>=ᶜ fun w₁ => prim.wtC t₂.2 t₂.1 fO >>=ᶜ fun w₂ =>
  (prim.mul w₁.1 w₂.1).run >>=ᶜ fun pn => (prim.mul w₁.2 w₂.2).run >>=ᶜ fun pd =>
  prim.drawB pn.toNat pd.toNat X.C.P.Tel >>=ᶜ fun c => match c with
    | none => Comp.pure .fail
    | some true => Comp.pure (.accept ((w, fι, Co, C), fS, fO))
    | some false => Comp.pure .skip

variable (X prim) in
/-- The rest of a node trial after the ancestor checks (Definition 4.5(2), third bullet). -/
noncomputable def nodeTailC [StatedStepCosts prim.C] (fac : ℕ → Comp (List (ℕ × ℕ))) (s : ℤ)
    (ι : Side) (j q : ℕ)
    (w : ℤ × ℤ) : Comp (TrialStep NodeAccTuple) :=
  X.fC prim ι w >>=ᶜ fun fι => prim.divC fι q >>=ᶜ fun qr =>
  if qr.2 = 0 then X.fC prim ι.other w >>=ᶜ fun Co =>
  rangeC s qr.1 >>=ᶜ fun r₁ => if r₁ then rangeC s Co >>=ᶜ fun r₂ => if r₂ then
  prim.powC w.1 X.C.d >>=ᶜ fun ad => (prim.mul X.C.P.M ad).run >>=ᶜ fun Mad =>
  X.tunedC prim Mad q (if j + 2 ≤ X.C.P.J then j + 2 else X.C.P.J) >>=ᶜ fun t₁ =>
  X.tunedC prim Mad 1 (if j + 2 ≤ X.C.P.J then j + 2 else X.C.P.J) >>=ᶜ fun t₂ =>
  if (2 : ℤ) ^ 100 ≤ (t₁.2 : ℤ) ∧ (2 : ℤ) ^ 100 ≤ (t₂.2 : ℤ) then
    X.nodeCoinC prim fac w fι Co qr.1 t₁ t₂
  else Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip
  else Comp.pure .skip

theorem cst_nodeCoinC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num) (hD : X.DescHypBox)
    {fac : ℕ → Comp (List (ℕ × ℕ))} {Rg : ℕ → Prop} (hfac : FacOn fac Rg S₂ T) (ι : Side)
    {q : ℕ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0) (w : ℤ × ℤ) (fι Co C : ℤ)
    (hpay : boxTest (X.C.P.Efun q) w ∧ Int.gcd w.1 w.2 = 1 ∧ fι = X.fs ι w ∧
      Co = X.fs ι.other w ∧ C = X.fs ι w / q)
    (hr1' : 1 ≤ C ∧ C ≤ (X.C.P.sqrtHalf : ℤ)) (hr2' : 1 ≤ Co ∧ Co ≤ (X.C.P.sqrtHalf : ℤ))
    (hC1 : RgOK X.C.N Rg ((C : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10)))
    (hC2 : RgOK X.C.N Rg ((Co : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10)))
    (t₁ t₂ : ℕ × ℕ) (hy₁ : 2 ^ 100 ≤ t₁.2) (hy₂ : 2 ^ 100 ≤ t₂.2) (hu₁ : 10 ≤ t₁.1)
    (hu₂ : 10 ≤ t₂.1) (hu₁L : t₁.1 ≤ lg X.C.N) (hu₂L : t₂.1 ≤ lg X.C.N) :
    (X.nodeCoinC prim fac w fι Co C t₁ t₂).Cst V S₂ T 5 2 10
      (TrialInv X.C.N (X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q)) := by
  have h := hS.unit
  have hsp := h.space
  have hV1 := hS.one_le_V
  obtain ⟨⟨hg₀, hg₁⟩, hC, hc⟩ := hD
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hN2 : 2 ≤ X.C.N := by have := hX.Q0_le; have := hX.two_B_le; have := hX.B_ge; omega
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hq0 : 0 < q := by have := hX.B_ge; omega
  have hlg1 := one_le_lg X.C.N
  have hlgN : lg X.C.N ≤ X.C.N := max_le (by omega) (Nat.size_le.2 Nat.lt_two_pow_self)
  have hd : X.C.d + 3 ≤ lg X.C.N := hX.d_le
  have hEB : ((X.C.P.Efun q : ℕ) : ℤ).natAbs < 2 ^ B := hS.int_lt_of_le_N (by simp; omega)
  have l := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) => hS.int_lt_of_le_N hx
  have lk := fun (x : ℤ) (k : ℕ) (hx : x.natAbs ≤ X.C.N ^ k) (hk : k ≤ 16 * lg X.C.N) =>
    hS.int_lt_of_le_pow hx hk
  have hA := hX.coef_le
  have hM := hX.M_pos
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  unfold nodeCoinC
  have hsq : ∀ m : ℤ, m ≤ (X.C.P.sqrtHalf : ℤ) → m ≤ ((Nat.sqrt X.C.N / 2 : ℕ) : ℤ) :=
    fun m hm => by unfold Params.sqrtHalf at hm; exact hm
  have hfS := cst_factorPosC (V := V) hfac hr1'.1 hC1 (hsq _ hr1'.2)
  have hfO := cst_factorPosC (V := V) hfac hr2'.1 hC2 (hsq _ hr2'.2)
  refine hfS.bind_sub (m := 1)
    (fun fd hfd => by rw [hfd]; exact hS.bits_facList (by omega) (by omega))
    (fun fS hfS' => ?_) (by omega) (by omega) (by omega) (by omega)
  refine hfO.bind_sub (m := 1)
    (fun fd hfd => by rw [hfd]; exact hS.bits_facList (by omega) (by omega))
    (fun fO hfO' => ?_) (by omega) (by omega) (by omega) (by omega)
  -- the weights and the coin
  have hwp := fun (yu : ℕ × ℕ) (hy : 2 ^ 100 ≤ yu.2) (hu : 10 ≤ yu.1) (huL : yu.1 ≤ lg X.C.N)
      (n : ℤ) => wt_parts_lt hy hu huL n
  have hbig3 : 3 * (16 * lg X.C.N ^ 2) ≤ B :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ prim.C + 3)) hS.big
  have hL2 : 1 ≤ lg X.C.N ^ 2 := Nat.one_le_pow _ _ hlg1
  have hB16 : 16 * lg X.C.N ^ 2 + 1 ≤ B := by omega
  have hB32 : 16 * lg X.C.N ^ 2 + 1 + (16 * lg X.C.N ^ 2 + 1) ≤ B := by omega
  have bw : ∀ (yu : ℕ × ℕ), 2 ^ 100 ≤ yu.2 → 10 ≤ yu.1 → yu.1 ≤ lg X.C.N → ∀ n : ℤ,
      Sized.bits ((wt yu.2 yu.1 n).num.toNat, (wt yu.2 yu.1 n).den) ≤ 1 * V := by
    intro yu hy hu huL n
    obtain ⟨p1, p2⟩ := wt_parts_lt hy hu huL n
    have := bits_nat_le (lt_of_lt_of_le p1 (Nat.pow_le_pow_right (by norm_num) hB16))
    have := bits_nat_le (lt_of_lt_of_le p2 (Nat.pow_le_pow_right (by norm_num) hB16))
    show Sized.bits (wt yu.2 yu.1 n).num.toNat + Sized.bits (wt yu.2 yu.1 n).den ≤ 1 * V
    omega
  refine (cst_wtC hS hy₁ hu₁ hu₁L hfS' (by omega) (by omega)).bind_det_sub (m := 1)
    (bw t₁ hy₁ hu₁ hu₁L _) ?_ (by omega) (by omega) (by omega)
  refine (cst_wtC hS hy₂ hu₂ hu₂L hfO' (by omega) (by omega)).bind_det_sub (m := 1)
    (bw t₂ hy₂ hu₂ hu₂L _) ?_ (by omega) (by omega) (by omega)
  obtain ⟨n1, d1⟩ := wt_parts_lt hy₁ hu₁ hu₁L (facVal fS)
  obtain ⟨n2, d2⟩ := wt_parts_lt hy₂ hu₂ hu₂L (facVal fO)
  have cB : ∀ x : ℕ, x < 2 ^ (16 * lg X.C.N ^ 2 + 1) → ((x : ℤ)).natAbs < 2 ^ B := fun x hx =>
    natAbs_mono (natAbs_natCast_lt hx) hB16
  have pB : ∀ x y : ℕ, x < 2 ^ (16 * lg X.C.N ^ 2 + 1) → y < 2 ^ (16 * lg X.C.N ^ 2 + 1) →
      (((x : ℤ)) * (y : ℤ)).natAbs < 2 ^ B := fun x y hx hy =>
    natAbs_mono (natAbs_mul_lt (natAbs_natCast_lt hx) (natAbs_natCast_lt hy)) hB32
  refine (prim.cst_mul h (cB _ n1) (cB _ n2)).bind_det_sub (m := 1)
    (h.bits_int (pB _ _ n1 n2)) ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_mul h (cB _ d1) (cB _ d2)).bind_det_sub (m := 1)
    (h.bits_int (pB _ _ d1 d2)) ?_ (by omega) (by omega) (by omega)
  have hlgpd : prim.C * lg (((((wt t₁.2 t₁.1 (facVal fS)).den : ℕ) : ℤ) *
      (((wt t₂.2 t₂.1 (facVal fO)).den : ℕ) : ℤ)).toNat) ≤ V := by
    have hp := pB _ _ d1 d2
    refine le_trans (Nat.mul_le_mul_left _ (max_le (h.one_le) (Nat.size_le.2 ?_))) ?_
    · omega
    · exact le_trans (Nat.le_add_left _ _) h.space
  refine (prim.cst_drawB _ _ X.C.P.Tel hlgpd).bind_sub (m := 1)
    (fun c _ => by
      rcases c with _ | _ | _
      · show 1 + 0 ≤ 1 * V; omega
      · show 1 + 1 ≤ 1 * V; omega
      · show 1 + 1 ≤ 1 * V; omega) (fun c _ => ?_) (by omega) (by omega) (by omega) (by omega)
  rcases c with _ | _ | _
  · exact cst_pure_any trialInv_fail
  · exact cst_pure_any trialInv_skip
  · refine cst_pure_any ⟨fun a ha => ?_, fun g hg => by cases hg⟩
    cases ha
    exact ⟨hpay.1, hpay.2.1, hpay.2.2.1, hpay.2.2.2.1, hpay.2.2.2.2, hr1', hr2', hfS', hfO'⟩



/-- The tuned pair `(u₀, y*)` step (Lemma 2.8): `Tuned.tunedC` at the scale `Xr` (denominator at
most `N`) is charged `Tuned.unitTime C (lg N)` units of `V` in time and `Tuned.unitSpace C (lg N)`
units in space, and returns `Params.tuned Xr k`. -/
theorem cst_tunedC (hS : X.Sz prim B V) (hX : X.Num) (Xr : ℚ) (k : ℕ) (hXd : Xr.den ≤ X.C.N) :
    (Tuned.tunedC prim X.C.P Xr k (2 * lg X.C.N) (lg X.C.N)).Cst V S₂ T
      (Tuned.unitTime prim.C (lg X.C.N)) 0 (Tuned.unitSpace prim.C (lg X.C.N))
      (· = X.C.P.tuned Xr k) := by
  have hC := prim.one_le_C
  have hdet := Tuned.detB_tunedC_ctx prim hC hX.tuned_coarse Xr k hXd
  have hU := hS.unit
  have hbig := hS.big
  set ℓ := lg X.C.N with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_lg _
  set b := EqTtry.operandB prim.C ℓ with hb
  have hb1 : 1 ≤ b := by
    rw [hb]; unfold EqTtry.operandB
    have : 1 ≤ 16 * ℓ ^ 2 := by nlinarith
    nlinarith
  have hbB : b ≤ B := hbig
  have hB1 := hU.one_le
  have hCD : prim.C * (b + 1) ^ 2 ≤ 4 * V := by
    have h2 : b + 1 ≤ 2 * B := by omega
    calc prim.C * (b + 1) ^ 2 ≤ prim.C * (2 * B) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)
      _ = 4 * (prim.C * B ^ 2) := by ring
      _ ≤ 4 * V := Nat.mul_le_mul_left _ hU.time
  have hCV : prim.C ≤ V := by
    have : prim.C ≤ prim.C * B ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hB1 2)
    exact this.trans hU.time
  have hV1 : 1 ≤ V := hC.trans hCV
  have hEo : EqTtry.operandE b = 2 ^ 30 * (b + 1) ^ 2 := rfl
  have hEo1 : 1 ≤ EqTtry.operandE b := by
    rw [hEo]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have ht : 2300 * (ℓ + 1) ^ 2 * (prim.C * (EqTtry.operandE b) ^ 2) ≤
      Tuned.unitTime prim.C ℓ * V := by
    set D := (b + 1) ^ 2 with hD
    have h1 : 2300 * (ℓ + 1) ^ 2 * (prim.C * (EqTtry.operandE b) ^ 2) =
        2300 * 2 ^ 60 * ((ℓ + 1) ^ 2 * D * (prim.C * D)) := by rw [hEo]; ring
    have h3 : (ℓ + 1) ^ 2 * D * (prim.C * D) ≤ (ℓ + 1) ^ 2 * D * (4 * V) :=
      Nat.mul_le_mul_left _ hCD
    have h4 : Tuned.unitTime prim.C ℓ * V = 2 ^ 74 * ((ℓ + 1) ^ 2 * D * V) := by
      unfold Tuned.unitTime; rw [hD, hb]; unfold EqTtry.operandB; ring
    rw [h1, h4]
    calc 2300 * 2 ^ 60 * ((ℓ + 1) ^ 2 * D * (prim.C * D))
        ≤ 2300 * 2 ^ 60 * ((ℓ + 1) ^ 2 * D * (4 * V)) := Nat.mul_le_mul_left _ h3
      _ = 9200 * 2 ^ 60 * ((ℓ + 1) ^ 2 * D * V) := by ring
      _ ≤ 2 ^ 74 * ((ℓ + 1) ^ 2 * D * V) := Nat.mul_le_mul_right _ (by norm_num)
  have hs : 42 * (EqTtry.operandE b + 1) + 2 * (prim.C * EqTtry.operandE b) ≤
      Tuned.unitSpace prim.C ℓ * V := by
    unfold Tuned.unitSpace
    rw [← hb]
    set Eo := EqTtry.operandE b
    have h1 : Eo * 1 ≤ Eo * V := Nat.mul_le_mul_left _ hV1
    have h2 : prim.C * Eo ≤ Eo * V := by
      rw [Nat.mul_comm Eo V]; exact Nat.mul_le_mul_right _ hCV
    have e : 100 * Eo * V = 100 * (Eo * V) := by ring
    omega
  have hm : (Tuned.tunedC prim X.C.P Xr k (2 * ℓ) ℓ).Meas :=
    (Tuned.ok_tunedC prim X.C.P Xr k (2 * ℓ) ℓ).meas
  exact (DetB.cst hm hdet ht hs).weaken fun x hx => by rw [hx]

theorem cst_nodeTailC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num) (hD : X.DescHypBox)
    {Rg : ℕ → Prop} (hT : RgOK X.C.N Rg X.Tenth)
    {fac : ℕ → Comp (List (ℕ × ℕ))} (hfac : FacOn fac Rg S₂ T) (ι : Side)
    (j : ℕ) {q : ℕ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0) (w : ℤ × ℤ)
    (hwt : boxTest (X.C.P.Efun q) w) (hg1 : Int.gcd w.1 w.2 = 1) :
    (X.nodeTailC prim fac (X.C.P.sqrtHalf : ℤ) ι j q w).Cst V S₂ T
      (9 * X.C.d + 9 + 2 * Tuned.unitTime prim.C (lg X.C.N)) 2
      (25 + Tuned.unitSpace prim.C (lg X.C.N))
      (TrialInv X.C.N (X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q)) := by
  have h := hS.unit
  have hsp := h.space
  have hV1 := hS.one_le_V
  obtain ⟨⟨hg₀, hg₁⟩, hC, hc⟩ := hD
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hN2 : 2 ≤ X.C.N := by have := hX.Q0_le; have := hX.two_B_le; have := hX.B_ge; omega
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hq0 : 0 < q := by have := hX.B_ge; omega
  have hlg1 := one_le_lg X.C.N
  have hlgN : lg X.C.N ≤ X.C.N := max_le (by omega) (Nat.size_le.2 Nat.lt_two_pow_self)
  have hd : X.C.d + 3 ≤ lg X.C.N := hX.d_le
  have hEB : ((X.C.P.Efun q : ℕ) : ℤ).natAbs < 2 ^ B := hS.int_lt_of_le_N (by simp; omega)
  have l := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) => hS.int_lt_of_le_N hx
  have lk := fun (x : ℤ) (k : ℕ) (hx : x.natAbs ≤ X.C.N ^ k) (hk : k ≤ 16 * lg X.C.N) =>
    hS.int_lt_of_le_pow hx hk
  have hA := hX.coef_le
  have hM := hX.M_pos
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  have hwB : w ∈ X.C.P.Bq q := (mem_Bq_iff X.C.P q w).2 hwt
  obtain ⟨t1, t2, t3, t4⟩ := hwt
  have w1 : 0 ≤ w.1 := by omega
  have w2 : w.1 ≤ X.C.P.Q0 := by omega
  have w3 : 1 ≤ w.2 := by omega
  have w4 : w.2 ≤ X.C.P.Q0 := by omega
  have hw1N : w.1.natAbs ≤ X.C.N := by omega
  have hw2N : w.2.natAbs ≤ X.C.N := by omega
  unfold nodeTailC
  -- `f_ι(a)` and `C_ι = f_ι(a)/q`
  have hbig : (X.C.d + 2) * (X.C.P.M + 6 * X.C.P.W + 4) * X.C.P.Q0 ^ (X.C.d + 1) < 2 ^ B := by
    refine hS.lt_of_le_pow (k := X.C.d + 3) ?_ (by omega)
    calc (X.C.d + 2) * (X.C.P.M + 6 * X.C.P.W + 4) * X.C.P.Q0 ^ (X.C.d + 1)
        ≤ X.C.N * X.C.N * X.C.N ^ (X.C.d + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hA) (Nat.pow_le_pow_left hQN _)
      _ = X.C.N ^ (X.C.d + 3) := by ring
  have hfb : ∀ ι', (X.fs ι' w).natAbs ≤ X.C.N ^ (X.C.d + 2) := fun ι' => by
    refine (X.fs_natAbs_le hC hc hM ι' (Q := X.C.P.Q0) (by omega) (by omega)).trans ?_
    calc (X.C.d + 1) * (X.C.P.M + 6 * X.C.P.W + 4) * X.C.P.Q0 ^ X.C.d
        ≤ X.C.N * X.C.N * X.C.N ^ X.C.d :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hA) (Nat.pow_le_pow_left hQN _)
      _ = X.C.N ^ (X.C.d + 2) := by ring
  have hfC : ∀ ι', (X.fC prim ι' w).Cst V S₂ T (4 * X.C.d) 0 5 (· = X.fs ι' w) := fun ι' =>
    Cst.of_allOut (Comp.allOut_of_out (X.out_fC prim ι' w))
      (cst_hornerC prim h (X.cf ι') w.1 w.2 X.C.d (A := X.C.P.M + 6 * X.C.P.W + 4)
        (Ew := X.C.P.Q0) (by omega) (by have := hX.two_B_le; have := hX.B_ge; omega)
        (X.cf_natAbs_le hC hc hM ι') (by omega) (by omega) hbig)
  have lf := fun ι' => lk _ _ (hfb ι') (by omega)
  have hqB : ((q : ℕ) : ℤ).natAbs < 2 ^ B := l _ (by simp; omega)
  refine (hfC ι).bind_det_sub (m := 1) (h.bits_int (lf ι)) ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_divC h (lf ι) hqB).bind_det_sub (m := 1) (prim.bits_divmod h (lf ι) hqB) ?_
    (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun hr0 => ?_) trialInv_skip
  refine (hfC ι.other).bind_det_sub (m := 1) (h.bits_int (lf ι.other)) ?_ (by omega) (by omega)
    (by omega)
  -- the range checks
  unfold rangeC
  refine (cst_pure (V := V) (S₂ := S₂) (T := T) (Q := (· = decide (1 ≤ X.fs ι w / q ∧
    X.fs ι w / q ≤ (X.C.P.sqrtHalf : ℤ)))) rfl).bind_det_sub (m := 1)
    (by show 1 ≤ 1 * V; omega) ?_ (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun hr1 => ?_) trialInv_skip
  refine (cst_pure (V := V) (S₂ := S₂) (T := T) (Q := (· = decide (1 ≤ X.fs ι.other w ∧
    X.fs ι.other w ≤ (X.C.P.sqrtHalf : ℤ)))) rfl).bind_det_sub (m := 1)
    (by show 1 ≤ 1 * V; omega) ?_ (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun hr2 => ?_) trialInv_skip
  have hr1' := of_decide_eq_true hr1
  have hr2' := of_decide_eq_true hr2
  -- `M a^d` and the tuned parameters
  have hpow : ∀ i ≤ X.C.d, (w.1 ^ i).natAbs ≤ X.C.N ^ X.C.d := fun i hi => by
    rw [Int.natAbs_pow]
    calc w.1.natAbs ^ i ≤ X.C.N ^ i := Nat.pow_le_pow_left hw1N _
      _ ≤ X.C.N ^ X.C.d := Nat.pow_le_pow_right (by omega) hi
  have hMa : ((X.C.P.M : ℤ) * w.1 ^ X.C.d).natAbs ≤ X.C.N ^ (X.C.d + 1) := by
    rw [Int.natAbs_mul, pow_succ, mul_comm]
    exact Nat.mul_le_mul (hpow _ le_rfl) (by simp; omega)
  refine (prim.cst_powC h w.1 X.C.d fun i hi => lk _ _ (hpow i hi) (by omega)).bind_det_sub
    (m := 1) (h.bits_int (lk _ _ (hpow _ le_rfl) (by omega))) ?_ (by omega) (by omega)
    (by omega)
  refine (prim.cst_mul h (l _ (by simp; omega)) (lk _ _ (hpow _ le_rfl) (by omega))).bind_det_sub
    (m := 1) (h.bits_int (lk _ _ hMa (by omega))) ?_ (by omega) (by omega) (by omega)
  set Mad := (X.C.P.M : ℤ) * w.1 ^ X.C.d with hMad
  set k₁ := (if j + 2 ≤ X.C.P.J then j + 2 else X.C.P.J) with hk₁
  unfold tunedC
  refine (cst_tunedC hS hX ((Mad : ℚ) / ((q : ℤ) : ℚ)) k₁
    (tuned_den_le hq0 (by omega))).bind_det_sub (m := 1)
    (hS.bits_tuned hX k₁ (tuned_den_le hq0 (by omega))) ?_ (by omega) (by omega) (by omega)
  refine (cst_tunedC hS hX ((Mad : ℚ) / ((1 : ℤ) : ℚ)) k₁ (by simp; omega)).bind_det_sub
    (m := 1) (hS.bits_tuned hX k₁ (by simp; omega)) ?_ (by omega) (by omega) (by omega)
  set t₁ := X.C.P.tuned ((Mad : ℚ) / ((q : ℤ) : ℚ)) k₁ with ht₁
  set t₂ := X.C.P.tuned ((Mad : ℚ) / ((1 : ℤ) : ℚ)) k₁ with ht₂
  refine cst_ite_pure (fun hty => ?_) trialInv_skip
  have hy₁ : 2 ^ 100 ≤ t₁.2 := by exact_mod_cast hty.1
  have hy₂ : 2 ^ 100 ≤ t₂.2 := by exact_mod_cast hty.2
  have hu₁ : 10 ≤ t₁.1 := Params.ten_le_tuned_fst _ _ _
  have hu₂ : 10 ≤ t₂.1 := Params.ten_le_tuned_fst _ _ _
  have hu₁L : t₁.1 ≤ lg X.C.N := (hX.tuned_le _ k₁ (tuned_den_le hq0 (by omega))).1
  have hu₂L : t₂.1 ≤ lg X.C.N := (hX.tuned_le _ k₁ (by simp; omega)).1
  -- the two `FactorPos` calls
  have hfpos : 0 < X.fs ι w := by
    by_contra hneg; push Not at hneg
    have e := Int.ediv_mul_le (X.fs ι w) (show (q : ℤ) ≠ 0 by omega)
    have : X.fs ι w / q ≤ 0 := by nlinarith
    omega
  have hC1 : RgOK X.C.N Rg ((((X.fs ι w / q : ℤ)) : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10)) :=
    hT.mono fun hT => by
      have e1 : X.fs ι w / q ≤ X.fs ι w := Int.ediv_le_self _ hfpos.le
      exact (Int.cast_le.2 e1).trans (hT.f_le q hq hqQ w hwB ι)
  have hC2 : RgOK X.C.N Rg ((((X.fs ι.other w : ℤ)) : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10)) :=
    hT.mono fun hT => hT.f_le q hq hqQ w hwB ι.other
  exact (X.cst_nodeCoinC hS hX ⟨⟨hg₀, hg₁⟩, hC, hc⟩ hfac ι hq hqQ w _ _ _
    ⟨⟨t1, t2, t3, t4⟩, hg1, rfl, rfl, rfl⟩ hr1' hr2' hC1 hC2 t₁ t₂ hy₁ hy₂ hu₁ hu₂ hu₁L
    hu₂L).mono (by omega) (by omega) (by omega) fun _ h => h

/-- **One trial of `AlgNode(ι, q, r_q; H)`** (Definition 4.5(2), PDF pp. 38–39): the capped draw
(`T_box` units), `9d + 30` further units, the `|H|` ancestor checks, and the two `FactorPos`
calls on `C_ι, C_{ι′} ≤ N^{1/10}`: `|H| + 2` calls of `Factor` ("calling `Factor` on at most
`r + 3` integers in `[2, N^{1/10}]` per trial", PDF p. 49). -/
theorem cst_nodeTrialC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num)
    (hD : X.DescHypBox)
    {Rg : ℕ → Prop} (hT : RgOK X.C.N Rg X.Tenth)
    {fac : ℕ → Comp (List (ℕ × ℕ))} (hfac : FacOn fac Rg S₂ T) (ι : Side)
    (j : ℕ) {q : ℕ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0) {bd : BoxData}
    (hbd : BoxDataBounded X.C.N bd)
    (hK₁ : 2 * bd.2.1.toNat + 1 ≤ X.C.N) (hK₂ : 2 * bd.2.2.toNat + 1 ≤ X.C.N)
    (H : List HEntry) (hH : X.HOK H) :
    (X.nodeTrialC prim fac (X.C.P.sqrtHalf : ℤ) ι j q (X.C.P.Efun q) bd H).Cst V S₂ T
      (X.C.P.Tbox + 9 * X.C.d + 30 + 2 * Tuned.unitTime prim.C (lg X.C.N) +
        H.length * ancA (lg X.C.N) H.length) (H.length + 2)
      (45 + Tuned.unitSpace prim.C (lg X.C.N))
      (TrialInv X.C.N (X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q)) := by
  have h := hS.unit
  have hsp := h.space
  have hV1 := hS.one_le_V
  obtain ⟨⟨hg₀, hg₁⟩, hC, hc⟩ := hD
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hN2 : 2 ≤ X.C.N := by have := hX.Q0_le; have := hX.two_B_le; have := hX.B_ge; omega
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hq0 : 0 < q := by have := hX.B_ge; omega
  have hlg1 := one_le_lg X.C.N
  have hlgN : lg X.C.N ≤ X.C.N := max_le (by omega) (Nat.size_le.2 Nat.lt_two_pow_self)
  have hd : X.C.d + 3 ≤ lg X.C.N := hX.d_le
  have hEB : ((X.C.P.Efun q : ℕ) : ℤ).natAbs < 2 ^ B := hS.int_lt_of_le_N (by simp; omega)
  have l := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) => hS.int_lt_of_le_N hx
  have lk := fun (x : ℤ) (k : ℕ) (hx : x.natAbs ≤ X.C.N ^ k) (hk : k ≤ 16 * lg X.C.N) =>
    hS.int_lt_of_le_pow hx hk
  have hA := hX.coef_le
  have hM := hX.M_pos
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  unfold nodeTrialC
  refine (X.cst_boxDrawC prim h _ bd (by positivity) hEB hX.Tel_pos (by simp; omega) hbd hK₁ hK₂
    hN2 (hS.nat_lt_B le_rfl) hS.bx hS.boxSpace_le).bind_sub (m := 1)
    (fun o ho => ?_) (fun o ho => ?_) (by omega)
        (by simp) (by omega)
    (by omega)
  · rcases o with _ | w
    · show 1 + 0 ≤ 1 * V; omega
    · obtain ⟨t1, t2, t3, t4⟩ := ho w rfl
      have := bits_int_le (show w.1.natAbs < 2 ^ B by
        have := l w.1 (by omega); exact this)
      have := bits_int_le (show w.2.natAbs < 2 ^ B by
        have := l w.2 (by omega); exact this)
      show 1 + (Sized.bits w.1 + Sized.bits w.2) ≤ 1 * V
      omega
  rcases o with _ | w
  · exact cst_pure_any trialInv_fail
  have hwt := ho w rfl
  have hwB : w ∈ X.C.P.Bq q := (mem_Bq_iff X.C.P q w).2 hwt
  obtain ⟨t1, t2, t3, t4⟩ := hwt
  have w1 : 0 ≤ w.1 := by omega
  have w2 : w.1 ≤ X.C.P.Q0 := by omega
  have w3 : 1 ≤ w.2 := by omega
  have w4 : w.2 ≤ X.C.P.Q0 := by omega
  have hw1N : w.1.natAbs ≤ X.C.N := by omega
  have hw2N : w.2.natAbs ≤ X.C.N := by omega
  dsimp only
  -- `gcd(a, b) = 1`
  refine (prim.cst_gcdC h (l _ hw1N) (l _ hw2N)).bind_det_sub (m := 1)
    (bits_nat_le (hS.nat_lt_B ((gcd_le_of_ne (b := w.2) (by omega)).trans hw1N)) |>.trans
      (by omega)) ?_ (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun hg1 => ?_) trialInv_skip
  -- `g* = gcd(a g₁ − b g₀, N)`
  have m1 : (w.1 * (X.C.g₁ : ℤ)).natAbs ≤ X.C.N ^ 2 := by
    rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hw1N (by simpa using hg₁)
  have m2 : (w.2 * (X.C.g₀ : ℤ)).natAbs ≤ X.C.N ^ 2 := by
    rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hw2N (by simpa using hg₀)
  have m3 : (w.1 * (X.C.g₁ : ℤ) - w.2 * (X.C.g₀ : ℤ)).natAbs ≤ X.C.N ^ 3 := by
    have : X.C.N ^ 2 + X.C.N ^ 2 ≤ X.C.N ^ 3 := by
      rw [pow_succ X.C.N 2]; nlinarith [pow_pos (show 0 < X.C.N by omega) 2]
    omega
  refine (prim.cst_mul h (l _ hw1N) (l _ (by simpa using hg₁))).bind_det_sub (m := 1)
    (h.bits_int (lk _ 2 m1 (by omega))) ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_mul h (l _ hw2N) (l _ (by simpa using hg₀))).bind_det_sub (m := 1)
    (h.bits_int (lk _ 2 m2 (by omega))) ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_subC h (lk _ 2 m1 (by omega)) (lk _ 2 m2 (by omega))).bind_det_sub (m := 1)
    (h.bits_int (lk _ 3 m3 (by omega))) ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_gcdC h (lk _ 3 m3 (by omega)) (l _ (by simp))).bind_det_sub (m := 1)
    (bits_nat_le (hS.nat_lt_B (Nat.le_of_dvd (by omega) (by
      have := Int.gcd_dvd_right (w.1 * (X.C.g₁ : ℤ) - w.2 * (X.C.g₀ : ℤ)) (X.C.N : ℤ)
      exact Int.natCast_dvd_natCast.1 (by simpa using this)))) |>.trans (by omega)) ?_
    (by omega) (by omega) (by omega)
  refine cst_gateC ?_ (fun hg => ⟨fun _ h => (by cases h), fun g' h' => (by cases h'; exact hg.2)⟩)
    (fun _ => trialInv_skip)
  -- the ancestor checks
  have hHN : ∀ e' ∈ H, e'.1.1.natAbs ≤ X.C.N ∧ e'.1.2.natAbs ≤ X.C.N := fun e' he' => by
    obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := hH e' he'; constructor <;> omega
  have hall := cst_allC (V := V) (S₂ := S₂) (T := T) hV1 H fun e he =>
    X.cst_ancCheckC hS hX hfac hT hq hqQ (X.C.P.Efun q) ⟨by omega, by omega⟩ H w e
      ⟨w1, w2, by omega, w4⟩
      (hH e he).1 (hH e he).2 hHN
  refine hall.bind_sub (m := 1) (fun _ _ => by show 1 ≤ 1 * V; omega) (fun anc _ => ?_)
    (by omega) (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun _ => ?_) trialInv_skip
  exact (X.cst_nodeTailC hS hX ⟨⟨hg₀, hg₁⟩, hC, hc⟩ hT hfac ι j hq hqQ w ⟨t1, t2, t3, t4⟩ hg1).mono
    (by omega) (by omega) (by omega) fun _ h => h

/-! ### One trial of the root step -/

theorem Sz.hB16 (hS : X.Sz prim B V) : 16 * lg X.C.N ^ 2 + 1 ≤ B := by
  have h3 : 3 * (16 * lg X.C.N ^ 2) ≤ B :=
    le_trans (Nat.mul_le_mul_right _ (by omega : 3 ≤ prim.C + 3)) hS.big
  have := Nat.one_le_pow 2 _ (one_le_lg X.C.N)
  omega

theorem Sz.bits_wt (hS : X.Sz prim B V) {yu : ℕ × ℕ} (hy : 2 ^ 100 ≤ yu.2) (hu : 10 ≤ yu.1)
    (huL : yu.1 ≤ lg X.C.N) (n : ℤ) :
    Sized.bits ((wt yu.2 yu.1 n).num.toNat, (wt yu.2 yu.1 n).den) ≤ 1 * V := by
  have hsp := hS.unit.space
  have hB16 := hS.hB16
  obtain ⟨p1, p2⟩ := wt_parts_lt hy hu huL n
  have := bits_nat_le (lt_of_lt_of_le p1 (Nat.pow_le_pow_right (by norm_num) hB16))
  have := bits_nat_le (lt_of_lt_of_le p2 (Nat.pow_le_pow_right (by norm_num) hB16))
  show Sized.bits (wt yu.2 yu.1 n).num.toNat + Sized.bits (wt yu.2 yu.1 n).den ≤ 1 * V
  omega

/-- What an accepted root trial carries (Definition 4.5(1)): `a₀ ∈ B_{q₀}` (the box test),
`gcd(a₀, b₀) = 1`, `n_rat = (a₀g₁ − b₀g₀)/q₀`, `n_alg = f₁(a₀)`, `n′_alg = f₂(a₀)`, all three in
`[1, s]`, and the factorizations of `n_rat` and `n_alg`. -/
def RootAccOK (s : ℤ) (q₀ : ℕ) (a : RootAccTuple) : Prop :=
  boxTest (X.C.P.Efun q₀) a.1.1 ∧ Int.gcd a.1.1.1 a.1.1.2 = 1 ∧
    a.1.2 = (a.1.1.1 * X.C.g₁ - a.1.1.2 * X.C.g₀) / q₀ ∧
    a.2.1.1 = X.fs .one a.1.1 ∧ a.2.1.2 = X.fs .two a.1.1 ∧
    (1 ≤ a.1.2 ∧ a.1.2 ≤ s) ∧ (1 ≤ a.2.1.1 ∧ a.2.1.1 ≤ s) ∧ (1 ≤ a.2.1.2 ∧ a.2.1.2 ≤ s) ∧
    a.2.2.1 = facList a.1.2.toNat ∧ a.2.2.2 = facList a.2.1.1.toNat

variable (X prim) in
/-- The end of a root trial (Definition 4.5(1), second bullet): `w̃_{y_r,u_r}(n_rat) > 0`,
`v_p(n_rat) ≤ 1` on `P(y_r)`, `p_acc = w̃_{y_a,u_a}(n_alg)` and the coin. -/
noncomputable def rootCoinC [StatedStepCosts prim.C] (w : ℤ × ℤ) (nr na na' : ℤ)
    (fr fa : List (ℕ × ℕ))
    (tr ta : ℕ × ℕ) : Comp (TrialStep RootAccTuple) :=
  prim.wtC tr.2 tr.1 fr >>=ᶜ fun wr => if (0 : ℤ) < (wr.1 : ℤ) then
  sqfreeDyC tr.2 fr >>=ᶜ fun sq => if sq then
  prim.wtC ta.2 ta.1 fa >>=ᶜ fun pa =>
  prim.drawB pa.1 pa.2 X.C.P.Tel >>=ᶜ fun c => match c with
    | none => Comp.pure .fail
    | some true => Comp.pure (.accept ((w, nr), (na, na'), fr, fa))
    | some false => Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip

variable (X prim) in
/-- The root trial after the gate (Definition 4.5(1), second bullet). -/
noncomputable def rootTailC [StatedStepCosts prim.C] (fac : ℕ → Comp (List (ℕ × ℕ))) (s : ℤ)
    (q₀ : ℕ) (w : ℤ × ℤ)
    (x : ℤ) : Comp (TrialStep RootAccTuple) :=
  prim.divC x q₀ >>=ᶜ fun qr => if qr.2 = 0 then
  X.fC prim .one w >>=ᶜ fun na => X.fC prim .two w >>=ᶜ fun na' =>
  rangeC s qr.1 >>=ᶜ fun r₁ => if r₁ then rangeC s na >>=ᶜ fun r₂ => if r₂ then
  rangeC s na' >>=ᶜ fun r₃ => if r₃ then
  factorPosC fac qr.1 >>=ᶜ fun fr => factorPosC fac na >>=ᶜ fun fa =>
  X.tunedC prim qr.1 1 X.C.P.J >>=ᶜ fun tr =>
  prim.powC w.1 X.C.d >>=ᶜ fun ad => (prim.mul X.C.P.M ad).run >>=ᶜ fun Mad =>
  X.tunedC prim Mad 1 2 >>=ᶜ fun ta =>
  if (2 : ℤ) ^ 100 ≤ (tr.2 : ℤ) ∧ (2 : ℤ) ^ 100 ≤ (ta.2 : ℤ) then
    X.rootCoinC prim w qr.1 na na' fr fa tr ta
  else Comp.pure .skip
  else Comp.pure .skip else Comp.pure .skip else Comp.pure .skip
  else Comp.pure .skip

theorem cst_rootCoinC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (q : ℕ) (w : ℤ × ℤ)
    (nr na na' : ℤ)
    (fr fa : List (ℕ × ℕ)) (tr ta : ℕ × ℕ)
    (hpay : X.RootAccOK (X.C.P.sqrtHalf : ℤ) q ((w, nr), (na, na'), fr, fa))
    (hyr : 2 ^ 100 ≤ tr.2) (hya : 2 ^ 100 ≤ ta.2) (hur : 10 ≤ tr.1) (hua : 10 ≤ ta.1)
    (hurL : tr.1 ≤ lg X.C.N) (huaL : ta.1 ≤ lg X.C.N) :
    (X.rootCoinC prim w nr na na' fr fa tr ta).Cst V S₂ T 3 0 6
      (TrialInv X.C.N (X.RootAccOK (X.C.P.sqrtHalf : ℤ) q)) := by
  have h := hS.unit
  have hsp := h.space
  have hV1 := hS.one_le_V
  have hp' := hpay
  obtain ⟨-, -, -, -, -, hr1, hr2, -, hfr, hfa⟩ := hp'
  dsimp only at hr1 hr2 hfr hfa
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  unfold rootCoinC
  refine (cst_wtC hS hyr hur hurL hfr (by omega) (by omega)).bind_det_sub (m := 1)
    (hS.bits_wt hyr hur hurL _) ?_ (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun _ => ?_) trialInv_skip
  unfold sqfreeDyC
  refine (cst_pure (V := V) (S₂ := S₂) (T := T) (Q := (· = decide (∀ pe ∈ fr,
    ((tr.2 : ℕ) : ℤ) / 2 < (pe.1 : ℤ) → (pe.1 : ℤ) ≤ ((tr.2 : ℕ) : ℤ) → (pe.2 : ℤ) ≤ 1)))
    rfl).bind_det_sub (m := 1) (by show 1 ≤ 1 * V; omega) ?_ (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun _ => ?_) trialInv_skip
  refine (cst_wtC hS hya hua huaL hfa (by omega) (by omega)).bind_det_sub (m := 1)
    (hS.bits_wt hya hua huaL _) ?_ (by omega) (by omega) (by omega)
  obtain ⟨-, d1⟩ := wt_parts_lt hya hua huaL (facVal fa)
  have hlg : prim.C * lg (wt ta.2 ta.1 (facVal fa)).den ≤ V := by
    refine le_trans (Nat.mul_le_mul_left _ (max_le h.one_le (Nat.size_le.2
      (lt_of_lt_of_le d1 (Nat.pow_le_pow_right (by norm_num) hS.hB16))))) ?_
    exact le_trans (Nat.le_add_left _ _) h.space
  refine (prim.cst_drawB _ _ X.C.P.Tel hlg).bind_sub (m := 1)
    (fun c _ => by
      rcases c with _ | _ | _
      · show 1 + 0 ≤ 1 * V; omega
      · show 1 + 1 ≤ 1 * V; omega
      · show 1 + 1 ≤ 1 * V; omega) (fun c _ => ?_) (by omega) (by omega) (by omega) (by omega)
  rcases c with _ | _ | _
  · exact cst_pure_any trialInv_fail
  · exact cst_pure_any trialInv_skip
  · refine cst_pure_any ⟨fun a ha => ?_, fun g hg => by cases hg⟩
    cases ha
    exact hpay

theorem cst_rootTailC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num) (hD : X.DescHypBox)
    {Rg : ℕ → Prop} (hT : RgOK X.C.N Rg X.Tenth)
    {fac : ℕ → Comp (List (ℕ × ℕ))} (hfac : FacOn fac Rg S₂ T)
    {q : ℕ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0) (w : ℤ × ℤ)
    (hwt : boxTest (X.C.P.Efun q) w) (hg1 : Int.gcd w.1 w.2 = 1) (x : ℤ)
    (hx : x = w.1 * X.C.g₁ - w.2 * X.C.g₀) (hxN : x.natAbs ≤ X.C.N ^ 3) :
    (X.rootTailC prim fac (X.C.P.sqrtHalf : ℤ) q w x).Cst V S₂ T
      (9 * X.C.d + 9 + 2 * Tuned.unitTime prim.C (lg X.C.N)) 2
      (25 + Tuned.unitSpace prim.C (lg X.C.N))
      (TrialInv X.C.N (X.RootAccOK (X.C.P.sqrtHalf : ℤ) q)) := by
  have h := hS.unit
  have hsp := h.space
  have hV1 := hS.one_le_V
  obtain ⟨⟨hg₀, hg₁⟩, hC, hc⟩ := hD
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hN2 : 2 ≤ X.C.N := by have := hX.Q0_le; have := hX.two_B_le; have := hX.B_ge; omega
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hq0 : 0 < q := by have := hX.B_ge; omega
  have hlg1 := one_le_lg X.C.N
  have hlgN : lg X.C.N ≤ X.C.N := max_le (by omega) (Nat.size_le.2 Nat.lt_two_pow_self)
  have hd : X.C.d + 3 ≤ lg X.C.N := hX.d_le
  have hEB : ((X.C.P.Efun q : ℕ) : ℤ).natAbs < 2 ^ B := hS.int_lt_of_le_N (by simp; omega)
  have l := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) => hS.int_lt_of_le_N hx
  have lk := fun (x : ℤ) (k : ℕ) (hx : x.natAbs ≤ X.C.N ^ k) (hk : k ≤ 16 * lg X.C.N) =>
    hS.int_lt_of_le_pow hx hk
  have hA := hX.coef_le
  have hM := hX.M_pos
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  have hwB : w ∈ X.C.P.Bq q := (mem_Bq_iff X.C.P q w).2 hwt
  obtain ⟨t1, t2, t3, t4⟩ := hwt
  have w1 : 0 ≤ w.1 := by omega
  have w2 : w.1 ≤ X.C.P.Q0 := by omega
  have w3 : 1 ≤ w.2 := by omega
  have w4 : w.2 ≤ X.C.P.Q0 := by omega
  have hw1N : w.1.natAbs ≤ X.C.N := by omega
  have hw2N : w.2.natAbs ≤ X.C.N := by omega
  unfold rootTailC
  have hbig : (X.C.d + 2) * (X.C.P.M + 6 * X.C.P.W + 4) * X.C.P.Q0 ^ (X.C.d + 1) < 2 ^ B := by
    refine hS.lt_of_le_pow (k := X.C.d + 3) ?_ (by omega)
    calc (X.C.d + 2) * (X.C.P.M + 6 * X.C.P.W + 4) * X.C.P.Q0 ^ (X.C.d + 1)
        ≤ X.C.N * X.C.N * X.C.N ^ (X.C.d + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hA) (Nat.pow_le_pow_left hQN _)
      _ = X.C.N ^ (X.C.d + 3) := by ring
  have hfb : ∀ ι', (X.fs ι' w).natAbs ≤ X.C.N ^ (X.C.d + 2) := fun ι' => by
    refine (X.fs_natAbs_le hC hc hM ι' (Q := X.C.P.Q0) (by omega) (by omega)).trans ?_
    calc (X.C.d + 1) * (X.C.P.M + 6 * X.C.P.W + 4) * X.C.P.Q0 ^ X.C.d
        ≤ X.C.N * X.C.N * X.C.N ^ X.C.d :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hA) (Nat.pow_le_pow_left hQN _)
      _ = X.C.N ^ (X.C.d + 2) := by ring
  have hfC : ∀ ι', (X.fC prim ι' w).Cst V S₂ T (4 * X.C.d) 0 5 (· = X.fs ι' w) := fun ι' =>
    Cst.of_allOut (Comp.allOut_of_out (X.out_fC prim ι' w))
      (cst_hornerC prim h (X.cf ι') w.1 w.2 X.C.d (A := X.C.P.M + 6 * X.C.P.W + 4)
        (Ew := X.C.P.Q0) (by omega) (by have := hX.two_B_le; have := hX.B_ge; omega)
        (X.cf_natAbs_le hC hc hM ι') (by omega) (by omega) hbig)
  have lf := fun ι' => lk _ _ (hfb ι') (by omega)
  have hqB : ((q : ℕ) : ℤ).natAbs < 2 ^ B := l _ (by simp; omega)
  have hxB := lk _ 3 hxN (by omega)
  refine (prim.cst_divC h hxB hqB).bind_det_sub (m := 1) (prim.bits_divmod h hxB hqB) ?_
    (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun hr0 => ?_) trialInv_skip
  refine (hfC .one).bind_det_sub (m := 1) (h.bits_int (lf .one)) ?_ (by omega) (by omega)
    (by omega)
  refine (hfC .two).bind_det_sub (m := 1) (h.bits_int (lf .two)) ?_ (by omega) (by omega)
    (by omega)
  unfold rangeC
  refine (cst_pure (V := V) (S₂ := S₂) (T := T) (Q := (· = decide (1 ≤ x / q ∧
    x / q ≤ (X.C.P.sqrtHalf : ℤ)))) rfl).bind_det_sub (m := 1)
    (by show 1 ≤ 1 * V; omega) ?_ (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun hr1 => ?_) trialInv_skip
  refine (cst_pure (V := V) (S₂ := S₂) (T := T) (Q := (· = decide (1 ≤ X.fs .one w ∧
    X.fs .one w ≤ (X.C.P.sqrtHalf : ℤ)))) rfl).bind_det_sub (m := 1)
    (by show 1 ≤ 1 * V; omega) ?_ (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun hr2 => ?_) trialInv_skip
  refine (cst_pure (V := V) (S₂ := S₂) (T := T) (Q := (· = decide (1 ≤ X.fs .two w ∧
    X.fs .two w ≤ (X.C.P.sqrtHalf : ℤ)))) rfl).bind_det_sub (m := 1)
    (by show 1 ≤ 1 * V; omega) ?_ (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun hr3 => ?_) trialInv_skip
  have hr1' := of_decide_eq_true hr1
  have hr2' := of_decide_eq_true hr2
  have hr3' := of_decide_eq_true hr3
  -- the two `FactorPos` calls
  have hC1 : RgOK X.C.N Rg (((x / q : ℤ) : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10)) :=
    hT.mono fun hT => by rw [hx]; exact hT.nrat_le q hq hqQ w hwB
  have hC2 : RgOK X.C.N Rg (((X.fs .one w : ℤ) : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10)) :=
    hT.mono fun hT => hT.f_le q hq hqQ w hwB .one
  have hsq : ∀ m : ℤ, m ≤ (X.C.P.sqrtHalf : ℤ) → m ≤ ((Nat.sqrt X.C.N / 2 : ℕ) : ℤ) :=
    fun m hm => by unfold Params.sqrtHalf at hm; exact hm
  have hfS := cst_factorPosC (V := V) hfac hr1'.1 hC1 (hsq _ hr1'.2)
  have hfO := cst_factorPosC (V := V) hfac hr2'.1 hC2 (hsq _ hr2'.2)
  refine hfS.bind_sub (m := 1)
    (fun fd hfd => by rw [hfd]; exact hS.bits_facList (by omega) (by omega))
    (fun fr hfr => ?_) (by omega) (by omega) (by omega) (by omega)
  refine hfO.bind_sub (m := 1)
    (fun fd hfd => by rw [hfd]; exact hS.bits_facList (by omega) (by omega))
    (fun fa hfa => ?_) (by omega) (by omega) (by omega) (by omega)
  -- the tuned parameters
  have hpow : ∀ i ≤ X.C.d, (w.1 ^ i).natAbs ≤ X.C.N ^ X.C.d := fun i hi => by
    rw [Int.natAbs_pow]
    calc w.1.natAbs ^ i ≤ X.C.N ^ i := Nat.pow_le_pow_left hw1N _
      _ ≤ X.C.N ^ X.C.d := Nat.pow_le_pow_right (by omega) hi
  have hMa : ((X.C.P.M : ℤ) * w.1 ^ X.C.d).natAbs ≤ X.C.N ^ (X.C.d + 1) := by
    rw [Int.natAbs_mul, pow_succ, mul_comm]
    exact Nat.mul_le_mul (hpow _ le_rfl) (by simp; omega)
  unfold tunedC
  refine (cst_tunedC hS hX (((x / q : ℤ) : ℚ) / ((1 : ℤ) : ℚ)) X.C.P.J
    (by simp; omega)).bind_det_sub (m := 1) (hS.bits_tuned hX _ (by simp; omega)) ?_
    (by omega) (by omega) (by omega)
  refine (prim.cst_powC h w.1 X.C.d fun i hi => lk _ _ (hpow i hi) (by omega)).bind_det_sub
    (m := 1) (h.bits_int (lk _ _ (hpow _ le_rfl) (by omega))) ?_ (by omega) (by omega)
    (by omega)
  refine (prim.cst_mul h (l _ (by simp; omega)) (lk _ _ (hpow _ le_rfl) (by omega))).bind_det_sub
    (m := 1) (h.bits_int (lk _ _ hMa (by omega))) ?_ (by omega) (by omega) (by omega)
  refine (cst_tunedC hS hX ((((X.C.P.M : ℤ) * w.1 ^ X.C.d : ℤ) : ℚ) / ((1 : ℤ) : ℚ)) 2
    (by rw [Int.cast_one, div_one, Rat.den_intCast]; omega)).bind_det_sub (m := 1)
    (hS.bits_tuned hX 2 (by rw [Int.cast_one, div_one, Rat.den_intCast]; omega)) ?_
    (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun hty => ?_) trialInv_skip
  have hyr : 2 ^ 100 ≤ (X.C.P.tuned (((x / q : ℤ) : ℚ) / ((1 : ℤ) : ℚ)) X.C.P.J).2 := by
    exact_mod_cast hty.1
  have hya : 2 ^ 100 ≤ (X.C.P.tuned ((((X.C.P.M : ℤ) * w.1 ^ X.C.d : ℤ) : ℚ) /
      ((1 : ℤ) : ℚ)) 2).2 := by exact_mod_cast hty.2
  refine (X.cst_rootCoinC hS q w _ _ _ fr fa _ _ ?_ hyr hya
    (Params.ten_le_tuned_fst _ _ _) (Params.ten_le_tuned_fst _ _ _)
    (hX.tuned_le _ _ (by simp; omega)).1
    (hX.tuned_le _ _ (by rw [Int.cast_one, div_one, Rat.den_intCast]; omega)).1).mono
    (by omega) (by omega) (by omega) fun _ h => h
  exact ⟨⟨t1, t2, t3, t4⟩, hg1, hx ▸ rfl, rfl, rfl, hr1', hr2', hr3', hfr, hfa⟩

/-- **One trial of the root step** (Definition 4.5(1), PDF p. 38): the capped draw (`T_box`
units), `9d + 20` further units, and the two `FactorPos` calls on `n_rat, n_alg ≤ N^{1/10}`
(PDF p. 40). -/
theorem cst_rootTrialC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num)
    (hD : X.DescHypBox)
    {Rg : ℕ → Prop} (hT : RgOK X.C.N Rg X.Tenth)
    {fac : ℕ → Comp (List (ℕ × ℕ))} (hfac : FacOn fac Rg S₂ T)
    {q : ℕ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0) {bd : BoxData}
    (hbd : BoxDataBounded X.C.N bd)
    (hK₁ : 2 * bd.2.1.toNat + 1 ≤ X.C.N) (hK₂ : 2 * bd.2.2.toNat + 1 ≤ X.C.N) :
    (X.rootTrialC prim fac (X.C.P.sqrtHalf : ℤ) q (X.C.P.Efun q) bd).Cst V S₂ T
      (X.C.P.Tbox + 9 * X.C.d + 20 + 2 * Tuned.unitTime prim.C (lg X.C.N)) 2
      (35 + Tuned.unitSpace prim.C (lg X.C.N))
      (TrialInv X.C.N (X.RootAccOK (X.C.P.sqrtHalf : ℤ) q)) := by
  have h := hS.unit
  have hsp := h.space
  have hV1 := hS.one_le_V
  obtain ⟨⟨hg₀, hg₁⟩, hC, hc⟩ := hD
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hN2 : 2 ≤ X.C.N := by have := hX.Q0_le; have := hX.two_B_le; have := hX.B_ge; omega
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hq0 : 0 < q := by have := hX.B_ge; omega
  have hlg1 := one_le_lg X.C.N
  have hlgN : lg X.C.N ≤ X.C.N := max_le (by omega) (Nat.size_le.2 Nat.lt_two_pow_self)
  have hd : X.C.d + 3 ≤ lg X.C.N := hX.d_le
  have hEB : ((X.C.P.Efun q : ℕ) : ℤ).natAbs < 2 ^ B := hS.int_lt_of_le_N (by simp; omega)
  have l := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) => hS.int_lt_of_le_N hx
  have lk := fun (x : ℤ) (k : ℕ) (hx : x.natAbs ≤ X.C.N ^ k) (hk : k ≤ 16 * lg X.C.N) =>
    hS.int_lt_of_le_pow hx hk
  have hA := hX.coef_le
  have hM := hX.M_pos
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  unfold rootTrialC
  refine (X.cst_boxDrawC prim h _ bd (by positivity) hEB hX.Tel_pos (by simp; omega) hbd hK₁ hK₂
    hN2 (hS.nat_lt_B le_rfl) hS.bx hS.boxSpace_le).bind_sub (m := 1)
    (fun o ho => ?_) (fun o ho => ?_) (by omega)
        (by simp) (by omega)
    (by omega)
  · rcases o with _ | w
    · show 1 + 0 ≤ 1 * V; omega
    · obtain ⟨t1, t2, t3, t4⟩ := ho w rfl
      have := bits_int_le (show w.1.natAbs < 2 ^ B from l w.1 (by omega))
      have := bits_int_le (show w.2.natAbs < 2 ^ B from l w.2 (by omega))
      show 1 + (Sized.bits w.1 + Sized.bits w.2) ≤ 1 * V
      omega
  rcases o with _ | w
  · exact cst_pure_any trialInv_fail
  have hwt := ho w rfl
  obtain ⟨t1, t2, t3, t4⟩ := hwt
  have w1 : 0 ≤ w.1 := by omega
  have w2 : w.1 ≤ X.C.P.Q0 := by omega
  have w3 : 1 ≤ w.2 := by omega
  have w4 : w.2 ≤ X.C.P.Q0 := by omega
  have hw1N : w.1.natAbs ≤ X.C.N := by omega
  have hw2N : w.2.natAbs ≤ X.C.N := by omega
  dsimp only
  refine (prim.cst_gcdC h (l _ hw1N) (l _ hw2N)).bind_det_sub (m := 1)
    (bits_nat_le (hS.nat_lt_B ((gcd_le_of_ne (b := w.2) (by omega)).trans hw1N)) |>.trans
      (by omega)) ?_ (by omega) (by omega) (by omega)
  refine cst_ite_pure (fun hg1 => ?_) trialInv_skip
  have m1 : (w.1 * (X.C.g₁ : ℤ)).natAbs ≤ X.C.N ^ 2 := by
    rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hw1N (by simpa using hg₁)
  have m2 : (w.2 * (X.C.g₀ : ℤ)).natAbs ≤ X.C.N ^ 2 := by
    rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul hw2N (by simpa using hg₀)
  have m3 : (w.1 * (X.C.g₁ : ℤ) - w.2 * (X.C.g₀ : ℤ)).natAbs ≤ X.C.N ^ 3 := by
    have : X.C.N ^ 2 + X.C.N ^ 2 ≤ X.C.N ^ 3 := by
      rw [pow_succ X.C.N 2]; nlinarith [pow_pos (show 0 < X.C.N by omega) 2]
    omega
  refine (prim.cst_mul h (l _ hw1N) (l _ (by simpa using hg₁))).bind_det_sub (m := 1)
    (h.bits_int (lk _ 2 m1 (by omega))) ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_mul h (l _ hw2N) (l _ (by simpa using hg₀))).bind_det_sub (m := 1)
    (h.bits_int (lk _ 2 m2 (by omega))) ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_subC h (lk _ 2 m1 (by omega)) (lk _ 2 m2 (by omega))).bind_det_sub (m := 1)
    (h.bits_int (lk _ 3 m3 (by omega))) ?_ (by omega) (by omega) (by omega)
  refine (prim.cst_gcdC h (lk _ 3 m3 (by omega)) (l _ (by simp))).bind_det_sub (m := 1)
    (bits_nat_le (hS.nat_lt_B (Nat.le_of_dvd (by omega) (by
      have := Int.gcd_dvd_right (w.1 * (X.C.g₁ : ℤ) - w.2 * (X.C.g₀ : ℤ)) (X.C.N : ℤ)
      exact Int.natCast_dvd_natCast.1 (by simpa using this)))) |>.trans (by omega)) ?_
    (by omega) (by omega) (by omega)
  refine cst_gateC ?_ (fun hg => ⟨fun _ h => (by cases h), fun g' h' => (by cases h'; exact hg.2)⟩)
    (fun _ => trialInv_skip)
  exact (X.cst_rootTailC hS hX ⟨⟨hg₀, hg₁⟩, hC, hc⟩ hT hfac hq hqQ w ⟨t1, t2, t3, t4⟩ hg1 _ rfl
    m3).mono (by omega) (by omega) (by omega) fun _ h => h

end DescCtx

end IntegerFactorization
