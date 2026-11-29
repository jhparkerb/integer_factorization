import IntegerFactorization.Sec6.DescentCostNumDef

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
* `nodeTrialC`: `nodeTrialA` units and `|H| + 2` `Factor` calls;
* `rootTrialC`: `rootTrialA` units and two `Factor` calls.
-/

namespace IntegerFactorization

open Real LapCost
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace DescCtx

open _root_.IntegerFactorization.Comp Primitives

variable (X : DescCtx) (prim : Primitives) {B V : ℕ} {S₂ : ℝ≥0∞} {T : ℕ∞}

/-- The unit `V` and the operand bound `B` for the descent of `X`: one §2.1 step on operands
below `2^B` (`UnitOK`), `B ≥ 16 (C+3) (lg N)²`, and the steps charged by the paper's stated costs
(`(ln N)^{O(1)}`: `C (lg N)^C`; non-skewness `C (lg N)³`; one box proposal `3 C (lg N)²`). -/
structure Sz (B V : ℕ) : Prop where
  unit : prim.UnitOK B V
  big : (prim.C + 3) * (16 * lg X.C.N ^ 2) ≤ B
  pl : prim.C * lg X.C.N ^ prim.C ≤ V
  ns : prim.C * lg X.C.N ^ 3 ≤ V
  bx : 3 * (prim.C * lg X.C.N ^ 2) ≤ V

variable {X prim}

theorem Sz.bx' (h : X.Sz prim B V) : 3 * (prim.C * lg X.C.N) ≤ V :=
  le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.le_self_pow (by norm_num) _))) h.bx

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
  h.lt_of_le_pow (k := 1) (by simpa using hx) (by have := LapCost.one_le_lg X.C.N; omega)

/-! ### The factorization returned by `Factor` -/

theorem two_pow_card_le {m : ℕ} (hm : 0 < m) : 2 ^ m.primeFactors.card ≤ m := by
  calc 2 ^ m.primeFactors.card = ∏ _p ∈ m.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ m.primeFactors, p :=
        Finset.prod_le_prod fun p hp =>
          (Nat.mem_primeFactors.1 hp).1.two_le
    _ ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem facList_length (m : ℕ) : (facList m).length = m.primeFactors.card := by
  unfold facList; simp

/-- `|facList m| ≤ log₂ m < lg N` for `1 ≤ m ≤ N`. -/
theorem facList_length_le {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) : (facList m).length ≤ lg N := by
  rw [facList_length]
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

/-! ### The checks on `Δ′_t` (Definition 4.5(2), second bullet) -/

/-- The count of `facChecksC` with `|H| = h`, `L = lg N`. -/
def facA (L h : ℕ) : ℕ := 1 + L * (2 * L + 1) + L * ((h + 1) * (h * 4) + 1) + L * (L + 2)

/-- **The three checks on `Δ′_t` from its factorization**: `facA (lg N) |H|` units. -/
theorem cst_facChecksC (hS : X.Sz prim B V) (H : List HEntry) (e : HEntry) {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ X.C.N) (he1 : e.2.1.natAbs ≤ X.C.N) (he2 : e.2.2.natAbs ≤ X.C.N)
    (hH : ∀ e' ∈ H, e'.1.1.natAbs ≤ X.C.N ∧ e'.1.2.natAbs ≤ X.C.N) (hH0 : X.C.P.H0 ≤ X.C.N) :
    (X.facChecksC prim H e (facList m)).Cst V S₂ T (facA (lg X.C.N) H.length) 0 9
      fun _ => True := by
  have h := hS.unit
  have hsp := h.space
  have hL1 := LapCost.one_le_lg X.C.N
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
  have hY : (e.2.1 * e.2.2).natAbs ≤ X.C.N ^ 2 := by
    rw [Int.natAbs_mul, sq]; exact Nat.mul_le_mul he1 he2
  have hYB : (e.2.1 * e.2.2).natAbs < 2 ^ B := hS.lt_of_le_pow hY (by omega)
  unfold facChecksC
  refine (prim.cst_mul h (hS.int_lt_of_le_N he1) (hS.int_lt_of_le_N he2)).bind_det_sub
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
      (by have := LapCost.one_le_lg X.C.N; omega)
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
    exact cst_ite (fun _ => cst_pure' (by simpa using hpN)) fun _ => cst_pure' (by simp; omega)
  have hP2 := cst_prodC prim (V := V) (S₂ := S₂) (T := T) h _ (facList m) hN1 hMB ht2
  have hA2 : (facList m).length * ((H.length + 1) * (H.length * 4) + 1) ≤
      L * ((H.length + 1) * (H.length * 4) + 1) := Nat.mul_le_mul_right _ hlen
  refine hP2.bind_sub (m := 1) (fun R hR => h.bits_int (lt_of_le_of_lt hR hMB))
    (fun R hR => ?_) (by unfold facA; omega) (by simp) (by omega) (by omega)
  refine cst_ite_pure (fun _ => ?_) trivial
  -- the third product: the high prime powers
  have ht3 : ∀ pe ∈ facList m, (if (pe.1 : ℤ) * pe.1 ≤ (X.C.P.H0 : ℤ) ∧ (2 : ℤ) ≤ (pe.2 : ℤ) then
      prim.polyLogC X.C.N (X.C.P.eH0 pe.1) >>=ᶜ fun eh =>
        prim.powC pe.1 (if (pe.2 : ℤ) ≤ (eh : ℤ) then pe.2 else eh)
      else Comp.pure 1).Cst V S₂ T (L + 1) 0 2 fun t => t.natAbs ≤ X.C.N := by
    intro pe hpe
    obtain ⟨hpL, hpN⟩ := hent pe hpe
    obtain ⟨hp, -, hpm⟩ := hent' pe hpe
    refine cst_ite (fun _ => ?_) fun _ => cst_pure' (by simp; omega)
    refine ((prim.cst_polyLogC X.C.N (X.C.P.eH0 pe.1) hS.pl).bind_det (m := 1)
      (a₂ := L) (k₂ := 0) (n₂ := 1) ?_ ?_).mono (by omega) le_rfl (by omega)
      fun _ h => h
    · have h1 : X.C.P.eH0 pe.1 ≤ X.C.N := (Nat.findGreatest_le _).trans hH0
      have := bits_nat_le (hS.lt_of_le_pow (k := 1) (by simpa using h1)
        (by have := LapCost.one_le_lg X.C.N; omega))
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
  have hA3 : (facList m).length * (L + 1 + 1) ≤ L * (L + 2) := Nat.mul_le_mul hlen (by omega)
  refine hP3.bind_sub (m := 1) (fun K hK => h.bits_int (lt_of_le_of_lt hK hMB))
    (fun K hK => cst_pure' trivial) (by unfold facA; omega) (by simp) (by omega) (by omega)

/-! ### `FactorPos` and one ancestor check -/

/-- **`FactorPos(m)`** (PDF p. 38) for `1 ≤ m ≤ ⌊½√N⌋`, `m ≤ N^{1/10}`: one `Factor` call
(expected time `≤ S₂`, space `≤ T`), returning `facList m` (zero error). -/
theorem cst_factorPosC {fac : ℕ → Comp (List (ℕ × ℕ))} {N : ℕ} {S₁ : ℝ≥0∞}
    (hfac : FacB fac N S₁ S₂ T) {m : ℤ} (h1 : 1 ≤ m) (h2 : (m : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 10))
    (h3 : m ≤ ((Nat.sqrt N / 2 : ℕ) : ℤ)) :
    (factorPosC fac m).Cst V S₂ T 0 1 0 (· = facList m.toNat) := by
  unfold factorPosC
  split
  · next hm => subst hm; exact cst_pure' (by simp [facList_one])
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
    exact (cst_fac (hfac.ok _) (hfac.time₂ _ hm2 (by rw [hmR]; exact h2))
      (hfac.space _ hm2 hsq) (hfac.out _ hm2 hsq)).mono (by simp) le_rfl le_rfl fun _ h => h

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
  have h4 : 1 ≤ lg X.C.N := LapCost.one_le_lg _
  nlinarith

/-- The count of `ancCheckC` with `|H| = h`, `L = lg N`. -/
def ancA (L h : ℕ) : ℕ := 3 + (2 * L + 2) + facA L h

/-- **One ancestor check of the second bullet** (Definition 4.5(2)): `Δ_t`, its range,
`Δ′_t = Δ_t/q^{v_q(Δ_t)}`, `FactorPos(Δ′_t)` (one `Factor` call, `Δ′_t ≤ Δ_t ≤ E²_{Q₀} ≤
N^{1/10}`, PDF p. 40) and the checks from its factorization. -/
theorem cst_ancCheckC (hS : X.Sz prim B V) (hX : X.Num) {fac : ℕ → Comp (List (ℕ × ℕ))}
    {S₁ : ℝ≥0∞} (hfac : FacB fac X.C.N S₁ S₂ T) {q : ℕ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0)
    (E : ℤ) (H : List HEntry) (w : ℤ × ℤ) (e : HEntry)
    (hw : 0 ≤ w.1 ∧ w.1 ≤ X.C.P.Q0 ∧ 0 ≤ w.2 ∧ w.2 ≤ X.C.P.Q0)
    (he : 0 ≤ e.1.1 ∧ e.1.1 ≤ X.C.P.Q0 ∧ 0 ≤ e.1.2 ∧ e.1.2 ≤ X.C.P.Q0)
    (hey : e.2.1.natAbs ≤ X.C.N ∧ e.2.2.natAbs ≤ X.C.N)
    (hH : ∀ e' ∈ H, e'.1.1.natAbs ≤ X.C.N ∧ e'.1.2.natAbs ≤ X.C.N) :
    (X.ancCheckC prim fac (X.C.P.sqrtHalf : ℤ) q E H w e).Cst V S₂ T
      (ancA (lg X.C.N) H.length) 1 16 fun _ => True := by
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
    hS.int_lt_of_le_pow (k := 2) (hx.trans hQ2) (by have := LapCost.one_le_lg X.C.N; omega)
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
  refine cst_ite_pure (fun hr => cst_ite_pure (fun _ => ?_) trivial) trivial
  have hr' := of_decide_eq_true hr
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
  have hfp := cst_factorPosC (V := V) hfac hΔ1 hΔ10 (by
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

/-- The coefficients of `f_ι` are at most `M + 6W + 1` (`c̃ ∈ B̃`, `h̄ᵢ < 3`). -/
theorem cf_natAbs_le (hC : X.C.Hyp) (hc : ∀ ι, X.vec ι ∈ X.C.Bt) (hM : 1 ≤ X.C.P.M)
    (ι : Side) (i : ℕ) :
    (X.cf ι i).natAbs ≤ X.C.P.M + 6 * X.C.P.W + 1 := by
  unfold cf
  split
  · next hi =>
    have hci := Fintype.mem_piFinset.1 (hc ι) ⟨i, hi⟩
    rw [Finset.mem_Icc] at hci
    unfold PolyCtx.coeff PolyCtx.cbar
    split
    · have := hC.2.2.1 ((⟨i, hi⟩ : Fin (X.C.d + 1)) : ℕ); omega
    · omega
  · simp

/-- `|f_ι(a, b)| ≤ (d + 1) (M + 6W + 1) Q^d` for `|a|, |b| ≤ Q`. -/
theorem fs_natAbs_le (hC : X.C.Hyp) (hc : ∀ ι, X.vec ι ∈ X.C.Bt) (hM : 1 ≤ X.C.P.M)
    (ι : Side) {w : ℤ × ℤ} {Q : ℕ}
    (h1 : w.1.natAbs ≤ Q) (h2 : w.2.natAbs ≤ Q) :
    (X.fs ι w).natAbs ≤ (X.C.d + 1) * (X.C.P.M + 6 * X.C.P.W + 1) * Q ^ X.C.d := by
  unfold fs PolyCtx.f
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ i : Fin (X.C.d + 1), (X.C.coeff (X.vec ι) i * w.1 ^ (i : ℕ) * w.2 ^ (X.C.d - i)).natAbs
      ≤ ∑ _i : Fin (X.C.d + 1), (X.C.P.M + 6 * X.C.P.W + 1) * Q ^ X.C.d := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, mul_assoc]
        refine Nat.mul_le_mul ?_ ?_
        · have := X.cf_natAbs_le hC hc hM ι i
          unfold cf at this; simpa [i.isLt] using this
        · calc w.1.natAbs ^ (i : ℕ) * w.2.natAbs ^ (X.C.d - i) ≤ Q ^ (i : ℕ) * Q ^ (X.C.d - i) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)
            _ = Q ^ X.C.d := by rw [← pow_add]; congr 1; have := i.2; omega
    _ = _ := by simp; ring

end DescCtx

end IntegerFactorization
