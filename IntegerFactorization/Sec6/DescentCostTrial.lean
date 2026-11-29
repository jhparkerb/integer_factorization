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

end DescCtx

end IntegerFactorization
