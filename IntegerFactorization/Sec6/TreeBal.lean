module

public import IntegerFactorization.Sec6.Phase
public import IntegerFactorization.Sec6.TreeInvBase
public import IntegerFactorization.Params
public import IntegerFactorization.Sec3.Weight

@[expose] public section

/-!
# Tree invariants for the length bookkeeping of Step 4 (Lemma 5.1(1))

The per-node facts behind the parity balance of a descent tree, and the postconditions of a
visited-node list (`TreePost`, `RelTreesPost`); the capped tree satisfies them almost surely
(`Sec6/TreeInvC.lean`):

* every node pair `a = (a, b)` is primitive, `f_s(a) ≥ 1` on both sides, and the prime factors of
  `f_s(a)` are `≤ Q₀` (`DescCtx.EntryOK`);
* **parity balance** (the "each spawned child cancels the odd valuation" of PDF p. 48):
  writing `lv_s(p, t, a) = v_p(f_s(a))` if `p ∣ f_s(a)` and `t ≡ c_{s,d} a b⁻¹ (mod p)` (the
  degree-1 prime `𝔭₀ = (p, θ_s − t)` of `γ_s(a)`, Lemma 5.1(1)), and `0` otherwise, the output list
  `l` of `AlgNode(ι, q, r_q)` satisfies, for every `p > B` prime with `p ∤ c_{s,d}`,
  `∑_{nd ∈ l} lv_s(p, t, nd.a) ≡ [s = ι ∧ p = q ∧ t ≡ c_{ι,d} r_q] (mod 2)`;
  the output of `DescentTree` is balanced to `0` (`bal_core`, `bal_root`).
-/

namespace IntegerFactorization

open Real Phase

/-! ### Generic lemmas -/

/-! ### Parameters: buckets -/

namespace Params

variable {P : Params}

theorem exists_bucket (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hBq : P.B < q)
    (hQ : q ≤ P.Q0) : ∃ j, j < P.J ∧ P.InBucket j q := by
  classical
  have hJ4 := Params.four_le_J hP hL
  have hYJ : P.Y P.J = P.B := Params.Y_of_ge hP hL le_rfl
  have hex : ∃ k, P.Y k < q := ⟨P.J, by rw [hYJ]; exact hBq⟩
  obtain ⟨k, hk1, hkmin⟩ : ∃ k, P.Y k < q ∧ ∀ m < k, ¬ P.Y m < q :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hkJ : k ≤ P.J := by
    by_contra h
    exact hkmin P.J (by omega) (by rw [hYJ]; exact hBq)
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, Params.Y_zero] at hk1
    omega
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · have : k - 1 + 1 = k := by omega
    rw [this]; exact hk1
  · exact not_lt.1 (hkmin (k - 1) (by omega))

end Params

/-! ### The invariants -/

namespace DescCtx

variable (X : DescCtx)

open Classical in
/-- `lv_s(p, t, a)`: the length at the prime `(p, θ_s − t)` of `γ_s(a)` (Lemma 5.1(1)). -/
noncomputable def lv (s : Side) (p : ℕ) (t : ℤ) (w : ℤ × ℤ) : ℕ :=
  if (p : ℤ) ∣ X.fs s w ∧
      ((t : ℤ) : ZMod p) =
        ((X.cds s : ℤ) : ZMod p) * ((w.1 : ℤ) : ZMod p) * ((w.2 : ℤ) : ZMod p)⁻¹
  then (X.fs s w).natAbs.factorization p else 0

/-- A primitive pair of a special-q box `B_q` (`B < q ≤ Q₀`) lies in `[1, N]²`: `a ≤ E_q ≤ q ≤ N`
(Lemma 2.8(3)), `a ≥ ¾E_q > 0`, `b ≥ ⅛E_q > 0`. -/
theorem inN_of_Bq {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ} (hBq : P.B < q)
    (hqQ : q ≤ P.Q0) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) (hc : Int.gcd w.1 w.2 = 1) :
    1 ≤ w.1 ∧ w.1 ≤ P.N ∧ 1 ≤ w.2 ∧ w.2 ≤ P.N := by
  obtain ⟨h1, h2, h3, h4⟩ := Params.Bq_bounds hw
  obtain ⟨n1, n2⟩ := Params.Bq_nonneg hw
  have hlam := hL.lam
  have hL13 : 1 ≤ L13 P.N 6.9 := Real.one_le_exp (mul_nonneg (by norm_num)
    (by linarith only [hlam]))
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hE1 : (P.Efun q : ℝ) ≤ q := (Params.E_le hP hL hBq hqQ).trans (div_le_self hq0.le hL13)
  have hEq : P.Efun q ≤ q := by exact_mod_cast hE1
  have hqN : q ≤ P.N := hqQ.trans Params.Q0_le_N
  have hEN : (P.Efun q : ℤ) ≤ P.N := by exact_mod_cast hEq.trans hqN
  have hE0 : 0 < P.Efun q := by
    by_contra h0
    have hE : P.Efun q = 0 := Nat.eq_zero_of_not_pos h0
    rw [hE] at h1 h2 h3 h4
    have e1 : w.1 = 0 := by omega
    have e2 : w.2 = 0 := by omega
    rw [e1, e2] at hc
    simp at hc
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- What the entries of a visited pair satisfy. -/
structure EntryOK (w : ℤ × ℤ) : Prop where
  cop : Int.gcd w.1 w.2 = 1
  /-- `(a, b) ∈ [1, N]²` (Lemma 5.2's input, PDF p. 43; from `a ∈ B_q`, `E_q ≤ q ≤ N`). -/
  inN : 1 ≤ w.1 ∧ w.1 ≤ X.C.P.N ∧ 1 ≤ w.2 ∧ w.2 ≤ X.C.P.N
  pos : ∀ s, 0 < X.fs s w
  smooth : ∀ s, ∀ p ∈ (X.fs s w).natAbs.primeFactors, p ≤ X.C.P.Q0

open Classical in
/-- Pure arithmetic of one visited node: with the kids of `AlgNode` (primes of `C_s` in
`(B, y(j)]` with odd valuation, `p ∤ c_{s,d}`), the length at `(s, p, t)` of the node plus the
spawned children's claims is `≡ [s = ι ∧ p = q ∧ t ≡ c_{ι,d} r_q] (mod 2)`. -/
theorem bal_core (ι : Side) (q rq : ℕ) (w : ℤ × ℤ) (yc B : ℕ) (hq : q.Prime) (hqy : yc < q)
    (hdvd : (q : ℤ) ∣ X.fs ι w) (hqb : ¬ (q : ℤ) ∣ w.2)
    (hlam : (q : ℤ) ∣ w.1 - (rq : ℤ) * w.2)
    (hCpos : ∀ s, 0 < X.Cside ι q w s)
    (hsm : ∀ s, ∀ p ∈ (X.Cside ι q w s).natAbs.primeFactors, p ≤ yc)
    (act : Prop) (hact : ¬ act → yc ≤ B)
    (s : Side) (p : ℕ) (t : ℤ) (hp : p.Prime) (hpB : B < p) (hpc : ¬ (p : ℤ) ∣ X.cds s) :
    (X.lv s p t w +
      (if act ∧ p ∈ childPrimes (X.Cside ι q w s) B yc (X.cds s) ∧
        ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p)
        then 1 else 0)) % 2 =
      if s = ι ∧ p = q ∧ ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * (rq : ZMod p)
        then 1 else 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcast : ((childRes p w : ℕ) : ZMod p) = (w.1 : ZMod p) * (w.2 : ZMod p)⁻¹ :=
    ZMod.natCast_zmod_val _
  have hCne : ∀ s, (X.Cside ι q w s).natAbs ≠ 0 := fun s => by
    have := hCpos s; omega
  have hfsι : X.fs ι w = (q : ℤ) * X.Cside ι q w ι := by
    simp only [Cside, ite_true]
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hfs : ∀ s, s ≠ ι → X.fs s w = X.Cside ι q w s := fun s hs => by
    simp [Cside, hs]
  have hq0 : q ≠ 0 := hq.ne_zero
  have hfac : ∀ s, (X.fs s w).natAbs.factorization p =
      (if s = ι ∧ p = q then 1 else 0) + (X.Cside ι q w s).natAbs.factorization p := by
    intro s
    by_cases hs : s = ι
    · have hfsq : X.fs s w = (q : ℤ) * X.Cside ι q w s := by rw [hs]; exact hfsι
      rw [hfsq, Int.natAbs_mul, Int.natAbs_natCast,
        Nat.factorization_mul hq0 (hCne s), Finsupp.add_apply, hq.factorization,
        Finsupp.single_apply]
      by_cases hpq : p = q
      · rw [ite_eq_left hpq.symm, ite_eq_left ⟨hs, hpq⟩]
      · rw [ite_eq_right (fun h => hpq h.symm), ite_eq_right (fun h => hpq h.2)]
    · rw [hfs s hs, ite_eq_right (fun h => hs h.1), zero_add]
  have hdvdfs : ∀ s, (p : ℤ) ∣ X.fs s w ↔
      ((s = ι ∧ p = q) ∨ (p : ℤ) ∣ X.Cside ι q w s) := by
    intro s
    by_cases hs : s = ι
    · have hfsq : X.fs s w = (q : ℤ) * X.Cside ι q w s := by rw [hs]; exact hfsι
      rw [hfsq]
      constructor
      · intro h
        rcases (Int.Prime.dvd_mul' hp h : (p : ℤ) ∣ q ∨ (p : ℤ) ∣ X.Cside ι q w s) with h1 | h2
        · left
          exact ⟨hs, (Nat.prime_dvd_prime_iff_eq hp hq).1 (by exact_mod_cast h1)⟩
        · right; exact h2
      · rintro (⟨-, hpq⟩ | h)
        · rw [hpq]; exact dvd_mul_right _ _
        · exact Dvd.dvd.mul_left h _
    · rw [hfs s hs]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · exact absurd h.1 hs
        · exact h
  by_cases hspec : s = ι ∧ p = q
  · -- the special prime of the node
    obtain ⟨hs, hpq⟩ := hspec
    subst hpq
    subst hs
    have hnC : ¬ (p : ℤ) ∣ X.Cside s p w s := by
      intro h
      have h1 : p ∣ (X.Cside s p w s).natAbs := Int.natCast_dvd.1 h
      have h2 : p ∈ (X.Cside s p w s).natAbs.primeFactors :=
        Nat.mem_primeFactors.2 ⟨hp, h1, hCne s⟩
      have := hsm s p h2
      omega
    have hef : (X.fs s w).natAbs.factorization p = 1 := by
      rw [hfac s]
      have : (X.Cside s p w s).natAbs.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (fun h => hnC (Int.natCast_dvd.2 h))
      simp [this]
    have hkid : p ∉ childPrimes (X.Cside s p w s) B yc (X.cds s) := by
      intro h
      have := (mem_childPrimes.1 h).1
      rw [Finset.mem_Ioc] at this
      omega
    have hwb : ((w.2 : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hqb
    have hw1 : ((w.1 : ℤ) : ZMod p) = (rq : ZMod p) * ((w.2 : ℤ) : ZMod p) := by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hlam
      push_cast at this
      linear_combination this
    have hcalc : ((X.cds s : ℤ) : ZMod p) * ((w.1 : ℤ) : ZMod p) * ((w.2 : ℤ) : ZMod p)⁻¹ =
        ((X.cds s : ℤ) : ZMod p) * (rq : ZMod p) := by
      rw [hw1]; field_simp
    have hlvv : X.lv s p t w =
        if ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * (rq : ZMod p) then 1 else 0 := by
      simp only [lv, hef, hcalc]
      by_cases hc : ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * (rq : ZMod p)
      · rw [ite_eq_left ⟨hdvd, hc⟩, ite_eq_left hc]
      · rw [ite_eq_right (fun h => hc h.2), ite_eq_right hc]
    have hk0 : (if True ∧ p ∈ childPrimes (X.Cside s p w s) B yc (X.cds s) ∧
        ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p)
        then 1 else 0) = 0 := ite_eq_right (fun h => hkid h.2.1)
    have hk1 : (if act ∧ p ∈ childPrimes (X.Cside s p w s) B yc (X.cds s) ∧
        ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p)
        then 1 else 0) = 0 := ite_eq_right (fun h => hkid h.2.1)
    rw [hlvv, hk1, add_zero]
    by_cases hc : ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * (rq : ZMod p)
    · rw [ite_eq_left hc, ite_eq_left ⟨rfl, rfl, hc⟩]
    · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2.2)]
  · -- a prime different from the special prime
    have hrhs : (if s = ι ∧ p = q ∧ ((t : ℤ) : ZMod p) =
        ((X.cds s : ℤ) : ZMod p) * (rq : ZMod p) then 1 else 0) = 0 := by
      rw [ite_eq_right]
      rintro ⟨h1, h2, -⟩
      exact hspec ⟨h1, h2⟩
    rw [hrhs]
    have hef : (X.fs s w).natAbs.factorization p = (X.Cside ι q w s).natAbs.factorization p := by
      rw [hfac s, ite_eq_right hspec, zero_add]
    have hψφ' : (((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * (((w.1 : ℤ) : ZMod p) *
        ((w.2 : ℤ) : ZMod p)⁻¹)) ↔ (((t : ℤ) : ZMod p) =
        ((X.cds s : ℤ) : ZMod p) * ((w.1 : ℤ) : ZMod p) * ((w.2 : ℤ) : ZMod p)⁻¹) := by
      rw [mul_assoc]
    by_cases hpC : (p : ℤ) ∣ X.Cside ι q w s
    · have h1 : p ∣ (X.Cside ι q w s).natAbs := Int.natCast_dvd.1 hpC
      have hmem : p ∈ (X.Cside ι q w s).natAbs.primeFactors :=
        Nat.mem_primeFactors.2 ⟨hp, h1, hCne s⟩
      have hpy : p ≤ yc := hsm s p hmem
      have hact' : act := by
        by_contra hna
        have := hact hna
        omega
      have hdv : (p : ℤ) ∣ X.fs s w := (hdvdfs s).2 (Or.inr hpC)
      by_cases hψ : ((t : ℤ) : ZMod p) =
          ((X.cds s : ℤ) : ZMod p) * ((w.1 : ℤ) : ZMod p) * ((w.2 : ℤ) : ZMod p)⁻¹
      · have hφ : ((t : ℤ) : ZMod p) =
            ((X.cds s : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p) := by
          rw [hcast]; exact hψφ'.2 hψ
        have hlvv : X.lv s p t w = (X.Cside ι q w s).natAbs.factorization p := by
          simp only [lv, hef]; rw [ite_eq_left ⟨hdv, hψ⟩]
        rw [hlvv]
        rcases Nat.even_or_odd ((X.Cside ι q w s).natAbs.factorization p) with he | ho
        · have hm : p ∉ childPrimes (X.Cside ι q w s) B yc (X.cds s) := by
            intro hm
            obtain ⟨-, -, -, -, ho⟩ := mem_childPrimes.1 hm
            exact (Nat.not_even_iff_odd.2 ho) he
          rw [ite_eq_right (fun h => hm h.2.1)]
          obtain ⟨k, hk⟩ := he
          omega
        · have hm : p ∈ childPrimes (X.Cside ι q w s) B yc (X.cds s) :=
            mem_childPrimes.2 ⟨Finset.mem_Ioc.2 ⟨hpB, hpy⟩, hp, hpC, hpc, ho⟩
          rw [ite_eq_left ⟨hact', hm, hφ⟩]
          obtain ⟨k, hk⟩ := ho
          omega
      · have hlvv : X.lv s p t w = 0 := by
          simp only [lv]; rw [ite_eq_right (fun h => hψ h.2)]
        have hφ : ¬ (((t : ℤ) : ZMod p) =
            ((X.cds s : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p)) := by
          rw [hcast]; exact fun h => hψ (hψφ'.1 h)
        rw [hlvv, ite_eq_right (fun h => hφ h.2.2)]
    · have hlvv : X.lv s p t w = 0 := by
        simp only [lv]
        rw [ite_eq_right]
        rintro ⟨hd, -⟩
        rcases (hdvdfs s).1 hd with h | h
        · exact hspec h
        · exact hpC h
      have hkid : p ∉ childPrimes (X.Cside ι q w s) B yc (X.cds s) := fun hm =>
        hpC (mem_childPrimes.1 hm).2.2.1
      rw [hlvv, ite_eq_right (fun h => hkid h.2.1)]

/-! #### Acceptance data of the trials -/

/-- What an accepted `AlgNode` trial records. -/
structure NodeAcc (ι : Side) (j q rq : ℕ) (w : ℤ × ℤ) : Prop where
  mem : w ∈ X.C.P.latBox q rq
  cop : Int.gcd w.1 w.2 = 1
  dvd : (q : ℤ) ∣ X.fs ι w
  rng : 1 ≤ X.fs ι w / q ∧ 1 ≤ X.fs ι.other w
  y1 : 2 ^ 100 ≤ (X.tunedNode j q w).1.2
  y2 : 2 ^ 100 ≤ (X.tunedNode j q w).2.2
  wt1 : 0 < wt (X.tunedNode j q w).1.2 (X.tunedNode j q w).1.1 (X.fs ι w / q)
  wt2 : 0 < wt (X.tunedNode j q w).2.2 (X.tunedNode j q w).2.1 (X.fs ι.other w)

/-- What an accepted root trial records. -/
structure RootAcc2 (q₀ : ℕ) (w : ℤ × ℤ) : Prop where
  mem : w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)
  cop : Int.gcd w.1 w.2 = 1
  rng : 1 ≤ X.fs .one w
  y : 2 ^ 100 ≤ (X.C.tuned0 w).2
  wt : 0 < wt (X.C.tuned0 w).2 (X.C.tuned0 w).1 (X.fs .one w)

/-! #### Smoothness from the weight -/

theorem smooth_of_wt {y u : ℕ} {n : ℤ} (hy : 2 ^ 100 ≤ y) (hu : 10 ≤ u) (hn : 0 < n)
    (hw : 0 < wt y u n) : ∀ p ∈ n.natAbs.primeFactors, p ≤ y := by
  have hw' : 0 < wt y u (n.toNat : ℤ) := by rwa [Int.toNat_of_nonneg hn.le]
  have hsm := (lemma_3_5_1 y u n.toNat hy hu hw').1
  intro p hp
  have : n.natAbs = n.toNat := by omega
  rw [this] at hp
  exact hsm p hp

theorem not_dvd_snd_of_lam {q : ℕ} (hq : q.Prime) {rq : ℕ} {w : ℤ × ℤ}
    (hlam : (q : ℤ) ∣ w.1 - (rq : ℤ) * w.2) (hcop : Int.gcd w.1 w.2 = 1) :
    ¬ (q : ℤ) ∣ w.2 := by
  intro hb
  have h1 : (q : ℤ) ∣ w.1 := by
    have := dvd_add hlam (Dvd.dvd.mul_left hb (rq : ℤ))
    simpa using this
  have h2 := Int.dvd_gcd h1 hb
  rw [hcop] at h2
  have h3 : q ∣ 1 := by exact_mod_cast h2
  exact hq.one_lt.ne' (Nat.dvd_one.1 h3)

theorem Side.ne_other (ι : Side) : ι ≠ ι.other := by cases ι <;> simp [Side.other]

theorem Side.eq_other_of_ne {s ι : Side} (h : s ≠ ι) : s = ι.other := by
  cases s <;> cases ι <;> simp_all [Side.other]

/-! #### The output of `AlgNode` -/

/-! #### The root -/

/-- Entries of the root pair: only side `1` is recorded. -/
structure EntryOKSideOne (w : ℤ × ℤ) : Prop where
  cop : Int.gcd w.1 w.2 = 1
  /-- `(a₀, b₀) ∈ [1, N]²` (Lemma 5.2's input, PDF p. 43). -/
  inN : 1 ≤ w.1 ∧ w.1 ≤ X.C.P.N ∧ 1 ≤ w.2 ∧ w.2 ≤ X.C.P.N
  pos : 0 < X.fs .one w
  smooth : ∀ p ∈ (X.fs .one w).natAbs.primeFactors, p ≤ X.C.P.Q0

open Classical in
/-- The postcondition of `DescentTree(q₀)`. -/
def TreePost (r : DescRel) : Prop :=
  X.EntryOKSideOne r.a0 ∧ (∀ nd ∈ r.nodes, X.EntryOK nd.a) ∧
  ∀ (s : Side) (p : ℕ) (t : ℤ), p.Prime → X.C.P.B < p → ¬ (p : ℤ) ∣ X.cds s →
    ((if s = .one then X.lv s p t r.a0 else 0) + (r.nodes.map fun nd => X.lv s p t nd.a).sum) % 2
      = 0

open Classical in
theorem bal_root (w : ℤ × ℤ) (yc B : ℕ) (hpos : 0 < X.fs .one w)
    (hsm : ∀ p ∈ (X.fs .one w).natAbs.primeFactors, p ≤ yc)
    (p : ℕ) (t : ℤ) (hp : p.Prime) (hpB : B < p) (hpc : ¬ (p : ℤ) ∣ X.cds .one) :
    (X.lv .one p t w +
      (if p ∈ childPrimes (X.fs .one w) B yc (X.cds .one) ∧
        ((t : ℤ) : ZMod p) = ((X.cds .one : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p)
        then 1 else 0)) % 2 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcast : ((childRes p w : ℕ) : ZMod p) = (w.1 : ZMod p) * (w.2 : ZMod p)⁻¹ :=
    ZMod.natCast_zmod_val _
  have hne : (X.fs .one w).natAbs ≠ 0 := by omega
  have hψφ' : (((t : ℤ) : ZMod p) = ((X.cds .one : ℤ) : ZMod p) * (((w.1 : ℤ) : ZMod p) *
      ((w.2 : ℤ) : ZMod p)⁻¹)) ↔ (((t : ℤ) : ZMod p) =
      ((X.cds .one : ℤ) : ZMod p) * ((w.1 : ℤ) : ZMod p) * ((w.2 : ℤ) : ZMod p)⁻¹) := by
    rw [mul_assoc]
  by_cases hpC : (p : ℤ) ∣ X.fs .one w
  · have h1 : p ∣ (X.fs .one w).natAbs := Int.natCast_dvd.1 hpC
    have hmem : p ∈ (X.fs .one w).natAbs.primeFactors := Nat.mem_primeFactors.2 ⟨hp, h1, hne⟩
    have hpy : p ≤ yc := hsm p hmem
    by_cases hψ : ((t : ℤ) : ZMod p) =
        ((X.cds .one : ℤ) : ZMod p) * ((w.1 : ℤ) : ZMod p) * ((w.2 : ℤ) : ZMod p)⁻¹
    · have hφ : ((t : ℤ) : ZMod p) =
          ((X.cds .one : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p) := by
        rw [hcast]; exact hψφ'.2 hψ
      have hlvv : X.lv .one p t w = (X.fs .one w).natAbs.factorization p := by
        simp only [lv]; rw [ite_eq_left ⟨hpC, hψ⟩]
      rw [hlvv]
      rcases Nat.even_or_odd ((X.fs .one w).natAbs.factorization p) with he | ho
      · have hm : p ∉ childPrimes (X.fs .one w) B yc (X.cds .one) := by
          intro hm
          obtain ⟨-, -, -, -, ho⟩ := mem_childPrimes.1 hm
          exact (Nat.not_even_iff_odd.2 ho) he
        rw [ite_eq_right (fun h => hm h.1)]
        obtain ⟨k, hk⟩ := he
        omega
      · have hm : p ∈ childPrimes (X.fs .one w) B yc (X.cds .one) :=
          mem_childPrimes.2 ⟨Finset.mem_Ioc.2 ⟨hpB, hpy⟩, hp, hpC, hpc, ho⟩
        rw [ite_eq_left ⟨hm, hφ⟩]
        obtain ⟨k, hk⟩ := ho
        omega
    · have hlvv : X.lv .one p t w = 0 := by
        simp only [lv]; rw [ite_eq_right (fun h => hψ h.2)]
      have hφ : ¬ (((t : ℤ) : ZMod p) =
          ((X.cds .one : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p)) := by
        rw [hcast]; exact fun h => hψ (hψφ'.1 h)
      rw [hlvv, ite_eq_right (fun h => hφ h.2)]
  · have hlvv : X.lv .one p t w = 0 := by
      simp only [lv]
      rw [ite_eq_right]
      rintro ⟨hd, -⟩
      exact hpC hd
    have hkid : p ∉ childPrimes (X.fs .one w) B yc (X.cds .one) := fun hm =>
      hpC (mem_childPrimes.1 hm).2.2.1
    rw [hlvv, ite_eq_right (fun h => hkid h.1)]

end DescCtx

end IntegerFactorization

namespace IntegerFactorization
open Real Phase

section TrialInv

variable {P : Params}

/-- Every tree of an accepted relation satisfies the tree postcondition. -/
def RelTreesPost (σ : Setup P) (r : PRel) : Prop := ∀ x ∈ r.trees, σ.X.TreePost x.2

end TrialInv

end IntegerFactorization
