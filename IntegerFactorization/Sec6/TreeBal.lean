import IntegerFactorization.Sec6.Phase
import IntegerFactorization.Sec6.TreeInvBase
import IntegerFactorization.Params
import IntegerFactorization.Sec3.Weight

/-!
# Tree invariants for the length bookkeeping of Step 4 (Lemma 5.1(1))

Structure of the visited-node list of `DescentTree` (`Sec6/Descent.lean`):

* every node pair `a = (a, b)` is primitive, `f_s(a) ≥ 1` on both sides, and the prime factors of
  `f_s(a)` are `≤ Q₀` (`DescCtx.EntryOK`);
* **parity balance** (the "each spawned child cancels the odd valuation" of PDF p. 48):
  writing `lv_s(p, t, a) = v_p(f_s(a))` if `p ∣ f_s(a)` and `t ≡ c_{s,d} a b⁻¹ (mod p)` (the
  degree-1 prime `𝔭₀ = (p, θ_s − t)` of `γ_s(a)`, Lemma 5.1(1)), and `0` otherwise, the output list
  `l` of `AlgNode(ι, q, r_q)` satisfies, for every `p > B` prime with `p ∤ c_{s,d}`,
  `∑_{nd ∈ l} lv_s(p, t, nd.a) ≡ [s = ι ∧ p = q ∧ t ≡ c_{ι,d} r_q] (mod 2)`;
  the output of `DescentTree` is balanced to `0`.

The invariants hold on every atom of positive mass (`coin` has no `true` atom of mass `0`).
-/

namespace IntegerFactorization

open Real Phase

/-! ### Generic lemmas -/

theorem DOut.all_seqList_par {β γ I : Type} (l : List γ) {f : γ → Dist (DOut (List β))}
    (H : I → Prop) (g : I → β → ℕ) (c : γ → I → ℕ)
    (hf : ∀ x ∈ l, (f x).All (OkAll fun r => ∀ i, H i → ((r.map (g i)).sum) % 2 = c x i % 2)) :
    (DOut.seqList l f).All
      (OkAll fun r => ∀ i, H i → ((r.map (g i)).sum) % 2 = (l.map fun x => c x i).sum % 2) := by
  induction l with
  | nil =>
    refine Dist.all_pure ?_
    intro i _
    simp
  | cons x xs ih =>
    refine DOut.all_bindD' (hf x List.mem_cons_self) fun r hr =>
      DOut.all_bindD' (ih fun y hy => hf y (List.mem_cons_of_mem _ hy)) fun rs hrs =>
        Dist.all_pure ?_
    intro i hi
    have h1 := hr i hi
    have h2 := hrs i hi
    show ((r ++ rs).map (g i)).sum % 2 = ((x :: xs).map fun x => c x i).sum % 2
    rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    omega

theorem sum_indicator_nodup (l : List ℕ) (hl : l.Nodup) (p : ℕ) (φ : ℕ → Prop) (e : Prop)
    [Decidable e] [DecidablePred φ] :
    (l.map fun p' => if e ∧ p = p' ∧ φ p' then 1 else 0).sum =
      if e ∧ p ∈ l ∧ φ p then 1 else 0 := by
  classical
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (List.nodup_cons.1 hl).2
    have hal : a ∉ l := (List.nodup_cons.1 hl).1
    rw [List.map_cons, List.sum_cons, ih']
    by_cases he : e
    · by_cases hpa : p = a
      · subst hpa
        simp [he, hal]
      · simp [he, hpa, List.mem_cons]
    · simp [he]

theorem Dist.all_map_coin {α : Type} (p : ℝ) (w : α) {Q : α → Prop} (h : 0 < p → Q w) :
    (Dist.map (fun b => if b then TrialStep.accept w else TrialStep.skip) (coin p)).All
      (TAcc Q) := by
  intro z hz
  simp only [Dist.map, List.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  unfold coin at hx
  split_ifs at hx with hp
  · simp only [Dist.bernoulli, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simpa [TAcc] using h hp
    · simp [TAcc]
  · simp only [Dist.pure, List.mem_singleton] at hx
    subst hx
    simp [TAcc]

theorem Dist.all_map_of {α β : Type} {d : Dist α} {f : α → β} {R : α → Prop} {Q : β → Prop}
    (hd : d.All R) (h : ∀ a, R a → Q (f a)) : (Dist.map f d).All Q := by
  intro z hz
  simp only [Dist.map, List.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact h x.2 (hd x hx)

/-! ### Parameters: buckets -/

namespace Params

variable {P : Params}

theorem ycap_le_Y (hP : P.Spec) (hL : LargeN P.N) {j : ℕ} (hj : j < P.J) :
    P.ycap j ≤ P.Y (j + 1) := by
  unfold Params.ycap
  by_cases h : j + 2 ≤ P.J
  · rw [min_eq_left h]
    by_cases h2 : j + 2 < P.J
    · exact (Params.Y_succ_lt hP hL (j := j + 1) h2).le
    · have hJ : j + 2 = P.J := by omega
      have e1 : P.Y (j + 2) = P.B := by rw [hJ]; exact Params.Y_of_ge hP hL le_rfl
      have h3 := Params.two_B_lt hP hL
      have h4 : P.J - 1 = j + 1 := by omega
      rw [h4] at h3
      have hB1 : 1 ≤ P.B := le_trans Nat.one_le_two_pow (Params.B_ge hP hL)
      omega
  · rw [min_eq_right (show P.J ≤ j + 2 by omega)]
    have : P.J = j + 1 := by omega
    exact le_of_eq (congrArg P.Y this)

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
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hcast : ((childRes p w : ℕ) : ZMod p) = (w.1 : ZMod p) * (w.2 : ZMod p)⁻¹ :=
    ZMod.natCast_zmod_val _
  have hCne : ∀ s, (X.Cside ι q w s).natAbs ≠ 0 := fun s => by
    have := hCpos s; omega
  have hfsι : X.fs ι w = (q : ℤ) * X.Cside ι q w ι := by
    simp only [Cside, if_true]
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
      · rw [if_pos hpq.symm, if_pos ⟨hs, hpq⟩]
      · rw [if_neg (fun h => hpq h.symm), if_neg (fun h => hpq h.2)]
    · rw [hfs s hs, if_neg (fun h => hs h.1), zero_add]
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
      · rw [if_pos ⟨hdvd, hc⟩, if_pos hc]
      · rw [if_neg (fun h => hc h.2), if_neg hc]
    have hk0 : (if True ∧ p ∈ childPrimes (X.Cside s p w s) B yc (X.cds s) ∧
        ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p)
        then 1 else 0) = 0 := if_neg (fun h => hkid h.2.1)
    have hk1 : (if act ∧ p ∈ childPrimes (X.Cside s p w s) B yc (X.cds s) ∧
        ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p)
        then 1 else 0) = 0 := if_neg (fun h => hkid h.2.1)
    rw [hlvv, hk1, add_zero]
    by_cases hc : ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * (rq : ZMod p)
    · rw [if_pos hc, if_pos ⟨rfl, rfl, hc⟩]
    · rw [if_neg hc, if_neg (fun h => hc h.2.2)]
  · -- a prime different from the special prime
    have hrhs : (if s = ι ∧ p = q ∧ ((t : ℤ) : ZMod p) =
        ((X.cds s : ℤ) : ZMod p) * (rq : ZMod p) then 1 else 0) = 0 := by
      rw [if_neg]
      rintro ⟨h1, h2, -⟩
      exact hspec ⟨h1, h2⟩
    rw [hrhs]
    have hef : (X.fs s w).natAbs.factorization p = (X.Cside ι q w s).natAbs.factorization p := by
      rw [hfac s, if_neg hspec, zero_add]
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
          simp only [lv, hef]; rw [if_pos ⟨hdv, hψ⟩]
        rw [hlvv]
        rcases Nat.even_or_odd ((X.Cside ι q w s).natAbs.factorization p) with he | ho
        · have hm : p ∉ childPrimes (X.Cside ι q w s) B yc (X.cds s) := by
            intro hm
            obtain ⟨-, -, -, -, ho⟩ := mem_childPrimes.1 hm
            exact (Nat.not_even_iff_odd.2 ho) he
          rw [if_neg (fun h => hm h.2.1)]
          obtain ⟨k, hk⟩ := he
          omega
        · have hm : p ∈ childPrimes (X.Cside ι q w s) B yc (X.cds s) :=
            mem_childPrimes.2 ⟨Finset.mem_Ioc.2 ⟨hpB, hpy⟩, hp, hpC, hpc, ho⟩
          rw [if_pos ⟨hact', hm, hφ⟩]
          obtain ⟨k, hk⟩ := ho
          omega
      · have hlvv : X.lv s p t w = 0 := by
          simp only [lv]; rw [if_neg (fun h => hψ h.2)]
        have hφ : ¬ (((t : ℤ) : ZMod p) =
            ((X.cds s : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p)) := by
          rw [hcast]; exact fun h => hψ (hψφ'.1 h)
        rw [hlvv, if_neg (fun h => hφ h.2.2)]
    · have hlvv : X.lv s p t w = 0 := by
        simp only [lv]
        rw [if_neg]
        rintro ⟨hd, -⟩
        rcases (hdvdfs s).1 hd with h | h
        · exact hspec h
        · exact hpC h
      have hkid : p ∉ childPrimes (X.Cside ι q w s) B yc (X.cds s) := fun hm =>
        hpC (mem_childPrimes.1 hm).2.2.1
      rw [hlvv, if_neg (fun h => hkid h.2.1)]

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

theorem inv_nodeTrial2 (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    (X.nodeTrial ι j q rq H).All (TAcc (X.NodeAcc ι j q rq)) := by
  classical
  unfold nodeTrial
  try dsimp only
  refine Dist.all_guard trivial fun _ => Dist.all_bind_uniform fun w hw => ?_
  try dsimp only
  refine Dist.all_guard trivial fun h1 => ?_
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun h5 => ?_
  refine Dist.all_guard trivial fun h6 => ?_
  refine Dist.all_guard trivial fun h7 => ?_
  refine Dist.all_map_coin _ _ (fun hp => ?_)
  rcases mul_pos_iff.1 hp with ⟨ha, hb⟩ | ⟨ha, -⟩
  · obtain ⟨-, -, hc1, hc2⟩ := not_not.1 h6
    have h7' := not_or.1 h7
    exact ⟨hw, not_not.1 h1, not_not.1 h5, ⟨(not_not.1 h6).1, (not_not.1 h6).2.2.1⟩,
      not_lt.1 h7'.1, not_lt.1 h7'.2, Rat.cast_pos.1 ha, Rat.cast_pos.1 hb⟩
  · exact absurd ha (not_lt.2 (Rat.cast_nonneg.2 (wt_nonneg _ _ _)))

/-- What an accepted root trial records. -/
structure RootAcc2 (q₀ : ℕ) (w : ℤ × ℤ) : Prop where
  mem : w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)
  cop : Int.gcd w.1 w.2 = 1
  rng : 1 ≤ X.fs .one w
  y : 2 ^ 100 ≤ (X.C.tuned0 w).2
  wt : 0 < wt (X.C.tuned0 w).2 (X.C.tuned0 w).1 (X.fs .one w)

theorem inv_rootTrial2 (q₀ : ℕ) :
    (X.rootTrial q₀).All (TAcc (fun x : (ℤ × ℤ) × ℤ => X.RootAcc2 q₀ x.1)) := by
  classical
  unfold rootTrial
  try dsimp only
  refine Dist.all_guard trivial fun _ => Dist.all_bind_uniform fun w hw => ?_
  try dsimp only
  refine Dist.all_guard trivial fun h1 => ?_
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun h5 => ?_
  refine Dist.all_guard trivial fun h6 => ?_
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_map_coin _ _ (fun hp => ?_)
  have h6' := not_or.1 h6
  exact ⟨hw, not_not.1 h1, (not_not.1 h5).2.2.1, not_lt.1 h6'.2, Rat.cast_pos.1 hp⟩

/-! #### Smoothness from the weight -/

theorem smooth_of_wt {y u : ℕ} {n : ℤ} (hy : 2 ^ 100 ≤ y) (hu : 10 ≤ u) (hn : 0 < n)
    (hw : 0 < wt y u n) : ∀ p ∈ n.natAbs.primeFactors, p ≤ y := by
  have hw' : 0 < wt y u (n.toNat : ℤ) := by rwa [Int.toNat_of_nonneg hn.le]
  have hsm := (wt_support_range y u n.toNat hy hu hw').1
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

theorem kids_sum (ι s : Side) (cps₁ cps₂ : List ℕ) (h₁ : cps₁.Nodup) (h₂ : cps₂.Nodup) (p : ℕ)
    (φ : Side → ℕ → Prop) [∀ a b, Decidable (φ a b)] :
    ((((cps₁.map fun p' => (ι, p')) ++ (cps₂.map fun p' => (ι.other, p'))).map
        fun k : Side × ℕ => if s = k.1 ∧ p = k.2 ∧ φ k.1 k.2 then 1 else 0).sum) =
      if s = ι then (if True ∧ p ∈ cps₁ ∧ φ ι p then 1 else 0)
      else (if True ∧ p ∈ cps₂ ∧ φ ι.other p then 1 else 0) := by
  classical
  simp only [List.map_append, List.sum_append, List.map_map, Function.comp_def]
  rw [sum_indicator_nodup cps₁ h₁ p (φ ι) (s = ι),
    sum_indicator_nodup cps₂ h₂ p (φ ι.other) (s = ι.other)]
  by_cases hs : s = ι
  · subst hs
    have := Side.ne_other s
    simp [this]
  · have hs' := Side.eq_other_of_ne hs
    have hne := (Side.ne_other ι).symm
    simp [hs', hne]

theorem mem_kids {ι : Side} {c₁ c₂ : List ℕ} {k : Side × ℕ}
    (h : k ∈ (c₁.map fun p => (ι, p)) ++ (c₂.map fun p => (ι.other, p))) :
    (k.1 = ι ∧ k.2 ∈ c₁) ∨ (k.1 = ι.other ∧ k.2 ∈ c₂) := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact Or.inl ⟨rfl, hp⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    exact Or.inr ⟨rfl, hp⟩

theorem kids_sum' (ι s : Side) (q : ℕ) (w : ℤ × ℤ) (yc B p : ℕ) (t : ℤ) :
    ((((childPrimes (X.Cside ι q w ι) B yc (X.cds ι)).map fun p' => (ι, p')) ++
        ((childPrimes (X.Cside ι q w ι.other) B yc (X.cds ι.other)).map
          fun p' => (ι.other, p'))).map
      fun k : Side × ℕ => if s = k.1 ∧ p = k.2 ∧ ((t : ℤ) : ZMod p) =
        ((X.cds s : ℤ) : ZMod p) * ((childRes k.2 w : ℕ) : ZMod p) then 1 else 0).sum =
    if True ∧ p ∈ childPrimes (X.Cside ι q w s) B yc (X.cds s) ∧ ((t : ℤ) : ZMod p) =
      ((X.cds s : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p) then 1 else 0 := by
  classical
  by_cases hs : s = ι
  · subst hs
    rw [kids_sum s s _ _ (childPrimes_nodup _ _ _ _) (childPrimes_nodup _ _ _ _) p
      (fun _ b => ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * ((childRes b w : ℕ) : ZMod p))]
    simp
  · obtain rfl : s = ι.other := Side.eq_other_of_ne hs
    rw [kids_sum ι ι.other _ _ (childPrimes_nodup _ _ _ _) (childPrimes_nodup _ _ _ _) p
      (fun _ b => ((t : ℤ) : ZMod p) =
        ((X.cds ι.other : ℤ) : ZMod p) * ((childRes b w : ℕ) : ZMod p))]
    simp [hs]

/-! #### The output of `AlgNode` -/

open Classical in
/-- The postcondition of `AlgNode(ι, q, r_q)`: entries are fine, and the lengths balance. -/
def NodePost (ι : Side) (q rq : ℕ) (l : List NodeRec) : Prop :=
  (∀ nd ∈ l, X.EntryOK nd.a) ∧
  ∀ (s : Side) (p : ℕ) (t : ℤ), p.Prime → X.C.P.B < p → ¬ (p : ℤ) ∣ X.cds s →
    ((l.map fun nd => X.lv s p t nd.a).sum) % 2 =
      if s = ι ∧ p = q ∧ ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * (rq : ZMod p)
        then 1 else 0

theorem Dist.all_and_ok {α : Type} {d : Dist (DOut α)} {Q₁ Q₂ : α → Prop}
    (h1 : d.All (OkAll Q₁)) (h2 : d.All (OkAll Q₂)) : d.All (OkAll fun a => Q₁ a ∧ Q₂ a) := by
  intro x hx
  have a := h1 x hx
  have b := h2 x hx
  rcases hxx : x.2 with _ | _ | a'
  · trivial
  · trivial
  · rw [hxx] at a b
    exact ⟨a, b⟩

theorem Dist.all_mono_ok {α : Type} {d : Dist (DOut α)} {Q R : α → Prop}
    (h : d.All (OkAll Q)) (hQR : ∀ a, Q a → R a) : d.All (OkAll R) := by
  intro x hx
  have a := h x hx
  rcases hxx : x.2 with _ | _ | a'
  · trivial
  · trivial
  · rw [hxx] at a
    exact hQR _ a

theorem inv_algNode2 (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hT : ∀ j q : ℕ, j < X.C.P.J → X.C.P.InBucket j q → ∀ ab ∈ X.C.P.Bq q,
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d / q) (min (j + 2) X.C.P.J) 0.96 ∧
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d) (min (j + 2) X.C.P.J) 0.96)
    (fuel : ℕ) : ∀ ι q rq H σ, q.Prime → X.C.P.B < q → q ≤ X.C.P.Q0 →
      (X.algNode fuel ι q rq H σ).All (OkAll (X.NodePost ι q rq)) := by
  classical
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _; exact Dist.all_pure trivial
  | succ fuel ih =>
    intro ι q rq H σ hq hqB hqQ
    unfold algNode
    try dsimp only
    refine Dist.all_guard trivial fun _ => ?_
    refine Dist.all_guard trivial fun _ => ?_
    refine Dist.all_guard trivial fun _ => ?_
    refine DOut.all_bindD' (Q := X.NodeAcc ι (X.C.P.bucket q) q rq)
      (all_trialLoop' _ (X.inv_nodeTrial2 _ _ _ _ _)) fun w hw => ?_
    try dsimp only
    obtain ⟨j, hjJ, hjb⟩ := Params.exists_bucket hP hL hqB hqQ
    have hbk : X.C.P.bucket q = j := Params.bucket_eq hP hL hjJ hjb
    rw [hbk] at hw ⊢
    -- facts about the accepted pair
    obtain ⟨hwBq, hlam⟩ := Finset.mem_filter.1 hw.mem
    obtain ⟨hTn1, hTn2⟩ := hT j q hjJ hjb w hwBq
    have hqb : ¬ (q : ℤ) ∣ w.2 := not_dvd_snd_of_lam hq hlam hw.cop
    have hqy : X.C.P.ycap j < q := lt_of_le_of_lt (Params.ycap_le_Y hP hL hjJ) hjb.1
    have hycQ : X.C.P.ycap j ≤ X.C.P.Q0 := Params.Y_le_Q0 hP hL _
    have hact : ¬ (j + 3 ≤ X.C.P.J) → X.C.P.ycap j ≤ X.C.P.B := by
      intro h
      unfold Params.ycap
      rw [min_eq_right (show X.C.P.J ≤ j + 2 by omega)]
      exact le_of_eq (Params.Y_of_ge hP hL le_rfl)
    -- smoothness of the cofactors
    obtain ⟨hu1, -, -, hy1Y, -, hy1Q, -⟩ := hTn1
    obtain ⟨hu2, -, -, hy2Y, -, hy2Q, -⟩ := hTn2
    have hu1' : 10 ≤ (X.tunedNode j q w).1.1 := by
      have : (10 : ℝ) ≤ ((X.tunedNode j q w).1.1 : ℝ) := le_trans (le_max_left _ _) hu1
      exact_mod_cast this
    have hu2' : 10 ≤ (X.tunedNode j q w).2.1 := by
      have : (10 : ℝ) ≤ ((X.tunedNode j q w).2.1 : ℝ) := le_trans (le_max_left _ _) hu2
      exact_mod_cast this
    have hCι : X.Cside ι q w ι = X.fs ι w / q := by simp [Cside]
    have hCι' : X.Cside ι q w ι.other = X.fs ι.other w := by
      simp [Cside, (Side.ne_other ι).symm]
    have hpos1 : 0 < X.fs ι w / q := lt_of_lt_of_le one_pos hw.rng.1
    have hpos2 : 0 < X.fs ι.other w := lt_of_lt_of_le one_pos hw.rng.2
    have hsm1 : ∀ p ∈ (X.fs ι w / q).natAbs.primeFactors, p ≤ X.C.P.ycap j :=
      fun p hp => (smooth_of_wt hw.y1 hu1' hpos1 hw.wt1 p hp).trans hy1Y
    have hsm2 : ∀ p ∈ (X.fs ι.other w).natAbs.primeFactors, p ≤ X.C.P.ycap j :=
      fun p hp => (smooth_of_wt hw.y2 hu2' hpos2 hw.wt2 p hp).trans hy2Y
    have hsmC : ∀ s, ∀ p ∈ (X.Cside ι q w s).natAbs.primeFactors, p ≤ X.C.P.ycap j := by
      intro s
      by_cases hs : s = ι
      · rw [hs, hCι]; exact hsm1
      · rw [Side.eq_other_of_ne hs, hCι']; exact hsm2
    have hCpos : ∀ s, 0 < X.Cside ι q w s := by
      intro s
      by_cases hs : s = ι
      · rw [hs, hCι]; exact hpos1
      · rw [Side.eq_other_of_ne hs, hCι']; exact hpos2
    have hfsι : X.fs ι w = (q : ℤ) * X.Cside ι q w ι := by
      rw [hCι]; exact (Int.mul_ediv_cancel' hw.dvd).symm
    -- entries
    have hEntry : X.EntryOK w := by
      refine ⟨hw.cop, inN_of_Bq hP hL hqB hqQ hwBq hw.cop, fun s => ?_, fun s => ?_⟩
      · by_cases hs : s = ι
        · rw [hs, hfsι]; exact mul_pos (by exact_mod_cast hq.pos) (hCpos ι)
        · rw [Side.eq_other_of_ne hs]; exact hpos2
      · intro p hp
        by_cases hs : s = ι
        · rw [hs, hfsι] at hp
          have hp' := Nat.mem_primeFactors.1 hp
          rw [Int.natAbs_mul, Int.natAbs_natCast] at hp'
          rcases (Nat.Prime.dvd_mul hp'.1).1 hp'.2.1 with h | h
          · exact ((Nat.prime_dvd_prime_iff_eq hp'.1 hq).1 h) ▸ hqQ
          · exact (hsmC ι p (Nat.mem_primeFactors.2 ⟨hp'.1, h, by
              have := hCpos ι; omega⟩)).trans hycQ
        · rw [Side.eq_other_of_ne hs] at hp
          exact (hsm2 p hp).trans hycQ
    -- the children
    have hIH : ∀ k : Side × ℕ,
        k.2 ∈ childPrimes (X.Cside ι q w k.1) X.C.P.B (X.C.P.ycap j) (X.cds k.1) →
        (X.childGate k.2 w (X.algNode fuel k.1 k.2 (childRes k.2 w)
          (H ++ [(w, X.fs .one w, X.fs .two w)]) (if k.1 = ι then -σ else σ))).All
          (OkAll (X.NodePost k.1 k.2 (childRes k.2 w))) := by
      intro k hk
      have hk' := mem_childPrimes.1 hk
      exact X.inv_childGate _ _ (ih k.1 k.2 (childRes k.2 w) _ _ hk'.2.1
        (Finset.mem_Ioc.1 hk'.1).1 (le_trans (Finset.mem_Ioc.1 hk'.1).2 hycQ))
    refine Dist.all_ite (fun hj3 => ?_) fun hj3 => Dist.all_pure ?_
    · -- the node spawns children
      have hIH' : ∀ k ∈ ((childPrimes (X.Cside ι q w ι) X.C.P.B (X.C.P.ycap j) (X.cds ι)).map
            (fun p => (ι, p)) ++
          (childPrimes (X.Cside ι q w ι.other) X.C.P.B (X.C.P.ycap j) (X.cds ι.other)).map
            (fun p => (ι.other, p))),
          (X.childGate k.2 w (X.algNode fuel k.1 k.2 (childRes k.2 w)
            (H ++ [(w, X.fs .one w, X.fs .two w)]) (if k.1 = ι then -σ else σ))).All
            (OkAll (X.NodePost k.1 k.2 (childRes k.2 w))) := by
        intro k hk
        rcases mem_kids hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hIH k (by rw [h1]; exact h2)
        · exact hIH k (by rw [h1]; exact h2)
      refine DOut.all_bindD' (Dist.all_and_ok
        (DOut.all_seqList' (R := fun y : NodeRec => X.EntryOK y.a) _ fun k hk =>
          Dist.all_mono_ok (hIH' k hk) fun r hr => hr.1)
        (DOut.all_seqList_par (I := Side × ℕ × ℤ) _
          (fun i => i.2.1.Prime ∧ X.C.P.B < i.2.1 ∧ ¬ ((i.2.1 : ℕ) : ℤ) ∣ X.cds i.1)
          (fun i nd => X.lv i.1 i.2.1 i.2.2 nd.a)
          (fun k i => if i.1 = k.1 ∧ i.2.1 = k.2 ∧ ((i.2.2 : ℤ) : ZMod i.2.1) =
            ((X.cds i.1 : ℤ) : ZMod i.2.1) * ((childRes k.2 w : ℕ) : ZMod i.2.1) then 1 else 0)
          fun k hk => Dist.all_mono_ok (hIH' k hk) fun r hr i hi => by
            rw [hr.2 i.1 i.2.1 i.2.2 hi.1 hi.2.1 hi.2.2]
            split_ifs <;> rfl)) fun rs hrs => Dist.all_pure ?_
      show X.NodePost ι q rq (⟨ι, w, σ⟩ :: rs)
      refine ⟨?_, ?_⟩
      · intro nd hnd
        rcases List.mem_cons.1 hnd with rfl | h
        · exact hEntry
        · exact hrs.1 nd h
      · intro s p t hp hpB hpc
        have h1 := hrs.2 (s, p, t) ⟨hp, hpB, hpc⟩
        have h2 := X.kids_sum' ι s q w (X.C.P.ycap j) X.C.P.B p t
        have h3 := X.bal_core ι q rq w (X.C.P.ycap j) X.C.P.B hq hqy hw.dvd hqb hlam hCpos hsmC
          True (fun h => absurd trivial h) s p t hp hpB hpc
        simp only [true_and] at h2 h3
        simp only [List.map_cons, List.sum_cons]
        dsimp only at h1 ⊢
        rw [h2] at h1
        omega
    · -- leaf
      show X.NodePost ι q rq [⟨ι, w, σ⟩]
      refine ⟨?_, ?_⟩
      · intro nd hnd
        rcases List.mem_singleton.1 hnd with rfl
        exact hEntry
      · intro s p t hp hpB hpc
        have h3 := X.bal_core ι q rq w (X.C.P.ycap j) X.C.P.B hq hqy hw.dvd hqb hlam hCpos hsmC
          False (fun _ => hact hj3) s p t hp hpB hpc
        simp only [false_and, if_false, add_zero] at h3
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        exact h3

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
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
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
        simp only [lv]; rw [if_pos ⟨hpC, hψ⟩]
      rw [hlvv]
      rcases Nat.even_or_odd ((X.fs .one w).natAbs.factorization p) with he | ho
      · have hm : p ∉ childPrimes (X.fs .one w) B yc (X.cds .one) := by
          intro hm
          obtain ⟨-, -, -, -, ho⟩ := mem_childPrimes.1 hm
          exact (Nat.not_even_iff_odd.2 ho) he
        rw [if_neg (fun h => hm h.1)]
        obtain ⟨k, hk⟩ := he
        omega
      · have hm : p ∈ childPrimes (X.fs .one w) B yc (X.cds .one) :=
          mem_childPrimes.2 ⟨Finset.mem_Ioc.2 ⟨hpB, hpy⟩, hp, hpC, hpc, ho⟩
        rw [if_pos ⟨hm, hφ⟩]
        obtain ⟨k, hk⟩ := ho
        omega
    · have hlvv : X.lv .one p t w = 0 := by
        simp only [lv]; rw [if_neg (fun h => hψ h.2)]
      have hφ : ¬ (((t : ℤ) : ZMod p) =
          ((X.cds .one : ℤ) : ZMod p) * ((childRes p w : ℕ) : ZMod p)) := by
        rw [hcast]; exact fun h => hψ (hψφ'.1 h)
      rw [hlvv, if_neg (fun h => hφ h.2)]
  · have hlvv : X.lv .one p t w = 0 := by
      simp only [lv]
      rw [if_neg]
      rintro ⟨hd, -⟩
      exact hpC hd
    have hkid : p ∉ childPrimes (X.fs .one w) B yc (X.cds .one) := fun hm =>
      hpC (mem_childPrimes.1 hm).2.2.1
    rw [hlvv, if_neg (fun h => hkid h.1)]

theorem inv_descentTree2 (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hT : ∀ j q : ℕ, j < X.C.P.J → X.C.P.InBucket j q → ∀ ab ∈ X.C.P.Bq q,
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d / q) (min (j + 2) X.C.P.J) 0.96 ∧
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d) (min (j + 2) X.C.P.J) 0.96)
    (hTr : ∀ q : ℕ, X.C.P.Q0 < 2 * q → q ≤ X.C.P.Q0 → ∀ ab ∈ X.C.P.Bq q,
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d) 2 0.46)
    (q₀ : ℕ) (hq₀ : q₀ ∈ X.C.P.rootPrimes X.C.g₀ X.C.g₁) :
    (X.descentTree q₀).All (OkAll X.TreePost) := by
  classical
  unfold descentTree
  try dsimp only
  refine Dist.all_guard trivial fun _ => ?_
  refine DOut.all_bindD' (Q := fun x : (ℤ × ℤ) × ℤ => X.RootAcc2 q₀ x.1)
    (all_trialLoop' _ (X.inv_rootTrial2 q₀)) fun x hx => ?_
  try dsimp only
  obtain ⟨hwBq, -⟩ := Finset.mem_filter.1 hx.mem
  have hq₀' : X.C.P.Q0 < 2 * q₀ ∧ q₀ ≤ X.C.P.Q0 := by
    unfold Params.rootPrimes at hq₀
    obtain ⟨hmem, -⟩ := Finset.mem_filter.1 hq₀
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hmem
    exact ⟨by omega, h2⟩
  obtain ⟨hu, -, -, hyY, -, hyQ, -⟩ := hTr q₀ hq₀'.1 hq₀'.2 x.1 hwBq
  have hu' : 10 ≤ (X.C.tuned0 x.1).1 := by
    have : (10 : ℝ) ≤ ((X.C.tuned0 x.1).1 : ℝ) := le_trans (le_max_left _ _) hu
    exact_mod_cast this
  have hpos : 0 < X.fs .one x.1 := lt_of_lt_of_le one_pos hx.rng
  have hsm : ∀ p ∈ (X.fs .one x.1).natAbs.primeFactors, p ≤ X.C.P.Y 2 :=
    fun p hp => (smooth_of_wt hx.y hu' hpos hx.wt p hp).trans hyY
  have hY2Q : X.C.P.Y 2 ≤ X.C.P.Q0 := Params.Y_le_Q0 hP hL 2
  have hEntry : X.EntryOKSideOne x.1 :=
    ⟨hx.cop, inN_of_Bq hP hL (Params.top_range hP hL (by omega) hq₀'.2).1 hq₀'.2 hwBq hx.cop,
      hpos, fun p hp => (smooth_of_wt hx.y hu' hpos hx.wt p hp).trans hyQ⟩
  have hIH : ∀ p ∈ childPrimes (X.fs .one x.1) X.C.P.B (X.C.P.Y 2) (X.cds .one),
      (X.childGate p x.1 (X.algNode X.C.P.J .one p (childRes p x.1)
        [(x.1, X.fs .one x.1, X.fs .two x.1)] 1)).All
        (OkAll (X.NodePost .one p (childRes p x.1))) := by
    intro p hp
    have hp' := mem_childPrimes.1 hp
    exact X.inv_childGate _ _ (X.inv_algNode2 hP hL hT _ _ _ _ _ _ hp'.2.1
      (Finset.mem_Ioc.1 hp'.1).1 (le_trans (Finset.mem_Ioc.1 hp'.1).2 hY2Q))
  refine DOut.all_bindD' (Dist.all_and_ok
    (DOut.all_seqList' (R := fun y : NodeRec => X.EntryOK y.a) _ fun k hk =>
      Dist.all_mono_ok (hIH k hk) fun r hr => hr.1)
    (DOut.all_seqList_par (I := Side × ℕ × ℤ) _
      (fun i => i.2.1.Prime ∧ X.C.P.B < i.2.1 ∧ ¬ ((i.2.1 : ℕ) : ℤ) ∣ X.cds i.1)
      (fun i nd => X.lv i.1 i.2.1 i.2.2 nd.a)
      (fun k i => if i.1 = .one ∧ i.2.1 = k ∧ ((i.2.2 : ℤ) : ZMod i.2.1) =
        ((X.cds i.1 : ℤ) : ZMod i.2.1) * ((childRes k x.1 : ℕ) : ZMod i.2.1) then 1 else 0)
      fun k hk => Dist.all_mono_ok (hIH k hk) fun r hr i hi => by
        rw [hr.2 i.1 i.2.1 i.2.2 hi.1 hi.2.1 hi.2.2]
        try dsimp only
        split_ifs <;> rfl)) fun rs hrs => Dist.all_pure ?_
  show X.TreePost ⟨x.1, x.2, rs⟩
  refine ⟨hEntry, hrs.1, ?_⟩
  intro s p t hp hpB hpc
  have h1 := hrs.2 (s, p, t) ⟨hp, hpB, hpc⟩
  dsimp only at h1 ⊢
  rw [sum_indicator_nodup (childPrimes (X.fs .one x.1) X.C.P.B (X.C.P.Y 2) (X.cds .one))
    (childPrimes_nodup _ _ _ _) p
    (fun b => ((t : ℤ) : ZMod p) = ((X.cds s : ℤ) : ZMod p) * ((childRes b x.1 : ℕ) : ZMod p))
    (s = .one)] at h1
  by_cases hs : s = .one
  · subst hs
    have h3 := X.bal_root x.1 (X.C.P.Y 2) X.C.P.B hpos hsm p t hp hpB hpc
    simp only [eq_self_iff_true, true_and, if_true] at h1
    rw [if_pos rfl]
    omega
  · simp only [hs, false_and, if_false] at h1
    rw [if_neg hs]
    omega

end DescCtx

end IntegerFactorization

namespace IntegerFactorization
open Real Phase

section TrialInv

variable {P : Params}

/-- Every tree of an accepted relation satisfies the tree postcondition. -/
def RelTreesPost (σ : Setup P) (r : PRel) : Prop := ∀ x ∈ r.trees, σ.X.TreePost x.2

/-- `Q` holds on every accepted trial outcome. -/
def OutAcc {α : Type} (Q : α → Prop) : TrialOut α → Prop
  | .accept a => Q a
  | _ => True

theorem inv_trialLaw2 [NeZero P.N] (σ : Setup P) (hP : P.Spec) (hL : LargeN P.N)
    (hT : ∀ j q : ℕ, j < P.J → P.InBucket j q → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d / q) (min (j + 2) P.J) 0.96 ∧
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) (min (j + 2) P.J) 0.96)
    (hTr : ∀ q : ℕ, P.Q0 < 2 * q → q ≤ P.Q0 → ∀ ab ∈ P.Bq q,
      P.TunedGood ((P.M : ℚ) * (ab.1 : ℚ) ^ P.d) 2 0.46)
    (w : ZMod P.N) : (trialLaw σ w).All (OutAcc (RelTreesPost σ)) := by
  classical
  obtain ⟨C, hP', c₁, c₂, ch₁, ch₂⟩ := σ
  subst hP'
  unfold trialLaw
  try dsimp only
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun _ => ?_
  refine Dist.all_guard trivial fun h3 => ?_
  refine Dist.all_guard trivial fun h4 => ?_
  obtain ⟨-, -, -, -, hAsub, hBsub, -, -⟩ := not_not.1 h4
  refine Dist.all_map_of (R := OkAll fun l : List (ℕ × DescRel) =>
      ∀ x ∈ l, (DescCtx.mk C c₁ c₂).TreePost x.2)
    (DOut.all_seqList' (R := fun x : ℕ × DescRel => (DescCtx.mk C c₁ c₂).TreePost x.2) _
      fun q hq => ?_) ?_
  · have hqm : q ∈ (lgOut C.P.N (w.val : ℤ)).1.toNat.primeFactors ∪
        (lgOut C.P.N (w.val : ℤ)).2.toNat.primeFactors := by
      rcases List.mem_append.1 hq with h | h
      · exact Finset.mem_union_left _ ((Finset.mem_sort _).1 h)
      · exact Finset.mem_union_right _ ((Finset.mem_sort _).1 h)
    have hqr : q ∈ C.P.rootPrimes C.g₀ C.g₁ := by
      rcases Finset.mem_union.1 hqm with h | h
      · exact hAsub h
      · exact hBsub h
    exact DOut.all_bindD' (Q := (DescCtx.mk C c₁ c₂).TreePost)
      ((DescCtx.mk C c₁ c₂).inv_descentTree2 hP hL hT hTr q hqr) fun t ht =>
        Dist.all_pure (fun y hy => by
          rcases List.mem_singleton.1 hy with rfl
          exact ht)
  · intro r hr
    cases r with
    | fail => trivial
    | split d => dsimp only; split_ifs <;> trivial
    | ok l =>
      show RelTreesPost ⟨C, rfl, c₁, c₂, ch₁, ch₂⟩ ⟨_, _, l⟩
      exact hr

end TrialInv

end IntegerFactorization
