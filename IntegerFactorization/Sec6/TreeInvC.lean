module

public import IntegerFactorization.Sec6.TreeAccC

@[expose] public section

/-!
# Output invariants of the capped `DescentTree`, almost surely (Definition 4.5; PDF p. 48)

The proof of Theorem 1.1, Step 3 (PDF p. 48) reads the accepted relations: "For every accepted
relation `m`, every `ι ∈ {1, 2}`, and every prime `p > B` with `p ∤ c_{ι,d}`, each degree-1
maximal ideal `𝔭 = (p, θ_ι − (c_{ι,d} r_p mod p))` receiving an odd valuation `σ_par v_p(C)`
spawned a child `AlgNode(ι, p, r_p)` whose accepted pair `a ∈ Λ_{p,r_p} ∩ B_p` satisfied
`f_ι(a) = p C_ι` with `P⁺(C_ι) ≤ y(j) < p`. By Lemma 5.1(1), this child contributes
`−σ_par l_{𝔭,A_ι}(γ_ι(a)) = −σ_par` at `𝔭` and `0` at every other `𝔭′ ∋ p`, leaving even total
valuation". The predicates are `DescCtx.TreeInv` (Sec6/Step3.lean) and `DescCtx.TreePost`
(Sec6/TreeBal.lean). Here the invariants for the capped tree
`descentTreeC` (Definition 4.5 with the caps of p. 45), almost surely (`Comp.AEOut`; the accepted
coins give `w̃ > 0` only almost surely, Sec6/AEOutC.lean):

* `aeOut_iterate_seqPass`: the parity bookkeeping of a loop over children;
* `aeOut_algNodeC`: the output of `AlgNode(ι, q, r_q)` satisfies `NodeOutPost` (entries fine,
  lengths balance to `[s = ι ∧ p = q ∧ t ≡ c_{ι,d} r_q]`) and every node has `gcd(a g₁ − b g₀, N)
  = 1` and sign `±1`;
* `aeOut_descentTreeC`: the output of `DescentTree(q₀)` satisfies `TreeInv q₀` and `TreePost`.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp
open Phase

namespace Comp

/-- **Parity bookkeeping over a loop of children** (for `seqC`): if each
body's `ok` output `r` has `R` on its entries and `∑_{y ∈ r} g i y ≡ c x i (mod 2)`, then from an
accumulated list with the same properties (total `K i`), the loop's `ok` output has them with total
`K i + ∑_x c x i`, almost surely. -/
theorem aeOut_iterate_seqPass {β γ I : Type} [Sized β] {body : γ → Comp (DOut (List β))}
    (hb : ∀ x, (body x).Ok) (R : β → Prop) (H : I → Prop) (g : I → β → ℕ) (c : γ → I → ℕ) :
    ∀ (l : List γ) (acc : List β) (K : I → ℕ),
    (∀ x ∈ l, (body x).AEOut fun o => ∀ r, o = .ok r →
      (∀ y ∈ r, R y) ∧ ∀ i, H i → (r.map (g i)).sum % 2 = c x i % 2) →
    (∀ y ∈ acc, R y) → (∀ i, H i → (acc.map (g i)).sum % 2 = K i % 2) →
    (iterate (seqPass body) l (.ok acc)).AEOut fun o => ∀ r, o = .ok r →
      (∀ y ∈ r, R y) ∧ ∀ i, H i → (r.map (g i)).sum % 2 = (K i + (l.map fun x => c x i).sum) % 2
  | [], acc, K, _, hR, hK => aeOut_pure fun r hr => by
      cases hr
      exact ⟨hR, fun i hi => by simpa using hK i hi⟩
  | x :: xs, acc, K, hl, hR, hK => by
    have e : (iterate (seqPass body) (x :: xs) (.ok acc)).outProb (fun v => ¬ (∀ r, v = .ok r →
        (∀ y ∈ r, R y) ∧ ∀ i, H i → (r.map (g i)).sum % 2 =
          (K i + ((x :: xs).map fun x => c x i).sum) % 2)) =
        (seqPass body x (.ok acc) >>=ᶜ iterate (seqPass body) xs).outProb (fun v => ¬ (∀ r,
          v = .ok r → (∀ y ∈ r, R y) ∧ ∀ i, H i → (r.map (g i)).sum % 2 =
            (K i + ((x :: xs).map fun x => c x i).sum) % 2)) := by
      unfold outProb
      simp only [out_iterate_eq_bind]
    unfold AEOut
    rw [e]
    refine aeOut_bind (R := fun st => ∀ r, st = .ok r → (∀ y ∈ r, R y) ∧
      ∀ i, H i → (r.map (g i)).sum % 2 = (K i + c x i) % 2) (ok_seqPass hb x _).1 ?_ ?_
    · show (bindDC (body x) fun r => Comp.pure (DOut.ok (acc ++ r))).AEOut _
      refine aeOut_bindDC (hb x).1 (by intro r hr; cases hr) (by intro g r hr; cases hr)
        (hl x List.mem_cons_self) fun r hr => aeOut_pure fun r' hr' => ?_
      cases hr'
      refine ⟨fun y hy => ?_, fun i hi => ?_⟩
      · rcases List.mem_append.1 hy with h | h
        · exact hR y h
        · exact hr.1 y h
      · rw [List.map_append, List.sum_append, Nat.add_mod, hK i hi, hr.2 i hi, ← Nat.add_mod]
    · intro st hst
      rcases st with _ | g' | r
      · exact aeOut_of_allOut fun ω v hv => by
          rw [out_iterate_seqPass_done body (by simp) xs ω] at hv
          cases hv; intro r hr; cases hr
      · exact aeOut_of_allOut fun ω v hv => by
          rw [out_iterate_seqPass_done body (by simp) xs ω] at hv
          cases hv; intro r hr; cases hr
      · obtain ⟨hR', hK'⟩ := hst r rfl
        refine (aeOut_iterate_seqPass hb R H g c xs r (fun i => K i + c x i)
          (fun x' hx' => hl x' (List.mem_cons_of_mem _ hx')) hR' hK').mono fun v hv r' hr' => ?_
        obtain ⟨h1, h2⟩ := hv r' hr'
        refine ⟨h1, fun i hi => ?_⟩
        rw [h2 i hi, List.map_cons, List.sum_cons, add_assoc]

end Comp

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) {fac : ℕ → Comp (List (ℕ × ℕ))}

/-- The index set of the parity claims: a side `s`, a prime `p > B` with `p ∤ c_{s,d}`, a residue
`t` (the degree-1 prime `(p, θ_s − t)`, Lemma 5.1(1)). -/
def ParIdx (i : Side × ℕ × ℤ) : Prop :=
  i.2.1.Prime ∧ X.C.P.B < i.2.1 ∧ ¬ ((i.2.1 : ℕ) : ℤ) ∣ X.cds i.1

open Classical in
/-- The claim of the child at prime `p` on side `s'` (pair `w`): `[s = s' ∧ p′ = p ∧
t ≡ c_{s,d}·(a b⁻¹ mod p)]`. -/
noncomputable def kidClaim (s' : Side) (w : ℤ × ℤ) (p : ℕ) (i : Side × ℕ × ℤ) : ℕ :=
  if i.1 = s' ∧ i.2.1 = p ∧ ((i.2.2 : ℤ) : ZMod i.2.1) =
    ((X.cds i.1 : ℤ) : ZMod i.2.1) * ((childRes p w : ℕ) : ZMod i.2.1) then 1 else 0

open Classical in
/-- The child filter of `kidsC` as a proposition. -/
def KidOk (y : ℕ) (cd : ℤ) (pe : ℕ × ℕ) : Prop :=
  ((X.C.P.B : ℤ) < (pe.1 : ℤ) ∧ (pe.1 : ℤ) ≤ (y : ℤ)) ∧ ¬ (pe.1 : ℤ) ∣ cd ∧ pe.2 % 2 = 1

open Classical in
/-- Summing the children's claims over the factorization of `C_s = m ≥ 1`: the claim of the prime
`p` if it is a child prime (`childPrimes m B y c_{s,d}`). -/
theorem sum_kidClaims (y : ℕ) (s' : Side) (w : ℤ × ℤ) {m : ℤ} (hm : 1 ≤ m) (i : Side × ℕ × ℤ) :
    ((facList m.toNat).map fun pe => if X.KidOk y (X.cds s') pe then X.kidClaim s' w pe.1 i
      else 0).sum =
    if i.1 = s' ∧ i.2.1 ∈ childPrimes m X.C.P.B y (X.cds s') ∧ ((i.2.2 : ℤ) : ZMod i.2.1) =
      ((X.cds i.1 : ℤ) : ZMod i.2.1) * ((childRes i.2.1 w : ℕ) : ZMod i.2.1) then 1 else 0 := by
  rw [sum_facList]
  have hmn : m.natAbs = m.toNat := by omega
  have key : ∀ p ∈ m.toNat.primeFactors,
      (if X.KidOk y (X.cds s') (p, m.toNat.factorization p) then X.kidClaim s' w p i else 0) =
      if p = i.2.1 then (if i.1 = s' ∧ i.2.1 ∈ childPrimes m X.C.P.B y (X.cds s') ∧
        ((i.2.2 : ℤ) : ZMod i.2.1) =
          ((X.cds i.1 : ℤ) : ZMod i.2.1) * ((childRes i.2.1 w : ℕ) : ZMod i.2.1) then 1 else 0)
      else 0 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpm : (p : ℤ) ∣ m := by
      have := Nat.dvd_of_mem_primeFactors hp
      rw [← Int.toNat_of_nonneg (by omega : 0 ≤ m)]
      exact Int.natCast_dvd_natCast.2 this
    have hmem : X.KidOk y (X.cds s') (p, m.toNat.factorization p) ↔
        p ∈ childPrimes m X.C.P.B y (X.cds s') := by
      rw [mem_childPrimes, hmn]
      unfold KidOk
      simp only [Finset.mem_Ioc, Nat.odd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, hpp, hpm, h3, h4⟩
      · rintro ⟨⟨h1, h2⟩, -, -, h3, h4⟩
        exact ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, h3, h4⟩
    by_cases hpi : p = i.2.1
    · subst hpi
      simp only [↓reduceIte]
      unfold kidClaim
      by_cases hk : X.KidOk y (X.cds s') (i.2.1, m.toNat.factorization i.2.1)
      · simp only [hk, ↓reduceIte]
        have := hmem.1 hk
        simp [this]
      · simp only [hk, ↓reduceIte]
        have := mt hmem.2 hk
        simp [this]
    · simp only [hpi, ↓reduceIte]
      unfold kidClaim
      split_ifs with h1 h2 <;> first | rfl | (exact absurd h2.2.1.symm hpi)
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  by_cases h1 : i.2.1 ∈ m.toNat.primeFactors
  · simp only [h1, ↓reduceIte]
  simp only [h1, ↓reduceIte]
  split_ifs with h3
  · exfalso
    apply h1
    obtain ⟨-, hpp, hd, -⟩ := mem_childPrimes.1 h3.2.1
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, by omega⟩
    rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg (by omega)]
    exact hd
  · rfl

open Classical in
/-- **The children of an accepted pair** (Definition 4.5(2), PDF p. 39), almost surely: if every
child call at a child prime `p` returns nodes with `R` whose lengths balance to the child's claim,
the loop over the factorization of `C_s = m` returns nodes with `R` whose lengths balance to the
claim of the child primes of `m` (`childPrimes`). -/
theorem aeOut_kidsC {y : ℕ} (s' : Side) {w : ℤ × ℤ} {m : ℤ} (hm : 1 ≤ m)
    {call : ℕ → ℕ → Comp (DOut (List NodeOut))} (hcall : ∀ p r, (call p r).Ok)
    (R : NodeOut → Prop)
    (hrec : ∀ p ∈ childPrimes m X.C.P.B y (X.cds s'), (call p (childRes p w)).AEOut fun o =>
      ∀ r, o = .ok r → (∀ nd ∈ r, R nd) ∧ ∀ i, X.ParIdx i →
        (r.map fun nd => X.lv i.1 i.2.1 i.2.2 nd.a).sum % 2 = X.kidClaim s' w p i % 2) :
    (X.kidsC prim y (X.cds s') w (facList m.toNat) call).AEOut fun o => ∀ r, o = .ok r →
      (∀ nd ∈ r, R nd) ∧ ∀ i, X.ParIdx i → (r.map fun nd => X.lv i.1 i.2.1 i.2.2 nd.a).sum % 2 =
        (if i.1 = s' ∧ i.2.1 ∈ childPrimes m X.C.P.B y (X.cds s') ∧ ((i.2.2 : ℤ) : ZMod i.2.1) =
          ((X.cds i.1 : ℤ) : ZMod i.2.1) * ((childRes i.2.1 w : ℕ) : ZMod i.2.1) then 1 else 0)
          % 2 := by
  have hbody : ∀ pe : ℕ × ℕ, (X.childOkC prim y (X.cds s') pe >>=ᶜ fun t => if t then
      X.childGateC prim pe.1 w (prim.resC w.1 w.2 pe.1 >>=ᶜ fun r => call pe.1 r)
    else Comp.pure (DOut.ok [])).Ok := fun pe =>
    Comp.ok_bind (X.ok_childOkC prim _ _ _) fun t => by
      split
      · exact X.ok_childGateC prim _ _ (Comp.ok_bind (prim.ok_resC _ _ _) fun _ => hcall _ _)
      · exact Comp.ok_pure _
  unfold kidsC Comp.seqC
  refine (Comp.aeOut_iterate_seqPass hbody R X.ParIdx (fun i nd => X.lv i.1 i.2.1 i.2.2 nd.a)
    (fun pe i => if X.KidOk y (X.cds s') pe then X.kidClaim s' w pe.1 i else 0) _ [] (fun _ => 0)
    (fun pe hpe => ?_) (by simp) (by simp)).mono fun v hv r hr => ?_
  · obtain ⟨hpf, hpe2⟩ := mem_facList.1 hpe
    have hpp : pe.1.Prime := Nat.prime_of_mem_primeFactors hpf
    have hpm : (pe.1 : ℤ) ∣ m := by
      have := Nat.dvd_of_mem_primeFactors hpf
      rw [← Int.toNat_of_nonneg (by omega : 0 ≤ m)]
      exact Int.natCast_dvd_natCast.2 this
    refine Comp.aeOut_detOk (X.ok_childOkC prim _ _ _) (X.out_childOkC prim _ _ _) ?_
    by_cases hok : X.KidOk y (X.cds s') pe
    · have hd : decide (((X.C.P.B : ℤ) < (pe.1 : ℤ) ∧ (pe.1 : ℤ) ≤ (y : ℤ)) ∧
          ¬ (pe.1 : ℤ) ∣ X.cds s' ∧ pe.2 % 2 = 1) = true := decide_eq_true hok
      simp only [hd, ↓reduceIte]
      obtain ⟨⟨hB, hy⟩, hcd, hodd⟩ := hok
      have hmem : pe.1 ∈ childPrimes m X.C.P.B y (X.cds s') := by
        rw [mem_childPrimes]
        refine ⟨Finset.mem_Ioc.2 ⟨by exact_mod_cast hB, by exact_mod_cast hy⟩, hpp, hpm, hcd, ?_⟩
        have hmn : m.natAbs = m.toNat := by omega
        rw [hmn, ← hpe2]; exact Nat.odd_iff.2 hodd
      unfold childGateC
      refine Comp.aeOut_detOk (prim.ok_gcdC _ _) (prim.out_gcdC _ _) ?_
      unfold Comp.gateC
      refine Comp.aeOut_ite (fun _ => Comp.aeOut_pure (by intro r hr; cases hr)) fun _ => ?_
      refine Comp.aeOut_ite (fun _ => Comp.aeOut_pure (by intro r hr; cases hr)) fun _ => ?_
      refine Comp.aeOut_detOk (prim.ok_dvdC _ _) (prim.out_dvdC _ _) ?_
      refine Comp.aeOut_ite (fun _ => Comp.aeOut_pure (by intro r hr; cases hr)) fun hb => ?_
      have hb' : ¬ (pe.1 : ℤ) ∣ w.2 := fun h => hb (decide_eq_true h)
      refine Comp.aeOut_detOk (prim.ok_resC _ _ _) (prim.out_resC hpp _ _ hb') ?_
      refine (hrec pe.1 hmem).mono fun o ho r hr => ?_
      obtain ⟨h1, h2⟩ := ho r hr
      refine ⟨h1, fun i hi => ?_⟩
      rw [h2 i hi]
      simp only [show X.KidOk y (X.cds s') pe from ⟨⟨hB, hy⟩, hcd, hodd⟩, ↓reduceIte]
    · have hd : decide (((X.C.P.B : ℤ) < (pe.1 : ℤ) ∧ (pe.1 : ℤ) ≤ (y : ℤ)) ∧
          ¬ (pe.1 : ℤ) ∣ X.cds s' ∧ pe.2 % 2 = 1) = false := decide_eq_false hok
      simp only [hd, Bool.false_eq_true, ↓reduceIte]
      refine Comp.aeOut_pure fun r hr => ?_
      cases hr
      refine ⟨by simp, fun i _ => ?_⟩
      simp [hok]
  · obtain ⟨h1, h2⟩ := hv r hr
    refine ⟨h1, fun i hi => ?_⟩
    rw [h2 i hi, zero_add, X.sum_kidClaims y s' w hm i]

/-- What every visited node of the capped tree satisfies: the entry conditions of Lemma 5.2's
input (`EntryOK`), `gcd(a g₁ − b g₀, N) = 1` and the sign `σ_par = ±1`. -/
def NodeOK (nd : NodeOut) : Prop := X.EntryOK nd.a ∧ X.NodeG nd.a ∧ (nd.σ = 1 ∨ nd.σ = -1)

open Classical in
/-- The postcondition of the capped `AlgNode(ι, q, r_q)` : the nodes satisfy
`NodeOK`, and the lengths balance to `[s = ι ∧ p = q ∧ t ≡ c_{ι,d} r_q] (mod 2)`. -/
def NodeOutPost (ι : Side) (q rq : ℕ) (l : List NodeOut) : Prop :=
  (∀ nd ∈ l, X.NodeOK nd) ∧ ∀ i, X.ParIdx i →
    (l.map fun nd => X.lv i.1 i.2.1 i.2.2 nd.a).sum % 2 =
      if i.1 = ι ∧ i.2.1 = q ∧ ((i.2.2 : ℤ) : ZMod i.2.1) =
        ((X.cds i.1 : ℤ) : ZMod i.2.1) * (rq : ZMod i.2.1) then 1 else 0

theorem nodeAcc_of (ι : Side) {j q rq : ℕ} {s : ℤ} {a : NodeAccTuple} (hae : X.NodeAE ι j q a)
    (hinv : X.NodeAccInv s ι q rq a) : X.NodeAcc ι j q rq a.1.1 := by
  obtain ⟨hmem, hcop, -, h2, h3, hdvd, ⟨r1, -⟩, ⟨r2, -⟩, -, -⟩ := hinv
  obtain ⟨-, y1, y2, wt1, wt2⟩ := hae
  exact ⟨hmem, hcop, hdvd, ⟨h3 ▸ r1, h2 ▸ r2⟩, y1, y2, wt1, wt2⟩

open Classical in
/-- **The capped `AlgNode(ι, q, r_q)` satisfies `NodeOutPost`, almost surely** (Definition 4.5(2),
PDF pp. 38–39; the balance of PDF p. 48), for `q` prime in `(B, Q₀]` and `σ_par = ±1`, under the
tuned-parameter facts of Lemma 2.8 (`hT`). -/
theorem aeOut_algNodeC [StatedStepCosts prim.C] (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hfac : FacSpec fac X.C.N)
    (hfacOk : ∀ m, (fac m).Ok)
    (hT : ∀ j q : ℕ, j < X.C.P.J → X.C.P.InBucket j q → ∀ ab ∈ X.C.P.Bq q,
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d / q) (min (j + 2) X.C.P.J) 0.96 ∧
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d) (min (j + 2) X.C.P.J) 0.96)
    (fuel : ℕ) : ∀ ι q rq H σ, q.Prime → X.C.P.B < q → q ≤ X.C.P.Q0 → (σ = 1 ∨ σ = -1) →
      (X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι q rq H σ).AEOut
        fun o => ∀ l, o = .ok l → X.NodeOutPost ι q rq l := by
  have hN : 0 < X.C.P.N := by have := hP.four_le_N; omega
  have hsN : (X.C.P.sqrtHalf : ℤ) < X.C.N := by
    have : X.C.P.sqrtHalf < X.C.N := by
      unfold Params.sqrtHalf
      have := Nat.sqrt_le_self X.C.P.N
      change Nat.sqrt X.C.P.N / 2 < X.C.P.N
      omega
    exact_mod_cast this
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _; exact Comp.aeOut_pure (by intro l hl; cases hl)
  | succ fuel ih =>
    intro ι q rq H σ hq hqB hqQ hσ
    obtain ⟨j, hjJ, hjb⟩ := Params.exists_bucket hP hL hqB hqQ
    have hbk : X.C.P.bucket q = j := Params.bucket_eq hP hL hjJ hjb
    rw [algNodeC]
    refine Comp.aeOut_detOk (prim.ok_gcdC _ _) (prim.out_gcdC _ _) ?_
    unfold Comp.gateC
    refine Comp.aeOut_ite (fun _ => Comp.aeOut_pure (by intro l hl; cases hl)) fun _ => ?_
    refine Comp.aeOut_ite (fun _ => Comp.aeOut_pure (by intro l hl; cases hl)) fun _ => ?_
    refine Comp.aeOut_detOk (X.ok_nonSkewC prim q rq) (X.out_nonSkewC prim q rq) ?_
    refine Comp.aeOut_ite (fun _ => ?_) (fun _ => Comp.aeOut_pure (by intro l hl; cases hl))
    refine Comp.aeOut_anyOk (by okn_tac) fun b₁ => ?_
    refine Comp.aeOut_ite (fun _ => Comp.aeOut_pure (by intro l hl; cases hl)) fun _ => ?_
    refine Comp.aeOut_anyOk (by okn_tac) fun b₂ => ?_
    refine Comp.aeOut_ite (fun _ => Comp.aeOut_pure (by intro l hl; cases hl)) fun _ => ?_
    refine Comp.aeOut_detOk (X.ok_bucketC q _ _) (X.out_bucketC_bucket hP hL hjJ hjb) ?_
    rw [hbk]
    refine Comp.aeOut_detOk (X.ok_eqTtryC prim _ _)
      (X.out_eqTtryC prim q 2 hP hL (le_trans hqQ X.C.P.Q0_le_N) hq.pos.ne'
      (Params.Efun_pos hq.one_le) (by norm_num)) ?_
    refine Comp.aeOut_detOk (ok_boxSetupC prim _ _) (X.out_boxSetupC_lg prim q rq) ?_
    -- the trial loop: an accepted payload carries `NodeAcc`, `NodeAE`, `NodeAccInv`
    have htrial := ((X.aeOut_nodeTrialC_ae prim hfac hfacOk hP hL hN (X.C.P.sqrtHalf : ℤ) hsN ι
        j q hq.pos (le_trans hqQ X.C.P.Q0_le_N) (X.C.P.Efun q) (X.lgBD q rq) H).and
        (Comp.aeOut_of_allOut
        (X.allOut_nodeTrialC prim hfac hsN ι j hq.pos rq H))).mono fun o ho a ha =>
      (⟨X.nodeAcc_of ι ((ho.1) a ha) ((ho.2) a ha), (ho.1) a ha, (ho.2) a ha⟩ :
        X.NodeAcc ι j q rq a.1.1 ∧ X.NodeAE ι j q a ∧ X.NodeAccInv (X.C.P.sqrtHalf : ℤ) ι q rq a)
    refine Comp.aeOut_bindDC (Comp.Ok.meas (by okn_tac)) (by intro l hl; cases hl)
      (by intro g l hl; cases hl)
      (Comp.aeOut_trialLoopC (Comp.Ok.meas (by okn_tac)) htrial _) fun acc hacc => ?_
    obtain ⟨hw, hae, hinv⟩ := hacc
    set w := acc.1.1 with hwdef
    -- facts about the accepted pair
    obtain ⟨hwBq, hlam⟩ := Finset.mem_filter.1 hw.mem
    obtain ⟨hTn1, hTn2⟩ := hT j q hjJ hjb w hwBq
    have hqb : ¬ (q : ℤ) ∣ w.2 := not_dvd_snd_of_lam hq hlam hw.cop
    have hqy : X.C.P.ycap j < q := lt_of_le_of_lt (Params.ycap_le hP hL hjJ) hjb.1
    have hycQ : X.C.P.ycap j ≤ X.C.P.Q0 := Params.Y_le_Q0 hP hL _
    have hact : ¬ (j + 3 ≤ X.C.P.J) → X.C.P.ycap j ≤ X.C.P.B := by
      intro h
      unfold Params.ycap
      rw [min_eq_right (show X.C.P.J ≤ j + 2 by omega)]
      exact le_of_eq (Params.Y_of_ge hP hL le_rfl)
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
    have hme : X.NodeOK ⟨ι, w, σ, acc.2.1, acc.2.2⟩ := ⟨hEntry, hae.1, hσ⟩
    -- the recorded factorizations
    obtain ⟨-, -, -, hC2, hC1, -, -, -, hf1, hf2⟩ := hinv
    -- the children's claims
    have hrec : ∀ (s' : Side) (σ' : ℤ), (σ' = 1 ∨ σ' = -1) → ∀ H' : List HEntry,
        ∀ p ∈ childPrimes (X.Cside ι q w s') X.C.P.B (X.C.P.ycap j) (X.cds s'),
        (X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) fuel s' p (childRes p w) H' σ').AEOut
          fun o => ∀ r, o = .ok r → (∀ nd ∈ r, X.NodeOK nd) ∧ ∀ i, X.ParIdx i →
            (r.map fun nd => X.lv i.1 i.2.1 i.2.2 nd.a).sum % 2 = X.kidClaim s' w p i % 2 := by
      intro s' σ' hσ' H' p hp
      have hp' := mem_childPrimes.1 hp
      refine (ih s' p (childRes p w) H' σ' hp'.2.1 (Finset.mem_Ioc.1 hp'.1).1
        (le_trans (Finset.mem_Ioc.1 hp'.1).2 hycQ) hσ').mono fun o ho r hr => ?_
      obtain ⟨h1, h2⟩ := ho r hr
      refine ⟨h1, fun i hi => ?_⟩
      rw [h2 i hi]
      unfold kidClaim
      split_ifs <;> rfl
    have hσn : -σ = 1 ∨ -σ = -1 := by omega
    refine Comp.aeOut_ite (fun hj3 => ?_) fun hj3 => Comp.aeOut_pure fun l hl => ?_
    · -- the node spawns children on side `ι` (sign `−σ_par`) then side `ι′` (sign `σ_par`)
      rw [hf1]
      refine Comp.aeOut_bindDC (Comp.Ok.meas (by okn_tac)) (by intro l hl; cases hl)
        (by intro g l hl; cases hl)
        (X.aeOut_kidsC prim ι (m := acc.1.2.2.2) (by rw [hC1]; exact hw.rng.1)
          (fun _ _ => by okn_tac) X.NodeOK (fun p hp => hrec ι (-σ) hσn _ p
            (by rw [hCι, ← hC1]; exact hp))) fun rs₁ hrs₁ => ?_
      rw [hf2]
      refine Comp.aeOut_bindDC (Comp.Ok.meas (by okn_tac)) (by intro l hl; cases hl)
        (by intro g l hl; cases hl)
        (X.aeOut_kidsC prim ι.other (m := acc.1.2.2.1) (by rw [hC2]; exact hw.rng.2)
          (fun _ _ => by okn_tac) X.NodeOK (fun p hp => hrec ι.other σ hσ _ p
            (by rw [hCι', ← hC2]; exact hp))) fun rs₂ hrs₂ => ?_
      refine Comp.aeOut_pure fun l hl => ?_
      cases hl
      refine ⟨fun nd hnd => ?_, fun i hi => ?_⟩
      · rcases List.mem_cons.1 hnd with rfl | h
        · exact hme
        · rcases List.mem_append.1 h with h | h
          · exact hrs₁.1 nd h
          · exact hrs₂.1 nd h
      · have h1 := hrs₁.2 i hi
        have h2 := hrs₂.2 i hi
        obtain ⟨hp, hpB, hpc⟩ := hi
        have h3 := X.bal_core ι q rq w (X.C.P.ycap j) X.C.P.B hq hqy hw.dvd hqb hlam hCpos hsmC
          True (fun h => absurd trivial h) i.1 i.2.1 i.2.2 hp hpB hpc
        rw [hC1, ← hCι] at h1
        rw [hC2, ← hCι'] at h2
        simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
        by_cases hs : i.1 = ι
        · rw [hs] at h3
          simp only [hs, true_and, Side.ne_other ι, false_and, ↓reduceIte, Nat.zero_mod]
            at h1 h2 h3 ⊢
          split_ifs at h1 h3 ⊢ <;> omega
        · have hs' := Side.eq_other_of_ne hs
          rw [hs'] at h3
          simp only [hs', (Side.ne_other ι).symm, false_and, true_and, ↓reduceIte,
            Nat.zero_mod] at h1 h2 h3 ⊢
          split_ifs at h2 h3 ⊢ <;> omega
    · -- a leaf
      cases hl
      refine ⟨fun nd hnd => by rcases List.mem_singleton.1 hnd with rfl; exact hme,
        fun i hi => ?_⟩
      obtain ⟨hp, hpB, hpc⟩ := hi
      have h3 := X.bal_core ι q rq w (X.C.P.ycap j) X.C.P.B hq hqy hw.dvd hqb hlam hCpos hsmC
        False (fun _ => hact hj3) i.1 i.2.1 i.2.2 hp hpB hpc
      simp only [false_and, ↓reduceIte, add_zero] at h3
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact h3

/-- `q₀ ∣ a₀g₁ − b₀g₀` for `a₀ ∈ Λ_{q₀, r^{rat}}` (`r^{rat} = g₀g₁⁻¹ mod q₀`, `q₀ ∤ g₁`). -/
theorem dvd_of_latBox {q₀ : ℕ} (hq : q₀.Prime) (hg1 : ¬ q₀ ∣ X.C.g₁) {w : ℤ × ℤ}
    (hw : w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)) :
    (q₀ : ℤ) ∣ w.1 * X.C.g₁ - w.2 * X.C.g₀ := by
  classical
  obtain ⟨-, hwL⟩ := Finset.mem_filter.1 hw
  have : Fact q₀.Prime := ⟨hq⟩
  have hz : ((w.1 - (Params.rrat X.C.g₀ X.C.g₁ q₀ : ℤ) * w.2 : ℤ) : ZMod q₀) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hwL
  have hg1' : (X.C.g₁ : ZMod q₀) ≠ 0 := by
    rwa [Ne, ZMod.natCast_eq_zero_iff]
  have e : ((Params.rrat X.C.g₀ X.C.g₁ q₀ : ℕ) : ZMod q₀) * (X.C.g₁ : ZMod q₀) = X.C.g₀ := by
    simp [Params.rrat, mul_assoc, inv_mul_cancel₀ hg1']
  have key : ((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ZMod q₀) = 0 := by
    push_cast at hz ⊢
    linear_combination (X.C.g₁ : ZMod q₀) * hz + (w.2 : ZMod q₀) * e
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 key

open Classical in
/-- **The capped `DescentTree(q₀)` satisfies `TreeInv q₀` and `TreePost`, almost surely**
(Definition 4.5, PDF pp. 38–39; the relation and balance read on PDF p. 48), for
`q₀ ∈ P₀(g₀, g₁)`, under the tuned-parameter facts of Lemma 2.8 (`hT` at the nodes, `hTr` for
`(M a₀ᵈ, Y₂)`, `hT0` for `(n_rat, B)`). -/
theorem aeOut_descentTreeC [StatedStepCosts prim.C] (hP : X.C.P.Spec) (hL : LargeN X.C.P.N)
    (hfac : FacSpec fac X.C.N)
    (hfacOk : ∀ m, (fac m).Ok)
    (hT : ∀ j q : ℕ, j < X.C.P.J → X.C.P.InBucket j q → ∀ ab ∈ X.C.P.Bq q,
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d / q) (min (j + 2) X.C.P.J) 0.96 ∧
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d) (min (j + 2) X.C.P.J) 0.96)
    (hTr : ∀ q : ℕ, X.C.P.Q0 < 2 * q → q ≤ X.C.P.Q0 → ∀ ab ∈ X.C.P.Bq q,
      X.C.P.TunedGood ((X.C.P.M : ℚ) * (ab.1 : ℚ) ^ X.C.P.d) 2 0.46)
    (q₀ : ℕ) (hq₀ : q₀ ∈ X.C.P.rootPrimes X.C.g₀ X.C.g₁)
    (hT0 : ∀ w ∈ X.C.P.Bq q₀,
      2 ^ 100 ≤ (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) X.C.P.J).2 ∧
      10 ≤ (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) X.C.P.J).1 ∧
      (X.C.P.tuned (((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀) X.C.P.J).2 ≤ X.C.P.B) :
    (X.descentTreeC prim fac q₀).AEOut fun o => ∀ t, o = .ok t →
      X.TreeInv q₀ ⟨t.a0, t.nrat, t.nodes.map fun n => ⟨n.side, n.a, n.σ⟩⟩ ∧
      X.TreePost ⟨t.a0, t.nrat, t.nodes.map fun n => ⟨n.side, n.a, n.σ⟩⟩ := by
  have hN : 0 < X.C.P.N := by have := hP.four_le_N; omega
  have hsN : (X.C.P.sqrtHalf : ℤ) < X.C.N := by
    have : X.C.P.sqrtHalf < X.C.N := by
      unfold Params.sqrtHalf
      have := Nat.sqrt_le_self X.C.P.N
      change Nat.sqrt X.C.P.N / 2 < X.C.P.N
      omega
    exact_mod_cast this
  obtain ⟨hmem, hq, hndvd⟩ := Finset.mem_filter.1 hq₀
  have hg1 : ¬ q₀ ∣ X.C.g₁ := fun h => hndvd (Dvd.dvd.mul_left h _)
  have hg' : ¬ (q₀ : ℤ) ∣ (X.C.g₁ : ℤ) := fun h => hg1 (Int.natCast_dvd_natCast.1 h)
  have hq₀' : X.C.P.Q0 < 2 * q₀ ∧ q₀ ≤ X.C.P.Q0 := by
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.1 hmem
    exact ⟨by omega, h2⟩
  unfold descentTreeC
  refine Comp.aeOut_detOk (X.ok_sqrtHalfC prim) (X.out_sqrtHalfC prim) ?_
  refine Comp.aeOut_detOk (prim.ok_resC _ _ _) (prim.out_resC hq _ _ hg') ?_
  rw [resC_rrat]
  refine Comp.aeOut_detOk (X.ok_nonSkewC prim _ _) (X.out_nonSkewC prim _ _) ?_
  refine Comp.aeOut_ite (fun _ => ?_) (fun _ => Comp.aeOut_pure (by intro t ht; cases ht))
  refine Comp.aeOut_detOk (X.ok_eqTtryC prim _ _)
    (X.out_eqTtryC prim q₀ 2.75 hP hL (le_trans hq₀'.2 X.C.P.Q0_le_N)
      hq.pos.ne' (Params.Efun_pos hq.one_le) (by norm_num)) ?_
  refine Comp.aeOut_detOk (ok_boxSetupC prim _ _) (X.out_boxSetupC_lg prim q₀ _) ?_
  have htrial := ((X.aeOut_rootTrialC_ae prim hfac hfacOk hP hL hN (X.C.P.sqrtHalf : ℤ) hsN q₀
      (X.C.P.Efun q₀) (X.lgBD q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀))).and (Comp.aeOut_of_allOut
      (X.allOut_rootTrialC prim hfac hsN hq.pos))).mono fun o ho a ha =>
    (⟨(ho.1) a ha, (ho.2) a ha⟩ : X.RootAE a ∧ X.RootAccInv (X.C.P.sqrtHalf : ℤ) q₀ a)
  refine Comp.aeOut_bindDC (Comp.Ok.meas (by okn_tac)) (by intro t ht; cases ht)
    (by intro g t ht; cases ht) (Comp.aeOut_trialLoopC (Comp.Ok.meas (by okn_tac)) htrial _)
    fun acc hacc => ?_
  have hae : X.RootAE acc := hacc.1
  have hinv : X.RootAccInv (X.C.P.sqrtHalf : ℤ) q₀ acc := hacc.2
  have hG := hae.1
  have hr1 := hae.2.1
  have hyr := hae.2.2.1
  have hwr := hae.2.2.2.1
  have hya := hae.2.2.2.2.1
  have hwa := hae.2.2.2.2.2
  have hw := hinv.1
  have hcop := hinv.2.1
  have hz := hinv.2.2.1
  have hna := hinv.2.2.2.1
  have hfa := hinv.2.2.2.2.2.2.2
  have r2 := hinv.2.2.2.2.2.1.1
  set w := acc.1.1 with hwdef
  obtain ⟨hwBq, -⟩ := Finset.mem_filter.1 hw
  -- the root relation `a₀g₁ − b₀g₀ = q₀ n_rat`
  have hdvd := X.dvd_of_latBox hq hg1 hw
  have hz' : acc.1.2 = (w.1 * X.C.g₁ - w.2 * X.C.g₀) / (q₀ : ℤ) := hz
  have hrel : w.1 * X.C.g₁ - w.2 * X.C.g₀ = (q₀ : ℤ) * acc.1.2 := by
    rw [hz']; exact (Int.mul_ediv_cancel' hdvd).symm
  have hq0 : ((q₀ : ℤ)) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hcast : ((acc.1.2 : ℤ) : ℚ) = ((w.1 * X.C.g₁ - w.2 * X.C.g₀ : ℤ) : ℚ) / q₀ := by
    rw [hz', Int.cast_div hdvd (by exact_mod_cast hq0), Int.cast_natCast]
  obtain ⟨-, hu0, hyB⟩ := hT0 w hwBq
  rw [← hcast] at hu0 hyB
  have hsmr : ∀ p ∈ acc.1.2.natAbs.primeFactors, p ≤ X.C.P.B :=
    fun p hp => (smooth_of_wt hyr hu0 (by omega) hwr p hp).trans hyB
  -- the root entry
  obtain ⟨hu, -, -, hyY, -, hyQ, -⟩ := hTr q₀ hq₀'.1 hq₀'.2 w hwBq
  have hu' : 10 ≤ (X.C.tuned0 w).1 := by
    have : (10 : ℝ) ≤ ((X.C.tuned0 w).1 : ℝ) := le_trans (le_max_left _ _) hu
    exact_mod_cast this
  have hpos : 0 < X.fs .one w := by rw [← hna]; omega
  have hsm : ∀ p ∈ (X.fs .one w).natAbs.primeFactors, p ≤ X.C.P.Y 2 :=
    fun p hp => (smooth_of_wt hya hu' hpos hwa p hp).trans hyY
  have hY2Q : X.C.P.Y 2 ≤ X.C.P.Q0 := Params.Y_le_Q0 hP hL 2
  have hEntry : X.EntryOKSideOne w :=
    ⟨hcop, inN_of_Bq hP hL (Params.top_range hP hL (by omega) hq₀'.2).1 hq₀'.2 hwBq hcop,
      hpos, fun p hp => (smooth_of_wt hya hu' hpos hwa p hp).trans hyQ⟩
  -- the children
  refine Comp.aeOut_anyOk (ok_factorPosC (fac := fac) hfacOk _) fun fa' => ?_
  rw [hfa]
  refine Comp.aeOut_bindDC (Comp.Ok.meas (by okn_tac)) (by intro t ht; cases ht)
    (by intro g t ht; cases ht)
    (X.aeOut_kidsC prim .one (m := acc.2.1.1) (by rw [hna]; omega) (fun _ _ => by okn_tac)
      X.NodeOK (fun p hp => ?_)) fun rs hrs => ?_
  · have hp' := mem_childPrimes.1 hp
    refine (X.aeOut_algNodeC prim hP hL hfac hfacOk hT X.C.P.J .one p (childRes p w) _ 1
      hp'.2.1 (Finset.mem_Ioc.1 hp'.1).1 (le_trans (Finset.mem_Ioc.1 hp'.1).2 hY2Q)
      (Or.inl rfl)).mono fun o ho r hr => ?_
    obtain ⟨h1, h2⟩ := ho r hr
    refine ⟨h1, fun i hi => ?_⟩
    rw [h2 i hi]
    unfold kidClaim
    split_ifs <;> rfl
  refine Comp.aeOut_pure fun t ht => ?_
  simp only [DOut.ok.injEq] at ht
  subst ht
  have hmap : ∀ (f : ℤ × ℤ → ℕ), ((rs.map fun n => (⟨n.side, n.a, n.σ⟩ : NodeRec)).map
      fun nd => f nd.a) = rs.map fun nd => f nd.a := fun f => by
    rw [List.map_map]; rfl
  refine ⟨⟨hrel, lt_of_lt_of_le one_pos hr1, hsmr, hG, fun nd hnd => ?_, fun nd hnd => ?_⟩,
    ⟨hEntry, fun nd hnd => ?_, fun s p t hp hpB hpc => ?_⟩⟩
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hnd
    exact (hrs.1 n hn).2.1
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hnd
    exact (hrs.1 n hn).2.2
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hnd
    exact (hrs.1 n hn).1
  · have h1 := hrs.2 (s, p, t) ⟨hp, hpB, hpc⟩
    rw [hmap fun a => X.lv s p t a]
    rw [hna] at h1
    dsimp only at h1 ⊢
    by_cases hs : s = .one
    · subst hs
      have h3 := X.bal_root w (X.C.P.Y 2) X.C.P.B hpos hsm p t hp hpB hpc
      simp only [true_and, ↓reduceIte] at h1 ⊢
      split_ifs at h1 h3 <;> omega
    · simp only [hs, false_and, ↓reduceIte, Nat.zero_mod, zero_add] at h1 ⊢
      exact h1

end DescCtx

end IntegerFactorization
