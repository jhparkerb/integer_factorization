module

public import IntegerFactorization.Sec6.TreeLocalC
public import IntegerFactorization.Sec6.DescentCostFrame

@[expose] public section

/-!
# The loop bounds of `AlgNode` and the bucket search are never reached under `ParamsValid`

Definition 4.5(2) (PDF pp. 38–39) recurses with no bound: a node in bucket `j` spawns children
only for `j ≤ J − 3`, on primes `p ∈ (B, y(j)]`, `y(j) = Y_{min(j+2, J)}`, and those lie at least
two buckets deeper. The code bounds the recursion by a fuel (`algNodeC`, starting at `J` in
`descentTreeC`) and the bucket search by `J` passes (`bucketC`), because a Lean recursion needs a
bound (deviation (l) of `docs/DEVIATIONS.md`).

`SingleSplit(N)` runs its phases only when `ParamsValid(N)` holds (`singleSplitC`, Definition 6.1,
PDF p. 45), and `ParamsValid` (Definition 2.7(4), p. 12) contains the ladder
`B = Y_J < Y_{J−1} < ⋯ < Y_0 = Q₀` (with `Y_{J−1} > 2B − 1`). That alone settles both bounds, for
every `N > N_alg`, with no largeness assumption:

* `Params.Valid.exists_bucket`, `Params.Valid.bucket_eq`: every `q ∈ (B, Q₀]` lies in exactly one
  bucket `I_j`, `j < J`; `DescCtx.out_bucketC_of_valid`: the `J`-pass search returns it;
* `DescCtx.algNodeC_fuel_succ`: once the fuel is at least the depth budget `(J − j(q) + 1)/2`,
  one more unit of fuel gives the same computation (time, space and output on every coin
  sequence), so the fuel-`0` branch is never reached; `DescCtx.algNodeC_fuel_add` for any extra
  fuel, and `DescCtx.depth_le_J` for the fuel `J` the root passes.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

namespace Params

variable {P : Params}

/-- The ladder clauses of `ParamsValid` (Definition 2.7(4), PDF p. 12): `J ≥ 4`, `B ≥ 2^{100}`,
`Y_{J−1} > 2B − 1`, and `Y_{j+1} < Y_j` for `j + 1 < J`. -/
theorem Valid.ladder (hV : P.Valid) : 4 ≤ P.J ∧ 2 ^ 100 ≤ P.B ∧ 2 * P.B - 1 < P.Y (P.J - 1) ∧
    ∀ j, j + 1 < P.J → P.Y (j + 1) < P.Y j := by
  unfold Valid at hV
  exact ⟨hV.2.2.1, hV.2.2.2.1, hV.2.2.2.2.1, hV.2.2.2.2.2.1⟩

/-- Under `ParamsValid`, `Y_j = B` for `j ≥ J`. -/
theorem Valid.Y_of_ge (hV : P.Valid) {j : ℕ} (hj : P.J ≤ j) : P.Y j = P.B := by
  have hJ : 4 ≤ P.J := hV.ladder.1
  have h0 : j ≠ 0 := by omega
  simp [Y, h0, show ¬ j < P.J by omega]

/-- Under `ParamsValid`, the ladder decreases strictly down to `Y_J = B`. -/
theorem Valid.Y_succ_lt (hV : P.Valid) {j : ℕ} (hj : j < P.J) : P.Y (j + 1) < P.Y j := by
  obtain ⟨hJ, hB, hBJ, hY⟩ := hV.ladder
  rcases lt_or_ge (j + 1) P.J with h | h
  · exact hY j h
  · have hj' : j = P.J - 1 := by omega
    rw [hV.Y_of_ge h, hj']
    have : 1 ≤ P.B := le_trans Nat.one_le_two_pow hB
    omega

/-- Under `ParamsValid`, `Y` is antitone on `[0, J]`. -/
theorem Valid.Y_anti (hV : P.Valid) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.J) : P.Y j ≤ P.Y i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (hV.Y_succ_lt (by omega)).le.trans (ih (by omega))

/-- Under `ParamsValid`, every `q ∈ (B, Q₀]` lies in a bucket `I_j = (Y_{j+1}, Y_j]`, `j < J`. -/
theorem Valid.exists_bucket (hV : P.Valid) {q : ℕ} (hBq : P.B < q) (hQ : q ≤ P.Q0) :
    ∃ j, j < P.J ∧ P.InBucket j q := by
  classical
  have hYJ : P.Y P.J = P.B := hV.Y_of_ge le_rfl
  have hex : ∃ k, P.Y k < q := ⟨P.J, by rw [hYJ]; exact hBq⟩
  obtain ⟨k, hk1, hkmin⟩ : ∃ k, P.Y k < q ∧ ∀ m < k, ¬ P.Y m < q :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hkJ : k ≤ P.J := by
    by_contra h
    exact hkmin P.J (by omega) (by rw [hYJ]; exact hBq)
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, Y_zero] at hk1
    omega
  refine ⟨k - 1, by omega, ?_, ?_⟩
  · have : k - 1 + 1 = k := by omega
    rw [this]; exact hk1
  · exact not_lt.1 (hkmin (k - 1) (by omega))

/-- Under `ParamsValid`, the bucket of `q ∈ I_j` is `j`. -/
theorem Valid.bucket_eq (hV : P.Valid) {j q : ℕ} (hj : j < P.J) (hq : P.InBucket j q) :
    P.bucket q = j := by
  classical
  have hex : ∃ j, j < P.J ∧ P.InBucket j q := ⟨j, hj, hq⟩
  unfold bucket
  rw [dite_eq_left hex]
  have hspec := Nat.find_spec hex
  have hmin : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, hq⟩
  by_contra hne
  have hlt : Nat.find hex < j := lt_of_le_of_ne hmin hne
  have h1 := hV.Y_anti (show Nat.find hex + 1 ≤ j by omega) hj.le
  have h2 := hspec.2.1
  have h3 := hq.2
  omega

/-- Under `ParamsValid`, the bucket of `q ∈ (B, Q₀]` is `< J` and contains `q`. -/
theorem Valid.bucket_spec (hV : P.Valid) {q : ℕ} (hBq : P.B < q) (hQ : q ≤ P.Q0) :
    P.bucket q < P.J ∧ P.InBucket (P.bucket q) q := by
  obtain ⟨j, hj, hjb⟩ := hV.exists_bucket hBq hQ
  rw [hV.bucket_eq hj hjb]
  exact ⟨hj, hjb⟩

/-- Under `ParamsValid`, a child prime `p ∈ (B, y(j)]` of a node in bucket `j ≤ J − 3` lies at
least two buckets deeper. -/
theorem Valid.bucket_child (hV : P.Valid) {j p : ℕ} (hj3 : j + 3 ≤ P.J) (hBp : P.B < p)
    (hp : p ≤ P.ycap j) : j + 2 ≤ P.bucket p := by
  have hpQ : p ≤ P.Q0 := by
    have := hV.Y_anti (Nat.zero_le (min (j + 2) P.J)) (min_le_right _ _)
    rw [Y_zero] at this
    exact hp.trans this
  obtain ⟨hj', hb⟩ := hV.bucket_spec hBp hpQ
  unfold ycap at hp
  rw [show min (j + 2) P.J = j + 2 by omega] at hp
  by_contra h
  have := hV.Y_anti (show P.bucket p + 1 ≤ j + 2 by omega) (by omega)
  have := hb.1
  omega

end Params

namespace DescCtx

variable (X : DescCtx) (prim : Primitives) {fac : ℕ → Comp (List (ℕ × ℕ))}

/-- **The bucket search returns the bucket, under `ParamsValid` alone**: for `q ∈ (B, Q₀]`, the
`J`-pass search `bucketC q J 0` returns `j(q)` on every coin sequence (`J` passes suffice: the
search stops at the first `j` with `Y_{j+1} < q`, and `j(q) < J`). -/
theorem out_bucketC_of_valid (hV : X.C.P.Valid) {q : ℕ} (hBq : X.C.P.B < q)
    (hQ : q ≤ X.C.P.Q0) (ω : ℕ → Bool) :
    (X.bucketC q X.C.P.J 0).out ω = some (X.C.P.bucket q) := by
  obtain ⟨hj, hjb⟩ := hV.bucket_spec hBq hQ
  refine X.out_bucketC_aux q _ (by exact_mod_cast hjb.1) X.C.P.J 0 (Nat.zero_le _) (by omega)
    (fun i _ hi => ?_) ω
  have h1 := hV.Y_anti (show i + 1 ≤ X.C.P.bucket q by omega) hj.le
  have h2 := hjb.2
  exact_mod_cast (show q ≤ X.C.P.Y (i + 1) by omega)

/-- The children of a node depend on `call p r` only for the primes `p ∈ (B, y]` that pass the
child filter. -/
theorem kidsC_congr {β : Type} [Sized β] (y : ℕ) (cd : ℤ) (w : ℤ × ℤ) (fs : List (ℕ × ℕ))
    {call call' : ℕ → ℕ → Comp (DOut (List β))}
    (h : ∀ p r, X.C.P.B < p → p ≤ y → call p r = call' p r) :
    X.kidsC prim y cd w fs call = X.kidsC prim y cd w fs call' := by
  unfold kidsC
  refine congrArg (fun b => Comp.seqC b fs) (funext fun pe => ?_)
  refine Comp.bind_congr_allOut (Q := fun t => t = true → X.C.P.B < pe.1 ∧ pe.1 ≤ y)
    (fun ω v hv ht => ?_) fun t ht => ?_
  · rw [X.out_childOkC prim y cd pe ω] at hv
    cases hv
    have := (of_decide_eq_true ht).1
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  · split
    · rename_i htt
      obtain ⟨h1, h2⟩ := ht htt
      have hc : ∀ r, call pe.1 r = call' pe.1 r := fun r => h pe.1 r h1 h2
      simp only [hc]
    · rfl

/-- **One more unit of `AlgNode` fuel changes nothing, under `ParamsValid`** (Definition 4.5(2),
PDF pp. 38–39, which has no bound): for `q ∈ (B, Q₀]` and fuel at least the depth budget
`(J − j(q) + 1)/2`, the capped `algNodeC` with fuel `F` and with fuel `F + 1` are the same
computation. The children of a node in bucket `j` are spawned only for `j ≤ J − 3` and lie in
buckets `≥ j + 2` (`Params.Valid.bucket_child`), so their budget is one less. -/
theorem algNodeC_fuel_succ [StatedStepCosts prim.C] (hV : X.C.P.Valid) (s : ℤ) :
    ∀ (F : ℕ) (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ), X.C.P.B < q → q ≤ X.C.P.Q0 →
      depth X.C.P q ≤ F →
      X.algNodeC prim fac s F ι q rq H σ = X.algNodeC prim fac s (F + 1) ι q rq H σ := by
  intro F
  induction F with
  | zero =>
    intro ι q rq H σ hBq hQ hF
    have := (hV.bucket_spec hBq hQ).1
    unfold depth at hF
    omega
  | succ F ih =>
    intro ι q rq H σ hBq hQ hF
    obtain ⟨hjJ, -⟩ := hV.bucket_spec hBq hQ
    rw [algNodeC.eq_2, algNodeC.eq_2]
    dsimp only
    refine congrArg (Comp.bind _) (funext fun g => ?_)
    unfold Comp.gateC
    by_cases h1 : 1 < g ∧ g < X.C.P.N
    · rw [ite_eq_left h1, ite_eq_left h1]
    rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : g = X.C.P.N
    · rw [ite_eq_left h2, ite_eq_left h2]
    rw [ite_eq_right h2, ite_eq_right h2]
    refine congrArg (Comp.bind _) (funext fun ns => ?_)
    by_cases hns : ns.1 = true
    swap
    · rw [ite_eq_right hns, ite_eq_right hns]
    rw [ite_eq_left hns, ite_eq_left hns]
    refine congrArg (Comp.bind _) (funext fun b₁ => ?_)
    by_cases hb₁ : b₁ = true
    · rw [ite_eq_left hb₁, ite_eq_left hb₁]
    rw [ite_eq_right hb₁, ite_eq_right hb₁]
    refine congrArg (Comp.bind _) (funext fun b₂ => ?_)
    by_cases hb₂ : b₂ = true
    · rw [ite_eq_left hb₂, ite_eq_left hb₂]
    rw [ite_eq_right hb₂, ite_eq_right hb₂]
    refine Comp.bind_congr_allOut (Q := fun j => j = X.C.P.bucket q)
      (fun ω v hv => by
        rw [X.out_bucketC_of_valid hV hBq hQ ω] at hv; exact (Option.some.inj hv).symm)
      fun j hj => ?_
    subst hj
    refine congrArg (Comp.bind _) (funext fun ET => ?_)
    refine congrArg (Comp.bind _) (funext fun bd => ?_)
    refine congrArg (Comp.bindDC _) (funext fun acc => ?_)
    by_cases h3 : X.C.P.bucket q + 3 ≤ X.C.P.J
    swap
    · rw [ite_eq_right h3, ite_eq_right h3]
    rw [ite_eq_left h3, ite_eq_left h3]
    · have hcall : ∀ (ι' : Side) (H' : List HEntry) (σ' : ℤ) (p r : ℕ), X.C.P.B < p →
          p ≤ X.C.P.ycap (X.C.P.bucket q) →
          X.algNodeC prim fac s F ι' p r H' σ' = X.algNodeC prim fac s (F + 1) ι' p r H' σ' := by
        intro ι' H' σ' p r hBp hpy
        have hb := hV.bucket_child h3 hBp hpy
        have hpQ : p ≤ X.C.P.Q0 := by
          have := hV.Y_anti (Nat.zero_le (min (X.C.P.bucket q + 2) X.C.P.J)) (min_le_right _ _)
          rw [Params.Y_zero] at this
          exact hpy.trans (by unfold Params.ycap; exact this)
        refine ih ι' p r H' σ' hBp hpQ ?_
        unfold depth at hF ⊢
        omega
      refine congrArg₂ Comp.bindDC
        (X.kidsC_congr prim _ _ _ _ fun p r hBp hpy => hcall _ _ _ p r hBp hpy)
        (funext fun rs₁ => ?_)
      exact congrArg (fun c => Comp.bindDC c _)
        (X.kidsC_congr prim _ _ _ _ fun p r hBp hpy => hcall _ _ _ p r hBp hpy)

/-- Any extra fuel beyond the depth budget gives the same computation (`algNodeC_fuel_succ`). -/
theorem algNodeC_fuel_add [StatedStepCosts prim.C] (hV : X.C.P.Valid) (s : ℤ) (F : ℕ)
    (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ) (hBq : X.C.P.B < q) (hQ : q ≤ X.C.P.Q0)
    (hF : depth X.C.P q ≤ F) :
    ∀ k, X.algNodeC prim fac s F ι q rq H σ = X.algNodeC prim fac s (F + k) ι q rq H σ
  | 0 => rfl
  | k + 1 => by
    rw [algNodeC_fuel_add hV s F ι q rq H σ hBq hQ hF k, ← Nat.add_assoc]
    exact X.algNodeC_fuel_succ prim hV s (F + k) ι q rq H σ hBq hQ (by omega)

/-- The fuel `J` that `descentTreeC` passes to its children covers their depth budget: under
`ParamsValid`, `(J − j(p) + 1)/2 ≤ J` for every `p`. -/
theorem depth_le_J (hV : X.C.P.Valid) (p : ℕ) : depth X.C.P p ≤ X.C.P.J := by
  have : 4 ≤ X.C.P.J := hV.ladder.1
  unfold depth
  omega

end DescCtx

end IntegerFactorization
