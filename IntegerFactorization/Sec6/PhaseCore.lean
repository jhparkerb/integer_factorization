import IntegerFactorization.Dixon
import IntegerFactorization.Prop23
import IntegerFactorization.Sec4.Level0
import IntegerFactorization.Sec6.Dist

/-!
# §6 Step 3, abstract layer: the outer phase as an experiment (item T6.3, Pass 1 skeleton, D9)

`factorProgram` is not written yet, so T6.3 is first proved for an **abstract outer phase**
(`PLAN.md` §9, D9): an ordinary Lean model of Definition 6.1 Steps 1–5 in which

* Steps 1–2 (setup: base pair, `h₀`, `c̃⁽¹⁾, c̃⁽²⁾`, factor bases, characters) are a law `setup` on
  `early d | restart | ok σ`;
* Step 3 is the *blind* collection: `M` draws `z_m` uniform in `{1, …, N−1}`; the collector
  sees only `w_m = z_m² mod N`, its own coins `ω_m ∈ Ω₁`, and the setup `σ`. Each trial on a
  unit `w_m` returns `split d`, `reject` or `accept rel`. Collection stops after `R` accepts;
* Steps 4–5 are `finish`, which from the `R` accepted `(w, rel)` pairs computes a nonempty subset
  `T` of positions and `Y` with `Y² = ∏_{i∈T} w_i`; then `gcd(∏_{T} z − Y, N)` is returned.

`blind_success` is the Chebyshev + Dixon core of the paper's Step 3 (`paper.txt:3878–3959`).
`phase_success` multiplies in the setup probability. The interface hypotheses (`TrialRate`,
`FinishSpec`, the setup bound) are what the concrete Steps 1–4 must provide (next pass).

Deviation (logged in `PLAN.md` §9): the abstract phase draws exact uniforms; the capped draws of
the program and their `o(1)` timeouts are handled by the refinement step, not here.
-/

namespace IntegerFactorization

namespace Phase

open Finset

/-- A divisor `d` is proper for `N`. -/
def Proper (N d : ℕ) : Prop := 1 < d ∧ d < N ∧ d ∣ N

/-- Outcome of one Step 3 trial on a unit `w`. -/
inductive TrialOut (Rel : Type) where
  | split (d : ℕ)
  | reject
  | accept (r : Rel)

/-- A trial event that ends the waiting: accept, or a split. -/
def TrialOut.IsHit {Rel : Type} : TrialOut Rel → Prop
  | .split _ => True
  | .reject => False
  | .accept _ => True

/-- Output of the blind collector (Steps 3–4) on `M` trials. -/
inductive BOut (N M : ℕ) where
  /-- a verified split found inside a trial -/
  | split (d : ℕ)
  /-- `gcd(w_m, N) > 1` at trial `m` (Step 3(a)) -/
  | nonunit (m : Fin M)
  /-- Steps 4: the accepted indices `T` and `Y` -/
  | rel (T : Finset (Fin M)) (Y : ZMod N)
  | fail

/-- The blind collector of Steps 3–4 for a fixed setup. Each trial uses fresh coins
`ω₁ ∈ Ω₁` drawn from the finite law `ρ`. -/
structure Blind (N : ℕ) where
  Rel : Type
  Ω₁ : Type
  [fin : Fintype Ω₁]
  [decRel : DecidableEq Rel]
  /-- the law of the coins of one trial -/
  ρ : Ω₁ → ℝ
  ρ_nonneg : ∀ ω₁, 0 ≤ ρ ω₁
  ρ_sum : ∑ ω₁, ρ ω₁ = 1
  /-- one trial, Step 3(b–c), on a unit `w` with coins `ω₁` -/
  trial : Ω₁ → ZMod N → TrialOut Rel
  /-- Step 4 on the accepted pairs: positions `T` and `Y` -/
  finish : List (ZMod N × Rel) → Option (Finset ℕ × ZMod N)
  /-- `R_tot` -/
  R : ℕ

attribute [instance] Blind.fin Blind.decRel

namespace Blind

variable {N : ℕ} (B : Blind N) {M : ℕ}

/-- Run the trials `ms` in order with accepted list `acc` (index, relation). -/
def scan (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N) :
    List (Fin M) → List (Fin M × B.Rel) → BOut N M
  | [], _ => .fail
  | m :: ms, acc =>
    if Nat.gcd (w m).val N ≠ 1 then .nonunit m else
    match B.trial (ω m) (w m) with
    | .split d => .split d
    | .reject => scan ω w ms acc
    | .accept r =>
      let acc' := acc ++ [(m, r)]
      if acc'.length = B.R then
        match B.finish (acc'.map fun x => (w x.1, x.2)) with
        | some (T, Y) => .rel ((T.filter (· < acc'.length)).image fun i => (acc'.getD i (m, r)).1) Y
        | none => .fail
      else scan ω w ms acc'

/-- The collector on all `M` trials. -/
def run (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N) : BOut N M :=
  B.scan ω w (List.finRange M) []

/-- `z_m = 1 + (index in Fin (N−1))`, so `z_m ∈ {1, …, N−1}`. -/
def zval (z : Fin M → Fin (N - 1)) (m : Fin M) : ℕ := (z m : ℕ) + 1

/-- The phase output for fixed setup, coins `ω` and draws `z`. -/
def outcome (ω : Fin M → B.Ω₁) (z : Fin M → Fin (N - 1)) : Option ℕ :=
  match B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) with
  | .split d => some d
  | .nonunit m => some (Nat.gcd (zval z m) N)
  | .rel T Y => some (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N)
  | .fail => none

/-- The weight `∏_m ρ(ω_m)` of the coins of `M` independent trials. -/
noncomputable def W (ω : Fin M → B.Ω₁) : ℝ := ∏ m, B.ρ (ω m)

theorem W_nonneg (ω : Fin M → B.Ω₁) : 0 ≤ B.W ω :=
  Finset.prod_nonneg fun m _ => B.ρ_nonneg (ω m)

open Classical in
/-- Success probability of Steps 3–5 for `M` trials (coins `ω ∼ ρ^{⊗M}`, `z` uniform). -/
noncomputable def success (M : ℕ) : ℝ :=
  ∑ ω : Fin M → B.Ω₁, B.W ω *
    (((univ.filter fun z : Fin M → Fin (N - 1) =>
      ∃ d, B.outcome ω z = some d ∧ Proper N d).card : ℝ) / (N - 1) ^ M)

/-! ### Interface hypotheses (provided by the concrete Steps 3–4) -/

/-- Splits returned by trials are verified. -/
def SplitsProper : Prop := ∀ ω₁ w d, B.trial ω₁ w = .split d → Proper N d

/-- A trial event that ends the waiting: accept, or a split. -/
def Hit : TrialOut B.Rel → Prop := TrialOut.IsHit

open Classical in
/-- Per-trial rate: for `t` uniform in `G_N` and `ω₁ ∼ ρ`, the trial on `w = t²` hits with
probability `≥ p`. -/
def TrialRate [NeZero N] (p : ℝ) : Prop :=
  p * Fintype.card (ZMod N)ˣ ≤
    ∑ t : (ZMod N)ˣ, ∑ ω₁, B.ρ ω₁ *
      (if B.Hit (B.trial ω₁ ((t ^ 2 : (ZMod N)ˣ) : ZMod N)) then 1 else 0)

/-- Step 4 (deterministic): on any `R` accepted pairs with unit `w`, `finish` returns a nonempty
`T ⊆ [0, R)` and a unit `Y` with `Y² = ∏_{i∈T} w_i`. This is where the parity bookkeeping,
`dim(E₁ × E₂) ≤ 2`, Lemma 5.1(1) and Lemma 5.2 enter. -/
def FinishSpec : Prop :=
  ∀ L : List (ZMod N × B.Rel), L.length = B.R →
    (∀ x ∈ L, IsUnit x.1 ∧ ∃ ω₁, B.trial ω₁ x.1 = .accept x.2) →
    ∃ T Y, B.finish L = some (T, Y) ∧ T.Nonempty ∧ (∀ i ∈ T, i < B.R) ∧ IsUnit Y ∧
      Y ^ 2 = ∏ i ∈ T, (L.map Prod.fst).getD i 1

/-! ### Skeleton steps of the core (`paper.txt:3893–3955`) -/

open Classical

/-- Coins and draws that reach an informative output: a trial split, a non-unit, or `R` accepted
relations. -/
def Informative (x : (Fin M → B.Ω₁) × (Fin M → Fin (N - 1))) : Prop :=
  match B.run x.1 (fun m => ((zval x.2 m : ZMod N)) ^ 2) with
  | .fail => False
  | _ => True

/-- **T6.3 step 3 (count)** (`paper.txt:3893–3906`). Trial indices are i.i.d.; index `m` hits
when `z_m` is not a unit, or `z_m` is a unit and the trial hits (probability `≥ p` since `z_m²` is
then distributed as `t²`, `t ∼ Unif(G_N)`). If `16 R ≤ M p` and `R ≥ 8`, Chebyshev gives
`Pr[#hits < R] ≤ 16/(15² R) < 1/100`; when `#hits ≥ R` the run is informative (the first hit
that is not an accept ends it, and otherwise `R` accepts reach `finish`). -/
theorem step_count [NeZero N] (hN : 1 < N) (p : ℝ) (hp : 0 < p) (hR : 8 ≤ B.R)
    (hrate : B.TrialRate p) (hfin : B.FinishSpec) (hM : 16 * (B.R : ℝ) ≤ M * p) :
    (99 / 100 : ℝ) * (N - 1) ^ M ≤ ∑ ω : Fin M → B.Ω₁, B.W ω *
      (univ.filter fun z : Fin M → Fin (N - 1) => B.Informative (ω, z)).card := by
  sorry

/-- **T6.3 step 5 (Dixon)** (`paper.txt:3946–3951`), a variant of `dixon_fruitfulness_prob`
for draws in `{1, …, N−1}` instead of `G_N`. Fix `ω`, `T ≠ ∅`, `Y`. Among the draws `z` on which
the collector outputs `rel T Y` (all `z_m`, `m ∈ T`, are units), at least half give a proper
`gcd(∏_T z − Y, N)` when `ω(N) ≥ 2`: twisting `z_{m₀}` (`m₀ ∈ T`) by `η ∈ μ₂` fixes `w`. -/
theorem step_dixon (hN : Odd N) (hk : 2 ≤ N.primeFactors.card) (hfin : B.FinishSpec)
    (ω : Fin M → B.Ω₁) (T : Finset (Fin M)) (Y : ZMod N) :
    let A := univ.filter fun z : Fin M → Fin (N - 1) =>
      B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .rel T Y
    A.card ≤ 2 * (A.filter fun z =>
      Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N)).card := by
  sorry

/-- A trial split comes from some trial; a `nonunit` output has `gcd(w_m, N) ≠ 1`. -/
theorem scan_split_or_nonunit (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N) :
    ∀ (ms : List (Fin M)) (acc : List (Fin M × B.Rel)),
      (∀ d, B.scan ω w ms acc = .split d → ∃ m, B.trial (ω m) (w m) = .split d) ∧
      (∀ m, B.scan ω w ms acc = .nonunit m → Nat.gcd (w m).val N ≠ 1) := by
  intro ms
  induction ms with
  | nil => intro acc; simp [scan]
  | cons m ms ih =>
    intro acc
    constructor
    · intro d h
      unfold scan at h
      split_ifs at h with h1
      split at h
      · rename_i d' hd; cases h; exact ⟨m, hd⟩
      · exact (ih acc).1 d h
      · dsimp only at h; split_ifs at h
        · split at h <;> cases h
        · exact (ih _).1 d h
    · intro m' h
      unfold scan at h
      split_ifs at h with h1
      · cases h; exact h1
      split at h
      · cases h
      · exact (ih acc).2 m' h
      · dsimp only at h; split_ifs at h
        · split at h <;> cases h
        · exact (ih _).2 m' h

/-- **T6.3 step (direct splits)**: trial splits are proper (verified), and a non-unit `w_m`
gives `1 < gcd(z_m, N) < N` since `1 ≤ z_m ≤ N − 1`. -/
theorem step_direct (hN : 1 < N) (hsp : B.SplitsProper) (ω : Fin M → B.Ω₁)
    (z : Fin M → Fin (N - 1)) :
    (∀ d, B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .split d → Proper N d) ∧
    (∀ m, B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .nonunit m →
      Proper N (Nat.gcd (zval z m) N)) := by
  have H := B.scan_split_or_nonunit ω (fun m => ((zval z m : ZMod N)) ^ 2) (List.finRange M) []
  refine ⟨fun d h => ?_, fun m h => ?_⟩
  · obtain ⟨m, hm⟩ := H.1 d h
    exact hsp _ _ _ hm
  · have hg := H.2 m h
    have : NeZero N := ⟨by omega⟩
    have hz1 : 1 ≤ zval z m := by unfold zval; omega
    have hzN : zval z m < N := by unfold zval; have := (z m).2; omega
    refine ⟨?_, ?_, Nat.gcd_dvd_right _ _⟩
    · have h0 : Nat.gcd (zval z m) N ≠ 0 := by
        intro h0; rw [Nat.gcd_eq_zero_iff] at h0; omega
      have h1 : Nat.gcd (zval z m) N ≠ 1 := by
        intro hc
        apply hg
        have hu : IsUnit ((zval z m : ZMod N)) := (ZMod.isUnit_iff_coprime _ _).2 hc
        have hu2 : IsUnit (((zval z m : ZMod N)) ^ 2) := hu.pow 2
        rw [← ZMod.natCast_zmod_val (((zval z m : ZMod N)) ^ 2)] at hu2
        exact (ZMod.isUnit_iff_coprime _ _).1 hu2
      omega
    · exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)) hzN


theorem outcome_split {ω : Fin M → B.Ω₁} {z : Fin M → Fin (N - 1)} {d : ℕ}
    (h : B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .split d) : B.outcome ω z = some d := by
  unfold outcome; rw [h]

theorem outcome_nonunit {ω : Fin M → B.Ω₁} {z : Fin M → Fin (N - 1)} {m : Fin M}
    (h : B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .nonunit m) :
    B.outcome ω z = some (Nat.gcd (zval z m) N) := by
  unfold outcome; rw [h]

theorem outcome_rel {ω : Fin M → B.Ω₁} {z : Fin M → Fin (N - 1)} {T : Finset (Fin M)} {Y : ZMod N}
    (h : B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .rel T Y) :
    B.outcome ω z = some (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N) := by
  unfold outcome; rw [h]

theorem informative_iff {x : (Fin M → B.Ω₁) × (Fin M → Fin (N - 1))} :
    B.Informative x ↔ B.run x.1 (fun m => ((zval x.2 m : ZMod N)) ^ 2) ≠ .fail := by
  unfold Informative
  cases B.run x.1 (fun m => ((zval x.2 m : ZMod N)) ^ 2) <;> simp

/-- **T6.3 core** (Steps 3–5 for a good setup): success probability `≥ (99/100)·(1/2)`. -/
theorem blind_success [NeZero N] (hN : Odd N) (h1 : 1 < N) (hk : 2 ≤ N.primeFactors.card)
    (p : ℝ) (hp : 0 < p) (hR : 8 ≤ B.R)
    (hsp : B.SplitsProper) (hrate : B.TrialRate p) (hfin : B.FinishSpec)
    (hM : 16 * (B.R : ℝ) ≤ M * p) :
    (99 / 100 : ℝ) * (1 / 2) ≤ B.success M := by
  -- per `ω`: informative draws are at most twice the successful ones
  have hper : ∀ ω : Fin M → B.Ω₁,
      (univ.filter fun z : Fin M → Fin (N - 1) => B.Informative (ω, z)).card ≤
        2 * (univ.filter fun z : Fin M → Fin (N - 1) =>
          ∃ d, B.outcome ω z = some d ∧ Proper N d).card := by
    intro ω
    set out : (Fin M → Fin (N - 1)) → BOut N M := fun z =>
      B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) with hout
    set I := univ.filter fun z : Fin M → Fin (N - 1) => B.Informative (ω, z)
    set G := univ.filter fun z : Fin M → Fin (N - 1) => ∃ d, B.outcome ω z = some d ∧ Proper N d
    set S := I.image out
    have hI := card_eq_sum_card_fiberwise (f := out) (s := I) (t := S)
      (fun z hz => mem_image_of_mem out hz)
    have hIG := card_eq_sum_card_fiberwise (f := out) (s := I ∩ G) (t := S)
      (fun z hz => mem_image_of_mem out (mem_inter.1 hz).1)
    have hfib : ∀ t ∈ S, (I.filter fun z => out z = t).card ≤
        2 * ((I ∩ G).filter fun z => out z = t).card := by
      intro t _
      have memG : ∀ z, (∃ d, B.outcome ω z = some d ∧ Proper N d) → z ∈ G := fun z h =>
        mem_filter.2 ⟨mem_univ _, h⟩
      have memI : ∀ z, out z ≠ .fail → z ∈ I := fun z h =>
        mem_filter.2 ⟨mem_univ _, (B.informative_iff (x := (ω, z))).2 h⟩
      cases t with
      | split d =>
        apply le_trans _ (Nat.le_mul_of_pos_left _ two_pos)
        apply card_le_card
        intro z hz
        rw [mem_filter] at hz ⊢
        have hr : B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .split d := hz.2
        exact ⟨mem_inter.2 ⟨hz.1, memG z ⟨d, B.outcome_split hr,
          (step_direct B h1 hsp ω z).1 d hr⟩⟩, hz.2⟩
      | nonunit m =>
        apply le_trans _ (Nat.le_mul_of_pos_left _ two_pos)
        apply card_le_card
        intro z hz
        rw [mem_filter] at hz ⊢
        have hr : B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .nonunit m := hz.2
        exact ⟨mem_inter.2 ⟨hz.1, memG z ⟨_, B.outcome_nonunit hr,
          (step_direct B h1 hsp ω z).2 m hr⟩⟩, hz.2⟩
      | rel T Y =>
        have hd := step_dixon B hN hk hfin ω T Y
        have e1 : (I.filter fun z => out z = .rel T Y) =
            univ.filter fun z => B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .rel T Y := by
          ext z
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h; exact ⟨memI z (by rw [show out z = _ from h]; simp), h⟩
        have e2 : ((univ.filter fun z => B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .rel T Y)
            |>.filter fun z => Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N)) ⊆
            ((I ∩ G).filter fun z => out z = .rel T Y) := by
          intro z hz
          simp only [mem_filter, mem_univ, true_and] at hz
          rw [mem_filter]
          refine ⟨mem_inter.2 ⟨memI z (by rw [show out z = _ from hz.1]; simp),
            memG z ⟨_, B.outcome_rel hz.1, hz.2⟩⟩, hz.1⟩
        rw [e1]
        have hd' := hd
        exact hd'.trans (Nat.mul_le_mul_left 2 (card_le_card e2))
      | fail =>
        have : (I.filter fun z => out z = .fail) = ∅ := by
          ext z
          simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro h h'
          exact ((B.informative_iff (x := (ω, z))).1 (mem_filter.1 h).2) h'
        rw [this, card_empty]; exact Nat.zero_le _
    calc I.card = ∑ t ∈ S, (I.filter fun z => out z = t).card := hI
      _ ≤ ∑ t ∈ S, 2 * ((I ∩ G).filter fun z => out z = t).card := sum_le_sum hfib
      _ = 2 * (I ∩ G).card := by rw [← mul_sum, ← hIG]
      _ ≤ 2 * G.card := Nat.mul_le_mul_left 2 (card_le_card inter_subset_right)
  -- sum over `ω`, weighted
  have htot : ∑ ω : Fin M → B.Ω₁, B.W ω *
        ((univ.filter fun z : Fin M → Fin (N - 1) => B.Informative (ω, z)).card : ℝ) ≤
      2 * ∑ ω : Fin M → B.Ω₁, B.W ω *
        ((univ.filter fun z : Fin M → Fin (N - 1) =>
          ∃ d, B.outcome ω z = some d ∧ Proper N d).card : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    have h := hper ω
    have h' : ((univ.filter fun z : Fin M → Fin (N - 1) => B.Informative (ω, z)).card : ℝ) ≤
        2 * ((univ.filter fun z : Fin M → Fin (N - 1) =>
          ∃ d, B.outcome ω z = some d ∧ Proper N d).card : ℝ) := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h' (B.W_nonneg ω)
    linarith
  have hc := step_count B h1 p hp hR hrate hfin hM
  have hpos : (0 : ℝ) < ((N : ℝ) - 1) ^ M := by
    have : (1 : ℝ) < N := by exact_mod_cast h1
    have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    positivity
  unfold success
  have e : ∑ ω : Fin M → B.Ω₁, B.W ω *
      (((univ.filter fun z : Fin M → Fin (N - 1) =>
        ∃ d, B.outcome ω z = some d ∧ Proper N d).card : ℝ) / (N - 1) ^ M) =
      (∑ ω : Fin M → B.Ω₁, B.W ω *
        ((univ.filter fun z : Fin M → Fin (N - 1) =>
          ∃ d, B.outcome ω z = some d ∧ Proper N d).card : ℝ)) / (N - 1) ^ M := by
    rw [sum_div]; refine sum_congr rfl fun ω _ => by ring
  rw [e, le_div_iff₀ hpos]
  linarith

/-! ### Collectors given by a trial law -/

theorem Dist.sum_atoms {α : Type} (d : Dist α) (f : ℝ × α → ℝ) :
    ∑ j : Fin d.atoms.length, f d.atoms[j.1] = (d.atoms.map f).sum :=
  Fin.sum_univ_fun_getElem d.atoms f

/-- The collector whose trial on `w` has law `law w`. Its coins are a table that picks, for every
`w`, an atom of `law w`, with product weight; so the trial on `w` is distributed as `law w`
(`ofDist_marginal`). -/
noncomputable def ofDist [NeZero N] (Rel : Type) [DecidableEq Rel]
    (law : ZMod N → Dist (TrialOut Rel)) (hlaw : ∀ w, (law w).Valid)
    (finish : List (ZMod N × Rel) → Option (Finset ℕ × ZMod N)) (R : ℕ) : Blind N where
  Rel := Rel
  Ω₁ := (w : ZMod N) → Fin (law w).atoms.length
  ρ ω₁ := ∏ w, ((law w).atoms[(ω₁ w).1]).1
  ρ_nonneg ω₁ := prod_nonneg fun w _ => (hlaw w).1 _ (List.getElem_mem _)
  ρ_sum := by
    rw [← Fintype.prod_sum (fun w (j : Fin (law w).atoms.length) => ((law w).atoms[j.1]).1)]
    refine prod_eq_one fun w _ => ?_
    rw [Dist.sum_atoms (law w) Prod.fst]
    have := (hlaw w).2
    simpa [Dist.mass, Dist.expect] using this
  trial ω₁ w := ((law w).atoms[(ω₁ w).1]).2
  finish := finish
  R := R

theorem ofDist_marginal [NeZero N] (Rel : Type) [DecidableEq Rel]
    (law : ZMod N → Dist (TrialOut Rel)) (hlaw : ∀ w, (law w).Valid)
    (finish : List (ZMod N × Rel) → Option (Finset ℕ × ZMod N)) (R : ℕ)
    (w₀ : ZMod N) (φ : TrialOut Rel → ℝ) :
    let B := ofDist Rel law hlaw finish R
    ∑ ω₁ : B.Ω₁, B.ρ ω₁ * φ (B.trial ω₁ w₀) = (law w₀).expect φ := by
  classical
  intro B
  set t : (w : ZMod N) → Fin (law w).atoms.length → ℝ := fun w j =>
    ((law w).atoms[j.1]).1 * (if w = w₀ then φ ((law w).atoms[j.1]).2 else 1) with ht
  have hprod : ∀ ω₁ : B.Ω₁, B.ρ ω₁ * φ (B.trial ω₁ w₀) = ∏ w, t w (ω₁ w) := by
    intro ω₁
    simp only [ht, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
    rfl
  simp_rw [hprod]
  change ∑ ω₁ : (w : ZMod N) → Fin (law w).atoms.length, ∏ w, t w (ω₁ w) = _
  rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ w₀)]
  have h1 : ∀ w ∈ univ.erase w₀, ∑ j, t w j = 1 := by
    intro w hw
    have hne : w ≠ w₀ := ne_of_mem_erase hw
    simp only [ht, hne, ite_false, mul_one]
    rw [Dist.sum_atoms (law w) Prod.fst]
    have := (hlaw w).2
    simpa [Dist.mass, Dist.expect] using this
  rw [prod_congr rfl h1, prod_const_one, mul_one]
  simp only [ht, ite_true]
  rw [Dist.sum_atoms (law w₀) fun x => x.1 * φ x.2]
  rfl

/-- `TrialRate` for a collector given by a law: the average over `t ∈ G_N` of the probability
that the trial on `t²` hits. -/
theorem ofDist_trialRate [NeZero N] (Rel : Type) [DecidableEq Rel]
    (law : ZMod N → Dist (TrialOut Rel)) (hlaw : ∀ w, (law w).Valid)
    (finish : List (ZMod N × Rel) → Option (Finset ℕ × ZMod N)) (R : ℕ) (p : ℝ)
    (h : p * Fintype.card (ZMod N)ˣ ≤
      ∑ t : (ZMod N)ˣ, (law ((t ^ 2 : (ZMod N)ˣ) : ZMod N)).prob TrialOut.IsHit) :
    (ofDist Rel law hlaw finish R).TrialRate p := by
  classical
  unfold TrialRate
  refine h.trans (le_of_eq (sum_congr rfl fun t _ => ?_))
  have := ofDist_marginal Rel law hlaw finish R ((t ^ 2 : (ZMod N)ˣ) : ZMod N)
    (fun o => if TrialOut.IsHit o then 1 else 0)
  exact this.symm

end Blind

/-! ### The whole phase: setup (Steps 1–2) followed by the blind collector -/

/-- Outcome of Steps 1–2. -/
inductive SetupOut (S : Type) where
  | early (d : ℕ)
  | restart
  | ok (σ : S)

/-- The abstract outer phase: a setup law (Steps 1–2) and, per setup, a collector with `M σ`
trials (Steps 3–5). -/
structure OuterPhase (N : ℕ) where
  S : Type
  setup : Dist (SetupOut S)
  setup_valid : setup.Valid
  blind : S → Blind N
  M : S → ℕ

namespace OuterPhase

variable {N : ℕ} (Φ : OuterPhase N)

open Classical in
/-- Value of a setup outcome: success probability of the rest of the phase. -/
noncomputable def value : SetupOut Φ.S → ℝ
  | .early d => if Proper N d then 1 else 0
  | .restart => 0
  | .ok σ => (Φ.blind σ).success (Φ.M σ)

/-- Success probability of one outer phase. -/
noncomputable def success : ℝ := Φ.setup.expect Φ.value

open Classical in
/-- Steps 1–2 end in a proper early split or in a setup satisfying `Good`. -/
noncomputable def goodValue (Good : Φ.S → Prop) : SetupOut Φ.S → ℝ
  | .early d => if Proper N d then 1 else 0
  | .restart => 0
  | .ok σ => if Good σ then 1 else 0

/-- **T6.3 assembly** (`paper.txt:3952–3955`): if Steps 1–2 end in a proper early split or a good
setup with probability `≥ (3/4)(98/100)`, and every good setup satisfies the core's hypotheses,
the phase splits with probability `> 1/3`. -/
theorem phase_success [NeZero N] (hN : Odd N) (h1 : 1 < N) (hk : 2 ≤ N.primeFactors.card)
    (Good : Φ.S → Prop)
    (hsetup : (3 / 4 : ℝ) * (98 / 100) ≤ Φ.setup.expect (Φ.goodValue Good))
    (hgood : ∀ σ, Good σ → ∃ p : ℝ, 0 < p ∧ 8 ≤ (Φ.blind σ).R ∧ (Φ.blind σ).SplitsProper ∧
      (Φ.blind σ).TrialRate p ∧ (Φ.blind σ).FinishSpec ∧ 16 * ((Φ.blind σ).R : ℝ) ≤ Φ.M σ * p) :
    (1 / 3 : ℝ) < Φ.success := by
  classical
  have hval : ∀ x : SetupOut Φ.S, (99 / 100 * (1 / 2) : ℝ) * Φ.goodValue Good x ≤ Φ.value x := by
    intro x
    cases x with
    | early d => simp only [goodValue, value]; split_ifs <;> norm_num
    | restart => simp [goodValue, value]
    | ok σ =>
      simp only [goodValue, value]
      split_ifs with hg
      · obtain ⟨p, hp, hR, hsp, hrate, hfin, hM⟩ := hgood σ hg
        have := (Φ.blind σ).blind_success hN h1 hk p hp hR hsp hrate hfin hM
        linarith
      · rw [mul_zero]
        unfold Blind.success
        refine sum_nonneg fun ω _ => mul_nonneg (Blind.W_nonneg _ ω) (div_nonneg (by positivity) ?_)
        have : (1 : ℝ) ≤ N := by exact_mod_cast h1.le
        have : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
        positivity
  have key : (99 / 100 * (1 / 2) : ℝ) * Φ.setup.expect (Φ.goodValue Good) ≤ Φ.success := by
    rw [← Dist.expect_const_mul]
    exact Dist.expect_mono Φ.setup_valid.1 fun x _ => hval x
  have : (99 / 100 * (1 / 2) : ℝ) * (3 / 4 * (98 / 100)) ≤
      (99 / 100 * (1 / 2) : ℝ) * Φ.setup.expect (Φ.goodValue Good) :=
    mul_le_mul_of_nonneg_left hsetup (by norm_num)
  linarith

end OuterPhase

end Phase

end IntegerFactorization
