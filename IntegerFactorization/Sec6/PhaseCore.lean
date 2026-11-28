import IntegerFactorization.Dixon
import IntegerFactorization.Prop23
import IntegerFactorization.Sec4.Level0
import IntegerFactorization.Sec6.Dist
import IntegerFactorization.Sec6.Binomial

/-!
# §6 Step 3, abstract layer: the outer phase as an experiment (item T6.3, skeleton)

`factorProgram` is not written yet, so T6.3 is first proved for an **abstract outer phase**
an ordinary Lean model of Definition 6.1 Steps 1–5 in which

* Steps 1–2 (setup: base pair, `h₀`, `c̃⁽¹⁾, c̃⁽²⁾`, factor bases, characters) are a law `setup` on
  `early d | restart | ok σ`;
* Step 3 is the *blind* collection: `M` draws `z_m` uniform in `{1, …, N−1}`; the collector
  sees only `w_m = z_m² mod N`, its own coins `ω_m ∈ Ω₁`, and the setup `σ`. Each trial on a
  unit `w_m` returns `split d`, `reject` or `accept rel`. Collection stops after `R` accepts;
* Steps 4–5 are `finish`, which from the `R` accepted `(w, rel)` pairs computes a nonempty subset
  `T` of positions and `Y` with `Y² = ∏_{i∈T} w_i`; then `gcd(∏_{T} z − Y, N)` is returned.

`blind_success` is the Chebyshev + Dixon core of the paper's Step 3 (PDF pp. 47–48).
`phase_success` multiplies in the setup probability. The interface hypotheses (`TrialRate`,
`FinishSpec`, the setup bound) are what the concrete Steps 1–4 must provide (next pass).

Deviation from the paper: the abstract phase draws exact uniforms; the capped draws of
the program and their `o(1)` timeouts are handled by the refinement step, not here.
-/

namespace IntegerFactorization

namespace Dist

variable {α β : Type}

theorem supp_pure_iff {a b : α} : (Dist.pure a).Supp b ↔ b = a := by
  simp [Supp, Dist.pure, eq_comm]

theorem supp_map_iff {f : α → β} {d : Dist α} {b : β} :
    (Dist.map f d).Supp b ↔ ∃ a, d.Supp a ∧ f a = b := by
  constructor
  · rintro ⟨w, hw⟩
    simp only [Dist.map, List.mem_map, Prod.mk.injEq] at hw
    obtain ⟨x, hx, -, hb⟩ := hw
    exact ⟨x.2, ⟨x.1, hx⟩, hb⟩
  · rintro ⟨a, ⟨w, hw⟩, rfl⟩
    exact ⟨w, List.mem_map.2 ⟨(w, a), hw, rfl⟩⟩

theorem supp_bind_iff {d : Dist α} {f : α → Dist β} {b : β} :
    (Dist.bind d f).Supp b ↔ ∃ a, d.Supp a ∧ (f a).Supp b := by
  constructor
  · rintro ⟨w, hw⟩
    simp only [Dist.bind, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hw
    obtain ⟨x, hx, y, hy, -, hb⟩ := hw
    exact ⟨x.2, ⟨x.1, hx⟩, ⟨y.1, by subst hb; exact hy⟩⟩
  · rintro ⟨a, ⟨w₁, h₁⟩, ⟨w₂, h₂⟩⟩
    refine ⟨w₁ * w₂, ?_⟩
    simp only [Dist.bind, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
    exact ⟨(w₁, a), h₁, (w₂, b), h₂, rfl, rfl⟩

theorem prob_map {f : α → β} (d : Dist α) (P : β → Prop) :
    (Dist.map f d).prob P = d.prob (fun a => P (f a)) := by
  classical
  simp only [Dist.prob, Dist.expect_map]; rfl

open Classical in
/-- Outside the support, an atom has probability `0`. -/
theorem prob_eq_zero_of_not_supp {d : Dist α} {a : α} (h : ¬ d.Supp a) :
    d.prob (· = a) = 0 := by
  unfold Dist.prob
  have := Dist.expect_congr (d := d) (φ := fun x => if x = a then (1 : ℝ) else 0)
    (ψ := fun _ => 0) (fun x hx => by
      have : x ≠ a := fun e => h (e ▸ hx)
      simp [this])
  rw [this]; simp [Dist.expect]

/-- Decompose a probability over a finite set `S` containing the support. -/
theorem prob_eq_sum_ite (d : Dist α) (S : Finset α) (hS : ∀ a, d.Supp a → a ∈ S) (Q : α → Prop)
    [DecidablePred Q] :
    d.prob Q = ∑ a ∈ S, if Q a then d.prob (· = a) else 0 := by
  classical
  obtain ⟨l⟩ := d
  have key : ∀ l : List (ℝ × α), (∀ x ∈ l, x.2 ∈ S) →
      (l.map fun x => x.1 * (if Q x.2 then (1 : ℝ) else 0)).sum =
      ∑ a ∈ S, if Q a then (l.map fun x => x.1 * (if x.2 = a then (1 : ℝ) else 0)).sum else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons x l ih =>
      intro hl
      have hx : x.2 ∈ S := hl x List.mem_cons_self
      have ih' := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
      simp only [List.map_cons, List.sum_cons]
      have hsplit : ∀ a, (if Q a then x.1 * (if x.2 = a then (1 : ℝ) else 0) +
            (l.map fun x => x.1 * (if x.2 = a then (1 : ℝ) else 0)).sum else 0) =
          (if Q a then x.1 * (if x.2 = a then (1 : ℝ) else 0) else 0) +
          (if Q a then (l.map fun x => x.1 * (if x.2 = a then (1 : ℝ) else 0)).sum else 0) := by
        intro a; split_ifs <;> simp
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, ← ih']
      congr 1
      have : ∀ a, (if Q a then x.1 * (if x.2 = a then (1 : ℝ) else 0) else 0) =
          if x.2 = a then x.1 * (if Q x.2 then (1 : ℝ) else 0) else 0 := by
        intro a; by_cases h : x.2 = a
        · subst h; simp
        · simp [h]
      simp_rw [this]
      simp [hx]
  unfold Dist.prob Dist.expect
  simp only [Dist.expect]
  convert key l fun x hx => hS x.2 ⟨x.1, hx⟩

end Dist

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
  /-- Step 4 on the accepted pairs: a (randomized) choice of positions `T` and `Y`, or `none` -/
  finish : List (ZMod N × Rel) → Dist (Option (Finset ℕ × ZMod N))
  /-- the finisher's output is a probability distribution -/
  finish_valid : ∀ L, (finish L).Valid
  /-- `R_tot` -/
  R : ℕ

attribute [instance] Blind.fin Blind.decRel

namespace Blind

variable {N : ℕ} (B : Blind N) {M : ℕ}

/-- The output of the collector once the finisher has answered on the `R` accepted pairs `acc'`
(`d` is a dummy default). -/
def finOut (acc' : List (Fin M × B.Rel)) (d : Fin M × B.Rel) :
    Option (Finset ℕ × ZMod N) → BOut N M
  | some (T, Y) => .rel ((T.filter (· < acc'.length)).image fun i => (acc'.getD i d).1) Y
  | none => .fail

/-- Run the trials `ms` in order with accepted list `acc` (index, relation). Deterministic until
`R` trials are accepted; then the randomized finisher is run once. -/
def scan (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N) :
    List (Fin M) → List (Fin M × B.Rel) → Dist (BOut N M)
  | [], _ => Dist.pure .fail
  | m :: ms, acc =>
    if Nat.gcd (w m).val N ≠ 1 then Dist.pure (.nonunit m) else
    match B.trial (ω m) (w m) with
    | .split d => Dist.pure (.split d)
    | .reject => scan ω w ms acc
    | .accept r =>
      let acc' := acc ++ [(m, r)]
      if acc'.length = B.R then
        Dist.map (B.finOut acc' (m, r)) (B.finish (acc'.map fun x => (w x.1, x.2)))
      else scan ω w ms acc'

/-- The collector on all `M` trials. -/
def run (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N) : Dist (BOut N M) :=
  B.scan ω w (List.finRange M) []

/-- `z_m = 1 + (index in Fin (N−1))`, so `z_m ∈ {1, …, N−1}`. -/
def zval (z : Fin M → Fin (N - 1)) (m : Fin M) : ℕ := (z m : ℕ) + 1

/-- Step 5 on a collector output. -/
def toOut (z : Fin M → Fin (N - 1)) : BOut N M → Option ℕ
  | .split d => some d
  | .nonunit m => some (Nat.gcd (zval z m) N)
  | .rel T Y => some (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N)
  | .fail => none

/-- The phase output (a distribution) for fixed setup, coins `ω` and draws `z`. -/
def outcome (ω : Fin M → B.Ω₁) (z : Fin M → Fin (N - 1)) : Dist (Option ℕ) :=
  Dist.map (toOut z) (B.run ω (fun m => ((zval z m : ZMod N)) ^ 2))

/-- The weight `∏_m ρ(ω_m)` of the coins of `M` independent trials. -/
noncomputable def W (ω : Fin M → B.Ω₁) : ℝ := ∏ m, B.ρ (ω m)

theorem W_nonneg (ω : Fin M → B.Ω₁) : 0 ≤ B.W ω :=
  Finset.prod_nonneg fun m _ => B.ρ_nonneg (ω m)

open Classical in
/-- Success probability of Steps 3–5 for `M` trials (coins `ω ∼ ρ^{⊗M}`, `z` uniform, and the
randomness of the finisher). -/
noncomputable def success (M : ℕ) : ℝ :=
  ∑ ω : Fin M → B.Ω₁, B.W ω *
    ((∑ z : Fin M → Fin (N - 1),
      (B.outcome ω z).prob fun o => ∃ d, o = some d ∧ Proper N d) / (N - 1) ^ M)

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

/-- Step 4 (randomized, support-wise): on any `R` accepted pairs with unit `w`, every `some (T, Y)`
in the support of `finish` has a nonempty `T ⊆ [0, R)` and a unit `Y` with `Y² = ∏_{i∈T} w_i`,
and the support has no `none`. This is where the parity bookkeeping, `dim(E₁ × E₂) ≤ 2`,
Lemma 5.1(1) and Lemma 5.2 enter.

Generalised (2026-11-28, randomized finisher) — the finisher is randomized as in the paper;
can be undone. -/
structure FinishSpec : Prop where
  /-- every `some` in the support is a valid answer -/
  sound : ∀ L : List (ZMod N × B.Rel), L.length = B.R →
    (∀ x ∈ L, IsUnit x.1 ∧ ∃ ω₁, B.trial ω₁ x.1 = .accept x.2) →
    ∀ T Y, (B.finish L).Supp (some (T, Y)) → T.Nonempty ∧ (∀ i ∈ T, i < B.R) ∧ IsUnit Y ∧
      Y ^ 2 = ∏ i ∈ T, (L.map Prod.fst).getD i 1
  /-- the support has no failure -/
  complete : ∀ L : List (ZMod N × B.Rel), L.length = B.R →
    (∀ x ∈ L, IsUnit x.1 ∧ ∃ ω₁, B.trial ω₁ x.1 = .accept x.2) →
    ∀ o, (B.finish L).Supp o → o.isSome

/-! ### Skeleton steps of the core (PDF pp. 47–48) -/

open Classical

/-- Probability (over the finisher's coins) that, for coins `ω` and draws `z`, the collector reaches
an informative output: a trial split, a non-unit, or `R` accepted relations that the finisher
answers. -/
noncomputable def informMass (ω : Fin M → B.Ω₁) (z : Fin M → Fin (N - 1)) : ℝ :=
  (B.run ω (fun m => ((zval z m : ZMod N)) ^ 2)).prob (· ≠ BOut.fail)

theorem isUnit_of_gcd_val {N : ℕ} [NeZero N] {x : ZMod N} (h : Nat.gcd x.val N = 1) :
    IsUnit x := by
  have := (ZMod.isUnit_iff_coprime x.val N).2 h
  rwa [ZMod.natCast_zmod_val] at this

theorem rel_spec_of_list [NeZero N] (hfin : B.FinishSpec) (w : Fin M → ZMod N)
    (acc : List (Fin M × B.Rel)) (d : Fin M × B.Rel) (hlen : acc.length = B.R)
    (hnd : (acc.map Prod.fst).Nodup)
    (hval : ∀ x ∈ acc, IsUnit (w x.1) ∧ ∃ ω₁, B.trial ω₁ (w x.1) = .accept x.2)
    {T' : Finset ℕ} {Y : ZMod N}
    (hf : (B.finish (acc.map fun x => (w x.1, x.2))).Supp (some (T', Y))) :
    let T := (T'.filter (· < acc.length)).image fun i => (acc.getD i d).1
    T.Nonempty ∧ IsUnit Y ∧ Y ^ 2 = ∏ m ∈ T, w m ∧ ∀ m ∈ T, IsUnit (w m) := by
  intro T
  obtain ⟨hne, hlt, hY, hsq⟩ := hfin.sound (acc.map fun x => (w x.1, x.2))
    (by simp [hlen]) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hval y hy) T' Y hf
  have hfilt : T'.filter (· < acc.length) = T' := by
    rw [filter_true_of_mem]; intro i hi; rw [hlen]; exact hlt i hi
  have hT : T = T'.image fun i => (acc.getD i d).1 := by simp only [T, hfilt]
  have hget : ∀ i (hi : i ∈ T'), (acc.getD i d) = acc[i]'(hlen ▸ hlt i hi) := by
    intro i hi; rw [List.getD_eq_getElem]
  refine ⟨?_, hY, ?_, ?_⟩
  · rw [hT]; exact hne.image _
  · rw [hT, prod_image]
    · refine hsq.trans (prod_congr rfl fun i hi => ?_)
      have hi' : i < acc.length := hlen ▸ hlt i hi
      rw [List.getD_eq_getElem _ _ (by simpa using hi'), hget i hi]
      simp
    · intro i hi j hj hij
      have hi' : i < acc.length := hlen ▸ hlt i hi
      have hj' : j < acc.length := hlen ▸ hlt j hj
      simp only at hij
      rw [hget i hi, hget j hj] at hij
      have := (List.Nodup.getElem_inj_iff hnd (i := i) (j := j)
        (hi := by simpa using hi') (hj := by simpa using hj')).1 (by simpa using hij)
      exact this
  · intro m hm
    rw [hT] at hm
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hm
    rw [hget i hi]
    exact (hval _ (List.getElem_mem _)).1

theorem scan_rel_spec [NeZero N] (hfin : B.FinishSpec) (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N) :
    ∀ (ms : List (Fin M)) (acc : List (Fin M × B.Rel)), ms.Nodup →
      (∀ m ∈ ms, m ∉ acc.map Prod.fst) → (acc.map Prod.fst).Nodup →
      (∀ x ∈ acc, IsUnit (w x.1) ∧ ∃ ω₁, B.trial ω₁ (w x.1) = .accept x.2) →
      ∀ T Y, (B.scan ω w ms acc).Supp (.rel T Y) →
        T.Nonempty ∧ IsUnit Y ∧ Y ^ 2 = ∏ m ∈ T, w m ∧ ∀ m ∈ T, IsUnit (w m) := by
  intro ms
  induction ms with
  | nil =>
    intro acc _ _ _ _ T Y h
    simp only [scan, Dist.supp_pure_iff] at h
    cases h
  | cons m ms ih =>
    intro acc hnd hdis hacc hval T Y h
    have hnd' := (List.nodup_cons.1 hnd)
    unfold scan at h
    split_ifs at h with h1
    · simp only [Dist.supp_pure_iff] at h; cases h
    have hu : IsUnit (w m) := isUnit_of_gcd_val (not_not.1 h1)
    split at h
    · simp only [Dist.supp_pure_iff] at h; cases h
    · exact ih acc hnd'.2 (fun m' hm' => hdis m' (List.mem_cons_of_mem _ hm')) hacc hval T Y h
    · rename_i r hr
      have hacc' : ((acc ++ [(m, r)]).map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hacc, by simp, ?_⟩
        intro a ha b hb
        simp at hb; subst hb
        intro hab; subst hab
        exact hdis a (List.mem_cons_self) ha
      have hval' : ∀ x ∈ acc ++ [(m, r)], IsUnit (w x.1) ∧
          ∃ ω₁, B.trial ω₁ (w x.1) = .accept x.2 := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hval x hx
        · simp at hx; subst hx; exact ⟨hu, _, hr⟩
      dsimp only at h
      split_ifs at h with hlen
      · obtain ⟨o, ho, hoe⟩ := Dist.supp_map_iff.1 h
        cases o with
        | none => simp only [finOut] at hoe; cases hoe
        | some TY =>
          obtain ⟨T', Y'⟩ := TY
          simp only [finOut, BOut.rel.injEq] at hoe
          obtain ⟨rfl, rfl⟩ := hoe
          exact B.rel_spec_of_list hfin w _ _ hlen hacc' hval' ho
      · refine ih _ hnd'.2 ?_ hacc' hval' T Y h
        intro m' hm' hmem
        rw [List.map_append, List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · exact hdis m' (List.mem_cons_of_mem _ hm') hmem
        · simp at hmem; subst hmem; exact hnd'.1 hm'

theorem run_rel_spec [NeZero N] (hfin : B.FinishSpec) (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N)
    {T : Finset (Fin M)} {Y : ZMod N} (h : (B.run ω w).Supp (.rel T Y)) :
    T.Nonempty ∧ IsUnit Y ∧ Y ^ 2 = ∏ m ∈ T, w m ∧ ∀ m ∈ T, IsUnit (w m) :=
  B.scan_rel_spec hfin ω w _ [] (List.nodup_finRange M) (by simp) (by simp) (by simp) T Y h

/-- Encode a nonzero residue as a draw in `{1, …, N−1}`. -/
def code (hN : 1 < N) (u : ZMod N) : Fin (N - 1) :=
  ⟨u.val - 1, by have : NeZero N := ⟨by omega⟩; have := ZMod.val_lt u; omega⟩

theorem zval_code (hN : 1 < N) {u : ZMod N} (hu : u ≠ 0) :
    (((code hN u : ℕ) + 1 : ℕ) : ZMod N) = u := by
  have : NeZero N := ⟨by omega⟩
  have h0 : u.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  simp only [code]
  rw [show u.val - 1 + 1 = u.val by omega, ZMod.natCast_zmod_val]

theorem code_zval (hN : 1 < N) (k : Fin (N - 1)) : code hN (((k : ℕ) + 1 : ℕ) : ZMod N) = k := by
  have : NeZero N := ⟨by omega⟩
  ext
  simp only [code]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := k.2; omega)]
  omega

/-- Multiply draw `m₀` by `η`. -/
def twistF (hN : 1 < N) (m₀ : Fin M) (η : ZMod N) (z : Fin M → Fin (N - 1)) :
    Fin M → Fin (N - 1) :=
  Function.update z m₀ (code hN (η * (zval z m₀ : ZMod N)))

theorem zval_twistF (hN : 1 < N) (m₀ : Fin M) {η : ZMod N} (z : Fin M → Fin (N - 1))
    (hne : η * (zval z m₀ : ZMod N) ≠ 0) (m : Fin M) :
    ((zval (twistF hN m₀ η z) m : ℕ) : ZMod N) =
      if m = m₀ then η * (zval z m₀ : ZMod N) else (zval z m : ZMod N) := by
  by_cases h : m = m₀
  · subst h; simp only [↓reduceIte, zval, twistF, Function.update_self]
    exact zval_code hN hne
  · simp [zval, twistF, h]

theorem twistF_twistF (hN : 1 < N) (m₀ : Fin M) {η : ZMod N} (hη : η ^ 2 = 1)
    (z : Fin M → Fin (N - 1)) (hne : η * (zval z m₀ : ZMod N) ≠ 0) :
    twistF hN m₀ η (twistF hN m₀ η z) = z := by
  funext m
  by_cases h : m = m₀
  · subst h
    have e := zval_twistF hN m z hne m
    simp only [↓reduceIte] at e
    simp only [twistF, Function.update_self] at e ⊢
    rw [e, ← mul_assoc, ← sq, hη, one_mul]
    exact code_zval hN (z m)
  · simp [twistF, h]

theorem scan_valid (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N) :
    ∀ (ms : List (Fin M)) (acc : List (Fin M × B.Rel)), (B.scan ω w ms acc).Valid := by
  intro ms
  induction ms with
  | nil => intro acc; exact Dist.valid_pure _
  | cons m ms ih =>
    intro acc
    unfold scan
    split_ifs with h1
    · exact Dist.valid_pure _
    split
    · exact Dist.valid_pure _
    · exact ih acc
    · dsimp only
      split_ifs
      · exact Dist.valid_map _ (B.finish_valid _)
      · exact ih _

theorem run_valid (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N) : (B.run ω w).Valid :=
  B.scan_valid ω w _ _

/-- **T6.3 step 5 (Dixon)** (PDF p. 48), a variant of `dixon_fruitfulness_prob`
for draws in `{1, …, N−1}` instead of `G_N`, with the finisher randomized. Fix `ω`, `T ≠ ∅`, `Y`.
Let `q(z)` be the probability that the collector outputs `rel T Y` (it depends on `z` only through
`w = z²`, hence is invariant under the twists). Among the draws `z` with `q(z) ≠ 0` (all `z_m`,
`m ∈ T`, are units), at least half of the `q`-mass gives a proper `gcd(∏_T z − Y, N)` when
`ω(N) ≥ 2`: twisting `z_{m₀}` (`m₀ ∈ T`) by `η ∈ μ₂` fixes `w` and `q`. The bound holds for every
`(T, Y)`, so it is independent of the finisher's choice.

Generalised (2026-11-28, randomized finisher) — weighted by `q` instead of counted. -/
theorem step_dixon (hN : Odd N) (hk : 2 ≤ N.primeFactors.card) (hfin : B.FinishSpec)
    (ω : Fin M → B.Ω₁) (T : Finset (Fin M)) (Y : ZMod N) :
    ∑ z : Fin M → Fin (N - 1),
        (B.run ω (fun m => ((zval z m : ZMod N)) ^ 2)).prob (· = BOut.rel T Y) ≤
      2 * ∑ z : Fin M → Fin (N - 1),
        (if Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N) then
          (B.run ω (fun m => ((zval z m : ZMod N)) ^ 2)).prob (· = BOut.rel T Y) else 0) := by
  classical
  have h1 : 1 < N := by
    by_contra h
    interval_cases N <;> simp at hk
  have : NeZero N := ⟨by omega⟩
  have : Fact (1 < N) := ⟨h1⟩
  set q : (Fin M → Fin (N - 1)) → ℝ := fun z =>
    (B.run ω (fun m => ((zval z m : ZMod N)) ^ 2)).prob (· = BOut.rel T Y) with hqdef
  set A := univ.filter fun z : Fin M → Fin (N - 1) =>
      (B.run ω (fun m => ((zval z m : ZMod N)) ^ 2)).Supp (.rel T Y) with hAdef
  have hq0 : ∀ z, 0 ≤ q z := fun z =>
    Dist.prob_nonneg (B.run_valid ω _).1 _
  have hqA : ∀ z, q z ≠ 0 → z ∈ A := by
    intro z hz
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    by_contra h
    exact hz (Dist.prob_eq_zero_of_not_supp h)
  show ∑ z, q z ≤ 2 * ∑ z, (if Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N)
    then q z else 0)
  rw [← sum_filter_of_ne (s := univ) (p := fun z => z ∈ A) (f := q) (fun z _ hz => hqA z hz)]
  rw [← sum_filter_of_ne (s := univ) (p := fun z => z ∈ A) (fun z _ hz => hqA z (by
    intro h0; apply hz; simp [h0]))]
  have e1 : univ.filter (fun z => z ∈ A) = A := by ext z; simp
  rw [e1, ← sum_filter]
  rcases A.eq_empty_or_nonempty with hA | ⟨z₀, hz₀⟩
  · rw [hA]; simp
  have hspec : ∀ z ∈ A, T.Nonempty ∧ IsUnit Y ∧
      Y ^ 2 = ∏ m ∈ T, ((zval z m : ZMod N)) ^ 2 ∧ ∀ m ∈ T, IsUnit ((zval z m : ZMod N)) := by
    intro z hz
    obtain ⟨a, b, c, d⟩ := B.run_rel_spec hfin ω _ (mem_filter.1 hz).2
    exact ⟨a, b, c, fun m hm => (isUnit_pow_iff (by norm_num)).1 (d m hm)⟩
  obtain ⟨m₀, hm₀⟩ := (hspec z₀ hz₀).1
  have hY : IsUnit Y := (hspec z₀ hz₀).2.1
  set Yi : ZMod N := ((hY.unit⁻¹ : (ZMod N)ˣ) : ZMod N) with hYi
  have hYYi : Y * Yi = 1 := by rw [hYi]; exact hY.mul_val_inv
  set Z : (Fin M → Fin (N - 1)) → ZMod N := fun z => ∏ m ∈ T, (zval z m : ZMod N) with hZ
  set ε : (Fin M → Fin (N - 1)) → ZMod N := fun z => Z z * Yi with hε
  set S : Finset (ZMod N) := univ.filter fun x => x ^ 2 = 1 with hSdef
  have hScard : S.card = 2 ^ N.primeFactors.card := by
    rw [← card_sqrt_one N hN, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hZsq : ∀ z ∈ A, Z z ^ 2 = Y ^ 2 := by
    intro z hz; rw [(hspec z hz).2.2.1, hZ]; simp only; rw [prod_pow]
  have hεS : ∀ z ∈ A, ε z ∈ S := by
    intro z hz
    simp only [hSdef, mem_filter, mem_univ, true_and, hε]
    rw [mul_pow, hZsq z hz, ← mul_pow, hYYi, one_pow]
  have hηu : ∀ η ∈ S, IsUnit η := fun η hη =>
    IsUnit.of_mul_eq_one η (by rw [← sq]; exact (mem_filter.1 hη).2)
  have hne : ∀ η ∈ S, ∀ z ∈ A, η * (zval z m₀ : ZMod N) ≠ 0 := fun η hη z hz =>
    ((hηu η hη).mul ((hspec z hz).2.2.2 m₀ hm₀)).ne_zero
  have hsqtw : ∀ η ∈ S, ∀ z ∈ A, (fun m => ((zval (twistF h1 m₀ η z) m : ZMod N)) ^ 2) =
      fun m => ((zval z m : ZMod N)) ^ 2 := by
    intro η hη z hz; funext m
    rw [zval_twistF h1 m₀ z (hne η hη z hz)]
    split_ifs with h
    · subst h; rw [mul_pow, (mem_filter.1 hη).2, one_mul]
    · rfl
  have hAtw : ∀ η ∈ S, ∀ z ∈ A, twistF h1 m₀ η z ∈ A := by
    intro η hη z hz
    simp only [hAdef, mem_filter, mem_univ, true_and] at hz ⊢
    rw [hsqtw η hη z (by simpa [hAdef] using hz)]; exact hz
  have hqtw : ∀ η ∈ S, ∀ z ∈ A, q (twistF h1 m₀ η z) = q z := by
    intro η hη z hz
    simp only [hqdef]
    rw [hsqtw η hη z hz]
  have hεtw : ∀ η ∈ S, ∀ z ∈ A, ε (twistF h1 m₀ η z) = η * ε z := by
    intro η hη z hz
    simp only [hε, hZ]
    rw [prod_congr rfl fun m _ => zval_twistF h1 m₀ z (hne η hη z hz) m,
      ← mul_prod_erase T _ hm₀, ← mul_prod_erase T (fun m => (zval z m : ZMod N)) hm₀]
    simp only [↓reduceIte]
    rw [prod_congr rfl fun m hm => ite_eq_right_iff.2 fun h => absurd h (ne_of_mem_erase hm)]
    ring
  -- all fibres over `S` have the same `q`-mass
  set c := ∑ z ∈ A.filter (fun z => ε z = 1), q z with hc
  have hfib : ∀ η ∈ S, ∑ z ∈ A.filter (fun z => ε z = η), q z = c := by
    intro η hη
    have hη2 : η * η = 1 := by rw [← sq]; exact (mem_filter.1 hη).2
    symm
    refine sum_nbij' (twistF h1 m₀ η) (twistF h1 m₀ η) ?_ ?_ ?_ ?_ ?_
    · intro z hz
      simp only [mem_filter] at hz ⊢
      exact ⟨hAtw η hη z hz.1, by rw [hεtw η hη z hz.1, hz.2, mul_one]⟩
    · intro z hz
      simp only [mem_filter] at hz ⊢
      exact ⟨hAtw η hη z hz.1, by rw [hεtw η hη z hz.1, hz.2, hη2]⟩
    · intro z hz
      simp only [mem_filter] at hz
      exact twistF_twistF h1 m₀ (mem_filter.1 hη).2 z (hne η hη z hz.1)
    · intro z hz
      simp only [mem_filter] at hz
      exact twistF_twistF h1 m₀ (mem_filter.1 hη).2 z (hne η hη z hz.1)
    · intro z hz
      simp only [mem_filter] at hz
      exact (hqtw η hη z hz.1).symm
  have hAcard : ∑ z ∈ A, q z = S.card * c := by
    rw [← sum_fiberwise_of_maps_to (s := A) (t := S) (g := ε) (fun z hz => hεS z hz)]
    rw [sum_congr rfl hfib]
    simp
  -- non-splitting ↔ `ε ∈ {1, −1}`
  have h1S : (1 : ZMod N) ∈ S := by simp [hSdef]
  have hm1S : (-1 : ZMod N) ∈ S := by simp [hSdef]
  have hne1 : (-1 : ZMod N) ≠ 1 := neg_one_ne_one_of_odd hN h1
  have hsplit : ∀ z ∈ A, Proper N (Nat.gcd (Z z - Y).val N) ↔ ¬ (ε z = 1 ∨ ε z = -1) := by
    intro z hz
    have hZu : IsUnit (Z z) := by
      have := (isUnit_pow_iff (n := 2) (by norm_num)).2 hY
      rw [← hZsq z hz] at this
      exact (isUnit_pow_iff (by norm_num)).1 this
    have hsq : ((hZu.unit : (ZMod N)ˣ) : ZMod N) ^ 2 = ((hY.unit : (ZMod N)ˣ) : ZMod N) ^ 2 := by
      simp only [IsUnit.unit_spec]; exact hZsq z hz
    have key := split_iff hN h1 hY.unit hZu.unit hsq
    simp only [IsUnit.unit_spec] at key
    have hP : Proper N (Nat.gcd (Z z - Y).val N) ↔ Splits N (Z z) Y :=
      ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Nat.gcd_dvd_right _ _⟩⟩
    rw [hP, key]
    have e1 : hZu.unit = hY.unit ↔ ε z = 1 := by
      rw [Units.ext_iff]; simp only [IsUnit.unit_spec, hε]
      constructor
      · intro h; rw [h, hYYi]
      · intro h
        calc Z z = Z z * Yi * Y := by rw [mul_assoc, mul_comm Yi, hYYi, mul_one]
          _ = Y := by rw [h, one_mul]
    have e2 : hZu.unit = -hY.unit ↔ ε z = -1 := by
      rw [Units.ext_iff]; simp only [IsUnit.unit_spec, Units.val_neg, hε]
      constructor
      · intro h; rw [h, neg_mul, hYYi]
      · intro h
        calc Z z = Z z * Yi * Y := by rw [mul_assoc, mul_comm Yi, hYYi, mul_one]
          _ = -Y := by rw [h, neg_one_mul]
    rw [ne_eq, ne_eq, e1, e2]; tauto
  have hbad : ∑ z ∈ A.filter (fun z => ¬ Proper N (Nat.gcd (Z z - Y).val N)), q z = 2 * c := by
    have : (A.filter fun z => ¬ Proper N (Nat.gcd (Z z - Y).val N)) =
        (A.filter fun z => ε z = 1) ∪ (A.filter fun z => ε z = -1) := by
      ext z
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hz, h⟩
        have := (not_congr (hsplit z hz)).1 h
        push Not at this
        tauto
      · rintro (⟨hz, h⟩ | ⟨hz, h⟩)
        · exact ⟨hz, fun hp => (hsplit z hz).1 hp (Or.inl h)⟩
        · exact ⟨hz, fun hp => (hsplit z hz).1 hp (Or.inr h)⟩
    rw [this, sum_union, hfib (-1) hm1S]
    · ring
    · rw [disjoint_filter]; intro z _ h h'; rw [h] at h'; exact hne1 h'.symm
  have hsum := sum_filter_add_sum_filter_not (s := A)
    (fun z => Proper N (Nat.gcd (Z z - Y).val N)) q
  have h4 : 4 ≤ S.card := by
    rw [hScard]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hk
  have h4' : (4 : ℝ) ≤ S.card := by exact_mod_cast h4
  have hc0 : 0 ≤ c := sum_nonneg fun z _ => hq0 z
  have : 4 * c ≤ ∑ z ∈ A, q z := by
    rw [hAcard]; exact mul_le_mul_of_nonneg_right h4' hc0
  show ∑ z ∈ A, q z ≤ 2 * ∑ z ∈ A.filter (fun z => Proper N (Nat.gcd (Z z - Y).val N)), q z
  linarith


open Classical in
/-- A trial index hits: a non-unit `w`, or a hit of the trial. -/
def IdxHit (ω₁ : B.Ω₁) (w : ZMod N) : Prop :=
  Nat.gcd w.val N ≠ 1 ∨ B.Hit (B.trial ω₁ w)

open Classical in
theorem scan_ne_fail [NeZero N] (hfin : B.FinishSpec) (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N) :
    ∀ (ms : List (Fin M)) (acc : List (Fin M × B.Rel)),
      (∀ x ∈ acc, IsUnit (w x.1) ∧ ∃ ω₁, B.trial ω₁ (w x.1) = .accept x.2) →
      acc.length < B.R → B.R ≤ acc.length + (ms.filter fun m => B.IdxHit (ω m) (w m)).length →
      ∀ o, (B.scan ω w ms acc).Supp o → o ≠ .fail := by
  intro ms
  induction ms with
  | nil => intro acc _ h1 h2; simp at h2; exfalso; omega
  | cons m ms ih =>
    intro acc hval hlt hcnt
    unfold scan
    split_ifs with h1
    · intro o ho; simp only [Dist.supp_pure_iff] at ho; subst ho; simp
    have hu : IsUnit (w m) := isUnit_of_gcd_val (not_not.1 h1)
    split
    · intro o ho; simp only [Dist.supp_pure_iff] at ho; subst ho; simp
    · rename_i hr
      refine ih acc hval hlt ?_
      have : ¬ B.IdxHit (ω m) (w m) := by
        simp only [IdxHit, hr, Hit, TrialOut.IsHit]; tauto
      simpa [List.filter_cons, this] using hcnt
    · rename_i r hr
      have hval' : ∀ x ∈ acc ++ [(m, r)], IsUnit (w x.1) ∧
          ∃ ω₁, B.trial ω₁ (w x.1) = .accept x.2 := by
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact hval x hx
        · simp at hx; subst hx; exact ⟨hu, _, hr⟩
      dsimp only
      split_ifs with hlen
      · intro o ho
        obtain ⟨x, hx, rfl⟩ := Dist.supp_map_iff.1 ho
        have hs := hfin.complete ((acc ++ [(m, r)]).map fun x => (w x.1, x.2))
          (by simp at hlen ⊢; omega) (by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
            exact hval' y hy) x hx
        cases x with
        | none => simp at hs
        | some TY => obtain ⟨T, Y⟩ := TY; simp [finOut]
      · have hh : B.IdxHit (ω m) (w m) := Or.inr (by simp [Hit, hr, TrialOut.IsHit])
        refine ih _ hval' ?_ ?_
        · simp at hlen ⊢; omega
        · simp [hh] at hcnt ⊢; omega

open Classical in
theorem p_le_one_of_trialRate [NeZero N] {p : ℝ} (hrate : B.TrialRate p) : p ≤ 1 := by
  have hpos : (0 : ℝ) < Fintype.card (ZMod N)ˣ := by exact_mod_cast Fintype.card_pos
  have hle : ∑ t : (ZMod N)ˣ, ∑ ω₁, B.ρ ω₁ *
      (if B.Hit (B.trial ω₁ ((t ^ 2 : (ZMod N)ˣ) : ZMod N)) then (1 : ℝ) else 0) ≤
      Fintype.card (ZMod N)ˣ := by
    calc _ ≤ ∑ t : (ZMod N)ˣ, ∑ ω₁, B.ρ ω₁ := by
          refine sum_le_sum fun t _ => sum_le_sum fun ω₁ _ => ?_
          have := B.ρ_nonneg ω₁
          split_ifs <;> linarith
      _ = Fintype.card (ZMod N)ˣ := by simp [B.ρ_sum]
  have := hrate.trans hle
  unfold TrialRate at hrate
  nlinarith

open Classical in
/-- The per-index hit mass is `≥ p`. -/
theorem hit_mass [NeZero N] (hN : 1 < N) {p : ℝ} (hrate : B.TrialRate p) :
    p ≤ ∑ a : B.Ω₁ × Fin (N - 1),
      if B.IdxHit a.1 ((((a.2 : ℕ) + 1 : ℕ) : ZMod N) ^ 2) then B.ρ a.1 / ((N : ℝ) - 1) else 0 := by
  have hp1 := B.p_le_one_of_trialRate hrate
  have : Fact (1 < N) := ⟨hN⟩
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    linarith
  set zv : Fin (N - 1) → ZMod N := fun z => (((z : ℕ) + 1 : ℕ) : ZMod N) with hzv
  set G : Fin (N - 1) → ℝ := fun z => ∑ ω₁, if B.IdxHit ω₁ (zv z ^ 2) then B.ρ ω₁ else 0
  have hsum : (∑ a : B.Ω₁ × Fin (N - 1),
      if B.IdxHit a.1 (zv a.2 ^ 2) then B.ρ a.1 / ((N : ℝ) - 1) else 0) =
      (∑ z, G z) / ((N : ℝ) - 1) := by
    rw [Fintype.sum_prod_type, sum_comm, sum_div]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_div]; exact sum_congr rfl fun ω₁ _ => by split_ifs <;> simp
  show p ≤ ∑ a : B.Ω₁ × Fin (N - 1),
      if B.IdxHit a.1 (zv a.2 ^ 2) then B.ρ a.1 / ((N : ℝ) - 1) else 0
  rw [hsum, le_div_iff₀ hN1]
  set U := univ.filter fun z : Fin (N - 1) => IsUnit (zv z) with hU
  -- units ↔ `U`
  have hcode : ∀ t : (ZMod N)ˣ, zv (code hN t) = t := fun t => zval_code hN t.ne_zero
  have hbij : ∀ (K : ZMod N → ℝ), ∑ t : (ZMod N)ˣ, K t = ∑ z ∈ U, K (zv z) := by
    intro K
    refine sum_bij' (fun t _ => code hN t) (fun z hz => (mem_filter.1 hz).2.unit)
      (fun t _ => ?_) (fun z _ => mem_univ _) (fun t _ => ?_) (fun z hz => ?_) (fun t _ => ?_)
    · simp only [hU, mem_filter, mem_univ, true_and]; rw [hcode]; exact t.isUnit
    · ext; simp [hcode]
    · simp only [IsUnit.unit_spec]; exact code_zval hN z
    · rw [hcode]
  have hUcard : (U.card : ℝ) = Fintype.card (ZMod N)ˣ := by
    have := hbij (fun _ => 1)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at this; exact this.symm
  have hcompl : (U.card : ℝ) + (univ.filter fun z => ¬ IsUnit (zv z)).card = (N : ℝ) - 1 := by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin (N - 1))))
      (fun z => IsUnit (zv z))
    rw [card_univ, Fintype.card_fin] at this
    have h' : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    have h3 : ((U.card + (univ.filter fun z => ¬ IsUnit (zv z)).card : ℕ) : ℝ) =
        ((N - 1 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at h3; linarith
  -- `G ≥ 1` off `U`, `G ≥ H` on `U`
  have hGnon : ∀ z, ¬ IsUnit (zv z) → G z = 1 := by
    intro z hz
    have : ∀ ω₁, B.IdxHit ω₁ (zv z ^ 2) := by
      intro ω₁; left; intro h
      exact hz ((isUnit_pow_iff (by norm_num)).1 (isUnit_of_gcd_val h))
    simp only [G, this, ↓reduceIte, B.ρ_sum]
  have hGu : ∀ z, IsUnit (zv z) → ∑ ω₁, B.ρ ω₁ *
      (if B.Hit (B.trial ω₁ (zv z ^ 2)) then (1 : ℝ) else 0) ≤ G z := by
    intro z _
    refine sum_le_sum fun ω₁ _ => ?_
    have := B.ρ_nonneg ω₁
    by_cases h : B.Hit (B.trial ω₁ (zv z ^ 2))
    · have : B.IdxHit ω₁ (zv z ^ 2) := Or.inr h
      simp [h, this]
    · simp only [h, ↓reduceIte, mul_zero]; split_ifs <;> linarith
  have hrate' := hrate
  unfold TrialRate at hrate'
  simp only [Units.val_pow_eq_pow_val] at hrate'
  rw [hbij (fun w => ∑ ω₁, B.ρ ω₁ * (if B.Hit (B.trial ω₁ (w ^ 2)) then (1 : ℝ) else 0))]
    at hrate'
  · rw [← hUcard] at hrate'
    have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin (N - 1)))
      (fun z => IsUnit (zv z)) G
    have h1 : ∑ z ∈ U, ∑ ω₁, B.ρ ω₁ * (if B.Hit (B.trial ω₁ (zv z ^ 2)) then (1 : ℝ) else 0)
        ≤ ∑ z ∈ U, G z := sum_le_sum fun z hz => hGu z (mem_filter.1 hz).2
    have h2 : ∑ z ∈ univ.filter (fun z => ¬ IsUnit (zv z)), G z =
        (univ.filter fun z => ¬ IsUnit (zv z)).card := by
      rw [sum_congr rfl fun z hz => hGnon z (mem_filter.1 hz).2]; simp
    have hp0 : 0 ≤ ((univ.filter fun z => ¬ IsUnit (zv z)).card : ℝ) := by positivity
    rw [← hcompl]
    nlinarith

theorem card_filter_univ_eq_length {M : ℕ} (p : Fin M → Prop) [DecidablePred p] :
    (univ.filter p).card = ((List.finRange M).filter fun m => decide (p m)).length := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
  congr 1; ext; simp

/-- **T6.3 step 3 (count)** (PDF p. 47). Trial indices are i.i.d.; index `m` hits
when `z_m` is not a unit, or `z_m` is a unit and the trial hits (probability `≥ p` since `z_m²` is
then distributed as `t²`, `t ∼ Unif(G_N)`). If `16 R ≤ M p` and `R ≥ 8`, Chebyshev gives
`Pr[#hits < R] ≤ 16/(15² R) < 1/100`; when `#hits ≥ R` the run is informative (the first hit
that is not an accept ends it, and otherwise `R` accepts reach `finish`). -/
theorem step_count [NeZero N] (hN : 1 < N) (p : ℝ) (hp : 0 < p) (hR : 8 ≤ B.R)
    (hrate : B.TrialRate p) (hfin : B.FinishSpec) (hM : 16 * (B.R : ℝ) ≤ M * p) :
    (99 / 100 : ℝ) * (N - 1) ^ M ≤ ∑ ω : Fin M → B.Ω₁, B.W ω *
      ∑ z : Fin M → Fin (N - 1), B.informMass ω z := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    linarith
  have hcastN : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  set π : B.Ω₁ × Fin (N - 1) → ℝ := fun a => B.ρ a.1 / ((N : ℝ) - 1) with hπ
  set E : B.Ω₁ × Fin (N - 1) → Prop :=
    fun a => B.IdxHit a.1 ((((a.2 : ℕ) + 1 : ℕ) : ZMod N) ^ 2) with hE
  have hπ0 : ∀ a, 0 ≤ π a := fun a => div_nonneg (B.ρ_nonneg _) hN1.le
  have hπ1 : ∑ a, π a = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hπ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hcastN]
    have : ∀ ω₁, ((N : ℝ) - 1) * (B.ρ ω₁ / ((N : ℝ) - 1)) = B.ρ ω₁ := fun ω₁ => by
      field_simp
    simp only [this, B.ρ_sum]
  have hq : p ≤ ∑ a, if E a then π a else 0 := B.hit_mass hN hrate
  have hbt := binomial_tail π hπ0 hπ1 E p hq M B.R hR hM
  -- `R` hits make the run informative
  have hinf : ∀ (ω : Fin M → B.Ω₁) (z : Fin M → Fin (N - 1)),
      B.R ≤ (univ.filter fun i => E (ω i, z i)).card → B.informMass ω z = 1 := by
    intro ω z h
    have hne := B.scan_ne_fail hfin ω (fun m => ((zval z m : ZMod N)) ^ 2) (List.finRange M) []
      (by simp) (by simp; omega) (by
        simp only [List.length_nil, zero_add]
        rw [← card_filter_univ_eq_length]; exact h)
    unfold informMass Dist.prob
    have hv := B.run_valid ω (fun m => ((zval z m : ZMod N)) ^ 2)
    rw [Dist.expect_congr (ψ := fun _ => 1) (fun a ha => by
      have := hne a ha; simp [this])]
    exact hv.2
  -- transfer
  have hle : ∑ x : Fin M → B.Ω₁ × Fin (N - 1), (∏ i, π (x i)) *
      (if B.R ≤ (univ.filter fun i => E (x i)).card then (1 : ℝ) else 0) ≤
      ∑ x : Fin M → B.Ω₁ × Fin (N - 1), (∏ i, π (x i)) *
      B.informMass (fun i => (x i).1) (fun i => (x i).2) := by
    refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hπ0 _)
    split_ifs with h1
    · exact (hinf _ _ h1).ge
    · exact Dist.prob_nonneg (B.run_valid _ _).1 _
  have heq : ∑ x : Fin M → B.Ω₁ × Fin (N - 1), (∏ i, π (x i)) *
      B.informMass (fun i => (x i).1) (fun i => (x i).2) =
      (∑ ω : Fin M → B.Ω₁, B.W ω *
        ∑ z : Fin M → Fin (N - 1), B.informMass ω z) /
        ((N : ℝ) - 1) ^ M := by
    rw [← Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin M) (fun _ => B.Ω₁)
      (fun _ => Fin (N - 1))).symm _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type, sum_div]
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun z _ => ?_
    simp only [hπ, Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk, prod_div_distrib,
      prod_const, card_univ, Fintype.card_fin, W]
    ring
  have hpow : (0 : ℝ) < ((N : ℝ) - 1) ^ M := pow_pos hN1 M
  rw [heq, le_div_iff₀ hpow] at hle
  linarith [mul_le_mul_of_nonneg_right hbt hpow.le]

/-- A trial split comes from some trial; a `nonunit` output has `gcd(w_m, N) ≠ 1`. -/
theorem scan_split_or_nonunit (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N) :
    ∀ (ms : List (Fin M)) (acc : List (Fin M × B.Rel)),
      (∀ d, (B.scan ω w ms acc).Supp (.split d) → ∃ m, B.trial (ω m) (w m) = .split d) ∧
      (∀ m, (B.scan ω w ms acc).Supp (.nonunit m) → Nat.gcd (w m).val N ≠ 1) := by
  intro ms
  induction ms with
  | nil => intro acc; simp [scan, Dist.supp_pure_iff]
  | cons m ms ih =>
    intro acc
    constructor
    · intro d h
      unfold scan at h
      split_ifs at h with h1
      · simp only [Dist.supp_pure_iff] at h; cases h
      split at h
      · rename_i d' hd
        simp only [Dist.supp_pure_iff, BOut.split.injEq] at h
        subst h; exact ⟨m, hd⟩
      · exact (ih acc).1 d h
      · dsimp only at h; split_ifs at h
        · obtain ⟨o, -, ho⟩ := Dist.supp_map_iff.1 h
          cases o with
          | none => simp [finOut] at ho
          | some TY => obtain ⟨T, Y⟩ := TY; simp [finOut] at ho
        · exact (ih _).1 d h
    · intro m' h
      unfold scan at h
      split_ifs at h with h1
      · simp only [Dist.supp_pure_iff, BOut.nonunit.injEq] at h; subst h; exact h1
      split at h
      · simp only [Dist.supp_pure_iff] at h; cases h
      · exact (ih acc).2 m' h
      · dsimp only at h; split_ifs at h
        · obtain ⟨o, -, ho⟩ := Dist.supp_map_iff.1 h
          cases o with
          | none => simp [finOut] at ho
          | some TY => obtain ⟨T, Y⟩ := TY; simp [finOut] at ho
        · exact (ih _).2 m' h

/-- **T6.3 step (direct splits)**: trial splits are proper (verified), and a non-unit `w_m`
gives `1 < gcd(z_m, N) < N` since `1 ≤ z_m ≤ N − 1`. -/
theorem step_direct (hN : 1 < N) (hsp : B.SplitsProper) (ω : Fin M → B.Ω₁)
    (z : Fin M → Fin (N - 1)) :
    (∀ d, (B.run ω (fun m => ((zval z m : ZMod N)) ^ 2)).Supp (.split d) → Proper N d) ∧
    (∀ m, (B.run ω (fun m => ((zval z m : ZMod N)) ^ 2)).Supp (.nonunit m) →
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


theorem outcome_valid (ω : Fin M → B.Ω₁) (z : Fin M → Fin (N - 1)) : (B.outcome ω z).Valid :=
  Dist.valid_map _ (B.run_valid _ _)

/-- **T6.3 core** (Steps 3–5 for a good setup): success probability `≥ (99/100)·(1/2)`.

Generalised (2026-11-28, randomized finisher): the bound is uniform over the finisher's answer
(`step_dixon` holds for every `(T, Y)`), so it survives integrating over the finisher's coins. -/
theorem blind_success [NeZero N] (hN : Odd N) (h1 : 1 < N) (hk : 2 ≤ N.primeFactors.card)
    (p : ℝ) (hp : 0 < p) (hR : 8 ≤ B.R)
    (hsp : B.SplitsProper) (hrate : B.TrialRate p) (hfin : B.FinishSpec)
    (hM : 16 * (B.R : ℝ) ≤ M * p) :
    (99 / 100 : ℝ) * (1 / 2) ≤ B.success M := by
  -- per `ω`: informative mass is at most twice the successful mass
  have hper : ∀ ω : Fin M → B.Ω₁,
      ∑ z : Fin M → Fin (N - 1), B.informMass ω z ≤
        2 * ∑ z : Fin M → Fin (N - 1),
          (B.outcome ω z).prob fun o => ∃ d, o = some d ∧ Proper N d := by
    intro ω
    set D : (Fin M → Fin (N - 1)) → Dist (BOut N M) := fun z =>
      B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) with hD
    set S : Finset (BOut N M) :=
      univ.biUnion fun z => ((D z).atoms.map Prod.snd).toFinset with hS
    have hmem : ∀ z a, (D z).Supp a → a ∈ S := by
      rintro z a ⟨w, hw⟩
      simp only [hS, mem_biUnion, mem_univ, true_and, List.mem_toFinset, List.mem_map]
      exact ⟨z, (w, a), hw, rfl⟩
    have hq0 : ∀ z o, 0 ≤ (D z).prob (· = o) := fun z o =>
      Dist.prob_nonneg (B.run_valid ω _).1 _
    have e1 : ∀ z, B.informMass ω z =
        ∑ o ∈ S, if o ≠ BOut.fail then (D z).prob (· = o) else 0 :=
      fun z => by
        convert Dist.prob_eq_sum_ite (D z) S (hmem z) (fun o => o ≠ BOut.fail)
        rfl
    have e2 : ∀ z, (B.outcome ω z).prob (fun o => ∃ d, o = some d ∧ Proper N d) =
        ∑ o ∈ S, if (∃ d, toOut z o = some d ∧ Proper N d) then (D z).prob (· = o) else 0 := by
      intro z
      unfold outcome
      rw [Dist.prob_map]
      convert Dist.prob_eq_sum_ite (D z) S (hmem z) (fun o => ∃ d, toOut z o = some d ∧ Proper N d)
    have hper' : ∀ o ∈ S, ∑ z : Fin M → Fin (N - 1),
        (if o ≠ BOut.fail then (D z).prob (· = o) else 0) ≤
        2 * ∑ z : Fin M → Fin (N - 1),
          (if (∃ d, toOut z o = some d ∧ Proper N d) then (D z).prob (· = o) else 0) := by
      intro o _
      have hnn : 0 ≤ ∑ z : Fin M → Fin (N - 1),
          (if (∃ d, toOut z o = some d ∧ Proper N d) then (D z).prob (· = o) else 0) :=
        sum_nonneg fun z _ => by split_ifs; exacts [hq0 z o, le_refl _]
      cases o with
      | fail => simp only [ne_eq, not_true, ite_false, sum_const_zero]; linarith
      | split d =>
        rw [mul_sum]
        refine sum_le_sum fun z _ => ?_
        by_cases hs : (D z).Supp (.split d)
        · have hp := (step_direct B h1 hsp ω z).1 d hs
          have hg : ∃ d', toOut z (BOut.split d) = some d' ∧ Proper N d' := ⟨d, rfl, hp⟩
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, hg, ite_true]
          linarith [hq0 z (.split d)]
        · rw [Dist.prob_eq_zero_of_not_supp hs]; simp
      | nonunit m =>
        rw [mul_sum]
        refine sum_le_sum fun z _ => ?_
        by_cases hs : (D z).Supp (.nonunit m)
        · have hp := (step_direct B h1 hsp ω z).2 m hs
          have hg : ∃ d', toOut z (BOut.nonunit m) = some d' ∧ Proper N d' := ⟨_, rfl, hp⟩
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, hg, ite_true]
          linarith [hq0 z (.nonunit m)]
        · rw [Dist.prob_eq_zero_of_not_supp hs]; simp
      | rel T Y =>
        have hd := step_dixon B hN hk hfin ω T Y
        have hc : ∀ z : Fin M → Fin (N - 1), (∃ d, toOut z (BOut.rel T Y) = some d ∧ Proper N d) ↔
            Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N) := by
          intro z; simp [toOut]
        simp_rw [hc]
        simpa using hd
    calc ∑ z, B.informMass ω z
        = ∑ z, ∑ o ∈ S, if o ≠ BOut.fail then (D z).prob (· = o) else 0 :=
          sum_congr rfl fun z _ => e1 z
      _ = ∑ o ∈ S, ∑ z, if o ≠ BOut.fail then (D z).prob (· = o) else 0 := sum_comm
      _ ≤ ∑ o ∈ S, 2 * ∑ z,
          (if (∃ d, toOut z o = some d ∧ Proper N d) then (D z).prob (· = o) else 0) :=
          sum_le_sum hper'
      _ = 2 * ∑ z, (B.outcome ω z).prob (fun o => ∃ d, o = some d ∧ Proper N d) := by
          rw [← mul_sum, sum_congr rfl fun z _ => e2 z, sum_comm]
  -- sum over `ω`, weighted
  have htot : ∑ ω : Fin M → B.Ω₁, B.W ω * ∑ z : Fin M → Fin (N - 1), B.informMass ω z ≤
      2 * ∑ ω : Fin M → B.Ω₁, B.W ω * ∑ z : Fin M → Fin (N - 1),
        (B.outcome ω z).prob fun o => ∃ d, o = some d ∧ Proper N d := by
    rw [mul_sum]
    refine sum_le_sum fun ω _ => ?_
    have := mul_le_mul_of_nonneg_left (hper ω) (B.W_nonneg ω)
    linarith
  have hc := step_count B h1 p hp hR hrate hfin hM
  have hpos : (0 : ℝ) < ((N : ℝ) - 1) ^ M := by
    have : (1 : ℝ) < N := by exact_mod_cast h1
    have : (0 : ℝ) < (N : ℝ) - 1 := by linarith
    positivity
  unfold success
  have e : ∑ ω : Fin M → B.Ω₁, B.W ω *
      ((∑ z : Fin M → Fin (N - 1),
        (B.outcome ω z).prob fun o => ∃ d, o = some d ∧ Proper N d) / (N - 1) ^ M) =
      (∑ ω : Fin M → B.Ω₁, B.W ω *
        ∑ z : Fin M → Fin (N - 1),
          (B.outcome ω z).prob fun o => ∃ d, o = some d ∧ Proper N d) / (N - 1) ^ M := by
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
    (finish : List (ZMod N × Rel) → Dist (Option (Finset ℕ × ZMod N)))
    (hfinish : ∀ L, (finish L).Valid) (R : ℕ) : Blind N where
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
  finish_valid := hfinish
  R := R

theorem ofDist_marginal [NeZero N] (Rel : Type) [DecidableEq Rel]
    (law : ZMod N → Dist (TrialOut Rel)) (hlaw : ∀ w, (law w).Valid)
    (finish : List (ZMod N × Rel) → Dist (Option (Finset ℕ × ZMod N)))
    (hfinish : ∀ L, (finish L).Valid) (R : ℕ)
    (w₀ : ZMod N) (φ : TrialOut Rel → ℝ) :
    let B := ofDist Rel law hlaw finish hfinish R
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
    (finish : List (ZMod N × Rel) → Dist (Option (Finset ℕ × ZMod N)))
    (hfinish : ∀ L, (finish L).Valid) (R : ℕ) (p : ℝ)
    (h : p * Fintype.card (ZMod N)ˣ ≤
      ∑ t : (ZMod N)ˣ, (law ((t ^ 2 : (ZMod N)ˣ) : ZMod N)).prob TrialOut.IsHit) :
    (ofDist Rel law hlaw finish hfinish R).TrialRate p := by
  classical
  unfold TrialRate
  refine h.trans (le_of_eq (sum_congr rfl fun t _ => ?_))
  have := ofDist_marginal Rel law hlaw finish hfinish R ((t ^ 2 : (ZMod N)ˣ) : ZMod N)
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

/-- **T6.3 assembly** (PDF p. 48): if Steps 1–2 end in a proper early split or a good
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
        refine sum_nonneg fun ω _ => mul_nonneg (Blind.W_nonneg _ ω) (div_nonneg
          (sum_nonneg fun z _ => Dist.prob_nonneg ((Φ.blind σ).outcome_valid ω z).1 _) ?_)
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
