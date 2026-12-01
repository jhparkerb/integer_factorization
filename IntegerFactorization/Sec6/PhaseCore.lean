import IntegerFactorization.Dixon
import IntegerFactorization.Sec6.DrawCond
import IntegerFactorization.Prop23
import IntegerFactorization.Sec4.Level0
import IntegerFactorization.Sec6.Dist
import IntegerFactorization.Sec6.Binomial

/-!
# §6 Step 3, abstract layer: the outer phase as an experiment

Step 3 is first proved for an **abstract outer phase**, an ordinary Lean model of Definition 6.1
Steps 1–5 in which

* Steps 1–2 (setup: base pair, `h₀`, `c̃⁽¹⁾, c̃⁽²⁾`, factor bases, characters) are a law `setup` on
  `early d | restart | ok σ`;
* Step 3 is the *blind* collection: `M` draws `z_m` uniform in `{1, …, N−1}`; the collector
  sees only `w_m = z_m² mod N`, its own coins `ω_m ∈ Ω₁`, and the setup `σ`. Each trial on a
  unit `w_m` returns `split d`, `reject` or `accept rel`. Collection stops after `R` accepts;
* Steps 4–5 are `finish`, which from the `R` accepted `(w, rel)` pairs computes a nonempty subset
  `T` of positions and `Y` with `Y² = ∏_{i∈T} w_i`; then `gcd(∏_{T} z − Y, N)` is returned.

The Chebyshev + Dixon core of the paper's Step 3 (PDF pp. 47–48) is `step_dixon` (the Dixon
count) and `hit_mass` (the hit rate); the interface hypotheses (`TrialRate`, `FinishSpec`) are what
the concrete steps provide.

Deviation from the paper: the abstract phase draws exact uniforms; the capped draws of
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

/-! ### Skeleton steps of the core (PDF pp. 47–48) -/

open Classical

/-- Coins and draws that reach an informative output: a trial split, a non-unit, or `R` accepted
relations. -/
def Informative (x : (Fin M → B.Ω₁) × (Fin M → Fin (N - 1))) : Prop :=
  match B.run x.1 (fun m => ((zval x.2 m : ZMod N)) ^ 2) with
  | .fail => False
  | _ => True

theorem isUnit_of_gcd_val {N : ℕ} [NeZero N] {x : ZMod N} (h : Nat.gcd x.val N = 1) :
    IsUnit x := by
  have := (ZMod.isUnit_iff_coprime x.val N).2 h
  rwa [ZMod.natCast_zmod_val] at this

theorem rel_spec_of_list [NeZero N] (hfin : B.FinishSpec) (w : Fin M → ZMod N)
    (acc : List (Fin M × B.Rel)) (d : Fin M × B.Rel) (hlen : acc.length = B.R)
    (hnd : (acc.map Prod.fst).Nodup)
    (hval : ∀ x ∈ acc, IsUnit (w x.1) ∧ ∃ ω₁, B.trial ω₁ (w x.1) = .accept x.2)
    {T' : Finset ℕ} {Y : ZMod N}
    (hf : B.finish (acc.map fun x => (w x.1, x.2)) = some (T', Y)) :
    let T := (T'.filter (· < acc.length)).image fun i => (acc.getD i d).1
    T.Nonempty ∧ IsUnit Y ∧ Y ^ 2 = ∏ m ∈ T, w m ∧ ∀ m ∈ T, IsUnit (w m) := by
  intro T
  obtain ⟨T'', Y'', hf', hne, hlt, hY, hsq⟩ := hfin (acc.map fun x => (w x.1, x.2))
    (by simp [hlen]) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hval y hy)
  rw [hf] at hf'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hf')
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
      ∀ T Y, B.scan ω w ms acc = .rel T Y →
        T.Nonempty ∧ IsUnit Y ∧ Y ^ 2 = ∏ m ∈ T, w m ∧ ∀ m ∈ T, IsUnit (w m) := by
  intro ms
  induction ms with
  | nil => intro acc _ _ _ _ T Y h; simp [scan] at h
  | cons m ms ih =>
    intro acc hnd hdis hacc hval T Y h
    have hnd' := (List.nodup_cons.1 hnd)
    unfold scan at h
    split_ifs at h with h1
    have hu : IsUnit (w m) := isUnit_of_gcd_val (not_not.1 h1)
    split at h
    · cases h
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
      · split at h
        · rename_i T' Y' hf
          cases h
          exact B.rel_spec_of_list hfin w _ _ hlen hacc' hval' hf
        · cases h
      · refine ih _ hnd'.2 ?_ hacc' hval' T Y h
        intro m' hm' hmem
        rw [List.map_append, List.mem_append] at hmem
        rcases hmem with hmem | hmem
        · exact hdis m' (List.mem_cons_of_mem _ hm') hmem
        · simp at hmem; subst hmem; exact hnd'.1 hm'

theorem run_rel_spec [NeZero N] (hfin : B.FinishSpec) (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N)
    {T : Finset (Fin M)} {Y : ZMod N} (h : B.run ω w = .rel T Y) :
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

/-! ### Step 3 through Lemma 5.3 (PDF pp. 47–48) -/

/-- The collector reads the residues `w` only up to the first non-unit: if `w` and `w'` agree
before index `L` and both are non-units at `L` (or `L = M`), the scan of an increasing list of
indices gives the same output on both. -/
theorem scan_congr_prefix (ω : Fin M → B.Ω₁) {w w' : Fin M → ZMod N} {L : ℕ}
    (hlt : ∀ m : Fin M, (m : ℕ) < L → w m = w' m)
    (hat : ∀ m : Fin M, (m : ℕ) = L → Nat.gcd (w m).val N ≠ 1 ∧ Nat.gcd (w' m).val N ≠ 1) :
    ∀ (ms : List (Fin M)) (acc : List (Fin M × B.Rel)), ms.Pairwise (· < ·) →
      (∀ m ∈ ms, L < (m : ℕ) → ∃ m' ∈ ms, (m' : ℕ) = L) →
      (∀ x ∈ acc, (x.1 : ℕ) < L) →
      B.scan ω w ms acc = B.scan ω w' ms acc := by
  intro ms
  induction ms with
  | nil => intro acc _ _ _; rfl
  | cons m ms ih =>
    intro acc hpw hgap hacc
    have hpw' := List.pairwise_cons.1 hpw
    rcases lt_trichotomy (m : ℕ) L with h | h | h
    · have hgap' : ∀ m'' ∈ ms, L < (m'' : ℕ) → ∃ m' ∈ ms, (m' : ℕ) = L := by
        intro m'' hm'' hL
        obtain ⟨m', hm', he⟩ := hgap m'' (List.mem_cons_of_mem _ hm'') hL
        rcases List.mem_cons.1 hm' with rfl | hm'
        · omega
        · exact ⟨m', hm', he⟩
      unfold scan
      rw [hlt m h]
      split_ifs
      · rfl
      split
      · rfl
      · exact ih acc hpw'.2 hgap' hacc
      · rename_i r _
        have hacc' : ∀ x ∈ acc ++ [(m, r)], (x.1 : ℕ) < L := by
          intro x hx
          rcases List.mem_append.1 hx with hx | hx
          · exact hacc x hx
          · simp at hx; subst hx; exact h
        dsimp only
        split_ifs
        · have hmap : (acc ++ [(m, r)]).map (fun x => (w x.1, x.2)) =
              (acc ++ [(m, r)]).map (fun x => (w' x.1, x.2)) :=
            List.map_congr_left fun x hx => by rw [hlt x.1 (hacc' x hx)]
          rw [hmap]
        · exact ih _ hpw'.2 hgap' hacc'
    · have h1 := hat m h
      unfold scan
      simp only [ne_eq, h1.1, h1.2, not_false_eq_true, ↓reduceIte]
    · obtain ⟨m', hm', he⟩ := hgap m List.mem_cons_self h
      rcases List.mem_cons.1 hm' with rfl | hm'
      · omega
      · have := hpw'.1 m' hm'
        have : (m : ℕ) < m' := this
        omega

/-- `scan_congr_prefix` for the collector on all `M` trials. -/
theorem run_congr_prefix (ω : Fin M → B.Ω₁) {w w' : Fin M → ZMod N} {L : ℕ}
    (hlt : ∀ m : Fin M, (m : ℕ) < L → w m = w' m)
    (hat : ∀ m : Fin M, (m : ℕ) = L → Nat.gcd (w m).val N ≠ 1 ∧ Nat.gcd (w' m).val N ≠ 1) :
    B.run ω w = B.run ω w' :=
  B.scan_congr_prefix ω hlt hat _ [] (List.sortedLT_finRange M).pairwise
    (fun m _ hL => ⟨⟨L, by omega⟩, List.mem_finRange _, rfl⟩) (by simp)

/-- The residues `w'` of a prefix of length `L`, extended by the non-unit `0` from index `L`. -/
def wExt {L : ℕ} (w' : Fin L → (ZMod N)ˣ) : Fin M → ZMod N :=
  fun j => if h : (j : ℕ) < L then (w' ⟨j, h⟩ : ZMod N) else 0

open Classical in
/-- The collector run on the residues `w'₁, …, w'_L` of a prefix (followed by a non-unit), as a
procedure `B_blind` of Lemma 5.3: it sees only the `w'` and the trial coins `ω`, and returns the
`rel T Y` of the collector as a subset of the prefix's indices and a unit, or `FAIL` (`none`). -/
noncomputable def blindPrefix {L : ℕ} (hLM : L ≤ M) (w' : Fin L → (ZMod N)ˣ) (ω : Fin M → B.Ω₁) :
    Option (Finset (Fin L) × (ZMod N)ˣ) :=
  match B.run ω (wExt w') with
  | .rel T Y => if h : IsUnit Y then
      some (univ.filter fun i : Fin L => Fin.castLE hLM i ∈ T, h.unit) else none
  | _ => none

/-- On a `rel T Y` output for an extended prefix, `T` lies in the prefix. -/
theorem lt_of_mem_rel_wExt [NeZero N] (h1 : 1 < N) (hfin : B.FinishSpec) {L : ℕ}
    (w' : Fin L → (ZMod N)ˣ) (ω : Fin M → B.Ω₁) {T : Finset (Fin M)} {Y : ZMod N}
    (h : B.run ω (wExt w') = .rel T Y) : ∀ m ∈ T, (m : ℕ) < L := by
  intro m hm
  have hu := (B.run_rel_spec hfin ω _ h).2.2.2 m hm
  by_contra hL
  have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.2 (by omega)
  simp only [wExt, hL, ↓reduceDIte] at hu
  exact not_isUnit_zero hu

/-- `blindPrefix` satisfies the hypothesis of Lemma 5.3 on `B_blind`. -/
theorem blindPrefix_spec [NeZero N] (h1 : 1 < N) (hfin : B.FinishSpec) {L : ℕ} (hLM : L ≤ M)
    (w' : Fin L → (ZMod N)ˣ) (ω : Fin M → B.Ω₁) (T' : Finset (Fin L)) (Y' : (ZMod N)ˣ)
    (h : B.blindPrefix hLM w' ω = some (T', Y')) : T'.Nonempty ∧ Y' ^ 2 = ∏ i ∈ T', w' i := by
  classical
  unfold blindPrefix at h
  split at h
  · rename_i T Y hrun
    split_ifs at h with hY
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨hne, -, hsq, -⟩ := B.run_rel_spec hfin ω _ hrun
    have hlt := B.lt_of_mem_rel_wExt h1 hfin w' ω hrun
    have hT : T = (univ.filter fun i : Fin L => Fin.castLE hLM i ∈ T).map (Fin.castLEEmb hLM) := by
      ext m
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.castLEEmb_apply]
      constructor
      · intro hm
        refine ⟨⟨m, hlt m hm⟩, ?_, rfl⟩
        simpa using hm
      · rintro ⟨i, hi, rfl⟩; exact hi
    refine ⟨?_, ?_⟩
    · obtain ⟨m, hm⟩ := hne
      exact ⟨⟨m, hlt m hm⟩, by simpa using hm⟩
    · ext
      rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec, hsq, Units.coe_prod]
      conv_lhs => rw [hT]
      rw [prod_map]
      refine prod_congr rfl fun i _ => ?_
      simp [wExt, Fin.castLEEmb_apply]
  · exact absurd h (by simp)

/-- **Step 3, part 5 (Dixon)** for one unit pattern (PDF p. 48, `paper.txt:3893-3898` and
`3940-3943`). Among the draws `z ∈ {1, …, N−1}^M` with unit-indicator vector `u` on which the
collector outputs `rel T Y`, at least half give a proper `gcd(∏_T z − Y, N)` when `ω(N) ≥ 2`.
As in the paper: given `u`, the residues before the first non-unit are i.i.d. uniform on `G_N`
(`cond_units_prefix`, in counts `card_unitPrefix_mem`), the collector reads only their squares
and its coins (`run_congr_prefix`), so it is a procedure `B_blind` of Lemma 5.3
(`blindPrefix`), and `lemma_5_3` (in counts `card_splits_blind`) gives the split fraction
`1 − 2^{1−ω(N)} ≥ 1/2`. -/
theorem dixon_of_unitPattern (hN : Odd N) (hk : 2 ≤ N.primeFactors.card) (hfin : B.FinishSpec)
    (ω : Fin M → B.Ω₁) (T : Finset (Fin M)) (Y : ZMod N) (u : Fin M → Bool) :
    let Au := univ.filter fun z : Fin M → Fin (N - 1) => unitPattern z = u ∧
      B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .rel T Y
    Au.card ≤ 2 * (Au.filter fun z =>
      Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N)).card := by
  classical
  intro Au
  have h1 : 1 < N := by
    by_contra h
    interval_cases N <;> simp at hk
  have : NeZero N := ⟨by omega⟩
  rcases Au.eq_empty_or_nonempty with hA | ⟨z₁, hz₁⟩
  · rw [hA]; simp
  have hz₁' := mem_filter.1 hz₁
  have hu : ∃ z : Fin M → Fin (N - 1), unitPattern z = u := ⟨z₁, hz₁'.2.1⟩
  set L := prefixLen u with hL
  have hLM : L ≤ M := prefixLen_le u
  set pre := unitPrefix u with hpre
  -- the collector on `z` with pattern `u` runs on the prefix's squares
  have hloc : ∀ z : Fin M → Fin (N - 1), unitPattern z = u →
      B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) =
        B.run ω (wExt (M := M) fun i => pre z i ^ 2) := by
    intro z hz
    refine B.run_congr_prefix ω (L := L) (fun m hm => ?_) (fun m hm => ?_)
    · have hum : u m = true := eq_true_of_lt_prefixLen m hm
      have hunit : IsUnit (zres (z m)) := by
        rw [isUnit_zres_iff h1]
        have := congrFun hz m
        simp only [unitPattern, hum, decide_eq_true_eq] at this
        exact this
      simp only [wExt, show (m : ℕ) < prefixLen u from hm, ↓reduceDIte, Units.val_pow_eq_pow_val,
        hpre, unitPrefix]
      rw [show Fin.castLE (prefixLen_le u) ⟨(m : ℕ), hm⟩ = m from Fin.ext rfl, coe_unitOf hunit]
      rfl
    · have hmL : (m : ℕ) < M := m.2
      have hum : u m = false := by
        have := eq_false_at_prefixLen (u := u) (by omega)
        rwa [show (⟨prefixLen u, by omega⟩ : Fin M) = m from Fin.ext hm.symm] at this
      have hnu : ¬ IsUnit (zres (z m)) := by
        rw [isUnit_zres_iff h1]
        have := congrFun hz m
        simp only [unitPattern, hum, decide_eq_false_iff_not] at this
        exact this
      refine ⟨fun hg => hnu ?_, ?_⟩
      · exact (isUnit_pow_iff (n := 2) (by norm_num)).1 (isUnit_of_gcd_val hg)
      · simp only [wExt, show ¬ (m : ℕ) < prefixLen u by omega, ↓reduceDIte, ZMod.val_zero,
          Nat.gcd_zero_left]
        omega
  -- the output on `z₁`
  have hrun₁ : B.run ω (wExt (M := M) fun i => pre z₁ i ^ 2) = .rel T Y :=
    (hloc z₁ hz₁'.2.1).symm.trans hz₁'.2.2
  obtain ⟨-, hY, -, -⟩ := B.run_rel_spec hfin ω _ hrun₁
  have hTlt := B.lt_of_mem_rel_wExt h1 hfin _ ω hrun₁
  set T' := univ.filter fun i : Fin L => Fin.castLE hLM i ∈ T with hT'
  set Yu := hY.unit with hYu
  have hTmap : ∀ {T₂ : Finset (Fin M)}, (∀ m ∈ T₂, (m : ℕ) < L) →
      T₂ = (univ.filter fun i : Fin L => Fin.castLE hLM i ∈ T₂).map (Fin.castLEEmb hLM) := by
    intro T₂ hlt
    ext m
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.castLEEmb_apply]
    constructor
    · intro hm; exact ⟨⟨m, hlt m hm⟩, by simpa using hm, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact hi
  -- membership in Au is an event of the prefix
  have hmemA : ∀ z : Fin M → Fin (N - 1), unitPattern z = u →
      (B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .rel T Y ↔
        B.blindPrefix hLM (fun i => pre z i ^ 2) ω = some (T', Yu)) := by
    intro z hz
    rw [hloc z hz]
    constructor
    · intro h
      unfold blindPrefix
      rw [h]
      simp [hY, hT', hYu]
    · intro h
      unfold blindPrefix at h
      split at h
      · rename_i T₂ Y₂ hrun
        split_ifs at h with hY₂
        obtain ⟨hTT, hYY⟩ := Prod.mk.inj (Option.some.inj h)
        have hY' : Y₂ = Y := by
          have := congrArg (fun v : (ZMod N)ˣ => (v : ZMod N)) hYY
          simpa [hYu] using this
        have hT₂ : T₂ = T := by
          rw [hTmap (B.lt_of_mem_rel_wExt h1 hfin _ ω hrun), hTmap hTlt, hTT]
        rw [hrun, hT₂, hY']
      · exact absurd h (by simp)
  -- the split event is an event of the prefix
  have hprod : ∀ z : Fin M → Fin (N - 1), unitPattern z = u →
      (∏ m ∈ T, (zval z m : ZMod N)) = ∏ i ∈ T', (pre z i : ZMod N) := by
    intro z hz
    rw [hTmap hTlt, prod_map]
    refine prod_congr rfl fun i _ => ?_
    have hum : u (Fin.castLE hLM i) = true :=
      eq_true_of_lt_prefixLen _ (show ((Fin.castLE hLM i : Fin M) : ℕ) < prefixLen u from i.2)
    have hunit : IsUnit (zres (z (Fin.castLE hLM i))) := by
      rw [isUnit_zres_iff h1]
      have := congrFun hz (Fin.castLE hLM i)
      simp only [unitPattern, hum, decide_eq_true_eq] at this
      exact this
    simp only [hpre, unitPrefix, Fin.castLEEmb_apply]
    rw [coe_unitOf hunit]; rfl
  have hsplit : ∀ z : Fin M → Fin (N - 1), unitPattern z = u →
      (Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N) ↔
        Splits N (∏ i ∈ T', (pre z i : ZMod N)) (Yu : ZMod N)) := by
    intro z hz
    rw [hprod z hz, hYu, IsUnit.unit_spec]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Nat.gcd_dvd_right _ _⟩⟩
  -- Lemma 5.3 on the prefix
  set E := univ.filter fun s : Fin L → (ZMod N)ˣ =>
    B.blindPrefix hLM (fun i => s i ^ 2) ω = some (T', Yu) with hE
  have hdix := card_splits_blind hN hk (fun w' ω => B.blindPrefix hLM w' ω)
    (fun w' ω T Y h => B.blindPrefix_spec h1 hfin hLM w' ω T Y h) ω T' Yu
  simp only at hdix
  set Esp := E.filter fun s => Splits N (∏ i ∈ T', (s i : ZMod N)) (Yu : ZMod N) with hEsp
  -- the conditioning of Step 3, in counts
  have hcA := card_unitPrefix_mem h1 u hu E
  have hcS := card_unitPrefix_mem h1 u hu Esp
  have hAu : Au = univ.filter fun z : Fin M → Fin (N - 1) => unitPattern z = u ∧ pre z ∈ E := by
    ext z
    simp only [Au, hE, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hz, h⟩; exact ⟨hz, (hmemA z hz).1 h⟩
    · rintro ⟨hz, h⟩; exact ⟨hz, (hmemA z hz).2 h⟩
  have hAus : (Au.filter fun z =>
      Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N)) =
      univ.filter fun z : Fin M → Fin (N - 1) => unitPattern z = u ∧ pre z ∈ Esp := by
    ext z
    simp only [Au, hEsp, hE, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hz, h⟩, hp⟩; exact ⟨hz, (hmemA z hz).1 h, (hsplit z hz).1 hp⟩
    · rintro ⟨hz, h, hp⟩; exact ⟨⟨hz, (hmemA z hz).2 h⟩, (hsplit z hz).2 hp⟩
  rw [← hpre] at hcA hcS
  rw [← hAu] at hcA
  rw [← hAus] at hcS
  set a := Au.card
  set sp := (Au.filter fun z =>
    Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N)).card
  set K := 2 ^ N.primeFactors.card with hK
  set G := Fintype.card (ZMod N)ˣ ^ L
  set P := (univ.filter fun z : Fin M → Fin (N - 1) => unitPattern z = u).card
  have hG : 0 < G := pow_pos Fintype.card_pos _
  have hK4 : 4 ≤ K := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ K := Nat.pow_le_pow_right (by norm_num) hk
  -- `K · sp = (K − 2) · a`
  have hrel : K * sp = (K - 2) * a := by
    have e1 : K * sp * G = (K - 2) * a * G := by
      calc K * sp * G = K * (sp * G) := by ring
        _ = K * (Esp.card * P) := by rw [hcS]
        _ = (K * Esp.card) * P := by ring
        _ = ((K - 2) * E.card) * P := by rw [hdix]
        _ = (K - 2) * (E.card * P) := by ring
        _ = (K - 2) * (a * G) := by rw [hcA]
        _ = (K - 2) * a * G := by ring
    exact Nat.eq_of_mul_eq_mul_right hG e1
  have : K * a ≤ K * (2 * sp) := by
    calc K * a ≤ 2 * (K - 2) * a := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * (K * sp) := by rw [hrel]; ring
      _ = K * (2 * sp) := by ring
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-- **Step 3, part 5 (Dixon)** (PDF pp. 47–48). Fix the trial coins `ω`, `T` and `Y`. Among the
draws `z ∈ {1, …, N−1}^M` on which the collector outputs `rel T Y`, at least half give a proper
`gcd(∏_T z − Y, N)` when `ω(N) ≥ 2`. The draws are split by their unit-indicator vector `u`,
and on each part `dixon_of_unitPattern` applies Lemma 5.3 (`lemma_5_3`) after the conditioning
of `paper.txt:3893-3898`. -/
theorem step_dixon (hN : Odd N) (hk : 2 ≤ N.primeFactors.card) (hfin : B.FinishSpec)
    (ω : Fin M → B.Ω₁) (T : Finset (Fin M)) (Y : ZMod N) :
    let A := univ.filter fun z : Fin M → Fin (N - 1) =>
      B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .rel T Y
    A.card ≤ 2 * (A.filter fun z =>
      Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N)).card := by
  classical
  intro A
  have hA := card_eq_sum_card_fiberwise (f := unitPattern) (s := A) (t := A.image unitPattern)
    (fun z hz => mem_image_of_mem _ hz)
  have hAS := card_eq_sum_card_fiberwise (f := unitPattern)
    (s := A.filter fun z => Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N))
    (t := A.image unitPattern) (fun z hz => mem_image_of_mem _ (mem_filter.1 hz).1)
  rw [hA, hAS, mul_sum]
  refine sum_le_sum fun u _ => ?_
  have h := B.dixon_of_unitPattern hN hk hfin ω T Y u
  simp only at h
  have e1 : (A.filter fun z => unitPattern z = u) =
      univ.filter fun z : Fin M → Fin (N - 1) => unitPattern z = u ∧
        B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .rel T Y := by
    ext z; simp only [A, mem_filter, mem_univ, true_and]; tauto
  have e2 : ((A.filter fun z =>
      Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N)).filter
        fun z => unitPattern z = u) =
      (univ.filter fun z : Fin M → Fin (N - 1) => unitPattern z = u ∧
        B.run ω (fun m => ((zval z m : ZMod N)) ^ 2) = .rel T Y).filter fun z =>
          Proper N (Nat.gcd ((∏ m ∈ T, (zval z m : ZMod N)) - Y).val N) := by
    ext z; simp only [A, mem_filter, mem_univ, true_and]; tauto
  rw [e1, e2]
  exact h

open Classical in
/-- A trial index hits: a non-unit `w`, or a hit of the trial. -/
def IdxHit (ω₁ : B.Ω₁) (w : ZMod N) : Prop :=
  Nat.gcd w.val N ≠ 1 ∨ B.Hit (B.trial ω₁ w)

open Classical in
theorem scan_ne_fail [NeZero N] (hfin : B.FinishSpec) (ω : Fin M → B.Ω₁) (w : Fin M → ZMod N) :
    ∀ (ms : List (Fin M)) (acc : List (Fin M × B.Rel)),
      (∀ x ∈ acc, IsUnit (w x.1) ∧ ∃ ω₁, B.trial ω₁ (w x.1) = .accept x.2) →
      acc.length < B.R → B.R ≤ acc.length + (ms.filter fun m => B.IdxHit (ω m) (w m)).length →
      B.scan ω w ms acc ≠ .fail := by
  intro ms
  induction ms with
  | nil => intro acc _ h1 h2; simp at h2; omega
  | cons m ms ih =>
    intro acc hval hlt hcnt
    unfold scan
    split_ifs with h1
    · simp
    have hu : IsUnit (w m) := isUnit_of_gcd_val (not_not.1 h1)
    split
    · simp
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
      · obtain ⟨T, Y, hf, -⟩ := hfin ((acc ++ [(m, r)]).map fun x => (w x.1, x.2))
          (by simp at hlen ⊢; omega) (by
            intro x hx
            obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
            exact hval' y hy)
        rw [hf]; simp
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

/-- **Step 3 (direct splits)**: trial splits are proper (verified), and a non-unit `w_m`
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

/-- **Step 3 core, per coin vector** (PDF p. 48): for fixed trial coins `ω`, the draws `z` on which
the collector is informative (a trial split, a non-unit `z_m`, or `R` accepted relations) are at
most twice those on which the phase returns a proper divisor (direct splits are proper; on each
`rel T Y` fibre, `step_dixon`). -/
theorem informative_le_two_success (hN : Odd N) (h1 : 1 < N) (hk : 2 ≤ N.primeFactors.card)
    (hsp : B.SplitsProper) (hfin : B.FinishSpec) (ω : Fin M → B.Ω₁) :
    (univ.filter fun z : Fin M → Fin (N - 1) => B.Informative (ω, z)).card ≤
      2 * (univ.filter fun z : Fin M → Fin (N - 1) =>
        ∃ d, B.outcome ω z = some d ∧ Proper N d).card := by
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

/-! ### Collectors given by a trial law -/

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

end Phase

end IntegerFactorization
