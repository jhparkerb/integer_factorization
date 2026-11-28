import IntegerFactorization.Sec6.DescentLawCall
import IntegerFactorization.Sec6.Machine
import IntegerFactorization.Sec6.EncodeInj

/-!
# Utilities for the program laws (program-semantics work, Sec. 6)

`Dist.prob`-level congruences (`LawSpec` depends on its law only through `prob`), the table lookup
of the main procedures, and `factorLawAt` (the `Factor` law at one input, the induction hypothesis
threaded through the descent lemmas: the program `descentS` calls `Factor` only on integers below
`N`, so the descent laws take `Factor`'s law on smaller inputs as a hypothesis, avoiding a cycle
with `factorP_lawSpec` (Sec6/ProgLaw.lean), whose proof is by strong induction on `N`).
-/

namespace IntegerFactorization

open Model
open scoped ENNReal

open Classical in
theorem Dist.prob_pure {α : Type} (a : α) (P : α → Prop) :
    (Dist.pure a).prob P = if P a then 1 else 0 := by
  simp [Dist.prob]

theorem Dist.prob_pure_bind {α β : Type} (a : α) (k : α → Dist β) (P : β → Prop) :
    ((Dist.pure a).bind k).prob P = (k a).prob P := by
  unfold Dist.prob
  rw [Dist.expect_bind, Dist.expect_pure]

open Classical in
theorem Dist.prob_eq_of_all {α : Type} {d : Dist α} {a : α} (hv : d.Valid)
    (h : d.All fun x => x = a) (P : α → Prop) : d.prob P = (Dist.pure a).prob P := by
  rw [Dist.prob_pure]
  unfold Dist.prob
  have h1 : d.expect (fun x => if P x then (1 : ℝ) else 0) =
      d.expect (fun _ => if P a then (1 : ℝ) else 0) :=
    Dist.expect_congr fun x hx => by rw [(Dist.all_iff_supp.1 h) x hx]
  rw [h1]
  have h2 := Dist.expect_const_mul d (if P a then (1 : ℝ) else 0) (fun _ => 1)
  simp only [mul_one] at h2
  rw [h2]
  have : d.expect (fun _ => (1 : ℝ)) = 1 := hv.2
  rw [this, mul_one]

/-- `LawSpec` depends on its law only through `prob`. -/
theorem Model.LawSpec.congr_prob {α : Type} {procs : List Stmt} {s : Stmt} {fr : Frame}
    {proj : Outcome → α} {d d' : Dist α} {T S : ℝ≥0∞} (h : LawSpec procs s fr proj d T S)
    (hv : d'.Valid) (hp : ∀ P, d'.prob P = d.prob P) : LawSpec procs s fr proj d' T S :=
  ⟨hv, fun P => by rw [hp P]; exact h.prob_eq P, h.halts_ae, h.time_le, h.space_le⟩

theorem Dist.bind_map_eq {α β γ : Type} (f : α → γ) (d : Dist α) (k : γ → Dist β) :
    (d.map f).bind k = d.bind fun a => k (f a) := by
  simp [Dist.bind, Dist.map, List.flatMap_map]

/-- **`seq` up to junk.** The law of `s; t` where the second statement's law from the intermediate
frame depends on it only through a projection `g` (forgetting junk registers such as an attempt
counter): the result is the `g`-image of the first law bound with `k'`. Derived from
`lawSpec_seq`. This is the form for composing frame-level laws (`lawSpec_while` gives the law of
the whole final frame) with a tail that reads a few registers only. -/
theorem Model.lawSpec_seq_proj {α β γ : Type} {procs : List Stmt} {s t : Stmt} {fr : Frame}
    {d : Dist α} {projf : α → Frame} {projt : Outcome → β} {Ts Tt Ss St : ℝ≥0∞}
    (g : Frame → γ) (k' : γ → Dist β) (hproj : FrameProj projt)
    (hs : LawSpec procs s fr (fun o => o.fr) (d.map projf) Ts Ss)
    (ht : ∀ a, d.Supp a → LawSpec procs t (projf a) projt (k' (g (projf a))) Tt St) :
    LawSpec procs (.seq s t) fr projt ((d.map fun a => g (projf a)).bind k') (Ts + Tt)
      (max Ss St) := by
  rw [Dist.bind_map_eq]
  exact lawSpec_seq hproj hs ht

/-- The `Factor` law at one input `N` (the conclusion of `factorP_lawSpec` for `N`). -/
def FactorLawAt (pp : ParamProgs) (N : ℕ) : Prop :=
  ∃ (d : Dist (List ℤ)) (T S : ℝ≥0∞), S < ⊤ ∧
    LawSpec (factorProgram pp).factorP.procs
      ((factorProgram pp).factorP.procs.getD (factorProgram pp).factorP.main .skip)
      ⟨[(N : ℤ)], []⟩ (fun o => o.fr.getAr 0) d T S ∧
    d.All fun o => encodeOut o = encodeFactorization N

theorem facWord_pos (N : ℕ) : ∀ z ∈ FP.facWord N, 0 < z := by
  intro z hz
  unfold FP.facWord at hz
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hz
  obtain ⟨p, hp, rfl | rfl⟩ := hz
  · have := (Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).1 hp))
    exact_mod_cast this.pos
  · have hpf := (Finset.mem_sort _).1 hp
    have := (Nat.prime_of_mem_primeFactors hpf).factorization_pos_of_dvd
      (Nat.mem_primeFactors.1 hpf).2.2 (Nat.dvd_of_mem_primeFactors hpf)
    exact_mod_cast this

theorem encodeOut_append (a b : List ℤ) : encodeOut (a ++ b) = encodeOut a ++ encodeOut b := by
  simp [encodeOut, List.map_append, List.flatten_append]

theorem encodeOut_facWord (N : ℕ) : encodeOut (FP.facWord N) = encodeFactorization N := by
  unfold FP.facWord encodeFactorization
  generalize N.primeFactors.sort (· ≤ ·) = L
  induction L with
  | nil => simp [encodeOut]
  | cons p L ih =>
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, encodeOut_append, ih]
    simp [encodeOut]

theorem eq_facWord_of_encode {N : ℕ} {o : List ℤ} (h : encodeOut o = encodeFactorization N) :
    o = FP.facWord N :=
  encodeOut_inj_pos (facWord_pos N) (h.trans (encodeOut_facWord N).symm)

/-- Entries of a pair word. -/
theorem flat_getD (L : List ℕ) (u v : ℕ → ℤ) : ∀ i (hi : i < L.length),
    (L.flatMap fun p => [u p, v p]).getD (2 * i) 0 = u L[i] ∧
    (L.flatMap fun p => [u p, v p]).getD (2 * i + 1) 0 = v L[i] := by
  induction L with
  | nil => intro i hi; simp at hi
  | cons p L ih =>
    intro i hi
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using hi)
      have e1 : 2 * (i + 1) = 2 * i + 2 := by ring
      simp only [List.flatMap_cons, e1, List.getElem_cons_succ]
      constructor
      · simpa using this.1
      · simpa using this.2

end IntegerFactorization
