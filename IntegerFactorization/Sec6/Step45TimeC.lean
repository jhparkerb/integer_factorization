module

public import IntegerFactorization.Sec6.Step45CostC
public import IntegerFactorization.Sec6.Step3DetC
public import IntegerFactorization.Sec6.SetupGateC

@[expose] public section

/-!
# Steps 4–5: `Y, Z, gcd(Z − Y, N)` at its §2.1 primitives' own time (PDF pp. 46, 49)

PDF p. 49 states "evaluating `Y, Z, gcd(Z − Y, N)` takes `≤ L_N(1/3, 19)`" for the evaluation
from the exponents Step 3(c) records. The algorithm (`yzComp`, `Sec6/PhaseC.lean`) recomputes the
exponents from the stored descent trees (`v_p(|n_rat|)` for every `p ≤ B` on every tree of
`T_x`) and evaluates `β̂_ι` by Horner on its `B_bit`-bit coefficients, so it is charged the time
of the §2.1 primitives it executes, which is more than the stated `L_N(1/3, 19)`:

* `Comp.TimeB c t Q`: on every coin sequence `c` returns a value within time `t` with a result
  satisfying
  `Q` (`Comp.Bnd` without the space); `TimeB.bind`, `timeB_iterate`, `TimeB.tb`;
* `tm_yzComp`: `yzComp` within `tYZ = 6 d C Eb² + (45 + 20 mm + 10 d + 2 π(B) mm + 6 π(B) + 5 R)
  (C + 1)³ (E + 1)³` for operands below `2^E` (`2^{Eb}` in Horner);
* `yz_total`: `tYZ ≤ L_N(1/3, 37)` under the sizes of Steps 1–3;
* `tb_step45C_gen`, `time_numeric`, `step45C_tb`: Steps 4–5 in `≤ L_N(1/3, 55.05)`.
-/

namespace IntegerFactorization

open Real Polynomial Phase
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α β : Type}

/-- **Worst-case time bound**: on every coin sequence `c` returns a value within time `t` with a
result satisfying `Q` (`Bnd` without the space). -/
def TimeB (c : Comp α) (t : ℕ) (Q : α → Prop) : Prop :=
  ∀ ω, ∃ x k, c ω = some (x, k) ∧ Q x ∧ k.time ≤ t

theorem TimeB.mono {c : Comp α} {t t' : ℕ} {Q Q' : α → Prop} (h : c.TimeB t Q) (ht : t ≤ t')
    (hQ : ∀ x, Q x → Q' x) : c.TimeB t' Q' := fun ω => by
  obtain ⟨x, k, h1, h2, h3⟩ := h ω
  exact ⟨x, k, h1, hQ x h2, h3.trans (by exact_mod_cast ht)⟩

theorem timeB_pure {a : α} {t : ℕ} {Q : α → Prop} (h : Q a) : (Comp.pure a).TimeB t Q :=
  fun _ => ⟨a, ⟨0, 0⟩, rfl, h, by simp⟩

theorem TimeB.bind [Sized α] {c : Comp α} {f : α → Comp β} {t₁ t₂ : ℕ} {Q : α → Prop}
    {R : β → Prop} (hc : c.TimeB t₁ Q) (hf : ∀ x, Q x → (f x).TimeB t₂ R) :
    (c >>=ᶜ f).TimeB (t₁ + t₂) R := fun ω => by
  obtain ⟨x, k, h1, h2, h3⟩ := hc (evens ω)
  obtain ⟨y, k', g1, g2, g3⟩ := hf x h2 (odds ω)
  refine ⟨y, ⟨k.time + k'.time, max k.space (Sized.bits x + k'.space)⟩, ?_, g2, ?_⟩
  · simp [Comp.bind, h1, g1]
  · push_cast; exact add_le_add h3 g3

/-- `TimeB.bind` with the bound stated by the caller. -/
theorem TimeB.bind_le [Sized α] {c : Comp α} {f : α → Comp β} {t₁ t₂ t : ℕ} {Q : α → Prop}
    {R : β → Prop} (hc : c.TimeB t₁ Q) (hf : ∀ x, Q x → (f x).TimeB t₂ R) (ht : t₁ + t₂ ≤ t) :
    (c >>=ᶜ f).TimeB t R :=
  (hc.bind hf).mono ht fun _ h => h

theorem TimeB.of_bnd {c : Comp α} {t s : ℕ} {Q : α → Prop} (h : c.Bnd t s Q) : c.TimeB t Q :=
  fun ω => by
    obtain ⟨x, k, h1, h2, h3, -⟩ := h ω
    exact ⟨x, k, h1, h2, h3⟩

theorem TimeB.of_detB {c : Comp α} {v : α} {t s : ℕ} (h : DetB c v t s) : c.TimeB t (· = v) :=
  TimeB.of_bnd (Bnd.of_detB h)

/-- Add to `Q` the output property of a space bound of the same computation. -/
theorem TimeB.and_sb {c : Comp α} {t : ℕ} {s : ℕ∞} {Q Q' : α → Prop} (h : c.TimeB t Q)
    (h' : c.SB s Q') : c.TimeB t (fun x => Q x ∧ Q' x) := fun ω => by
  obtain ⟨x, k, h1, h2, h3⟩ := h ω
  obtain ⟨x', k', h1', h2', -⟩ := h' ω
  rw [h1, Option.some.injEq, Prod.mk.injEq] at h1'
  obtain ⟨rfl, rfl⟩ := h1'
  exact ⟨x, k, h1, ⟨h2, h2'⟩, h3⟩

theorem TimeB.time_le {c : Comp α} {t : ℕ} {Q : α → Prop} (h : c.TimeB t Q) (ω : ℕ → Bool) :
    c.time ω ≤ t := by
  obtain ⟨x, k, h1, -, h3⟩ := h ω
  simp only [time, h1, Option.elim_some]; exact h3

theorem TimeB.allOut {c : Comp α} {t : ℕ} {Q : α → Prop} (h : c.TimeB t Q) : c.AllOut Q := by
  intro ω v hv
  obtain ⟨x, k, h1, h2, -⟩ := h ω
  simp only [Comp.out, h1, Option.map_some, Option.some.injEq] at hv
  exact hv ▸ h2

/-- A worst-case time bound is an expected-time bound. -/
theorem TimeB.tb {c : Comp α} {t : ℕ} {Q : α → Prop} (h : c.TimeB t Q) (hm : c.Meas) :
    c.TB (t : ℝ≥0∞) Q :=
  ⟨hm, (expTime_le_of_time_le h.time_le).trans (by simp), aeOut_of_allOut h.allOut⟩

/-- **The overwrite loop, worst-case time** (invariant on the remaining list): passes of time
`≤ t` each; the loop takes `≤ |xs| t`. -/
theorem timeB_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (I : List γ → σ → Prop)
    (t : ℕ) (h : ∀ x xs s, I (x :: xs) s → (step x s).TimeB t (I xs)) :
    ∀ (xs : List γ) (s : σ), I xs s → (iterate step xs s).TimeB (xs.length * t) (I [])
  | [], s, hI => by rw [iterate_nil]; exact timeB_pure hI
  | x :: xs, s, hI => fun ω => by
    obtain ⟨s', k, h1, h2, h3⟩ := h x xs s hI (evens ω)
    obtain ⟨y, k', g1, g2, g3⟩ := timeB_iterate I t h xs s' h2 (odds ω)
    refine ⟨y, ⟨k.time + k'.time, max (Sized.bits s + k.space) k'.space⟩, ?_, g2, ?_⟩
    · simp [iterate_cons, seqWith_eq, seqRest, h1, g1, overCost]
    · simp only [List.length_cons]
      calc k.time + k'.time ≤ (t : ℕ∞) + ((xs.length * t : ℕ) : ℕ∞) := add_le_add h3 g3
        _ = (((xs.length + 1) * t : ℕ) : ℕ∞) := by push_cast; ring

end Comp

namespace PhaseC

open LapCost

/-! ### Worst-case time of the §2.1 arithmetic of `Y, Z, gcd(Z − Y, N)` (`yzComp`)

Every operand is below `2^E`; one §2.1 call costs `≤ C E²` (`modpow` `≤ C E³`), and the unit is
`uYZ C E = (C + 1)³ (E + 1)³`. Horner on `β̂_ι` (coefficients of `B_bit` bits) is charged on a
separate bit bound Eb. -/

section YZTime

/-- The unit of the time bounds. -/
def uYZ (C E : ℕ) : ℕ := (C + 1) ^ 3 * (E + 1) ^ 3

theorem uT_facts (C E : ℕ) :
    C * E ^ 2 ≤ uYZ C E ∧ C * E ^ 3 ≤ uYZ C E ∧ C * (C * E + E) ^ 2 ≤ uYZ C E ∧
      E * (C * E ^ 2) ≤ uYZ C E := by
  have h1 : C ≤ (C + 1) ^ 3 := (Nat.le_succ C).trans (Nat.le_self_pow (by norm_num) _)
  have h2 : C * (C + 1) ^ 2 ≤ (C + 1) ^ 3 := by
    rw [pow_succ' (C + 1) 2]; exact Nat.mul_le_mul_right _ (Nat.le_succ C)
  have e2 : E ^ 2 ≤ (E + 1) ^ 3 := (Nat.pow_le_pow_left (Nat.le_succ E) 2).trans
    (Nat.pow_le_pow_right (Nat.succ_pos E) (by norm_num))
  have e3 : E ^ 3 ≤ (E + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ E) 3
  refine ⟨Nat.mul_le_mul h1 e2, Nat.mul_le_mul h1 e3, ?_, ?_⟩
  · have : C * (C * E + E) ^ 2 = C * (C + 1) ^ 2 * E ^ 2 := by ring
    rw [this]; exact Nat.mul_le_mul h2 e2
  · have : E * (C * E ^ 2) = C * E ^ 3 := by ring
    rw [this]; exact Nat.mul_le_mul h1 e3

variable (prim : Primitives) {N E : ℕ}

theorem tm_modC (hN : 1 ≤ N) (hE : 1 ≤ E) (hNE : N < 2 ^ E) {p : ℤ} (hp : p.natAbs < 2 ^ E) :
    (prim.modC p N).TimeB (uYZ prim.C E) (InR N) :=
  (Comp.TimeB.of_detB (prim.detB_modC p hN hE hp hNE)).mono (uT_facts prim.C E).1 fun r hr => by
    subst hr; exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem tm_mulModC (hN : 1 ≤ N) (hE : 1 ≤ E) (hNE : N < 2 ^ E) {a b : ℤ}
    (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) (hab : (a * b).natAbs < 2 ^ E) :
    (mulModC prim N a b).TimeB (2 * uYZ prim.C E) (InR N) := by
  have hU := uT_facts prim.C E
  unfold mulModC
  exact (Comp.TimeB.of_detB (prim.detB_mul hE ha hb)).bind_le
    (fun x hx => by subst hx; exact tm_modC prim hN hE hNE hab) (by omega)

theorem tm_invModC (hN : 1 ≤ N) (hE : 1 ≤ E) (hNE : N < 2 ^ E) {a : ℤ}
    (ha : a.natAbs < 2 ^ E) : (invModC prim N a).TimeB (2 * uYZ prim.C E) (InR N) := by
  have hU := uT_facts prim.C E
  have hN' : ((N : ℤ)).natAbs < 2 ^ E := natAbs_natCast_lt hNE
  have hs := prim.xgcd_s_lt hE ha hN'
  have hs' : (prim.xgcd a N).val.2.1.natAbs < 2 ^ (prim.C * E + E) := natAbs_mono hs (by omega)
  have hNE' : N < 2 ^ (prim.C * E + E) :=
    lt_of_lt_of_le hNE (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hm := Comp.TimeB.of_detB
    (prim.detB_modC (N := N) (E := prim.C * E + E) _ hN (by omega) hs' hNE')
  unfold invModC
  refine (Comp.TimeB.of_detB (prim.detB_xgcd hE ha hN')).bind_le
    (t₂ := prim.C * (prim.C * E + E) ^ 2) (fun x hx => ?_) (by omega)
  subst hx
  exact hm.mono le_rfl fun r hr => by
    subst hr; exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem tm_modpowC (hN : 2 ≤ N) (hE : 1 ≤ E) (hNE : N < 2 ^ E) (b : ℤ) {k : ℕ}
    (hk : k < 2 ^ E) : (modpowC prim N b k).TimeB (uYZ prim.C E) (InR N) := by
  have hU := uT_facts prim.C E
  have h1 : lg k ≤ E := CollectCost.lg_le_of_lt hE hk
  have h2 : lg N ≤ E := CollectCost.lg_le_of_lt hE hNE
  have hT : prim.C * lg k * lg N ^ 2 ≤ prim.C * E ^ 3 := by
    calc prim.C * lg k * lg N ^ 2 = prim.C * (lg k * lg N ^ 2) := by ring
      _ ≤ prim.C * (E * E ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 (Nat.pow_le_pow_left h2 2))
      _ = prim.C * E ^ 3 := by ring
  unfold modpowC
  split
  · next h =>
    refine (Comp.TimeB.of_detB ((prim.modpow b.toNat k N h.1 h.2).detB)).bind_le (t₂ := 0)
      (fun x hx => Comp.timeB_pure ?_) (by omega)
    subst hx
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.mod_lt _ (by omega)⟩
  · exact Comp.timeB_pure ⟨le_rfl, by exact_mod_cast (show 0 < N by omega)⟩

theorem tm_zpowC (hN : 2 ≤ N) (hE : 1 ≤ E) (hNE : N < 2 ^ E) {x : ℤ} (hx : x.natAbs < 2 ^ E)
    {e : ℤ} (he : e.natAbs < 2 ^ E) : (zpowC prim N x e).TimeB (3 * uYZ prim.C E) (InR N) := by
  have hU := uT_facts prim.C E
  have h1 : (if 0 ≤ e then prim.modC x N else invModC prim N x).TimeB (2 * uYZ prim.C E)
      (InR N) := by
    split
    · exact (tm_modC prim (by omega) hE hNE hx).mono (by omega) fun _ h => h
    · exact tm_invModC prim (by omega) hE hNE hx
  unfold zpowC
  exact h1.bind_le (fun b _ => tm_modpowC prim hN hE hNE b he) (by omega)

theorem tm_sumC (hE : 1 ≤ E) (l : List ℤ) (hl : (l.map Int.natAbs).sum < 2 ^ E) :
    (sumC prim l).TimeB (l.length * (prim.C * E ^ 2)) fun s => s.natAbs < 2 ^ E := by
  have key := Comp.timeB_iterate (step := sumPass prim)
    (fun rem (s : ℤ) => s.natAbs + (rem.map Int.natAbs).sum < 2 ^ E) (prim.C * E ^ 2)
    (fun x xs s hs => by
      simp only [List.map_cons, List.sum_cons] at hs
      refine (Comp.TimeB.of_detB (prim.detB_add hE (show s.natAbs < 2 ^ E by omega)
        (show x.natAbs < 2 ^ E by omega))).mono le_rfl ?_
      rintro v rfl
      have := Int.natAbs_add_le s x
      omega)
    l 0 (by simpa using hl)
  exact key.mono le_rfl fun s hs => by simpa using hs

theorem tm_halfSumC (hE : 2 ≤ E) (l : List ℤ) (hl : (l.map Int.natAbs).sum < 2 ^ E) :
    (halfSumC prim l).TimeB ((l.length + 1) * uYZ prim.C E) fun q => q.natAbs < 2 ^ E := by
  have hU := uT_facts prim.C E
  have h2 := Primitives.two_natAbs_lt hE
  have hl' := Nat.mul_le_mul_left l.length hU.1
  unfold halfSumC
  refine (tm_sumC prim (by omega) l hl).bind_le (t₂ := uYZ prim.C E) (fun S hS =>
    (Comp.TimeB.of_detB (prim.detB_divmod two_ne_zero (by omega) hS h2)).bind_le (t₂ := 0)
      (fun qr hqr => Comp.timeB_pure ?_) (by omega)) (by rw [add_one_mul]; omega)
  subst hqr
  exact lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) hS

theorem tm_prodModC (hN : 2 ≤ N) (hE : 1 ≤ E) (hNE : N < 2 ^ E) (l : List ℤ)
    (hl : ∀ x ∈ l, x.natAbs * N < 2 ^ E) :
    (prodModC prim N l).TimeB (l.length * (2 * uYZ prim.C E)) (InR N) := by
  have key := Comp.timeB_iterate (step := prodModPass prim N)
    (fun rem (acc : ℤ) => (∀ x ∈ rem, x.natAbs * N < 2 ^ E) ∧ InR N acc) (2 * uYZ prim.C E)
    (fun x xs acc ⟨hx, hacc⟩ => by
      have h1 := hx x List.mem_cons_self
      have ha := hacc.natAbs_lt hNE
      have hxE : x.natAbs < 2 ^ E := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) h1
      have hax : (acc * x).natAbs < 2 ^ E := by
        rw [Int.natAbs_mul]
        have : acc.natAbs ≤ N := by have := hacc.1; have := hacc.2; omega
        calc acc.natAbs * x.natAbs ≤ N * x.natAbs := Nat.mul_le_mul_right _ this
          _ = x.natAbs * N := Nat.mul_comm _ _
          _ < 2 ^ E := h1
      exact (tm_mulModC prim (by omega) hE hNE ha hxE hax).mono le_rfl fun r hr =>
        ⟨fun y hy => hx y (List.mem_cons_of_mem _ hy), hr⟩)
    l 1 ⟨hl, by constructor <;> omega⟩
  exact key.mono le_rfl fun _ h => h.2

theorem tm_hornModC (hN : 2 ≤ N) (hE : 1 ≤ E) (hNE : N < 2 ^ E) (β : ℤ[X]) {t : ℤ}
    (hβ : ∀ j, t.natAbs * N + (β.coeff j).natAbs < 2 ^ E) :
    (hornModC prim N β t).TimeB ((β.natDegree + 1) * (3 * (prim.C * E ^ 2))) (InR N) := by
  have key := Comp.timeB_iterate (step := hornModPass prim N t)
    (fun rem (acc : ℤ) => (∀ c ∈ rem, t.natAbs * N + c.natAbs < 2 ^ E) ∧ InR N acc)
    (3 * (prim.C * E ^ 2))
    (fun c cs acc ⟨hc, hacc⟩ => by
      have h1 := hc c List.mem_cons_self
      have ha := hacc.natAbs_lt hNE
      have htN : t.natAbs ≤ t.natAbs * N := Nat.le_mul_of_pos_right _ (by omega)
      have hat : (acc * t).natAbs ≤ t.natAbs * N := by
        rw [Int.natAbs_mul, Nat.mul_comm t.natAbs]
        exact Nat.mul_le_mul_right _ (by have := hacc.1; have := hacc.2; omega)
      have hy : (acc * t).natAbs < 2 ^ E := by omega
      have hs : (acc * t + c).natAbs < 2 ^ E := by
        have := Int.natAbs_add_le (acc * t) c; omega
      unfold hornModPass
      refine (Comp.TimeB.of_detB (prim.detB_mul hE ha (by omega))).bind_le
        (t₂ := 2 * (prim.C * E ^ 2)) (fun y hy' => ?_) (by omega)
      subst hy'
      refine (Comp.TimeB.of_detB (prim.detB_add hE hy (by omega))).bind_le
        (t₂ := prim.C * E ^ 2) (fun z hz => ?_) (by omega)
      subst hz
      exact (Comp.TimeB.of_detB (prim.detB_modC _ (by omega) hE hs hNE)).mono le_rfl
        fun r hr => ⟨fun y hy => hc y (List.mem_cons_of_mem _ hy), by
          subst hr; exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩⟩)
    ((List.range (β.natDegree + 1)).reverse.map β.coeff) 0 ⟨fun c hc => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hc; exact hβ j, by constructor <;> omega⟩
  unfold hornModC
  refine key.mono (le_of_eq ?_) fun _ h => h.2
  simp

/-- `[f x | x ∈ l]` (`listC`), worst-case time. -/
theorem tm_listC {γ δ : Type} [Sized δ] {f : γ → Comp δ} {l : List γ} {t : ℕ}
    {Pv : δ → Prop} (hf : ∀ x ∈ l, (f x).TimeB t Pv) :
    (listC f l).TimeB (l.length * t) fun r => (∀ y ∈ r, Pv y) ∧ r.length = l.length := by
  have key := Comp.timeB_iterate (step := listPass f)
    (fun rem (acc : List δ) => (∀ x ∈ rem, x ∈ l) ∧ (∀ y ∈ acc, Pv y) ∧
      acc.length + rem.length = l.length) t
    (fun x xs acc ⟨hrem, hacc, hlen⟩ => by
      unfold listPass
      refine (hf x (hrem x List.mem_cons_self)).bind_le (t₂ := 0)
        (fun y hy => Comp.timeB_pure ⟨fun z hz => hrem z (List.mem_cons_of_mem _ hz),
          fun z hz => ?_, ?_⟩) (by omega)
      · rcases List.mem_append.1 hz with hz | hz
        · exact hacc z hz
        · rw [List.mem_singleton.1 hz]; exact hy
      · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega)
    l [] ⟨fun _ h => h, by simp, by simp⟩
  exact key.mono le_rfl fun r hr => ⟨hr.2.1, by simpa using hr.2.2⟩


variable {P : Params} (σ : Setup P)

theorem tm_gamInvC (hN : 2 ≤ P.N) (hE : 1 ≤ E) (hNE : P.N < 2 ^ E) {m : ℤ} (hm : InR P.N m)
    {ab : ℤ × ℤ} (ha : ab.1.natAbs ≤ P.N) (hb : ab.2.natAbs ≤ P.N) (ι : Side)
    (hcd : (cdS σ ι).natAbs * (P.N * P.N + P.N) < 2 ^ E) (hNN : P.N * P.N + P.N < 2 ^ E) :
    (gamInvC prim σ m ι ab).TimeB (5 * uYZ prim.C E) (InR P.N) := by
  have hU := uT_facts prim.C E
  have hm' : m.natAbs ≤ P.N := by have := hm.1; have := hm.2; omega
  have hu : (ab.2 * m).natAbs ≤ P.N * P.N := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul hb hm'
  have hv : (ab.1 - ab.2 * m).natAbs ≤ P.N * P.N + P.N := by
    have := Int.natAbs_sub_le ab.1 (ab.2 * m); omega
  have hw : (cdS σ ι * (ab.1 - ab.2 * m)).natAbs < 2 ^ E := by
    rw [Int.natAbs_mul]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hv) hcd
  have hcd' : (cdS σ ι).natAbs < 2 ^ E := by
    rcases Nat.eq_zero_or_pos (cdS σ ι).natAbs with h | h
    · rw [h]; exact Nat.two_pow_pos _
    · exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) hcd
  have hb' : ab.2.natAbs < 2 ^ E := by omega
  have hm'' : m.natAbs < 2 ^ E := by omega
  have ha' : ab.1.natAbs < 2 ^ E := by omega
  unfold gamInvC
  refine (Comp.TimeB.of_detB (prim.detB_mul hE hb' hm'')).bind_le (t₂ := 4 * uYZ prim.C E)
    (fun u hu' => ?_) (by omega)
  subst hu'
  refine (Comp.TimeB.of_bnd (prim.bnd_subC hE ha'
    (show (ab.2 * m).natAbs < 2 ^ E by omega))).bind_le (t₂ := 3 * uYZ prim.C E)
    (fun v hv' => ?_) (by omega)
  obtain ⟨rfl, -⟩ := hv'
  refine (Comp.TimeB.of_detB (prim.detB_mul hE hcd'
    (show (ab.1 - ab.2 * m).natAbs < 2 ^ E by omega))).bind_le (t₂ := 2 * uYZ prim.C E)
    (fun w hw' => ?_) (by omega)
  subst hw'
  exact tm_invModC prim (by omega) hE hNE hw

/-- **Side `ι`'s factor of `Y`** (`sideYC`, PDF p. 46), worst-case time: Horner on `β̂_ι`
(bit bound Eb), `f̃′_ι(t)` (`detB_fdC`), its inverse, the inverses of the pairs, their
product. -/
theorem tm_sideYC {n nb Eb : ℕ} (hN : 2 ≤ P.N) (hNn : P.N < 2 ^ n) (hE : 1 ≤ E)
    (hE3 : 3 * n + 2 ≤ E)
    (hEfd : 2 * ((n + P.d + 2) * P.d) + 3 * (n + P.d + 2) + P.d + 4 ≤ E)
    (hEb : E ≤ Eb) (hEb3 : 3 * n + nb + 3 ≤ Eb)
    {m : ℤ} (hm : InR P.N m) (rs : List PRel) (ι : Side) (β : ℤ[X])
    (hcd : (cdS σ ι).natAbs ≤ 2 * P.N) (hcf : ∀ i, (cfN σ.C (σ.X.vec ι) i).natAbs ≤ 2 * P.N)
    (hβ : ∀ j, (β.coeff j).natAbs < 2 ^ nb) (hβd : β.natDegree < P.d)
    (hpr : ∀ y ∈ rs.flatMap fun r => sideList r ι, y.1.1.natAbs ≤ P.N ∧ y.1.2.natAbs ≤ P.N) :
    (sideYC prim σ m rs ι β).TimeB (3 * P.d * (prim.C * Eb ^ 2) +
      (5 * P.d + 7 * (rs.flatMap fun r => sideList r ι).length + 7) * uYZ prim.C E)
      (InR P.N) := by
  have hU := uT_facts prim.C E
  obtain ⟨p1, p2, p3⟩ := pow_facts hNn
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hNn; omega
    · exact h
  have hm1 : m.natAbs < 2 ^ n := by have := hm.1; have := hm.2; omega
  have hcd1 : (cdS σ ι).natAbs < 2 ^ (n + 1) := by omega
  have ht : (cdS σ ι * m).natAbs < 2 ^ (n + 1 + n) := natAbs_mul_lt hcd1 hm1
  have hNE : P.N < 2 ^ E := lt_of_lt_of_le hNn (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hNEb : P.N < 2 ^ Eb := lt_of_lt_of_le hNE (Nat.pow_le_pow_right (by norm_num) hEb)
  -- Horner's hypothesis
  have hhorn : ∀ j, (cdS σ ι * m).natAbs * P.N + (β.coeff j).natAbs < 2 ^ Eb := by
    intro j
    have h1 : (cdS σ ι * m).natAbs * P.N < 2 ^ (n + 1 + n + n) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' ht hNn
    have h2 := hβ j
    have e1 : 2 ^ (n + 1 + n + n) ≤ 2 ^ (Eb - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : 2 ^ nb ≤ 2 ^ (Eb - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e3 : 2 ^ Eb = 2 ^ (Eb - 1) + 2 ^ (Eb - 1) := by
      rw [← two_mul, ← pow_succ']; congr 1; omega
    omega
  have hH := tm_hornModC prim hN (by omega) hNEb β hhorn
  -- `f̃′_ι(t)`
  have hcdC : σ.C.cd (σ.X.vec ι) = cdS σ ι := rfl
  have hdC : σ.C.d = P.d := congrArg Params.d σ.hP
  obtain ⟨w, hw, hwb⟩ := detB_fdC prim σ.C (σ.X.vec ι) (L := n + P.d + 2) (E := E) hE
    (by rw [hdC]; omega) (by rw [hcdC]; exact natAbs_mono hcd1 (by omega))
    (fun i => natAbs_mono (show (cfN σ.C (σ.X.vec ι) i).natAbs < 2 ^ (n + 1) by
      have := hcf i; omega) (by omega))
    (cdS σ ι * m) (natAbs_mono ht (by omega)) (by rw [hdC]; exact hEfd)
  rw [hdC] at hw hwb
  have hwE : w.natAbs < 2 ^ E := natAbs_mono hwb (by omega)
  -- the list of inverses
  set S := (rs.flatMap fun r => sideList r ι).length
  set l := (rs.flatMap fun r => sideList r ι).filter fun y => y.2 = -1
  have hl : l.length ≤ S := List.length_filter_le _ _
  have hcdN : (cdS σ ι).natAbs * (P.N * P.N + P.N) < 2 ^ E := by
    have : (cdS σ ι).natAbs * (P.N * P.N + P.N) < 2 ^ (n + 1 + (2 * n + 1)) := by
      rw [pow_add]; exact Nat.mul_lt_mul'' hcd1 p3
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hNN : P.N * P.N + P.N < 2 ^ E :=
    lt_of_lt_of_le p3 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlist := tm_listC (l := l) (t := 5 * uYZ prim.C E) (Pv := InR P.N)
    (f := fun y : (ℤ × ℤ) × ℤ => gamInvC prim σ m ι y.1) fun y hy => by
      have hy' := hpr y (List.mem_filter.1 hy).1
      exact tm_gamInvC prim σ hN hE hNE hm hy'.1 hy'.2 ι hcdN hNN
  have hprod : ∀ gs : List ℤ, (∀ y ∈ gs, InR P.N y) → gs.length = l.length → ∀ bv fi,
      InR P.N bv → InR P.N fi →
      (prodModC prim P.N (bv :: fi :: gs)).TimeB ((l.length + 2) * (2 * uYZ prim.C E))
        (InR P.N) := by
    intro gs hgs hlen bv fi hbv hfi
    refine (tm_prodModC prim hN hE hNE _ fun x hx => ?_).mono (by simp [hlen]) fun _ h => h
    have hx' : InR P.N x := by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hbv
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hfi
      · exact hgs x hx
    have : x.natAbs * P.N < 2 ^ (2 * n) := by
      have : x.natAbs ≤ P.N := by have := hx'.1; have := hx'.2; omega
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ this) p2
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hβd' : β.natDegree + 1 ≤ P.d := hβd
  have a1 := Nat.mul_le_mul_right (3 * (prim.C * Eb ^ 2)) hβd'
  have a2 := Nat.mul_le_mul_right (5 * (prim.C * E ^ 2)) (Nat.sub_le P.d 1)
  have a3 := Nat.mul_le_mul_right (5 * uYZ prim.C E) hl
  have a4 := Nat.mul_le_mul_right (2 * uYZ prim.C E) (Nat.add_le_add_right hl 2)
  have a5 := Nat.mul_le_mul_left P.d (Nat.mul_le_mul_left 5 hU.1)
  unfold sideYC
  refine (Comp.TimeB.of_detB (prim.detB_mul hE (natAbs_mono hcd1 (by omega))
    (natAbs_mono hm1 (by omega)))).bind_le (fun t ht' => ?_) (t₂ :=
      (β.natDegree + 1) * (3 * (prim.C * Eb ^ 2)) + ((P.d - 1) * (5 * (prim.C * E ^ 2)) +
        (2 * uYZ prim.C E + (l.length * (5 * uYZ prim.C E) +
          (l.length + 2) * (2 * uYZ prim.C E))))) ?_
  · subst ht'
    refine hH.bind_le (fun bv hbv => ?_) le_rfl
    refine (Comp.TimeB.of_detB hw).bind_le (fun fd hfd => ?_) le_rfl
    subst hfd
    refine (tm_invModC prim (by omega) hE hNE hwE).bind_le (fun fi hfi => ?_) le_rfl
    exact hlist.bind_le (fun gs hgs => hprod gs hgs.1 hgs.2 bv fi hbv hfi) le_rfl
  · nlinarith [hU.1]

omit σ in
/-- **`p^{U_p/2} mod N`** (`primeYC`, PDF p. 46), worst-case time: `v_p(|n_rat|)` per tree
(`vpC`, at most `E` divisions), their half sum, the power. -/
theorem tm_primeYC {n T : ℕ} (hN : 2 ≤ P.N) (hNn : P.N < 2 ^ n) (hE : 2 ≤ E) (hnE : n ≤ E)
    (hT : 1 ≤ T) (hTE : T ≤ E) (rs : List PRel) {p : ℕ} (hp : 0 < p) (hpN : p < P.N)
    (hnr : ∀ r ∈ rs, ∀ x ∈ r.trees, x.2.nrat.natAbs < 2 ^ T)
    (hcnt : (rs.flatMap fun r => r.trees.map fun x => (r, x)).length * T < 2 ^ E) :
    (primeYC prim (P := P) rs p).TimeB
      ((2 * (rs.flatMap fun r => r.trees.map fun x => (r, x)).length + 4) * uYZ prim.C E)
      (InR P.N) := by
  have hU := uT_facts prim.C E
  have hNE : P.N < 2 ^ E := lt_of_lt_of_le hNn (Nat.pow_le_pow_right (by norm_num) hnE)
  have hpE : p < 2 ^ E := by omega
  set l := rs.flatMap fun r => r.trees.map fun x => (r, x)
  have hl : ∀ x ∈ l, x.2.2.nrat.natAbs < 2 ^ T := by
    intro x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hnr r hr y hy
  have hlist := tm_listC (l := l) (t := uYZ prim.C E) (Pv := fun y : ℤ => y.natAbs ≤ T)
    (f := fun x : PRel × (ℕ × DescRel) => vpC prim p x.2.2.nrat >>=ᶜ fun v =>
      Comp.pure (-(if x.2.1 ∈ x.1.A then (1 : ℤ) else -1) * v)) fun x hx => by
      have hn := natAbs_mono (hl x hx) hTE
      have hv := (Comp.TimeB.of_bnd (prim.bnd_vpC (by omega) hpE hn)).and_sb
        (sb_vpC prim hE hp hpE hn)
      have hlg : lg x.2.2.nrat.natAbs ≤ T := LapCost.lg_le_of_lt (hl x hx) hT
      refine hv.bind_le (t₂ := 0) (fun v hv' => Comp.timeB_pure ?_) (by have := hU.2.2.2; omega)
      have hvT : v ≤ T := hv'.2.trans hlg
      have habs : (-(if x.2.1 ∈ x.1.A then (1 : ℤ) else -1) * (v : ℤ)).natAbs = v := by
        split <;> simp
      rw [habs]; exact hvT
  unfold primeYC
  refine hlist.bind_le (t₂ := (l.length + 4) * uYZ prim.C E) (fun ts hts => ?_) (by nlinarith)
  have hsum : (ts.map Int.natAbs).sum < 2 ^ E := by
    have := List.sum_le_length_nsmul (ts.map Int.natAbs) T (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz; exact hts.1 y hy)
    rw [List.length_map, hts.2, smul_eq_mul] at this
    omega
  refine (tm_halfSumC prim hE ts hsum).bind_le (t₂ := 3 * uYZ prim.C E)
    (fun e he => tm_zpowC prim hN (by omega) hNE (natAbs_natCast_lt hpE) he) ?_
  rw [hts.2]; nlinarith

/-- **`Y mod N`** (`yC`, PDF p. 46), worst-case time, for `mm` bounding the lengths of the
exponent lists, of the list of trees and of the pair lists of `T_x`. -/
theorem tm_yC {n nb T Eb mm : ℕ} (hN : 2 ≤ P.N) (hNn : P.N < 2 ^ n) (hE : 2 ≤ E)
    (hE3 : 3 * n + 2 ≤ E)
    (hEfd : 2 * ((n + P.d + 2) * P.d) + 3 * (n + P.d + 2) + P.d + 4 ≤ E)
    (hEm : prim.C * n + n + 1 ≤ E) (hEb : E ≤ Eb) (hEb3 : 3 * n + nb + 3 ≤ Eb)
    (hBN : P.B < P.N) (hg₀ : σ.C.g₀ ≤ P.N) (hg₁ : σ.C.g₁ ≤ P.N) (hT : 1 ≤ T) (hTE : T ≤ E)
    (pl : List ℕ) (hpl : pl = primesB (P := P)) (rs : List PRel) (β₁ β₂ : ℤ[X])
    (hcd : ∀ ι, (cdS σ ι).natAbs ≤ 2 * P.N)
    (hcf : ∀ ι i, (cfN σ.C (σ.X.vec ι) i).natAbs ≤ 2 * P.N)
    (hβ : ∀ j, (β₁.coeff j).natAbs < 2 ^ nb ∧ (β₂.coeff j).natAbs < 2 ^ nb)
    (hβd : β₁.natDegree < P.d ∧ β₂.natDegree < P.d)
    (hpr : ∀ ι, ∀ y ∈ rs.flatMap fun r => sideList r ι,
      y.1.1.natAbs ≤ P.N ∧ y.1.2.natAbs ≤ P.N)
    (hnr : ∀ r ∈ rs, ∀ x ∈ r.trees, x.2.nrat.natAbs < 2 ^ T)
    (hcnt : (rs.flatMap fun r => r.trees.map fun x => (r, x)).length * T < 2 ^ E)
    (hsC : ∀ ι, ((rs.flatMap (cdExponentTerms · ι)).map Int.natAbs).sum < 2 ^ E)
    (hsG : ((rs.flatMap expGTerms).map Int.natAbs).sum < 2 ^ E)
    (hlC : ∀ ι, (rs.flatMap (cdExponentTerms · ι)).length ≤ mm)
    (hlG : (rs.flatMap expGTerms).length ≤ mm)
    (hlT : (rs.flatMap fun r => r.trees.map fun x => (r, x)).length ≤ mm)
    (hlS : ∀ ι, (rs.flatMap fun r => sideList r ι).length ≤ mm) :
    (yC prim σ pl rs β₁ β₂).TimeB (6 * P.d * (prim.C * Eb ^ 2) +
      (40 + 20 * mm + 10 * P.d + 2 * (primesB (P := P)).length * mm +
        6 * (primesB (P := P)).length) * uYZ prim.C E) (InR P.N) := by
  subst hpl
  have hU := uT_facts prim.C E
  obtain ⟨p1, p2, p3⟩ := pow_facts hNn
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hNn; omega
    · exact h
  have hnE : n ≤ E := by omega
  have hNE : P.N < 2 ^ E := lt_of_lt_of_le hNn (Nat.pow_le_pow_right (by norm_num) hnE)
  have hCN : σ.C.N = P.N := congrArg Params.N σ.hP
  obtain ⟨m, hmB, hmN⟩ := σ.C.detB_mNC prim (E := E) (L := n) (by rw [hCN]; omega)
    (by rw [hCN]; exact hNn) hn (by rw [hCN]; exact hg₀) (by rw [hCN]; exact hg₁) hEm
  rw [hCN] at hmN
  have hcdE : ∀ ι, (cdS σ ι).natAbs < 2 ^ E := fun ι =>
    lt_of_lt_of_le (show (cdS σ ι).natAbs < 2 ^ (n + 1) by have := hcd ι; omega)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hg1E : ((σ.C.g₁ : ℤ)).natAbs < 2 ^ E := natAbs_natCast_lt (by omega)
  have hmR : InR P.N (m : ℤ) := ⟨Int.natCast_nonneg _, by exact_mod_cast hmN⟩
  set nB := (primesB (P := P)).length
  set Tn := (rs.flatMap fun r => r.trees.map fun x => (r, x)).length
  have hplist := tm_listC (l := primesB (P := P)) (t := (2 * Tn + 4) * uYZ prim.C E)
    (Pv := InR P.N) (f := primeYC prim (P := P) rs) fun p hp => by
      obtain ⟨hpp, hpB⟩ := prime_and_le_B_of_mem_primesB hp
      exact tm_primeYC prim hN hNn hE hnE hT hTE rs hpp.pos (by omega) hnr hcnt
  have hside := fun ι β (hb : ∀ j, (β.coeff j).natAbs < 2 ^ nb) (hd : β.natDegree < P.d) =>
    tm_sideYC prim σ hN hNn (by omega) hE3 hEfd hEb hEb3 hmR rs ι β (hcd ι) (hcf ι) hb hd
      (hpr ι)
  have hprod : ∀ l : List ℤ, (∀ y ∈ l, InR P.N y) →
      (prodModC prim P.N l).TimeB (l.length * (2 * uYZ prim.C E)) (InR P.N) := by
    intro l hl
    refine tm_prodModC prim hN (by omega) hNE _ fun x hx => ?_
    have : x.natAbs ≤ P.N := by have := (hl x hx).1; have := (hl x hx).2; omega
    exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul_right _ this) p2)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  set S₁ := (rs.flatMap fun r => sideList r .one).length
  set S₂ := (rs.flatMap fun r => sideList r .two).length
  set c₁ := (rs.flatMap (cdExponentTerms · .one)).length
  set c₂ := (rs.flatMap (cdExponentTerms · .two)).length
  set cg := (rs.flatMap expGTerms).length
  have hl1 : c₁ ≤ mm := hlC .one
  have hl2 : c₂ ≤ mm := hlC .two
  have hs1 : S₁ ≤ mm := hlS .one
  have hs2 : S₂ ≤ mm := hlS .two
  have k1 := Nat.mul_le_mul_right (uYZ prim.C E) (Nat.add_le_add_right hl1 1)
  have k2 := Nat.mul_le_mul_right (uYZ prim.C E) (Nat.add_le_add_right hl2 1)
  have k3 := Nat.mul_le_mul_right (uYZ prim.C E) (Nat.add_le_add_right hlG 1)
  have k4 := Nat.mul_le_mul_left nB
    (Nat.mul_le_mul_right (uYZ prim.C E) (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hlT) 4))
  have k5 := Nat.mul_le_mul_right (uYZ prim.C E) (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hs1) (5 * P.d)) 7)
  have k6 := Nat.mul_le_mul_right (uYZ prim.C E) (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hs2) (5 * P.d)) 7)
  unfold yC
  refine (Comp.TimeB.of_detB hmB).bind_le (fun x hx => ?_) (t₂ :=
    (c₁ + 1) * uYZ prim.C E + (3 * uYZ prim.C E + ((c₂ + 1) * uYZ prim.C E +
    (3 * uYZ prim.C E + ((cg + 1) * uYZ prim.C E + (3 * uYZ prim.C E +
    (nB * ((2 * Tn + 4) * uYZ prim.C E) +
    ((3 * P.d * (prim.C * Eb ^ 2) + (5 * P.d + 7 * S₁ + 7) * uYZ prim.C E) +
    ((3 * P.d * (prim.C * Eb ^ 2) + (5 * P.d + 7 * S₂ + 7) * uYZ prim.C E) +
    (5 + nB) * (2 * uYZ prim.C E)))))))))) ?_
  · subst hx
    refine (tm_halfSumC prim hE _ (hsC .one)).bind_le (fun e₁ he₁ => ?_) le_rfl
    refine (tm_zpowC prim hN (by omega) hNE (hcdE .one) he₁).bind_le (fun y₁ hy₁ => ?_) le_rfl
    refine (tm_halfSumC prim hE _ (hsC .two)).bind_le (fun e₂ he₂ => ?_) le_rfl
    refine (tm_zpowC prim hN (by omega) hNE (hcdE .two) he₂).bind_le (fun y₂ hy₂ => ?_) le_rfl
    refine (tm_halfSumC prim hE _ hsG).bind_le (fun eg heg => ?_) le_rfl
    refine (tm_zpowC prim hN (by omega) hNE hg1E heg).bind_le (fun yg hyg => ?_) le_rfl
    refine hplist.bind_le (fun yp hyp => ?_) le_rfl
    refine (hside .one β₁ (fun j => (hβ j).1) hβd.1).bind_le (fun s₁ hs₁ => ?_) le_rfl
    refine (hside .two β₂ (fun j => (hβ j).2) hβd.2).bind_le (fun s₂ hs₂ => ?_) le_rfl
    refine (hprod _ fun y hy => ?_).mono
      (le_of_eq (by simp only [List.length_cons, hyp.2]; ring)) fun _ h => h
    simp only [List.mem_cons] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | hy
    · exact hy₁
    · exact hy₂
    · exact hyg
    · exact hs₁
    · exact hs₂
    · exact hyp.1 y hy
  · have hU1 := hU.1
    ring_nf at k1 k2 k3 k4 k5 k6 hU1 ⊢
    omega

theorem tList_length_le {R : ℕ} (x : Fin R → ZMod 2) : (tList x).length ≤ R := by
  unfold tList
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-- **`Y`, its checks, `Z`, `gcd(Z − Y, N)`** (`yzComp`, PDF p. 46) by §2.1 primitives:
worst-case time. -/
theorem tm_yzComp {n nb T Eb mm : ℕ} (hN : 2 ≤ P.N) (hNn : P.N < 2 ^ n) (hE : 2 ≤ E)
    (hE3 : 3 * n + 2 ≤ E)
    (hEfd : 2 * ((n + P.d + 2) * P.d) + 3 * (n + P.d + 2) + P.d + 4 ≤ E)
    (hEm : prim.C * n + n + 1 ≤ E) (hEb : E ≤ Eb) (hEb3 : 3 * n + nb + 3 ≤ Eb)
    (hBN : P.B < P.N) (hg₀ : σ.C.g₀ ≤ P.N) (hg₁ : σ.C.g₁ ≤ P.N) (hT : 1 ≤ T) (hTE : T ≤ E)
    (hTnE : T + n ≤ E)
    (pl : List ℕ) (hpl : pl = primesB (P := P)) (zs ms : List ℕ) (hzs : ∀ z ∈ zs, z < 2 ^ T)
    (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (lam : Fin 3 → ZMod 2) (β₁ β₂ : ℤ[X])
    (hcd : ∀ ι, (cdS σ ι).natAbs ≤ 2 * P.N)
    (hcf : ∀ ι i, (cfN σ.C (σ.X.vec ι) i).natAbs ≤ 2 * P.N)
    (hβ : ∀ j, (β₁.coeff j).natAbs < 2 ^ nb ∧ (β₂.coeff j).natAbs < 2 ^ nb)
    (hβd : β₁.natDegree < P.d ∧ β₂.natDegree < P.d)
    (hpr : ∀ ι, ∀ y ∈ (rsOf L (xvec xs lam)).flatMap fun r => sideList r ι,
      y.1.1.natAbs ≤ P.N ∧ y.1.2.natAbs ≤ P.N)
    (hnr : ∀ r ∈ rsOf L (xvec xs lam), ∀ x ∈ r.trees, x.2.nrat.natAbs < 2 ^ T)
    (hcnt : ((rsOf L (xvec xs lam)).flatMap fun r => r.trees.map fun x => (r, x)).length * T <
      2 ^ E)
    (hsC : ∀ ι, (((rsOf L (xvec xs lam)).flatMap (cdExponentTerms · ι)).map Int.natAbs).sum <
      2 ^ E)
    (hsG : (((rsOf L (xvec xs lam)).flatMap expGTerms).map Int.natAbs).sum < 2 ^ E)
    (hlC : ∀ ι, ((rsOf L (xvec xs lam)).flatMap (cdExponentTerms · ι)).length ≤ mm)
    (hlG : ((rsOf L (xvec xs lam)).flatMap expGTerms).length ≤ mm)
    (hlT : ((rsOf L (xvec xs lam)).flatMap fun r => r.trees.map fun x => (r, x)).length ≤ mm)
    (hlS : ∀ ι, ((rsOf L (xvec xs lam)).flatMap fun r => sideList r ι).length ≤ mm) :
    (yzComp prim σ pl zs ms L xs lam β₁ β₂).TimeB (6 * P.d * (prim.C * Eb ^ 2) +
      (45 + 20 * mm + 10 * P.d + 2 * (primesB (P := P)).length * mm +
        6 * (primesB (P := P)).length + 5 * L.length) * uYZ prim.C E) (fun _ => True) := by
  subst hpl
  have hU := uT_facts prim.C E
  obtain ⟨p1, p2, p3⟩ := pow_facts hNn
  have hnE : n ≤ E := by omega
  have hNE : P.N < 2 ^ E := lt_of_lt_of_le hNn (Nat.pow_le_pow_right (by norm_num) hnE)
  have hNE' : ((P.N : ℤ)).natAbs < 2 ^ E := natAbs_natCast_lt hNE
  have hy := tm_yC prim σ hN hNn hE hE3 hEfd hEm hEb hEb3 hBN hg₀ hg₁ hT hTE
    _ rfl (rsOf L (xvec xs lam)) β₁ β₂ hcd hcf hβ hβd hpr hnr hcnt hsC hsG hlC hlG hlT hlS
  have htl := tList_length_le (xvec xs lam)
  set tl := (tList (xvec xs lam)).length
  have k1 := Nat.mul_le_mul_right (2 * uYZ prim.C E) htl
  have : NeZero P.N := ⟨by omega⟩
  have h3C : 3 * prim.C ≤ uYZ prim.C E := by
    unfold uYZ
    have h1 : 3 * prim.C ≤ (prim.C + 1) ^ 3 := by
      have : (prim.C + 1) ^ 3 = prim.C ^ 3 + 3 * prim.C ^ 2 + 3 * prim.C + 1 := by ring
      omega
    exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos E)))
  have h3R := Nat.mul_le_mul_left L.length h3C
  unfold yzComp
  refine (Comp.TimeB.of_detB (detB_xvecC prim xs lam)).bind_le (fun x hx => ?_)
    (t₂ := 6 * P.d * (prim.C * Eb ^ 2) +
      (45 + 20 * mm + 10 * P.d + 2 * (primesB (P := P)).length * mm +
        6 * (primesB (P := P)).length + 4 * L.length) * uYZ prim.C E) (by linarith [h3R])
  subst hx
  refine hy.bind_le (fun Y hY => ?_) (t₂ := prim.C * E ^ 2 + (2 * uYZ prim.C E +
    (tl * (2 * uYZ prim.C E) + (tl * (2 * uYZ prim.C E) + (prim.C * E ^ 2 + prim.C * E ^ 2)))))
    (by nlinarith [hU.1])
  refine (Comp.TimeB.of_bnd (prim.bnd_gcdC (by omega) (hY.natAbs_lt hNE) hNE')).bind_le
    (fun gY _ => ?_) le_rfl
  refine (tm_mulModC prim (by omega) (by omega) hNE (hY.natAbs_lt hNE) (hY.natAbs_lt hNE) (by
      rw [Int.natAbs_mul]
      have : Y.natAbs ≤ P.N := by have := hY.1; have := hY.2; omega
      exact lt_of_lt_of_le (lt_of_le_of_lt (Nat.mul_le_mul this this) p2)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))).bind_le (fun Y2 _ => ?_) le_rfl
  refine (tm_prodModC prim hN (by omega) hNE _ fun y hy => ?_).bind_le
    (t₂ := tl * (2 * uYZ prim.C E) + (prim.C * E ^ 2 + prim.C * E ^ 2)) (fun W _ => ?_)
    (by simp [tl])
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    have h1 : (((L.map Prod.fst).getD i 1).val : ℤ).natAbs < P.N := by
      rw [Int.natAbs_natCast]; exact ZMod.val_lt _
    have h2 : (((L.map Prod.fst).getD i 1).val : ℤ).natAbs * P.N < P.N * P.N :=
      Nat.mul_lt_mul_of_pos_right h1 (by omega)
    exact lt_of_lt_of_le (h2.trans p2) (Nat.pow_le_pow_right (by norm_num) (by omega))
  split
  · refine (tm_prodModC prim hN (by omega) hNE _ fun y hy => ?_).bind_le
      (t₂ := prim.C * E ^ 2 + prim.C * E ^ 2) (fun Z hZ => ?_) (by simp [tl])
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      have : zs.getD (ms.getD i 0) 0 < 2 ^ T := by
        rw [List.getD_eq_getElem?_getD]
        rcases h : zs[ms.getD i 0]? with _ | z
        · simp
        · simp only [Option.getD_some]; exact hzs z (List.mem_of_getElem? h)
      rw [Int.natAbs_natCast]
      calc zs.getD (ms.getD i 0) 0 * P.N < 2 ^ T * 2 ^ n := Nat.mul_lt_mul'' this hNn
        _ = 2 ^ (T + n) := (pow_add _ _ _).symm
        _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) hTnE
    have hZY : (Z - Y).natAbs < 2 ^ E := by
      have := hZ.1; have := hZ.2; have := hY.1; have := hY.2
      have : (Z - Y).natAbs < 2 ^ (n + 1) := by omega
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
    refine (Comp.TimeB.of_bnd (prim.bnd_subC (by omega) (hZ.natAbs_lt hNE)
      (hY.natAbs_lt hNE))).bind_le (fun D hD => ?_) le_rfl
    obtain ⟨rfl, -⟩ := hD
    refine (Comp.TimeB.of_bnd (prim.bnd_gcdC (by omega) hZY hNE')).bind_le (t₂ := 0)
      (fun d _ => Comp.timeB_pure trivial) (by omega)
  · exact Comp.timeB_pure trivial

end YZTime

/-! ### Steps 4–5 with `yzComp` charged at its primitives' time -/

section Gen

variable {P : Params}

theorem ok_step45Cont (σ : Setup P) (pl zs : List ℕ) (acc : List (ℕ × Acc))
    (L : List (ZMod P.N × PRel)) (xs : Fin 3 → Fin L.length → ZMod 2)
    (found : Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X]))) (prim : Primitives) :
    (match found with
      | none => Comp.pure .fail
      | some (lam, (β₁, β₂)) => yzComp prim σ pl zs (acc.map Prod.fst) L xs lam β₁ β₂ :
        Comp (DOut Bool)).Ok := by
  rcases found with _ | ⟨lam, β₁, β₂⟩
  · exact Comp.ok_pure _
  · exact ok_yzComp prim σ _ _ _ _ _ _ _ _

/-- One pass of the `λ` loop (PDF p. 46), time: `x = ∑_s λ_s x⁽ˢ⁾` by at most three XORs
(`xvecC`) and two Lemma 5.2 invocations; the square roots it holds are those Lemma 5.2 returns
(`Ist`). -/
theorem tb_lamPass (σ : Setup P) (prim : Primitives) [StatedStepCosts prim.C]
    (L : List (ZMod P.N × PRel))
    (xs : Fin 3 → Fin L.length → ZMod 2) (lam : Fin 3 → ZMod 2)
    (st : Option ((Fin 3 → ZMod 2) × (ℤ[X] × ℤ[X]))) {e : ℝ≥0∞} {d B : ℕ}
    (h : ∀ ι, (sqrtSideC prim σ ι (pairs (rsOf L (xvec xs lam)) ι)).TB e (Qβ d B))
    (hst : Ist d B st) :
    (lamPass prim σ L xs lam st).TB (((3 * (prim.C * L.length) : ℕ) : ℝ≥0∞) + (e + e))
      (Ist d B) := by
  rcases st with _ | f
  · rw [lamPass]
    refine ((detB_xvecC prim xs lam).tb (meas_xvecC prim xs lam)).bind (fun x => ?_)
      fun x hx => ?_
    · exact Comp.meas_bind (ok_sqrtSideC prim σ _ _).1 fun o₁ => (ok_lamCont σ prim lam _ o₁).1
    subst hx
    refine (h .one).bind (e₂ := e) (fun o₁ => (ok_lamCont σ prim lam _ o₁).1) fun o₁ h₁ =>
      ((h .two).bind (e₂ := 0) (R := Ist d B) (fun o₂ => ?_)
        fun o₂ h₂ => ?_).mono (by simp) fun _ h => h
    · rcases o₁ with _ | β₁ <;> rcases o₂ with _ | β₂ <;> exact Comp.meas_pure _
    · rcases o₁ with _ | β₁ <;> rcases o₂ with _ | β₂
      · exact Comp.tb_pure fun f hf => by cases hf
      · exact Comp.tb_pure fun f hf => by cases hf
      · exact Comp.tb_pure fun f hf => by cases hf
      · exact Comp.tb_pure fun f hf => by cases hf; exact ⟨h₁, h₂⟩
  · exact (Comp.tb_pure hst).mono zero_le fun _ h => h

theorem natDegree_lt_of_degree_lt {β : ℤ[X]} {d : ℕ} (hd1 : 1 ≤ d) (h : β.degree < d) :
    β.natDegree < d := by
  by_cases h0 : β = 0
  · subst h0; simp; omega
  · exact (Polynomial.natDegree_lt_iff_degree_lt h0).2 h

/-- The facts `tm_yzComp` uses about `T_x`'s relations, from the accepted records, for
`mm 2^T < 2^E` (the integers formed are below `2^E`). -/
theorem yz_data_time (acc : List (ℕ × Acc)) (x : Fin (accList (P := P) acc).length → ZMod 2)
    {T mm E : ℕ} (hpair : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, ∀ w ∈ DescCtx.treePairs t.2, PairOK P.N w)
    (hbits : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, Sized.bits t.2 ≤ T)
    (hmm : (acc.map recCount).sum ≤ mm) (hmT : mm * 2 ^ T < 2 ^ E) :
    let rs := rsOf (accList (P := P) acc) x
    (∀ ι, ∀ y ∈ rs.flatMap fun r => sideList r ι, y.1.1.natAbs ≤ P.N ∧ y.1.2.natAbs ≤ P.N) ∧
    (∀ r ∈ rs, ∀ x ∈ r.trees, x.2.nrat.natAbs < 2 ^ T) ∧
    (rs.flatMap fun r => r.trees.map fun x => (r, x)).length * T < 2 ^ E ∧
    (∀ ι, ((rs.flatMap (cdExponentTerms · ι)).map Int.natAbs).sum < 2 ^ E) ∧
    ((rs.flatMap expGTerms).map Int.natAbs).sum < 2 ^ E ∧
    (∀ ι, (rs.flatMap (cdExponentTerms · ι)).length ≤ mm) ∧
    (rs.flatMap expGTerms).length ≤ mm ∧
    (rs.flatMap fun r => r.trees.map fun x => (r, x)).length ≤ mm ∧
    (∀ ι, (rs.flatMap fun r => sideList r ι).length ≤ mm) := by
  intro rs
  have htr : ∀ r ∈ rs, ∀ z ∈ r.trees, ∃ y ∈ acc, ∃ t ∈ y.2.2.1.2, z = (t.1, treeRel t.2) := by
    intro r hr z hz
    obtain ⟨y, hy, rfl⟩ := rs_mem hr
    rw [accRel_trees] at hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hz
    exact ⟨y, hy, t, ht, rfl⟩
  have hsig : ∀ r ∈ rs, ∀ z ∈ r.trees, ∀ nd ∈ z.2.nodes, nd.σ.natAbs < 2 ^ T := by
    intro r hr z hz nd hnd
    obtain ⟨y, hy, t, ht, rfl⟩ := htr r hr z hz
    simp only [treeRel] at hnd
    obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hnd
    exact natAbs_lt_of_bits ((bits_sig_le t.2 hn).trans (hbits y hy t ht))
  have hT2 : T < 2 ^ T := Nat.lt_two_pow_self
  have hmT' : mm * T < 2 ^ E := lt_of_le_of_lt (Nat.mul_le_mul_left _ hT2.le) hmT
  have hlenC : ∀ ι, (rs.flatMap (cdExponentTerms · ι)).length ≤ mm := fun ι => by
    rw [List.length_flatMap]
    exact (rs_sum_le acc x _).trans ((List.sum_le_sum fun y _ =>
      expCTerms_length_le y ι).trans hmm)
  have hlenG : (rs.flatMap expGTerms).length ≤ mm := by
    rw [List.length_flatMap]
    exact (rs_sum_le acc x _).trans ((List.sum_le_sum fun y _ =>
      expGTerms_length_le y).trans hmm)
  refine ⟨fun ι y hy => ?_, fun r hr z hz => ?_, ?_, fun ι => ?_, ?_, hlenC, hlenG,
    (trees_length_le (P := P) acc x).trans hmm,
    fun ι => (sideList_flat_length_le (P := P) acc ι x).trans hmm⟩
  · have hw : y.1 ∈ pairs rs ι := List.mem_map_of_mem hy
    obtain ⟨y', hy', t, ht, hwt⟩ := pairs_mem acc ι x hw
    obtain ⟨h1, h2, h3, h4, -⟩ := hpair y' hy' t ht y.1 hwt
    omega
  · obtain ⟨y, hy, t, ht, rfl⟩ := htr r hr z hz
    exact natAbs_lt_of_bits ((bits_nrat_le t.2).trans (hbits y hy t ht))
  · have := trees_length_le (P := P) acc x
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (this.trans hmm)) hmT'
  · have hle : ∀ z ∈ (rs.flatMap (cdExponentTerms · ι)).map Int.natAbs, z ≤ 2 ^ T := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      obtain ⟨r, hr, hu⟩ := List.mem_flatMap.1 hu
      unfold cdExponentTerms at hu
      obtain ⟨w, hw, hu⟩ := List.mem_flatMap.1 hu
      rcases List.mem_append.1 hu with hu | hu
      · rw [List.mem_singleton.1 hu]
        have := Nat.one_le_two_pow (n := T)
        split_ifs <;> simp <;> omega
      · obtain ⟨nd, hnd, rfl⟩ := List.mem_map.1 hu
        have := hsig r hr w hw nd hnd
        split_ifs <;> simp <;> omega
    have := List.sum_le_length_nsmul _ _ hle
    rw [List.length_map, smul_eq_mul] at this
    have := Nat.mul_le_mul_right (2 ^ T) (hlenC ι)
    omega
  · have hle : ∀ z ∈ (rs.flatMap expGTerms).map Int.natAbs, z ≤ 1 := by
      intro z hz
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
      obtain ⟨r, hr, hu⟩ := List.mem_flatMap.1 hu
      unfold expGTerms at hu
      obtain ⟨w, -, rfl⟩ := List.mem_map.1 hu
      split_ifs <;> simp
    have := List.sum_le_length_nsmul _ _ hle
    rw [List.length_map, smul_eq_mul, mul_one] at this
    have : mm ≤ mm * 2 ^ T := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    omega

/-- The time of `Y, Z, gcd(Z − Y, N)` by §2.1 primitives (`tm_yzComp`) for `R` accepted
records, `π(B)` primes nB, `mm` pairs, bit bounds `E` and Eb. -/
def tYZ (C d mm nB R E Eb : ℕ) : ℕ :=
  6 * d * (C * Eb ^ 2) + (45 + 20 * mm + 10 * d + 2 * nB * mm + 6 * nB + 5 * R) * uYZ C E

/-- **Expected time of Steps 4–5** for given sizes, `yzComp` at its primitives' time:
Gaussian elimination by XORs (`gaussTime`, `detB_gaussC`) `+` the seven `x = ∑_s λ_s x⁽ˢ⁾` of the
`λ` loop (`3 C R` each, `detB_xvecC`) `+ 14` invocations of Lemma 5.2 `+ tYZ` (`Y, Z, gcd`, PDF
p. 49). -/
theorem tb_step45C_gen (prim : Primitives) [StatedStepCosts prim.C] {K : ℝ}
    (hK : SqrtCostBound prim K)
    (D : SetupData P) (hpl : D.2.2.1 = primesB (P := P)) {Lr : ℕ} (hLr : lg D.2.1.1 ≤ Lr)
    (zs : List ℕ) (acc : List (ℕ × Acc)) {n T mm E Eb : ℕ} (hN : 2 ≤ P.N)
    (hNn : P.N < 2 ^ n) (hE : 2 ≤ E) (hd1 : 1 ≤ P.d) (hE3 : 3 * n + 2 ≤ E)
    (hEfd : 2 * ((n + P.d + 2) * P.d) + 3 * (n + P.d + 2) + P.d + 4 ≤ E)
    (hEm : prim.C * n + n + 1 ≤ E) (hEb : E ≤ Eb)
    (hEb3 : 3 * n + (FormField.Bbit P.d P.M P.N mm + 1) + 3 ≤ Eb)
    (hBN : P.B < P.N) (hg₀ : D.1.C.g₀ ≤ P.N) (hg₁ : D.1.C.g₁ ≤ P.N) (hT : 1 ≤ T)
    (hTE : T ≤ E) (hTnE : T + n ≤ E) (hmT : mm * 2 ^ T < 2 ^ E)
    (hS : ∀ ι, SideHyp D.1 ι) (hcd : ∀ ι, (cdS D.1 ι).natAbs ≤ 2 * P.N)
    (hcf : ∀ ι i, (cfN D.1.C (D.1.X.vec ι) i).natAbs ≤ 2 * P.N)
    (hpair : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, ∀ w ∈ DescCtx.treePairs t.2, PairOK P.N w)
    (hbits : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, Sized.bits t.2 ≤ T)
    (hmm : (acc.map recCount).sum ≤ mm) (hzs : ∀ z ∈ zs, z < 2 ^ T) :
    (step45C prim D zs acc).TB
      (((prim.C * (Lr + 2) ^ 2 : ℕ) : ℝ≥0∞) +
        (((gaussTime prim.C acc.length (D.2.1.1 - 3) : ℕ) : ℝ≥0∞) +
        (((7 * (3 * (prim.C * acc.length)) : ℕ) : ℝ≥0∞) +
        (14 * ENNReal.ofReal (K * P.d ^ 3 * (FormField.Bbit P.d P.M P.N mm : ℝ) ^ 2 + K) +
          ((tYZ prim.C P.d mm (primesB (P := P)).length acc.length E Eb : ℕ) : ℝ≥0∞)))))
      (fun _ => True) := by
  set B := FormField.Bbit P.d P.M P.N mm
  set e := ENNReal.ofReal (K * P.d ^ 3 * (B : ℝ) ^ 2 + K)
  have hN1 : 1 ≤ P.N := by omega
  have hlen : (accList (P := P) acc).length = acc.length := List.length_map _
  have hside : ∀ (xs : Fin 3 → Fin (accList (P := P) acc).length → ZMod 2)
      (lam : Fin 3 → ZMod 2) (ι : Side),
      (sqrtSideC prim D.1 ι (pairs (rsOf (accList (P := P) acc) (xvec xs lam)) ι)).TB e
        (Qβ P.d B) := by
    intro xs lam ι
    have hab : ∀ w ∈ pairs (rsOf (accList (P := P) acc) (xvec xs lam)) ι, PairOK P.N w :=
      fun w hw => by
        obtain ⟨y, hy, t, ht, hwt⟩ := pairs_mem acc ι _ hw
        exact hpair y hy t ht w hwt
    have hl := (pairs_length_le (P := P) acc ι (xvec xs lam)).trans hmm
    have h1 := (tb_sqrtSideC D.1 prim hK (hS ι) _ hab).and_aeOut
      (Comp.aeOut_of_allOut (sb_sqrtSideC D.1 prim hK (hS ι) hN1 _ hab hl).allOut)
    refine h1.mono ?_ fun _ h => h.2
    apply ENNReal.ofReal_le_ofReal
    have hB := Bbit_mono P.d P.M P.N hN1 (hS ι).1 hl
    have hB' : (FormField.Bbit P.d P.M P.N
        (pairs (rsOf (accList acc) (xvec xs lam)) ι).length : ℝ) ≤ B := by exact_mod_cast hB
    have h0 : (0 : ℝ) ≤ FormField.Bbit P.d P.M P.N
        (pairs (rsOf (accList acc) (xvec xs lam)) ι).length := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ K * P.d ^ 3 := by have := hK.1; positivity
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hB' 2) hK0
    linarith
  have hdr : (((D.2.1.1 : ℕ) : ℤ) - 3).toNat = D.2.1.1 - 3 := by omega
  unfold step45C
  refine Comp.TB.bind (Q := (· = ((D.2.1.1 : ℕ) : ℤ) - 3))
    ((Comp.DetB.tb (detB_subC_three prim hLr)) (prim.meas_subC _ _)) (fun dr => ?_)
    (fun dr hdr' => ?_)
  · refine Comp.meas_bind (ok_gaussC prim _).1 fun ok => ?_
    rcases ok with _ | xs
    · exact Comp.meas_pure _
    · exact (Comp.ok_bind (Comp.ok_iterate (ok_lamPass prim D.1 _ xs) _ _) fun found =>
        ok_step45Cont D.1 D.2.2.1 zs acc _ xs found prim).1
  subst hdr'
  rw [hdr]
  refine Comp.TB.bind (Q := (· = Gauss.gaussKernel (storedV acc (D.2.1.1 - 3))))
    (((detB_gaussC prim (storedV acc (D.2.1.1 - 3))).tb (ok_gaussC prim _).1).mono
      (by rw [hlen]) fun _ h => h) (fun ok => ?_)
    (fun ok hok => ?_)
  · rcases ok with _ | xs
    · exact Comp.meas_pure _
    · exact (Comp.ok_bind (Comp.ok_iterate (ok_lamPass prim D.1 _ xs) _ _) fun found =>
        ok_step45Cont D.1 D.2.2.1 zs acc _ xs found prim).1
  rcases ok with _ | xs
  · exact (Comp.tb_pure (Q := fun _ => True) trivial).mono zero_le fun _ _ => trivial
  dsimp only
  have hit := Comp.tb_iterate (fun lam st => (ok_lamPass prim D.1 _ xs lam st).1) (Ist P.d B)
    (fun _ => ((3 * (prim.C * (accList (P := P) acc).length) : ℕ) : ℝ≥0∞) + (e + e))
    (fun lam st hst => tb_lamPass D.1 prim _ xs lam st (hside xs lam) hst)
    lambdas none (fun f hf => by cases hf)
  refine (hit.bind (e₂ := ((tYZ prim.C P.d mm (primesB (P := P)).length acc.length E Eb : ℕ) :
      ℝ≥0∞)) (R := fun _ => True)
    (fun found => (ok_step45Cont D.1 D.2.2.1 zs acc _ xs found prim).1)
    (fun found hfound => ?_)).mono ?_ fun _ _ => trivial
  · rcases found with _ | ⟨lam, β₁, β₂⟩
    · exact (Comp.tb_pure (Q := fun _ => True) trivial).mono zero_le fun _ _ => trivial
    obtain ⟨hq₁, hq₂⟩ := hfound _ rfl
    obtain ⟨hdeg₁, hc₁⟩ := hq₁ β₁ rfl
    obtain ⟨hdeg₂, hc₂⟩ := hq₂ β₂ rfl
    obtain ⟨d1, d2, d3, d4, d5, l1, l2, l3, l4⟩ :=
      yz_data_time (P := P) acc (xvec xs lam) hpair hbits hmm hmT
    have hyz := tm_yzComp prim D.1 (nb := B + 1) hN hNn hE hE3 hEfd hEm hEb hEb3 hBN hg₀ hg₁
      hT hTE hTnE _ hpl zs (acc.map Prod.fst) hzs (accList (P := P) acc) xs lam β₁ β₂ hcd hcf
      (fun j => ⟨natAbs_coeff_lt hc₁ j, natAbs_coeff_lt hc₂ j⟩)
      ⟨natDegree_lt_of_degree_lt hd1 hdeg₁, natDegree_lt_of_degree_lt hd1 hdeg₂⟩
      d1 d2 d3 d4 d5 l1 l2 l3 l4
    refine (hyz.tb (ok_yzComp prim D.1 _ _ _ _ _ _ _ _).1).mono ?_ fun _ _ => trivial
    unfold tYZ
    rw [hlen]
  · simp only [lambdas, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen]
    push_cast
    apply le_of_eq
    ring

/-! ### Numerics (PDF p. 49) -/

/-- The real arithmetic of `tYZ` (PDF p. 49): with `ℓ = ln N`, `a = L_N(1/3, 18.1)`,
`x = exp((ln ln N)²)`, `l = L_N(1/3, 0.1)`, both terms are `≤ (const) ℓ⁹ a² x² l³`. -/
theorem yz_real {C ℓ a x l mm nB R n T d lgm Bb E Eb : ℝ} (hC : 0 ≤ C) (hℓ : 1 ≤ ℓ)
    (ha : 1 ≤ a) (hx : 1 ≤ x) (hl : 1 ≤ l) (hmm0 : 0 ≤ mm) (hmm : mm ≤ 8 * ℓ * a * x)
    (_hnB0 : 0 ≤ nB) (hnB : nB ≤ 10 ^ 9 * a) (_hR0 : 0 ≤ R) (hR : R ≤ a) (hn0 : 0 ≤ n)
    (hn : n ≤ 4 * ℓ) (hT0 : 0 ≤ T) (hT : T ≤ 2 * l) (hd0 : 0 ≤ d) (hd : d ≤ ℓ)
    (hlg0 : 0 ≤ lgm) (hlg : lgm ≤ 100 * ℓ) (hBb0 : 0 ≤ Bb) (hBb : Bb ≤ 114 * ℓ ^ 4 * a * x)
    (hE : E = T + n + lgm + 2 * ((n + d + 2) * d) + 3 * (n + d + 2) + d + C * n + 10)
    (hEb : Eb = E + 3 * n + Bb + 4) :
    6 * d * (C * Eb ^ 2) + (45 + 20 * mm + 10 * d + 2 * nB * mm + 6 * nB + 5 * R) *
      ((C + 1) ^ 3 * (E + 1) ^ 3) ≤
    (6 * C * (283 + 4 * C) ^ 2 + 3 * 10 ^ 10 * (C + 1) ^ 3 * (153 + 4 * C) ^ 3) *
      (ℓ ^ 9 * (a ^ 2 * x ^ 2 * l ^ 3)) := by
  set cE := 153 + 4 * C with hcE
  set cB := 283 + 4 * C with hcB
  set Z := ℓ ^ 9 * (a ^ 2 * x ^ 2 * l ^ 3) with hZ
  have hcE0 : 0 ≤ cE := by positivity
  have hℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ hℓ
  have hℓℓ2 : ℓ ≤ ℓ ^ 2 := le_self_pow₀ hℓ two_ne_zero
  set V := ℓ ^ 2 * l with hV
  have hV1 : 1 ≤ V := one_le_mul_of_one_le_of_one_le hℓ2 hl
  have hℓ2V : ℓ ^ 2 ≤ V := le_mul_of_one_le_right (by positivity) hl
  have hℓV : ℓ ≤ V := hℓℓ2.trans hℓ2V
  have hlV : l ≤ V := le_mul_of_one_le_left (by linarith) hℓ2
  -- `E + 1 ≤ cE ℓ² l`
  have hk : n + d + 2 ≤ 7 * ℓ := by linarith
  have hkd : (n + d + 2) * d ≤ 7 * ℓ ^ 2 := by
    have := mul_le_mul hk hd hd0 (by positivity)
    linarith [show 7 * ℓ * ℓ = 7 * ℓ ^ 2 by ring]
  have hCn : C * n ≤ 4 * (C * V) := by
    have := mul_le_mul_of_nonneg_left (show n ≤ 4 * V by linarith) hC
    linarith [show C * (4 * V) = 4 * (C * V) by ring]
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hE1 : E + 1 ≤ cE * V := by
    rw [hE, hcE]
    linarith [show (153 + 4 * C) * V = 153 * V + 4 * (C * V) by ring]
  -- `Eb ≤ cB ℓ⁴ a x l`
  set W := ℓ ^ 4 * a * x * l with hW
  have hax : 1 ≤ a * x := one_le_mul_of_one_le_of_one_le ha hx
  have hℓ4 : ℓ ^ 2 ≤ ℓ ^ 4 := pow_le_pow_right₀ hℓ (by norm_num)
  have hVW : V ≤ W := by
    have h1 : ℓ ^ 2 ≤ ℓ ^ 4 * (a * x) := hℓ4.trans (le_mul_of_one_le_right (by positivity) hax)
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ l by linarith)
    linarith [show ℓ ^ 4 * (a * x) * l = W by rw [hW]; ring]
  have hW1 : 1 ≤ W := hV1.trans hVW
  have hBW : ℓ ^ 4 * a * x ≤ W := le_mul_of_one_le_right (by positivity) hl
  have hEb0 : 0 ≤ Eb := by rw [hEb]; positivity
  have hEb1 : Eb ≤ cB * W := by
    have := mul_le_mul_of_nonneg_left hVW hcE0
    rw [hEb, hcB]
    linarith [show (283 + 4 * C) * W = cE * W + 130 * W by rw [hcE]; ring]
  -- the first term
  have hZ1 : ℓ * W ^ 2 ≤ Z := by
    have h1 : ℓ * W ^ 2 = ℓ ^ 9 * (a ^ 2 * x ^ 2 * l ^ 2) := by rw [hW]; ring
    have h2 : l ^ 2 ≤ l ^ 3 := pow_le_pow_right₀ hl (by norm_num)
    rw [h1, hZ]
    gcongr
  have t1 : 6 * d * (C * Eb ^ 2) ≤ 6 * C * cB ^ 2 * Z := by
    have h1 : Eb ^ 2 ≤ (cB * W) ^ 2 := pow_le_pow_left₀ hEb0 hEb1 2
    calc 6 * d * (C * Eb ^ 2) ≤ 6 * ℓ * (C * (cB * W) ^ 2) := by gcongr
      _ = 6 * C * cB ^ 2 * (ℓ * W ^ 2) := by ring
      _ ≤ 6 * C * cB ^ 2 * Z := by gcongr
  -- the second term
  have hq : 1 ≤ ℓ * a ^ 2 * x := by
    have : 1 ≤ a ^ 2 := one_le_pow₀ ha
    have := one_le_mul_of_one_le_of_one_le hℓ this
    exact one_le_mul_of_one_le_of_one_le this hx
  have hc : 45 + 20 * mm + 10 * d + 2 * nB * mm + 6 * nB + 5 * R ≤
      3 * 10 ^ 10 * (ℓ * a ^ 2 * x) := by
    have h1 : nB * mm ≤ 10 ^ 9 * a * (8 * ℓ * a * x) := mul_le_mul hnB hmm hmm0 (by positivity)
    have h2 : ℓ * a * x ≤ ℓ * a ^ 2 * x := by
      have : a ≤ a ^ 2 := le_self_pow₀ ha two_ne_zero
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ ℓ by linarith)
      exact mul_le_mul_of_nonneg_right this (by linarith)
    have h3 : a ≤ ℓ * a ^ 2 * x := by
      have : a ≤ a ^ 2 := le_self_pow₀ ha two_ne_zero
      have h4 : a ^ 2 ≤ ℓ * a ^ 2 * x := by
        have := le_mul_of_one_le_left (show 0 ≤ a ^ 2 by positivity) hℓ
        exact this.trans (le_mul_of_one_le_right (by positivity) hx)
      linarith
    have h5 : ℓ ≤ ℓ * a ^ 2 * x := by
      have : 1 ≤ a ^ 2 * x := one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) hx
      have := le_mul_of_one_le_right (show 0 ≤ ℓ by linarith) this
      linarith [show ℓ * (a ^ 2 * x) = ℓ * a ^ 2 * x by ring]
    have h6 : 2 * nB * mm ≤ 16 * 10 ^ 9 * (ℓ * a ^ 2 * x) := by
      linarith [show 10 ^ 9 * a * (8 * ℓ * a * x) = 8 * 10 ^ 9 * (ℓ * a ^ 2 * x) by ring]
    linarith
  have hE3 : (C + 1) ^ 3 * (E + 1) ^ 3 ≤ (C + 1) ^ 3 * (cE ^ 3 * V ^ 3) := by
    have : (E + 1) ^ 3 ≤ (cE * V) ^ 3 := pow_le_pow_left₀ (by linarith) hE1 3
    rw [mul_pow] at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hZ2 : ℓ * a ^ 2 * x * V ^ 3 ≤ Z := by
    have h1 : ℓ * a ^ 2 * x * V ^ 3 = ℓ ^ 7 * (a ^ 2 * x * l ^ 3) := by rw [hV]; ring
    have h2 : ℓ ^ 7 ≤ ℓ ^ 9 := pow_le_pow_right₀ hℓ (by norm_num)
    have h3 : x ≤ x ^ 2 := le_self_pow₀ hx two_ne_zero
    rw [h1, hZ]
    have : a ^ 2 * x * l ^ 3 ≤ a ^ 2 * x ^ 2 * l ^ 3 := by gcongr
    exact mul_le_mul h2 this (by positivity) (by positivity)
  have t2 : (45 + 20 * mm + 10 * d + 2 * nB * mm + 6 * nB + 5 * R) *
      ((C + 1) ^ 3 * (E + 1) ^ 3) ≤ 3 * 10 ^ 10 * (C + 1) ^ 3 * cE ^ 3 * Z := by
    calc _ ≤ 3 * 10 ^ 10 * (ℓ * a ^ 2 * x) * ((C + 1) ^ 3 * (cE ^ 3 * V ^ 3)) :=
          mul_le_mul hc hE3 (by positivity) (by positivity)
      _ = 3 * 10 ^ 10 * (C + 1) ^ 3 * cE ^ 3 * (ℓ * a ^ 2 * x * V ^ 3) := by ring
      _ ≤ _ := by gcongr
  linarith [show (6 * C * cB ^ 2 + 3 * 10 ^ 10 * (C + 1) ^ 3 * cE ^ 3) * Z =
    6 * C * cB ^ 2 * Z + 3 * 10 ^ 10 * (C + 1) ^ 3 * cE ^ 3 * Z by ring]


/-- The bit bound `E` of the integers `yzComp` forms (other than in Horner on `β̂_ι`), for
`N < 2^n`, `d`, the tree bits `T` and `lgm = lg mm`. -/
def Eyz (C n d T lgm : ℕ) : ℕ :=
  T + n + lgm + 2 * ((n + d + 2) * d) + 3 * (n + d + 2) + d + C * n + 10

/-- **The time of `Y, Z, gcd(Z − Y, N)` by §2.1 primitives is `≤ L_N(1/3, 37)`** (PDF p. 49
states `≤ L_N(1/3, 19)` for it; the primitives' own count is `π(B) · mm` divisions of `v_p` on
`L_N(1/3, 0.1)`-bit operands and Horner on `β̂_ι`'s `B_bit`-bit coefficients): `tYZ ≤
K ℓ⁹ a² x² l³ ≤ e^{0.49 Λ} L_N(1/3, 36.51)`. -/
theorem yz_total (C : ℕ) {N mm nB R n T d lgm Bb : ℕ}
    (hℓ : 1 ≤ log (N : ℝ)) (hΛ : 0 ≤ Lambda13 (N : ℝ))
    (hpoly : (6 * C * (283 + 4 * C) ^ 2 + 3 * 10 ^ 10 * (C + 1) ^ 3 * (153 + 4 * C) ^ 3) *
      (log (N : ℝ) + 1) ^ 9 ≤ exp (0.49 * Lambda13 (N : ℝ)))
    (hx1 : 1 ≤ exp (log (log (N : ℝ)) ^ 2))
    (hX : exp (log (log (N : ℝ)) ^ 2) ≤ exp (1e-5 * Lambda13 N))
    (hmm : (mm : ℝ) ≤ 8 * log (N : ℝ) * L13 N 18.1 * exp (log (log (N : ℝ)) ^ 2))
    (hnB : (nB : ℝ) ≤ 10 ^ 9 * L13 N 18.1) (hR : (R : ℝ) ≤ L13 N 18.1)
    (hn : (n : ℝ) ≤ 4 * log (N : ℝ)) (hT : (T : ℝ) ≤ 2 * L13 N 0.1)
    (hd : (d : ℝ) ≤ log (N : ℝ)) (hlg : (lgm : ℝ) ≤ 100 * log (N : ℝ))
    (hBb : (Bb : ℝ) ≤ 114 * log (N : ℝ) ^ 4 * L13 N 18.1 * exp (log (log (N : ℝ)) ^ 2)) :
    (tYZ C d mm nB R (Eyz C n d T lgm) (Eyz C n d T lgm + 3 * n + Bb + 4) : ℝ) ≤
      L13 N 37 := by
  have ha1 : 1 ≤ L13 N 18.1 := one_le_exp (by positivity)
  have hl1 : 1 ≤ L13 N 0.1 := one_le_exp (by positivity)
  have key := yz_real (C := C) (ℓ := log (N : ℝ)) (a := L13 N 18.1)
    (x := exp (log (log (N : ℝ)) ^ 2)) (l := L13 N 0.1) (mm := mm) (nB := nB) (R := R)
    (n := n) (T := T) (d := d) (lgm := lgm) (Bb := Bb) (E := (Eyz C n d T lgm : ℕ))
    (Eb := ((Eyz C n d T lgm + 3 * n + Bb + 4 : ℕ) : ℝ))
    (Nat.cast_nonneg _) hℓ ha1 hx1 hl1 (Nat.cast_nonneg _) hmm (Nat.cast_nonneg _) hnB
    (Nat.cast_nonneg _) hR (Nat.cast_nonneg _) hn (Nat.cast_nonneg _) hT (Nat.cast_nonneg _) hd
    (Nat.cast_nonneg _) hlg (Nat.cast_nonneg _) hBb (by simp only [Eyz]; push_cast; ring)
    (by push_cast; ring)
  have hax : L13 N 18.1 ^ 2 * exp (log (log (N : ℝ)) ^ 2) ^ 2 * L13 N 0.1 ^ 3 ≤
      L13 N 36.51 := by
    have hxL : exp (log (log (N : ℝ)) ^ 2) ^ 2 ≤ L13 N 0.01 := by
      calc exp (log (log (N : ℝ)) ^ 2) ^ 2 ≤ exp (1e-5 * Lambda13 N) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hX 2
        _ = exp (2e-5 * Lambda13 N) := by rw [← exp_nat_mul]; ring_nf
        _ ≤ L13 N 0.01 := exp_le_exp.2 (by nlinarith)
    have h2 : L13 N 18.1 ^ 2 = L13 N 36.2 := by rw [sq, L13_mul]; norm_num
    have h3 : L13 N 0.1 ^ 3 = L13 N 0.3 := by
      rw [pow_succ, sq, L13_mul, L13_mul]; norm_num
    rw [h2, h3]
    calc L13 N 36.2 * exp (log (log (N : ℝ)) ^ 2) ^ 2 * L13 N 0.3
        ≤ L13 N 36.2 * L13 N 0.01 * L13 N 0.3 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxL (L13_pos _ _).le)
            (L13_pos _ _).le
      _ = L13 N 36.51 := by rw [L13_mul, L13_mul]; norm_num
  set cst : ℝ := 6 * C * (283 + 4 * C) ^ 2 + 3 * 10 ^ 10 * (C + 1) ^ 3 * (153 + 4 * C) ^ 3
  have hcst : cst * log (N : ℝ) ^ 9 ≤ exp (0.49 * Lambda13 (N : ℝ)) := by
    have h1 : log (N : ℝ) ^ 9 ≤ (log (N : ℝ) + 1) ^ 9 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 9
    have : 0 ≤ cst := by positivity
    exact (mul_le_mul_of_nonneg_left h1 this).trans hpoly
  have hfin : cst * (log (N : ℝ) ^ 9 * (L13 N 18.1 ^ 2 * exp (log (log (N : ℝ)) ^ 2) ^ 2 *
      L13 N 0.1 ^ 3)) ≤ L13 N 37 := by
    calc _ = (cst * log (N : ℝ) ^ 9) *
          (L13 N 18.1 ^ 2 * exp (log (log (N : ℝ)) ^ 2) ^ 2 * L13 N 0.1 ^ 3) := by ring
      _ ≤ exp (0.49 * Lambda13 (N : ℝ)) * L13 N 36.51 :=
          mul_le_mul hcst hax (by positivity) (by positivity)
      _ = L13 N 37 := by
          show exp (0.49 * Lambda13 (N : ℝ)) * exp (36.51 * Lambda13 (N : ℝ)) =
            exp (37 * Lambda13 (N : ℝ))
          rw [← exp_add]; ring_nf
  have hcast : (tYZ C d mm nB R (Eyz C n d T lgm) (Eyz C n d T lgm + 3 * n + Bb + 4) : ℝ) =
      6 * d * (C * ((Eyz C n d T lgm + 3 * n + Bb + 4 : ℕ) : ℝ) ^ 2) +
        (45 + 20 * mm + 10 * d + 2 * nB * mm + 6 * nB + 5 * R) *
          ((C + 1) ^ 3 * ((Eyz C n d T lgm : ℕ) + 1) ^ 3) := by
    simp only [tYZ, uYZ]; push_cast; ring
  rw [hcast]
  exact key.trans hfin

/-- `lg mm ≤ 100 ln N` for the pair count `mm ≤ 8 ln N · L_N(1/3, 18.1) · exp((ln ln N)²)`. -/
theorem lg_mm_le {N mm : ℕ} (hℓ : 1 ≤ log (N : ℝ)) (hΛ : 0 ≤ Lambda13 (N : ℝ))
    (hX : exp (log (log (N : ℝ)) ^ 2) ≤ exp (1e-5 * Lambda13 N))
    (hmm : (mm : ℝ) ≤ 8 * log (N : ℝ) * L13 N 18.1 * exp (log (log (N : ℝ)) ^ 2)) :
    (lg mm : ℝ) ≤ 100 * log (N : ℝ) := by
  set ℓ := log (N : ℝ)
  set a := L13 N 18.1
  set x := exp (log (log (N : ℝ)) ^ 2)
  have hlam : Lambda13 (N : ℝ) ≤ ℓ := Lambda13_le_log hℓ
  have ha1 : 1 ≤ a := one_le_exp (by positivity)
  have hx1 : 1 ≤ x := one_le_exp (sq_nonneg _)
  have h3 : lg mm ≤ lg (mm + 3) := max_le_max le_rfl (Nat.size_le_size (by omega))
  have hlog3 : (1 : ℝ) < log 3 := by
    have := Real.exp_one_lt_d9
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith
  have hm3 : (3 : ℝ) ≤ ((mm + 3 : ℕ) : ℝ) := by
    push_cast; linarith [(Nat.cast_nonneg mm : (0 : ℝ) ≤ _)]
  have hlogm : 1 ≤ log ((mm + 3 : ℕ) : ℝ) :=
    hlog3.le.trans (log_le_log (by norm_num) hm3)
  have h4 := lg_le_four_log (m := mm + 3) (by omega) hlogm
  have hq : 1 ≤ ℓ * a * x :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hℓ ha1) hx1
  have h5 : ((mm + 3 : ℕ) : ℝ) ≤ 11 * (ℓ * a * x) := by
    push_cast; linarith [show 8 * ℓ * a * x = 8 * (ℓ * a * x) by ring]
  have h6 : log ((mm + 3 : ℕ) : ℝ) ≤ log 11 + log ℓ + log a + log x := by
    have := log_le_log (by linarith) h5
    rw [log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)] at this
    linarith
  have h11 : log (11 : ℝ) < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have : exp (3 : ℝ) = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [this]
    have h1 : (2.7182818283 : ℝ) ^ 3 < exp 1 ^ 3 := pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have h2 : (11 : ℝ) < 2.7182818283 ^ 3 := by norm_num
    linarith
  have hla : log a = 18.1 * Lambda13 (N : ℝ) := log_exp _
  have hlx : log x ≤ 1e-5 * Lambda13 (N : ℝ) := by
    rw [log_exp]; exact exp_le_exp.1 hX
  have hlℓ : log ℓ ≤ ℓ - 1 := log_le_sub_one_of_pos (by linarith)
  have : ((lg mm : ℕ) : ℝ) ≤ ((lg (mm + 3) : ℕ) : ℝ) := by exact_mod_cast h3
  nlinarith

/-- **The time sum of Steps 4–5** with `Y, Z, gcd` at its primitives' time (PDF p. 49):
`C R³ ≤ C L_N(1/3, 54.3)` (Gaussian elimination), `14 (K d³ B_bit² + K) ≤ L_N(1/3, 38)`
(Lemma 5.2) and `y ≤ L_N(1/3, 37)` (`yz_total`) add up to `≤ L_N(1/3, 55.05)` for
`R ≤ L_N(1/3, 18.1)`. -/
theorem time_numeric (K C : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C) : ∀ᶠ N : ℕ in Filter.atTop,
    ∀ (R Lr : ℝ) (mm : ℕ) (y : ℝ), 0 ≤ R → R ≤ L13 N 18.1 → 0 ≤ Lr → Lr ≤ L13 N 18.1 →
    (mm : ℝ) ≤ R * (2 * (Params.ofN N).r0 * (exp (log (log (N : ℝ)) ^ 2) + 1)) →
    y ≤ L13 N 37 →
    C * (Lr + 2) ^ 2 + (C * R ^ 3 + 14 * (K * (Params.ofN N).d ^ 3 *
        (FormField.Bbit (Params.ofN N).d (Params.ofN N).M N mm : ℝ) ^ 2 + K) +
      y) ≤ L13 N 55.05 := by
  filter_upwards [eventually_LargeN, Filter.eventually_gt_atTop Nalg,
    polylog_le_L13 (10 * C + 14 * 13000 * K + 2) 11 (show (0 : ℝ) < 0.74 by norm_num)]
    with N hL hN hpoly R Lr mm y hR0 hR hLr0 hLr hmm hy
  set P := Params.ofN N
  have hP : P.Spec := Params.ofN_spec N hN
  have hPN : P.N = N := rfl
  obtain ⟨-, hdl, -, -, -, hX, hlog, hlam⟩ := param_sizes hP hL
  rw [hPN] at hdl hX hlog hlam
  have hB := Bbit_le hP hL hR0 (mm := mm) (by rw [hPN]; exact hmm)
  rw [hPN] at hB
  clear_value P
  clear hN hP hL hmm
  set ℓ := log (N : ℝ)
  set X := exp (log (log (N : ℝ)) ^ 2)
  set Λ := Lambda13 (N : ℝ)
  have hΛ : 0 ≤ Λ := by linarith
  have hℓ : 1 ≤ ℓ := by linarith
  have hd : (P.d : ℝ) ≤ ℓ := by linarith
  have hd0 : (0 : ℝ) ≤ P.d := Nat.cast_nonneg _
  have hX1 : 1 ≤ X := one_le_exp (sq_nonneg _)
  have hL1 : 1 ≤ L13 N 18.1 := one_le_exp (by positivity)
  set A := L13 N 18.1
  have hB2 : (FormField.Bbit P.d P.M N mm : ℝ) ≤ 114 * ℓ ^ 4 * A * X := by
    have : R + 1 ≤ 2 * A := by linarith
    have h0 : 0 ≤ 57 * ℓ ^ 4 := by positivity
    calc _ ≤ 57 * ℓ ^ 4 * (R + 1) * X := hB
      _ ≤ 57 * ℓ ^ 4 * (2 * A) * X := by gcongr
      _ = _ := by ring
  have hBn : (0 : ℝ) ≤ FormField.Bbit P.d P.M N mm := Nat.cast_nonneg _
  have h52 : K * P.d ^ 3 * (FormField.Bbit P.d P.M N mm : ℝ) ^ 2 + K ≤
      13000 * K * ℓ ^ 11 * (A ^ 2 * X ^ 2) := by
    have h1 : (FormField.Bbit P.d P.M N mm : ℝ) ^ 2 ≤ (114 * ℓ ^ 4 * A * X) ^ 2 :=
      pow_le_pow_left₀ hBn hB2 2
    have h2 : (P.d : ℝ) ^ 3 ≤ ℓ ^ 3 := pow_le_pow_left₀ hd0 hd 3
    have h3 : K * P.d ^ 3 * (FormField.Bbit P.d P.M N mm : ℝ) ^ 2 ≤
        K * ℓ ^ 3 * (114 * ℓ ^ 4 * A * X) ^ 2 := by gcongr
    have h4 : 1 ≤ ℓ ^ 11 * (A ^ 2 * X ^ 2) := by
      exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hℓ)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) (one_le_pow₀ hX1))
    have : K * ℓ ^ 3 * (114 * ℓ ^ 4 * A * X) ^ 2 = 12996 * K * ℓ ^ 11 * (A ^ 2 * X ^ 2) := by
      ring
    nlinarith
  set L5 := L13 N 54.31
  have hXL : X ^ 2 ≤ L13 N 0.01 := by
    calc X ^ 2 ≤ exp (1e-5 * Λ) ^ 2 := pow_le_pow_left₀ (by linarith) hX 2
      _ = exp (2e-5 * Λ) := by rw [← exp_nat_mul]; ring_nf
      _ ≤ L13 N 0.01 := exp_le_exp.2 (by nlinarith)
  have hA2 : A ^ 2 * X ^ 2 ≤ L5 := by
    have : A ^ 2 = L13 N 36.2 := by rw [sq, L13_mul]; norm_num
    rw [this]
    calc L13 N 36.2 * X ^ 2 ≤ L13 N 36.2 * L13 N 0.01 :=
          mul_le_mul_of_nonneg_left hXL (L13_pos _ _).le
      _ = L13 N 36.21 := by rw [L13_mul]; norm_num
      _ ≤ L5 := L13_mono_of_nonneg hΛ (by norm_num)
  have hA3 : A ^ 3 ≤ L5 := by
    calc A ^ 3 = L13 N 54.3 := by rw [pow_succ, sq, L13_mul, L13_mul]; norm_num
      _ ≤ L5 := L13_mono_of_nonneg hΛ (by norm_num)
  have hR3 : R ^ 3 ≤ L5 := (pow_le_pow_left₀ hR0 hR 3).trans hA3
  have hLr3 : (Lr + 2) ^ 2 ≤ 9 * L5 := by
    have h1 : Lr + 2 ≤ 3 * A := by linarith
    have h2 : (Lr + 2) ^ 2 ≤ (3 * A) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    have h3 : A ^ 2 ≤ A ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
    nlinarith
  have h37 : y ≤ 2 * L5 := by
    have : L13 N 37 ≤ L5 := L13_mono_of_nonneg hΛ (by norm_num)
    have : 0 ≤ L5 := (L13_pos _ _).le
    linarith
  have hℓ11 : 1 ≤ ℓ ^ 11 := one_le_pow₀ hℓ
  have hL50 : 0 ≤ L5 := (L13_pos _ _).le
  have hsum : C * (Lr + 2) ^ 2 + (C * R ^ 3 + 14 * (K * P.d ^ 3 *
      (FormField.Bbit P.d P.M N mm : ℝ) ^ 2 + K) + y) ≤
      (10 * C + 14 * 13000 * K + 2) * ℓ ^ 11 * L5 := by
    have e0 : C * (Lr + 2) ^ 2 ≤ 9 * C * ℓ ^ 11 * L5 := by
      have hl5 : L5 ≤ ℓ ^ 11 * L5 := le_mul_of_one_le_left hL50 hℓ11
      have : (Lr + 2) ^ 2 ≤ 9 * (ℓ ^ 11 * L5) := by linarith only [hLr3, hl5]
      calc C * (Lr + 2) ^ 2 ≤ C * (9 * (ℓ ^ 11 * L5)) := mul_le_mul_of_nonneg_left this hC
        _ = _ := by ring
    have e1 : C * R ^ 3 ≤ C * ℓ ^ 11 * L5 := by
      have : R ^ 3 ≤ ℓ ^ 11 * L5 := hR3.trans (le_mul_of_one_le_left hL50 hℓ11)
      calc C * R ^ 3 ≤ C * (ℓ ^ 11 * L5) := mul_le_mul_of_nonneg_left this hC
        _ = _ := by ring
    have e2 : 13000 * K * ℓ ^ 11 * (A ^ 2 * X ^ 2) ≤ 13000 * K * ℓ ^ 11 * L5 :=
      mul_le_mul_of_nonneg_left hA2 (by positivity)
    have e3 : 2 * L5 ≤ 2 * ℓ ^ 11 * L5 := by
      have := le_mul_of_one_le_left hL50 hℓ11
      linarith only [this, show 2 * ℓ ^ 11 * L5 = 2 * (ℓ ^ 11 * L5) by ring]
    have e4 : 14 * (K * P.d ^ 3 * (FormField.Bbit P.d P.M N mm : ℝ) ^ 2 + K) ≤
        14 * (13000 * K * ℓ ^ 11 * (A ^ 2 * X ^ 2)) := by linarith only [h52]
    have e5 : y ≤ 2 * ℓ ^ 11 * L5 := h37.trans e3
    have : (10 * C + 14 * 13000 * K + 2) * ℓ ^ 11 * L5 =
        9 * C * ℓ ^ 11 * L5 + C * ℓ ^ 11 * L5 + 14 * (13000 * K * ℓ ^ 11 * L5) +
          2 * ℓ ^ 11 * L5 := by ring
    linarith only [e0, e1, e2, e4, e5, this]
  have hpoly' : (10 * C + 14 * 13000 * K + 2) * ℓ ^ 11 ≤ exp (0.74 * Λ) := by
    have h1 : ℓ ^ 11 ≤ (ℓ + 1) ^ 11 := pow_le_pow_left₀ (by linarith) (by linarith) 11
    have : 0 ≤ 10 * C + 14 * 13000 * K + 2 := by positivity
    calc (10 * C + 14 * 13000 * K + 2) * ℓ ^ 11
        ≤ (10 * C + 14 * 13000 * K + 2) * (ℓ + 1) ^ 11 := mul_le_mul_of_nonneg_left h1 this
      _ ≤ _ := hpoly
  calc _ ≤ (10 * C + 14 * 13000 * K + 2) * ℓ ^ 11 * L5 := hsum
    _ ≤ exp (0.74 * Λ) * L5 := mul_le_mul_of_nonneg_right hpoly' hL50
    _ = L13 N 55.05 := by
      show exp (0.74 * Λ) * exp (54.31 * Λ) = exp (55.05 * Λ)
      rw [← exp_add]; ring_nf

/-- **Expected time of Steps 4–5** (PDF p. 49) for `P` with `P.Spec`, `LargeN P.N`, the polylog
and time sums, Lemma 5.2's hypotheses `hS` and the sealed array's bound. -/
theorem step45C_tb_P (prim : Primitives) [StatedStepCosts prim.C] {K : ℝ}
    (hK : SqrtCostBound prim K) {P : Params}
    (hP : P.Spec) (hL : LargeN P.N)
    (hpoly : (6 * prim.C * (283 + 4 * prim.C) ^ 2 +
      3 * 10 ^ 10 * (prim.C + 1) ^ 3 * (153 + 4 * prim.C) ^ 3) *
        (log (P.N : ℝ) + 1) ^ 9 ≤ exp (0.49 * Lambda13 (P.N : ℝ)))
    (hnum' : ∀ (R Lr : ℝ) (mm : ℕ) (y : ℝ), 0 ≤ R → R ≤ L13 P.N 18.1 → 0 ≤ Lr →
      Lr ≤ L13 P.N 18.1 →
      (mm : ℝ) ≤ R * (2 * P.r0 * (exp (log (log (P.N : ℝ)) ^ 2) + 1)) → y ≤ L13 P.N 37 →
      23 * prim.C * (Lr + 2) ^ 2 + (23 * prim.C * R ^ 3 + 14 * (K * P.d ^ 3 *
        (FormField.Bbit P.d P.M P.N mm : ℝ) ^ 2 + K) + y) ≤ L13 P.N 55.05)
    (D : SetupData P) (zs : List ℕ) (acc : List (ℕ × Acc)) (hH : Step45Hyp D zs acc)
    (hS : ∀ ι, SideHyp D.1 ι) (hzs : ∀ z ∈ zs, z < 2 ^ ⌈L13 P.N 0.1⌉₊) :
    (step45C prim D zs acc).TB (ENNReal.ofReal (L13 P.N 55.05)) (fun _ => True) := by
  set N := P.N with hNdef
  have hXN : D.1.X.C.N = N := by show D.1.C.P.N = N; rw [D.1.hP]
  obtain ⟨hd1, hdl, hM1, hMN, hr0, hX, hlog, hlam⟩ := param_sizes hP hL
  obtain ⟨hG, hBN, hBr⟩ := setup_sizes hP hL
  have hN4 : 4 ≤ N := hP.four_le_N
  -- the data facts
  have hpair : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, ∀ w ∈ DescCtx.treePairs t.2, PairOK N w := by
    intro y hy t ht w hw
    have := ((hH.trees y hy).2 t ht).2 w hw
    rw [hXN] at this
    exact this
  set T := ⌈L13 N 0.1⌉₊ with hTdef
  have hbits : ∀ y ∈ acc, ∀ t ∈ y.2.2.1.2, Sized.bits t.2 ≤ T := by
    intro y hy t ht
    have := ((hH.trees y hy).2 t ht).1.2.1
    rw [hXN] at this
    exact_mod_cast this.trans (Nat.le_ceil _)
  have hcnt := recCount_sum_le acc P.r0 (exp (log (log (N : ℝ)) ^ 2))
    (fun y hy => ⟨(hH.trees y hy).1, fun t ht => by
      have := ((hH.trees y hy).2 t ht).1.1
      rw [hXN] at this; exact this⟩)
  set mm := (acc.map recCount).sum with hmmdef
  set n := lg N with hndef
  have hNn : N < 2 ^ n := LapCost.lt_two_pow_lg N
  set Bb := FormField.Bbit P.d P.M N mm with hBbdef
  set E := Eyz prim.C n P.d T (lg mm) with hEdef
  set Eb := E + 3 * n + Bb + 4 with hEbdef
  have hEv : E = T + n + lg mm + 2 * ((n + P.d + 2) * P.d) + 3 * (n + P.d + 2) + P.d +
      prim.C * n + 10 := rfl
  have hT1 : 1 ≤ T := Nat.one_le_iff_ne_zero.2 fun h => by
    rw [hTdef, Nat.ceil_eq_zero] at h; linarith [L13_pos (N : ℝ) 0.1]
  have hcoef : ∀ ι i, (D.1.C.coeff (D.1.X.vec ι) i).natAbs ≤ 2 * N := fun ι i => by
    have h := (hS ι).2.1 i
    rw [Int.abs_eq_natAbs] at h
    have : (D.1.C.coeff (D.1.X.vec ι) i).natAbs ≤ 2 * P.M := by exact_mod_cast h
    omega
  have hcd : ∀ ι, (cdS D.1 ι).natAbs ≤ 2 * N := fun ι => by
    unfold cdS DescCtx.cds PolyCtx.cd; exact hcoef ι _
  have hcf : ∀ ι i, (cfN D.1.C (D.1.X.vec ι) i).natAbs ≤ 2 * N := fun ι i => by
    unfold cfN; split
    · exact hcoef ι _
    · simp
  have hg : D.1.C.g₀ ≤ N ∧ D.1.C.g₁ ≤ N := by
    obtain ⟨hb, -⟩ := hH.ctx
    obtain ⟨-, -, h0, -, h1, -⟩ := hb
    have hCP : D.1.C.P = P := D.1.hP
    rw [hCP] at h0 h1
    omega
  have hmT : mm * 2 ^ T < 2 ^ E := by
    have h1 : mm < 2 ^ lg mm := LapCost.lt_two_pow_lg mm
    calc mm * 2 ^ T < 2 ^ lg mm * 2 ^ T := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      _ = 2 ^ (lg mm + T) := (pow_add _ _ _).symm
      _ ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hgen := tb_step45C_gen prim ⟨hK.1, hK.2⟩ D hH.plist (Lr := lg D.2.1.1) le_rfl zs acc
    (n := n) (T := T) (mm := mm)
    (E := E) (Eb := Eb) (by omega) hNn (by omega) hd1 (by omega) (by omega) (by omega)
    (by omega) (show 3 * n + (Bb + 1) + 3 ≤ Eb by omega) hBN hg.1 hg.2 hT1 (by omega) (by omega)
    hmT hS hcd hcf hpair hbits
    le_rfl hzs
  refine hgen.mono ?_ fun _ _ => trivial
  -- the numerics
  have hℓ : 1 ≤ log (N : ℝ) := by linarith
  have hΛ : 0 ≤ Lambda13 (N : ℝ) := by linarith
  have hx1 : 1 ≤ exp (log (log (N : ℝ)) ^ 2) := one_le_exp (sq_nonneg _)
  have hR : (acc.length : ℝ) ≤ L13 N 18.1 :=
    le_trans (by exact_mod_cast hH.len) hH.rtot
  have hmm' : (mm : ℝ) ≤ 8 * log (N : ℝ) * L13 N 18.1 * exp (log (log (N : ℝ)) ^ 2) := by
    have h1 : (P.r0 : ℝ) * (exp (log (log (N : ℝ)) ^ 2) + 1) ≤
        2 * log (N : ℝ) * (2 * exp (log (log (N : ℝ)) ^ 2)) :=
      mul_le_mul hr0 (by linarith) (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ acc.length by positivity)
    have h3 : (acc.length : ℝ) * (2 * log (N : ℝ) * (2 * exp (log (log (N : ℝ)) ^ 2))) ≤
        L13 N 18.1 * (2 * log (N : ℝ) * (2 * exp (log (log (N : ℝ)) ^ 2))) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    calc (mm : ℝ) ≤ acc.length * (2 * P.r0 * (exp (log (log (N : ℝ)) ^ 2) + 1)) := hcnt
      _ = 2 * (acc.length * (P.r0 * (exp (log (log (N : ℝ)) ^ 2) + 1))) := by ring
      _ ≤ 2 * (L13 N 18.1 * (2 * log (N : ℝ) * (2 * exp (log (log (N : ℝ)) ^ 2)))) := by
          linarith
      _ = 8 * log (N : ℝ) * L13 N 18.1 * exp (log (log (N : ℝ)) ^ 2) := by ring
  have hBb : (Bb : ℝ) ≤ 114 * log (N : ℝ) ^ 4 * L13 N 18.1 * exp (log (log (N : ℝ)) ^ 2) := by
    have h := Bbit_le hP hL (Nat.cast_nonneg acc.length) (mm := mm) hcnt
    have h1 : (1 : ℝ) ≤ L13 N 18.1 := one_le_exp (by positivity)
    have : (acc.length : ℝ) + 1 ≤ 2 * L13 N 18.1 := by linarith
    calc (Bb : ℝ) ≤ 57 * log (N : ℝ) ^ 4 * (acc.length + 1) * exp (log (log (N : ℝ)) ^ 2) := h
      _ ≤ 57 * log (N : ℝ) ^ 4 * (2 * L13 N 18.1) * exp (log (log (N : ℝ)) ^ 2) := by gcongr
      _ = _ := by ring
  have hT' : (T : ℝ) ≤ 2 * L13 N 0.1 := by
    have : (T : ℝ) < L13 N 0.1 + 1 := by rw [hTdef]; exact Nat.ceil_lt_add_one (L13_pos _ _).le
    have h1 : (1 : ℝ) ≤ L13 N 0.1 := one_le_exp (by positivity)
    linarith
  have hn' : (n : ℝ) ≤ 4 * log (N : ℝ) := lg_le_four_log (by omega) hℓ
  have hd' : (P.d : ℝ) ≤ log (N : ℝ) := by linarith
  have hnB : ((primesB (P := P)).length : ℝ) ≤ 10 ^ 9 * L13 N 18.1 := by
    classical
    have h1 : (primesB (P := P)).length ≤ P.B + 1 := by
      unfold primesB
      rw [Finset.length_sort]
      exact (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (exp 20 : ℝ) ≤ 10 ^ 9 / 2 := by
      have := Real.exp_one_lt_d9
      calc exp (20 : ℝ) = exp 1 ^ 20 := by rw [← exp_nat_mul]; norm_num
        _ ≤ 2.7182818286 ^ 20 := pow_le_pow_left₀ (exp_pos 1).le this.le 20
        _ ≤ 10 ^ 9 / 2 := by norm_num
    have h3 : L13 N 18 ≤ L13 N 18.1 := L13_mono_of_nonneg hΛ (by norm_num)
    have h4 : (1 : ℝ) ≤ L13 N 18 := one_le_exp (by positivity)
    have : ((primesB (P := P)).length : ℝ) ≤ P.B + 1 := by exact_mod_cast h1
    have hBr' : (P.B : ℝ) ≤ exp 20 * L13 N 18 := hBr
    have h5 : (P.B : ℝ) ≤ 10 ^ 9 / 2 * L13 N 18 :=
      hBr'.trans (mul_le_mul_of_nonneg_right h2 (L13_pos _ _).le)
    linarith
  have hlg := lg_mm_le hℓ hΛ hX hmm'
  have hy : (tYZ prim.C P.d mm (primesB (P := P)).length acc.length E Eb : ℝ) ≤ L13 N 37 :=
    yz_total prim.C hℓ hΛ hpoly hx1 hX hmm' hnB hR hn' hT' hd' hlg hBb
  have hLr : ((lg D.2.1.1 : ℕ) : ℝ) ≤ L13 N 18.1 := by
    have ha1 : (1 : ℝ) ≤ L13 N 18.1 := one_le_exp (by positivity)
    rcases Nat.eq_zero_or_pos D.2.1.1 with h0 | h0
    · rw [h0]; have : lg 0 = 1 := by simp [lg]
      rw [this]; simpa using ha1
    · exact (by exact_mod_cast (PolyCtx.lg_le_self h0) : ((lg D.2.1.1 : ℕ) : ℝ) ≤ D.2.1.1).trans
        hH.rtot
  have hcnt' : (mm : ℝ) ≤ (D.2.1.1 : ℝ) * (2 * P.r0 * (exp (log (log (N : ℝ)) ^ 2) + 1)) :=
    hcnt.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hH.len) (by positivity))
  have key := hnum' D.2.1.1 (lg D.2.1.1) mm _ (Nat.cast_nonneg _) hH.rtot (Nat.cast_nonneg _) hLr
    hcnt' hy
  have hG : ((gaussTime prim.C acc.length (D.2.1.1 - 3) : ℕ) : ℝ) +
      7 * (3 * ((prim.C : ℝ) * acc.length)) ≤ 23 * prim.C * (D.2.1.1 : ℝ) ^ 3 := by
    have h1 := gaussTime_le prim.C hH.len (show D.2.1.1 - 3 ≤ D.2.1.1 by omega)
    have h2 : acc.length ≤ D.2.1.1 ^ 3 := hH.len.trans (Nat.le_self_pow (by norm_num) _)
    have h3 := Nat.mul_le_mul_left prim.C h2
    have : gaussTime prim.C acc.length (D.2.1.1 - 3) + 7 * (3 * (prim.C * acc.length)) ≤
        23 * prim.C * D.2.1.1 ^ 3 :=
      calc _ ≤ 2 * prim.C * D.2.1.1 ^ 3 + 21 * (prim.C * D.2.1.1 ^ 3) := by omega
        _ = 23 * prim.C * D.2.1.1 ^ 3 := by ring
    exact_mod_cast this
  have hCL : (prim.C : ℝ) * ((lg D.2.1.1 : ℕ) + 2) ^ 2 ≤
      23 * prim.C * ((lg D.2.1.1 : ℕ) + 2) ^ 2 := by
    have : (0 : ℝ) ≤ prim.C * ((lg D.2.1.1 : ℕ) + 2) ^ 2 := by positivity
    linarith
  set x := K * ((P.d : ℝ)) ^ 3 * (FormField.Bbit P.d P.M N mm : ℝ) ^ 2 + K
  have hx0 : 0 ≤ x := by have := hK.1; positivity
  rw [← ENNReal.ofReal_natCast (prim.C * (lg D.2.1.1 + 2) ^ 2),
    ← ENNReal.ofReal_natCast (gaussTime prim.C acc.length (D.2.1.1 - 3)),
    ← ENNReal.ofReal_natCast (7 * (3 * (prim.C * acc.length))),
    ← ENNReal.ofReal_natCast (tYZ prim.C P.d mm (primesB (P := P)).length acc.length E Eb),
    show (14 : ℝ≥0∞) = ENNReal.ofReal 14 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  linarith

/-- **Expected time of Steps 4–5** (PDF p. 49): "Gaussian elimination takes `O(R_tot³) ≤
L_N(1/3, 55)`, at most 14 invocations of Lemma 5.2 take `≤ L_N(1/3, 38)`", and evaluating `Y, Z,
gcd(Z − Y, N)` by its §2.1 primitives (`yzComp`) takes `≤ L_N(1/3, 37)` (`yz_total`; the paper
states `L_N(1/3, 19)`, below the primitives' count); together `≤ L_N(1/3, 55.05)`. Uses the
sealed array's bound `z_m < 2^{⌈L_N(1/3, 0.1)⌉}` (`Step3OutAll`). -/
theorem step45C_tb (prim : Primitives) [StatedStepCosts prim.C] : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
    ∀ (D : SetupData (Params.ofN N)) (zs : List ℕ) (acc : List (ℕ × Acc)),
    Step45Hyp D zs acc → (∀ z ∈ zs, z < 2 ^ ⌈L13 N 0.1⌉₊) →
    (step45C prim D zs acc).TB (ENNReal.ofReal (L13 N 55.05)) (fun _ => True) := by
  obtain ⟨K, hK⟩ := exists_sqrtCostBound prim
  obtain ⟨N₀, hside⟩ := sideHyp_of
  obtain ⟨N₂, hnum⟩ := Filter.eventually_atTop.1
    (((time_numeric K (23 * prim.C) (by linarith [hK.1]) (by positivity)).and
      eventually_LargeN).and
      (polylog_le_L13 (6 * prim.C * (283 + 4 * prim.C) ^ 2 +
        3 * 10 ^ 10 * (prim.C + 1) ^ 3 * (153 + 4 * prim.C) ^ 3) 9
        (show (0 : ℝ) < 0.49 by norm_num)))
  refine ⟨max N₀ N₂, fun N hN hSS D zs acc hH hzs => ?_⟩
  have hP : (Params.ofN N).Spec := Params.ofN_spec N hSS.1
  obtain ⟨⟨hnum', hL⟩, hpoly⟩ := hnum N (le_of_max_le_right hN)
  have hS := hside _ hP (le_of_max_le_left hN) hL D.1 hH.ctx hH.lnb₁ hH.lnb₂
  exact step45C_tb_P prim ⟨hK.1, hK.2⟩ hP hL hpoly hnum' D zs acc hH hS hzs

end Gen

end PhaseC

end IntegerFactorization
