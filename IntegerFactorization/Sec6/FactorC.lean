module

public import IntegerFactorization.Sec6.RaceC
public import IntegerFactorization.Sec6.PhaseOneThirdC
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# `Factor` and `SingleSplit` (Definition 6.1, PDF pp. 44–45) over `Comp`; Step 1 of the proof of
Theorem 1.1 (PDF p. 46)

Definition 6.1 (PDF pp. 44–45), quoted in the docstrings below:
* `Primitives.factorC` is `Factor(N)`: (1) trial division for `N ≤ N_alg`, (2) strip `2^{v₂(N)}`
  and run the worklist, (3) sort, group, certify and return;
* `Primitives.procC` is the worklist (one popped item and its pushed copies);
* `Primitives.findDivC` is the search for `d*` of one worklist item;
* `Primitives.singleSplitC` is `SingleSplit(N)`: parameters and `ParamsValid(N)` (Lemma 2.8,
  `Primitives.paramsC`; the record is held while the phases run, `Params.storedBits`), the
  trial-division fallback, and the race (`race`, `Sec6/RaceC.lean`) of the outer phase
  (`PhaseC.phaseC`) against the background trial division (`Primitives.bgC`).

`Factor` and `SingleSplit` are mutually recursive in the paper (Step 3(b) of the outer phase calls
`Factor(x₁)`, `Factor(y₁)`, and `DescentTree` calls `Factor` on smaller integers). Here `Factor(N)`
is defined by well-founded recursion on `N`; the outer phases inside `Factor(N)` call
`facBelow N m`, which is `Factor(m)` for `m < N` (every call of the phase has `m ≤ ½√N` or
`m ≤ N^{1/10}`, PDF pp. 45, 38). The branch `m ≥ N` (return `[]`) is never reached by the phase;
it only makes the recursion well founded.

Comparisons, equality tests, the reading of a flag and list bookkeeping (sorting, grouping,
copying, `min`) are free, as everywhere in the cost model (`docs/costs.md` §A). The free
guards `x.1 ≤ N₁` and `1 < d* < N₂` make the recursion well founded; the second, with the test
`d* ∣ N₂` by the §2.1 `divmod` (`dvdC`, whose quotient is `N₂ / d*`), is the paper's
verification ("verify deterministically that `1 < d* < N₂` and `d* ∣ N₂`"). The paper states it
only for the `d*` returned by `SingleSplit`; here it is also run (one extra `divmod`) on the `d*`
of the trial-division and minimum-divisor branches, where it cannot fail. Both always pass
(`allOut_procC`).

Step 1 (PDF p. 46): `factorC_returns_meas_out_eq` — on every coin sequence `Factor(N)` returns a
value, and it returns exactly the sorted prime factorization `facList N`; `Factor(N)` is measurable.
-/

namespace IntegerFactorization

open MeasureTheory
open scoped ENNReal _root_.IntegerFactorization.Comp

/-! ### Deterministic loops that stop -/

/-- A loop whose passes, from a state that is not done, either finish or at least halve a
measure `μ ≥ 1`, is done after `l.length` passes when it starts with `μ < 2^{l.length}`. -/
theorem foldl_halving {γ σ : Type} (g : γ → σ → σ) (I D : σ → Prop) (μ : σ → ℕ)
    (hD : ∀ x s, I s → D s → I (g x s) ∧ D (g x s))
    (hN : ∀ x s, I s → ¬ D s → I (g x s) ∧ (D (g x s) ∨ 2 * μ (g x s) ≤ μ s))
    (h1 : ∀ s, I s → ¬ D s → 1 ≤ μ s) :
    ∀ (l : List γ) (s : σ), I s → (D s ∨ μ s < 2 ^ l.length) →
      I (l.foldl (fun s x => g x s) s) ∧ D (l.foldl (fun s x => g x s) s)
  | [], s, hs, hd => ⟨hs, by
      rcases hd with hd | hd
      · exact hd
      · by_contra hDs
        have := h1 s hs hDs
        simp at hd
        omega⟩
  | x :: l, s, hs, hd => by
    rw [List.foldl_cons]
    by_cases hDs : D s
    · exact foldl_halving g I D μ hD hN h1 l _ (hD x s hs hDs).1 (Or.inl (hD x s hs hDs).2)
    · obtain ⟨hI', hd'⟩ := hN x s hs hDs
      refine foldl_halving g I D μ hD hN h1 l _ hI' ?_
      rcases hd' with hd' | hd'
      · exact Or.inl hd'
      · right
        have hlt := hd.resolve_left hDs
        rw [List.length_cons, pow_succ] at hlt
        omega


/-! ### Time bounds on every coin sequence (Step 1, PDF p. 46) -/

namespace Comp

variable {α β : Type}

/-- `c` returns one value `v` on every coin sequence within one finite time (it reads no coin
in effect). -/
def DetFin (c : Comp α) : Prop := ∃ v : α, ∃ t : ℕ, ∀ ω, c.out ω = some v ∧ c.time ω ≤ t

/-- `c` returns a value within one finite time on every coin sequence. -/
def TimeBdd (c : Comp α) : Prop := ∃ T : ℕ, ∀ ω, c.time ω ≤ T

theorem detFin_pure (a : α) : (Comp.pure a).DetFin :=
  ⟨a, 0, fun _ => ⟨rfl, by simp [Comp.time, Comp.pure]⟩⟩

theorem detFin_charge (t s : ℕ) (a : α) : (Comp.charge t s a).DetFin :=
  ⟨a, t, fun _ => ⟨rfl, by simp [Comp.time, Comp.charge]⟩⟩

theorem DetFin.timeBdd {c : Comp α} (h : c.DetFin) : c.TimeBdd := by
  obtain ⟨_, t, h⟩ := h
  exact ⟨t, fun ω => (h ω).2⟩

theorem detFin_bind [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.DetFin)
    (hf : ∀ x, (f x).DetFin) : (c >>=ᶜ f).DetFin := by
  obtain ⟨v, t, hv⟩ := hc
  obtain ⟨w, t', hw⟩ := hf v
  refine ⟨w, t + t', fun ω => ⟨?_, ?_⟩⟩
  · rw [Comp.out_bind, (hv _).1, Option.bind_some, (hw _).1]
  · have := Comp.time_bind_le (c := c) (f := f) (t₁ := t) (t₂ := t') (fun ω => (hv ω).2)
      (fun ω x hx ω' => by rw [(hv ω).1] at hx; cases hx; exact (hw ω').2) ω
    exact_mod_cast this

theorem detFin_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ}
    (h : ∀ x s, (step x s).DetFin) : ∀ (l : List γ) (s : σ), (iterate step l s).DetFin
  | [], s => detFin_pure s
  | x :: xs, s => by
    obtain ⟨w, t, hw⟩ := detFin_bind (h x s) fun s' => detFin_iterate h xs s'
    exact ⟨w, t, fun ω => ⟨(out_iterate_eq_bind step x xs s ω).trans (hw ω).1,
      (time_iterate_eq_bind step x xs s ω).trans_le (hw ω).2⟩⟩

theorem DetCost.detFin_run {v : α} [Sized α] {t s : ℕ} (k : DetCost v t s) : k.run.DetFin :=
  ⟨v, t, fun ω => ⟨rfl, k.time_run ω⟩⟩

/-- Time across a bind whose continuation is uniformly bounded at every value the first part
returns that satisfies `R` (every value does, `hout`). -/
theorem timeBdd_bind_reach [Sized α] {c : Comp α} {f : α → Comp β} (R : α → Prop)
    (hc : c.TimeBdd) (hout : c.AllOut R) (hf : ∃ T : ℕ, ∀ x, R x → ∀ ω, (f x).time ω ≤ T) :
    (c >>=ᶜ f).TimeBdd := by
  obtain ⟨T₁, h₁⟩ := hc
  obtain ⟨T₂, h₂⟩ := hf
  refine ⟨T₁ + T₂, fun ω => ?_⟩
  have := Comp.time_bind_le (c := c) (f := f) (t₁ := T₁) (t₂ := T₂) h₁
    (fun ω x hx ω' => h₂ x (hout ω x hx) ω') ω
  exact_mod_cast this

theorem timeBdd_bind_detFin [Sized α] {c : Comp α} {f : α → Comp β} (hc : c.DetFin)
    (hf : ∀ x, (f x).TimeBdd) : (c >>=ᶜ f).TimeBdd := by
  obtain ⟨v, t, hv⟩ := hc
  obtain ⟨T, hT⟩ := hf v
  exact timeBdd_bind_reach (· = v) ⟨t, fun ω => (hv ω).2⟩
    (fun ω x hx => by rw [(hv ω).1] at hx; exact (Option.some.inj hx).symm)
    ⟨T, fun x hx => hx ▸ hT⟩

/-- A bound for each element of a finite set gives one bound for all of them. -/
theorem exists_bound_finset {γ : Type} (s : Finset γ) (g : γ → Comp β)
    (h : ∀ x ∈ s, (g x).TimeBdd) : ∃ T : ℕ, ∀ x ∈ s, ∀ ω, (g x).time ω ≤ T := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  | insert a s ha ih =>
    obtain ⟨T, hT⟩ := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    obtain ⟨Ta, hTa⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨max T Ta, fun x hx ω => ?_⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (hTa ω).trans (by exact_mod_cast le_max_right T Ta)
    · exact (hT x hx ω).trans (by exact_mod_cast le_max_left T Ta)

end Comp

/-- **The race is bounded by the background thread**: its time is `2 · min(…) ≤ 2 ×` the
background thread's time (PDF p. 46: "the interleaved background trial-division thread halts
deterministically … on every coin tape"). -/
theorem timeBdd_race {α : Type} {phase : Comp (Option α)} {b : Comp α} (hb : b.TimeBdd) :
    (race phase b).TimeBdd := by
  obtain ⟨T, hT⟩ := hb
  refine ⟨2 * T, fun ω => ?_⟩
  rw [(raceAdmissible_race phase b ω).2.1]
  calc 2 * min (loopTime phase ω) (b.time ω) ≤ 2 * b.time ω := by
        gcongr; exact min_le_right _ _
    _ ≤ 2 * T := by gcongr; exact hT ω
    _ = ((2 * T : ℕ) : ℕ∞) := by push_cast; rfl

/-- The first element of `range' a n` satisfying `p` is the least one in `[a, a + n)`. -/
theorem find?_range'_min (p : ℕ → Bool) : ∀ (n a t : ℕ), (List.range' a n).find? p = some t →
    ∀ s, a ≤ s → s < t → p s = false
  | 0, a, t, h => by simp at h
  | n + 1, a, t, h => by
    intro s has hst
    rw [List.range'_succ, List.find?_cons] at h
    by_cases hpa : p a
    · rw [hpa] at h; cases h; omega
    · rw [Bool.not_eq_true] at hpa
      rw [hpa] at h
      rcases Nat.eq_or_lt_of_le has with rfl | has'
      · exact hpa
      · exact find?_range'_min p n (a + 1) t h s has' hst

/-- Some element of the list passes the test, so `find?` returns one. -/
theorem find?_some_of_mem {p : ℕ → Bool} {l : List ℕ} {a : ℕ} (ha : a ∈ l) (hp : p a = true) :
    ∃ t, l.find? p = some t :=
  Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨a, ha, hp⟩)

/-- The odd integers `3, 5, …` up to `U`. -/
def oddList (U : ℕ) : List ℕ := List.range' 3 ((U - 1) / 2) 2

theorem mem_oddList {U t : ℕ} (h : t ∈ oddList U) : 3 ≤ t ∧ t ≤ U ∧ Odd t := by
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.1 h
  refine ⟨by omega, by omega, ⟨i + 1, by ring⟩⟩

theorem mem_oddList_of {U t : ℕ} (h3 : 3 ≤ t) (hU : t ≤ U) (ho : Odd t) : t ∈ oddList U := by
  obtain ⟨k, rfl⟩ := ho
  exact List.mem_range'.2 ⟨k - 1, by omega, by omega⟩

/-! ### Facts about the smallest prime factor -/

theorem minFac_three_le {n : ℕ} (ho : Odd n) (h1 : n ≠ 1) : 3 ≤ n.minFac := by
  have hp := Nat.minFac_prime h1
  have h2 := hp.two_le
  rcases Nat.eq_or_lt_of_le h2 with h | h
  · exfalso
    have : 2 ∣ n := h ▸ Nat.minFac_dvd n
    exact (Nat.not_even_iff_odd.2 ho) (even_iff_two_dvd.2 this)
  · omega

theorem minFac_le_sub_two {n : ℕ} (h3 : 3 ≤ n) (hnp : ¬ n.Prime) : n.minFac ≤ n - 2 := by
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  have hlt := (Nat.not_prime_iff_minFac_lt (by omega)).1 hnp
  have hpos := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hk2 : 2 ≤ k := by
    rcases k with _ | _ | k
    · simp at hk; omega
    · simp at hk; omega
    · omega
  have : n.minFac * 2 ≤ n.minFac * k := Nat.mul_le_mul_left _ hk2
  omega

/-! ### Trial division (§2.1 `divmod` per candidate) -/

/-- The value of one trial division pass: the divisor found so far, or `t` if `t ∣ n`. -/
def tdVal (n t : ℕ) : Option ℕ → Option ℕ
  | some d => some d
  | none => if t ∣ n then some t else none

theorem foldl_tdVal (n : ℕ) : ∀ (ts : List ℕ) (s : Option ℕ),
    ts.foldl (fun s t => tdVal n t s) s = s.or (ts.find? fun t => decide (t ∣ n))
  | [], s => by cases s <;> rfl
  | t :: ts, s => by
    rw [List.foldl_cons, foldl_tdVal n ts, List.find?_cons]
    cases s with
    | some d => rfl
    | none =>
      by_cases ht : t ∣ n
      · rw [show tdVal n t none = some t from if_pos ht]
        simp only [decide_eq_true ht, Option.some_or, Option.none_or]
      · rw [show tdVal n t none = none from if_neg ht]
        simp only [decide_eq_false ht, Option.none_or]

/-! ### The parameter record held by `SingleSplit` -/

/-- A list of naturals each at most `N` has bits at most `length · (size N + 1) + 1`. -/
theorem bits_list_nat_le {N : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x ≤ N) :
    Sized.bits l ≤ l.length * (N.size + 1) + 1 := by
  show (l.map Sized.bits).sum + 1 ≤ _
  have : (l.map Sized.bits).sum ≤ (l.map Sized.bits).length • (N.size + 1) :=
    List.sum_le_length_nsmul _ _ fun b hb => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      show x.size + 1 ≤ N.size + 1
      exact Nat.add_le_add_right (Nat.size_le_size (h x hx)) 1
  simp only [List.length_map, smul_eq_mul] at this
  omega

/-- A list of rationals, each with numerator and denominator at most `N`, stored as
`(numerator, denominator)` pairs, has bits at most `length · 2 (size N + 1) + 1`. -/
theorem bits_list_rat_le {N : ℕ} (l : List ℚ) (h : ∀ q ∈ l, q.num.natAbs ≤ N ∧ q.den ≤ N) :
    Sized.bits (l.map fun q => (q.num, q.den)) ≤ l.length * (2 * (N.size + 1)) + 1 := by
  show ((l.map fun q => (q.num, q.den)).map Sized.bits).sum + 1 ≤ _
  have : ((l.map fun q => (q.num, q.den)).map Sized.bits).sum ≤
      ((l.map fun q => (q.num, q.den)).map Sized.bits).length • (2 * (N.size + 1)) :=
    List.sum_le_length_nsmul _ _ fun b hb => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hb
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      show (q.num.natAbs.size + 1) + (q.den.size + 1) ≤ 2 * (N.size + 1)
      have := Nat.size_le_size (h q hq).1
      have := Nat.size_le_size (h q hq).2
      omega
  simp only [List.length_map, smul_eq_mul] at this
  omega

/-- **The bits of the Definition 2.7 record held by `SingleSplit(N)`** while its phase loop runs
(Definition 6.1, PDF p. 45: "Compute the parameters of Definition 2.7 and test `ParamsValid(N)`",
then the phases read them): `N`; the seven dyadic approximations `L̂₁, L̂₂, Λ̂_{1/3}, Λ̂_{2/3}, Υ̂`,
`L̂₁^{1/4}`, `κ̂₀` (numerator and denominator); the fourteen rounded exponentials `B, G, M_pre,
K_ξ, W_cut, S_skew, M_bins, M_wed, H₀, K₀, E_gcd, K_ch, M_cf, T_out` (`T_out = ⌈exp(2Λ̂_{1/3})⌉`,
pp. 41, 45); the scalars computed once from
them, `d, r₀, Q₀, J, P_log, u_cap, L_grid, Λ₀, M, W`, the precision `P = ⌈8 ln̂(M)⌉` of the Laplace
sampler (p. 30) and the caps `⌈10(L̂₁+1)²⌉`, `⌈10³(L̂₁+1)²⌉`, `⌈10⁴(L̂₁+1)³⌉`,
`⌈20d(L̂₁+1)²⌉` (twice), `L_ch` (pp. 38, 41, 45); and the ladder
`Y₀, …, Y_J`. The function fields (`ln̂`, `E_q`, the tuned grid, `T_try`) are evaluated on demand
and charged where they are used. -/
noncomputable def Params.storedBits (P : Params) : ℕ :=
  Sized.bits P.N +
    Sized.bits ([P.L1h, P.L2h, P.Λ13h, P.Λ23h, P.Υh, P.L1qh, P.κ0h].map fun q => (q.num, q.den)) +
    Sized.bits [P.B, P.G, P.Mpre, P.Kξ, P.Wcut, P.Sskew, P.Mbins, P.Mwed, P.H0, P.K0, P.Egcd,
      P.Kch, P.Mcf, P.Tout] +
    Sized.bits [P.d, P.r0, P.Q0, P.J, P.Plog, P.ucap, P.Lgrid, P.Λ0, P.M, P.W, P.prec, P.Tel,
      P.TGbox, P.Tbox, PhaseC.Th0 P, Primitives.Tcz P, Lch P] +
    Sized.bits ((List.range (P.J + 1)).map P.Y)

/-- `Sized` for a parameter record: the bits it holds, `Params.storedBits` (as for a setup,
`Sized (Setup P)`, `Sec6/PhaseSetupC.lean`). -/
noncomputable instance : Sized Params := ⟨Params.storedBits⟩

/-- The stored bits are at most `(J + 50)(size N + 1) + 5` when every stored number is at most
`N`. -/
theorem Params.storedBits_le {P : Params}
    (hr : ∀ q ∈ [P.L1h, P.L2h, P.Λ13h, P.Λ23h, P.Υh, P.L1qh, P.κ0h],
      q.num.natAbs ≤ P.N ∧ q.den ≤ P.N)
    (hf : ∀ x ∈ [P.B, P.G, P.Mpre, P.Kξ, P.Wcut, P.Sskew, P.Mbins, P.Mwed, P.H0, P.K0, P.Egcd,
      P.Kch, P.Mcf, P.Tout], x ≤ P.N)
    (hd : ∀ x ∈ [P.d, P.r0, P.Q0, P.J, P.Plog, P.ucap, P.Lgrid, P.Λ0, P.M, P.W, P.prec, P.Tel,
      P.TGbox, P.Tbox, PhaseC.Th0 P, Primitives.Tcz P, Lch P], x ≤ P.N)
    (hY : ∀ j, P.Y j ≤ P.N) :
    P.storedBits ≤ (P.J + 50) * (P.N.size + 1) + 5 := by
  have h1 := bits_list_rat_le _ hr
  have h2 := bits_list_nat_le _ hf
  have h3 := bits_list_nat_le _ hd
  have h4 := bits_list_nat_le ((List.range (P.J + 1)).map P.Y) (fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact hY j)
  simp only [List.length_map, List.length_range, List.length_cons, List.length_nil] at h1 h2 h3 h4
  unfold Params.storedBits
  have h0 : Sized.bits P.N = P.N.size + 1 := rfl
  nlinarith


namespace Primitives

variable (prim : Primitives)

/-- One trial division `t ∣ n` by the §2.1 `divmod` (`dvdC`, PDF p. 7), skipped at no cost once
a divisor has been found (the loop stops). -/
noncomputable def tdPass (n t : ℕ) : Option ℕ → Comp (Option ℕ)
  | some d => Comp.pure (some d)
  | none => prim.dvdC t n >>=ᶜ fun b => Comp.pure (if b then some t else none)

theorem out_tdPass (n t : ℕ) (s : Option ℕ) (ω : ℕ → Bool) :
    (prim.tdPass n t s).out ω = some (tdVal n t s) := by
  cases s with
  | some d => rfl
  | none =>
    simp only [tdPass, Comp.out_bind, prim.out_dvdC, Option.bind_some, tdVal]
    by_cases ht : t ∣ n
    · simp [Comp.out, Comp.pure, ht, Int.natCast_dvd_natCast.2 ht]
    · simp [Comp.out, Comp.pure, ht, Int.natCast_dvd_natCast]

theorem ok_tdPass (n t : ℕ) (s : Option ℕ) : (prim.tdPass n t s).Ok := by
  cases s with
  | some d => exact Comp.ok_pure _
  | none =>
    show (prim.dvdC t n >>=ᶜ fun b => Comp.pure (if b then some t else none)).Ok
    exact Comp.ok_bind (prim.ok_dvdC _ _) fun _ => Comp.ok_pure _

/-- **Trial division** of `n` by the candidates `ts` in order, stopping at the first divisor
(an overwrite loop, `Comp.iterate`; state: the divisor found so far). -/
noncomputable def trialDivC (n : ℕ) (ts : List ℕ) : Comp (Option ℕ) :=
  Comp.iterate (prim.tdPass n) ts none

theorem out_trialDivC (n : ℕ) (ts : List ℕ) (ω : ℕ → Bool) :
    (prim.trialDivC n ts).out ω = some (ts.find? fun t => decide (t ∣ n)) := by
  rw [trialDivC, Comp.out_iterate_foldl _ (fun t s => tdVal n t s) (prim.out_tdPass n),
    foldl_tdVal]
  rfl

theorem ok_trialDivC (n : ℕ) (ts : List ℕ) : (prim.trialDivC n ts).Ok :=
  Comp.ok_iterate (prim.ok_tdPass n) _ _

/-- `min{t ≥ 3 : t ∣ n}` by trial division (Definition 6.1, PDF p. 45: "find and return
`min{t ≥ 3 : t | N}` by deterministic trial division"; p. 44: "set `d* := min{t ≥ 3 : t | N₂}`"),
over the candidates `3 ≤ t < n` (the minimum is `< n` for the odd composite `n` it is used on;
`1` if none divides). -/
@[glue_allow HSub.hSub@Nat rLin, glue_allow List.range' rCount, glue_allow Option.getD rMove]
noncomputable def minDivC (n : ℕ) : Comp ℕ :=
  prim.trialDivC n (List.range' 3 (n - 3)) >>=ᶜ fun o => Comp.pure (o.getD 1)

/-- **The background thread** of `SingleSplit(N)` (Definition 6.1, PDF p. 45): "a deterministic
background thread performing trial division of `N` by odd integers `3, 5, 7, …, N − 2`"; it
returns the divisor found (`1` if none). -/
@[glue_allow HSub.hSub@Nat rLin, glue_allow Option.getD rMove, glue_allow oddList rCount]
noncomputable def bgC (n : ℕ) : Comp ℕ :=
  prim.trialDivC n (oddList (n - 2)) >>=ᶜ fun o => Comp.pure (o.getD 1)

theorem ok_minDivC (n : ℕ) : (prim.minDivC n).Ok :=
  Comp.ok_bind (prim.ok_trialDivC _ _) fun _ => Comp.ok_pure _

theorem ok_bgC (n : ℕ) : (prim.bgC n).Ok :=
  Comp.ok_bind (prim.ok_trialDivC _ _) fun _ => Comp.ok_pure _

/-- For an odd composite `n ≥ 3`, `minDivC n` returns a proper divisor. -/
theorem allOut_minDivC {n : ℕ} (ho : Odd n) (h3 : 3 ≤ n) (hnp : ¬ n.Prime) :
    (prim.minDivC n).AllOut fun d => 1 < d ∧ d < n ∧ d ∣ n := by
  have hm : n.minFac ∈ List.range' 3 (n - 3) := by
    rw [List.mem_range'_1]
    have := minFac_three_le ho (by omega)
    have := (Nat.not_prime_iff_minFac_lt (by omega)).1 hnp
    omega
  obtain ⟨t, ht⟩ := find?_some_of_mem (p := fun t => decide (t ∣ n)) hm
    (decide_eq_true (Nat.minFac_dvd n))
  have hmem := List.mem_of_find?_eq_some ht
  have hdvd : t ∣ n := by simpa using List.find?_some ht
  rw [List.mem_range'_1] at hmem
  refine Comp.allOut_det_bind (fun ω => prim.out_trialDivC n _ ω) ?_
  simp only [ht, Option.getD_some]
  exact Comp.allOut_pure ⟨by omega, by omega, hdvd⟩

/-- For an odd composite `n ≥ 3`, the background thread returns a proper divisor. -/
theorem allOut_bgC {n : ℕ} (ho : Odd n) (h3 : 3 ≤ n) (hnp : ¬ n.Prime) :
    (prim.bgC n).AllOut fun d => 1 < d ∧ d < n ∧ d ∣ n := by
  have hm : n.minFac ∈ oddList (n - 2) :=
    mem_oddList_of (minFac_three_le ho (by omega)) (minFac_le_sub_two h3 hnp)
      (Odd.of_dvd_nat ho (Nat.minFac_dvd n))
  obtain ⟨t, ht⟩ := find?_some_of_mem (p := fun t => decide (t ∣ n)) hm
    (decide_eq_true (Nat.minFac_dvd n))
  have hmem := mem_oddList (List.mem_of_find?_eq_some ht)
  have hdvd : t ∣ n := by simpa using List.find?_some ht
  refine Comp.allOut_det_bind (fun ω => prim.out_trialDivC n _ ω) ?_
  simp only [ht, Option.getD_some]
  exact Comp.allOut_pure ⟨by omega, by omega, hdvd⟩

/-! ### Stripping `2^{v₂(N)}` -/

/-- One halving: `(m, v, done)`. -/
def halveStep : ℕ × ℕ × Bool → ℕ × ℕ × Bool
  | (m, v, true) => (m, v, true)
  | (m, v, false) => if m % 2 = 0 then (m / 2, v + 1, false) else (m, v, true)

/-- One pass of "strip off `2^{v₂(N)}`" (Definition 6.1 (2), PDF p. 44): divide by `2` with the
§2.1 `divmod` (`divC`) until the remainder is not `0`. -/
@[glue_allow HAdd.hAdd@Nat rCount]
noncomputable def halvePass (_ : ℕ) : ℕ × ℕ × Bool → Comp (ℕ × ℕ × Bool)
  | (m, v, true) => Comp.pure (m, v, true)
  | (m, v, false) => prim.divC m 2 >>=ᶜ fun qr =>
      Comp.pure (if qr.2 = 0 then (qr.1.toNat, v + 1, false) else (m, v, true))

theorem out_halvePass (u : ℕ) (s : ℕ × ℕ × Bool) (ω : ℕ → Bool) :
    (prim.halvePass u s).out ω = some (halveStep s) := by
  obtain ⟨m, v, _ | _⟩ := s
  · simp only [halvePass, Comp.out_bind, prim.out_divC, Option.bind_some, halveStep]
    by_cases h : m % 2 = 0
    · have h' : (m : ℤ) % 2 = 0 := by omega
      have h'' : ((m : ℤ) / 2).toNat = m / 2 := by omega
      simp [Comp.out, Comp.pure, h, h', h'']
    · have h' : ¬ (m : ℤ) % 2 = 0 := by omega
      simp [Comp.out, Comp.pure, h, h']
  · rfl

theorem ok_halvePass (u : ℕ) (s : ℕ × ℕ × Bool) : (prim.halvePass u s).Ok := by
  obtain ⟨m, v, _ | _⟩ := s
  · show (prim.divC m 2 >>=ᶜ fun qr =>
      Comp.pure (if qr.2 = 0 then (qr.1.toNat, v + 1, false) else (m, v, true))).Ok
    exact Comp.ok_bind (prim.ok_divC _ _) fun _ => Comp.ok_pure _
  · exact Comp.ok_pure _

/-- **Strip off `2^{v₂(N)}`** (Definition 6.1 (2), PDF p. 44): returns `(N / 2^{v₂(N)}, v₂(N))`.
An overwrite loop of at most `lg N` halvings. -/
@[glue_allow lg rCount]
noncomputable def strip2C (N : ℕ) : Comp (ℕ × ℕ) :=
  Comp.iterate prim.halvePass (List.range (lg N)) (N, 0, false) >>=ᶜ fun s =>
    Comp.pure (s.1, s.2.1)

theorem ok_strip2C (N : ℕ) : (prim.strip2C N).Ok :=
  Comp.ok_bind_pure (Comp.ok_iterate (prim.ok_halvePass) _ _) _

theorem lt_two_pow_lg (N : ℕ) : N < 2 ^ (List.range (lg N)).length := by
  rw [List.length_range]
  exact lt_of_lt_of_le (Nat.lt_size_self N) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

/-- The value of `strip2C`: `(m, v)` with `m · 2^v = N` and `m` odd. -/
theorem out_strip2C {N : ℕ} (hN : 1 ≤ N) (ω : ℕ → Bool) :
    ∃ m v, (prim.strip2C N).out ω = some (m, v) ∧ m * 2 ^ v = N ∧ Odd m := by
  let I : ℕ × ℕ × Bool → Prop := fun s => s.1 * 2 ^ s.2.1 = N ∧ (s.2.2 = true → s.1 % 2 = 1)
  have key := foldl_halving (fun _ s => halveStep s) I (fun s => s.2.2 = true) (fun s => s.1)
    (fun _ s hs hd => by obtain ⟨m, v, b⟩ := s; simp only at hd; subst hd; exact ⟨hs, rfl⟩)
    (fun _ s hs hd => by
      obtain ⟨m, v, b⟩ := s
      simp only [Bool.not_eq_true] at hd
      subst hd
      by_cases h : m % 2 = 0
      · simp only [halveStep, h, if_true]
        refine ⟨⟨?_, fun h => by simp at h⟩, Or.inr (by omega)⟩
        rw [← hs.1, pow_succ]
        have : m = 2 * (m / 2) := by omega
        conv_rhs => rw [this]
        ring
      · simp only [halveStep, h, if_false]
        exact ⟨⟨hs.1, fun _ => by omega⟩, Or.inl (by simp)⟩)
    (fun s hs _ => by
      obtain ⟨m, v, b⟩ := s
      have h := hs.1
      simp only at h ⊢
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at h; omega
      · omega)
    (List.range (lg N)) (N, 0, false) ⟨by simp, fun h => by simp at h⟩
    (Or.inr (lt_two_pow_lg N))
  set s := (List.range (lg N)).foldl (fun s x => halveStep s) (N, 0, false)
  refine ⟨s.1, s.2.1, ?_, key.1.1, Nat.odd_iff.2 (key.1.2 key.2)⟩
  rw [strip2C, Comp.out_bind, Comp.out_iterate_foldl _ (fun _ s => halveStep s)
    (prim.out_halvePass), Option.bind_some]
  rfl

/-! ### Perfect-power extraction -/

/-- One extraction step `(n, k, done)`, with the §2.1 perfect-power check's value. -/
def ppStep (s : ℕ × ℕ × Bool) : ℕ × ℕ × Bool :=
  if s.2.2 then s else
  if h : 2 ≤ s.1 then
    match (prim.perfectPower s.1 h).val with
    | none => (s.1, s.2.1, true)
    | some (m, k) => (m, s.2.1 * k, false)
  else (s.1, s.2.1, true)

/-- One pass of "extract `N₁ = N₂^{k₂}` deterministically (Section 2.1)" (Definition 6.1 (2),
PDF p. 45; §2.1, p. 8: "Iterating writes `n = n₀^{k₀}` with `k₀ ∈ ℕ` and `n₀ ≥ 2` not a perfect
power"): one §2.1 perfect-power check `n = m^k`, then the accumulated exponent `k₀ · k` (one §2.1
`mul`); stopped once `n` is not a perfect power. -/
noncomputable def ppPass (_ : ℕ) (s : ℕ × ℕ × Bool) : Comp (ℕ × ℕ × Bool) :=
  if s.2.2 then Comp.pure s else
  if h : 2 ≤ s.1 then
    (prim.perfectPower s.1 h).run >>=ᶜ fun v => match v with
      | none => Comp.pure (s.1, s.2.1, true)
      | some (m, k) => (prim.mul (s.2.1 : ℤ) (k : ℤ)).run >>=ᶜ fun k₂ =>
          Comp.pure (m, k₂.toNat, false)
  else Comp.pure (s.1, s.2.1, true)

theorem out_ppPass (u : ℕ) (s : ℕ × ℕ × Bool) (ω : ℕ → Bool) :
    (prim.ppPass u s).out ω = some (prim.ppStep s) := by
  unfold ppPass ppStep
  split_ifs with h1 h2
  · rfl
  · rw [Comp.out_bind]
    simp only [DetPrim.run, DetCost.out_run, Option.bind_some]
    rcases (prim.perfectPower s.1 h2).val with _ | ⟨m, k⟩
    · rfl
    · simp only [Comp.out_bind, DetCost.out_run, Option.bind_some]
      show some (m, ((s.2.1 : ℤ) * (k : ℤ)).toNat, false) = some (m, s.2.1 * k, false)
      rw [← Nat.cast_mul, Int.toNat_natCast]
  · rfl

theorem ok_ppPass (u : ℕ) (s : ℕ × ℕ × Bool) : (prim.ppPass u s).Ok := by
  unfold ppPass
  split_ifs
  · exact Comp.ok_pure _
  · refine Comp.ok_bind (DetCost.ok_run _) fun v => ?_
    split
    · exact Comp.ok_pure _
    · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _
  · exact Comp.ok_pure _

/-- **Perfect-power extraction** of `N₁` (Definition 6.1 (2), PDF p. 45): returns `(N₂, k₂)` with
`N₁ = N₂^{k₂}`, `N₂` not a perfect power. An overwrite loop of at most `lg N₁` checks. -/
@[glue_allow lg rCount]
noncomputable def ppExtC (N1 : ℕ) : Comp (ℕ × ℕ) :=
  Comp.iterate prim.ppPass (List.range (lg N1)) (N1, 1, false) >>=ᶜ fun s =>
    Comp.pure (s.1, s.2.1)

theorem ok_ppExtC (N1 : ℕ) : (prim.ppExtC N1).Ok :=
  Comp.ok_bind_pure (Comp.ok_iterate (prim.ok_ppPass) _ _) _

/-- The value of `ppExtC`: `(n₀, k₀)` with `n₀^{k₀} = N₁`, `n₀ ≥ 2`, `k₀ ≥ 1`, `n₀` not a perfect
power. -/
theorem out_ppExtC {N1 : ℕ} (h2 : 2 ≤ N1) (ω : ℕ → Bool) :
    ∃ n0 k0, (prim.ppExtC N1).out ω = some (n0, k0) ∧ n0 ^ k0 = N1 ∧ 2 ≤ n0 ∧ 1 ≤ k0 ∧
      ¬ ∃ m k, 2 ≤ k ∧ m ^ k = n0 := by
  let I : ℕ × ℕ × Bool → Prop := fun s => s.1 ^ s.2.1 = N1 ∧ 2 ≤ s.1 ∧ 1 ≤ s.2.1 ∧
    (s.2.2 = true → ¬ ∃ m k, 2 ≤ k ∧ m ^ k = s.1)
  have key := foldl_halving (fun _ s => prim.ppStep s) I (fun s => s.2.2 = true) (fun s => s.1)
    (fun _ s hs hd => by
      have e : prim.ppStep s = s := by simp [ppStep, hd]
      rw [e]; exact ⟨hs, hd⟩)
    (fun _ s hs hd => by
      obtain ⟨n, k, b⟩ := s
      simp only [Bool.not_eq_true] at hd
      subst hd
      obtain ⟨hs1, hn, hs3, -⟩ := hs
      simp only at hs1 hn hs3
      simp only [ppStep, Bool.false_eq_true, if_false, dif_pos hn]
      have hspec := (prim.perfectPower n hn).spec
      rcases hv : (prim.perfectPower n hn).val with _ | ⟨m, k'⟩
      · exact ⟨⟨hs1, hn, hs3, fun _ => hspec.1.1 hv⟩, Or.inl rfl⟩
      · obtain ⟨hk', hmk⟩ := hspec.2 m k' hv
        have hm2 : 2 ≤ m := by
          by_contra hm
          interval_cases m
          · rw [zero_pow (by omega)] at hmk; omega
          · rw [one_pow] at hmk; omega
        have hsq : m * m ≤ n := by
          rw [← hmk]
          calc m * m = m ^ 2 := by ring
            _ ≤ m ^ k' := Nat.pow_le_pow_right (by omega) hk'
        refine ⟨⟨?_, hm2, Nat.mul_pos (by omega) (by omega),
          fun h => by simp at h⟩, Or.inr ?_⟩
        · show m ^ (k * k') = N1
          rw [mul_comm, pow_mul, hmk, hs1]
        · show 2 * m ≤ n
          nlinarith)
    (fun s hs _ => le_trans (by norm_num) hs.2.1)
    (List.range (lg N1)) (N1, 1, false) ⟨by simp, h2, le_rfl, fun h => by simp at h⟩
    (Or.inr (lt_two_pow_lg N1))
  set s := (List.range (lg N1)).foldl (fun s x => prim.ppStep s) (N1, 1, false)
  refine ⟨s.1, s.2.1, ?_, key.1.1, key.1.2.1, key.1.2.2.1, key.1.2.2.2 key.2⟩
  rw [ppExtC, Comp.out_bind, Comp.out_iterate_foldl _ (fun _ s => prim.ppStep s)
    (prim.out_ppPass), Option.bind_some]
  rfl

/-! ### Step (1): trial division for `N ≤ N_alg` -/

/-- One pass of "factor `N` completely by deterministic trial division up to `N`" (Definition 6.1
(1), PDF p. 44) on the state `(m, primes found)`: the smallest divisor `t ≥ 2` of `m` by trial
division (`trialDivC`), then `m / t` (its quotient, already returned by the successful `divmod`;
free). Stops once `m ≤ 1`. -/
@[glue_allow HDiv.hDiv@Nat rQuot, glue_allow HSub.hSub@Nat rLin, glue_allow List.range' rCount]
noncomputable def basePass (_ : ℕ) (s : ℕ × List ℕ) : Comp (ℕ × List ℕ) :=
  if s.1 ≤ 1 then Comp.pure s else
  prim.trialDivC s.1 (List.range' 2 (s.1 - 1)) >>=ᶜ fun o => Comp.pure (match o with
    | some t => (s.1 / t, t :: s.2)
    | none => s)

/-- The value of `basePass`. -/
noncomputable def baseStep (s : ℕ × List ℕ) : ℕ × List ℕ :=
  if s.1 ≤ 1 then s else
  match (List.range' 2 (s.1 - 1)).find? fun t => decide (t ∣ s.1) with
    | some t => (s.1 / t, t :: s.2)
    | none => s

theorem out_basePass (u : ℕ) (s : ℕ × List ℕ) (ω : ℕ → Bool) :
    (prim.basePass u s).out ω = some (baseStep s) := by
  unfold basePass baseStep
  split_ifs
  · rfl
  · rw [Comp.out_bind, prim.out_trialDivC, Option.bind_some]; rfl

theorem ok_basePass (u : ℕ) (s : ℕ × List ℕ) : (prim.basePass u s).Ok := by
  unfold basePass
  split_ifs
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (prim.ok_trialDivC _ _) fun _ => Comp.ok_pure _

/-- The smallest divisor `≥ 2` of `m ≥ 2` found by trial division is `minFac m`. -/
theorem find?_minFac {m : ℕ} (hm : 2 ≤ m) :
    (List.range' 2 (m - 1)).find? (fun t => decide (t ∣ m)) = some m.minFac := by
  have hmem : m ∈ List.range' 2 (m - 1) := List.mem_range'_1.2 ⟨hm, by omega⟩
  obtain ⟨t, ht⟩ := find?_some_of_mem (p := fun t => decide (t ∣ m)) hmem
    (decide_eq_true (dvd_refl m))
  rw [ht]
  have htm := List.mem_range'_1.1 (List.mem_of_find?_eq_some ht)
  have hdvd : t ∣ m := by simpa using List.find?_some ht
  have hmin := find?_range'_min _ _ _ _ ht
  have hp := Nat.minFac_prime (by omega : m ≠ 1)
  have h1 : m.minFac ≤ t := Nat.minFac_le_of_dvd htm.1 hdvd
  by_contra hne
  have h2 : m.minFac < t := lt_of_le_of_ne h1 (Ne.symm (fun h => hne (congrArg some h)))
  have := hmin m.minFac hp.two_le h2
  simp [Nat.minFac_dvd] at this

/-! ### Step (3): sort, group, certify -/

/-- "Sort and group `O` as `p₁^{e₁} ⋯ p_k^{e_k}`" (Definition 6.1 (3), PDF p. 45): the distinct
elements in increasing order with their multiplicities (free list bookkeeping). -/
noncomputable def groupL (ps : List ℕ) : List (ℕ × ℕ) :=
  (ps.toFinset.sort (· ≤ ·)).map fun p => (p, ps.count p)

/-- One AKS certification (§2.1, C8) of a grouped prime, `&&`-ed into the running verdict. -/
noncomputable def aksPass (pe : ℕ × ℕ) (ok : Bool) : Comp Bool :=
  if h : 2 ≤ pe.1 then (prim.aks pe.1 h).run >>=ᶜ fun b => Comp.pure (ok && b)
  else Comp.pure false

/-- One factor `p^e` of the product check: `p^e` by `e` §2.1 multiplications (`powC`), then one
§2.1 multiplication into the running product. -/
noncomputable def mulPowPass (pe : ℕ × ℕ) (acc : ℤ) : Comp ℤ :=
  prim.powC pe.1 pe.2 >>=ᶜ fun y => (prim.mul acc y).run

/-- The checks of step (3) on the grouped list `L`, then `L`. -/
noncomputable def finishLC (N : ℕ) (L : List (ℕ × ℕ)) : Comp (List (ℕ × ℕ)) :=
  Comp.iterate prim.aksPass L true >>=ᶜ fun okP =>
    Comp.iterate prim.mulPowPass L 1 >>=ᶜ fun pr =>
      Comp.pure (if okP = true ∧ pr = N then L else [])

/-- **Step (3) of `Factor(N)`** (Definition 6.1, PDF p. 45): "Sort and group `O` as
`p₁^{e₁} ⋯ p_k^{e_k}`, verify AKS primality of each `pᵢ` and exact multiplication
`∏ pᵢ^{eᵢ} = N`, and return." Both checks are overwrite loops; the grouped list is returned when
both pass (they always do, `out_finishC`). -/
@[glue_allow Primitives.groupL rSort]
noncomputable def finishC (N : ℕ) (ps : List ℕ) : Comp (List (ℕ × ℕ)) :=
  prim.finishLC N (groupL ps)

theorem ok_aksPass (pe : ℕ × ℕ) (ok : Bool) : (prim.aksPass pe ok).Ok := by
  unfold aksPass
  split_ifs
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _
  · exact Comp.ok_pure _

theorem ok_mulPowPass (pe : ℕ × ℕ) (acc : ℤ) : (prim.mulPowPass pe acc).Ok :=
  Comp.ok_bind (prim.ok_powC _ _) fun _ => DetCost.ok_run _

theorem ok_finishC (N : ℕ) (ps : List ℕ) : (prim.finishC N ps).Ok :=
  show (prim.finishLC N (groupL ps)).Ok from
    Comp.ok_bind (Comp.ok_iterate (prim.ok_aksPass) _ _) fun _ =>
    Comp.ok_bind (Comp.ok_iterate (prim.ok_mulPowPass) _ _) fun _ => Comp.ok_pure _

theorem groupL_eq_facList {ps : List ℕ} {N : ℕ} (hp : ∀ p ∈ ps, p.Prime) (hprod : ps.prod = N) :
    groupL ps = facList N := by
  have hperm := Nat.primeFactorsList_unique hprod hp
  have hfin : ps.toFinset = N.primeFactors := by
    rw [Nat.primeFactors, List.toFinset_eq_of_perm _ _ hperm]
  unfold groupL facList
  rw [hfin]
  refine List.map_congr_left fun p _ => ?_
  rw [hperm.count_eq, Nat.primeFactorsList_count_eq]

theorem out_finishC {ps : List ℕ} {N : ℕ} (hp : ∀ p ∈ ps, p.Prime) (hprod : ps.prod = N)
    (ω : ℕ → Bool) : (prim.finishC N ps).out ω = some (facList N) := by
  have hmem : ∀ pe ∈ groupL ps, pe.1.Prime := by
    intro pe hpe
    obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hpe
    exact hp p (List.mem_toFinset.1 ((Finset.mem_sort _).1 hp'))
  -- the AKS loop returns `true`
  have haks : ∀ (L : List (ℕ × ℕ)), (∀ pe ∈ L, pe.1.Prime) → ∀ ω,
      (Comp.iterate prim.aksPass L true).out ω = some true := by
    intro L
    induction L with
    | nil => intro _ ω; rfl
    | cons pe L ih =>
      intro hL ω
      have h2 := (hL pe (List.mem_cons_self ..)).two_le
      rw [Comp.out_iterate_cons]
      have : (prim.aksPass pe true).out (evens ω) = some true := by
        simp only [aksPass, dif_pos h2, Comp.out_bind, DetCost.out_run, Option.bind_some]
        simp [Comp.out, Comp.pure, hL pe (List.mem_cons_self ..)]
      rw [this, Option.bind_some]
      exact ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)) _
  -- the product loop returns `∏ pᵢ^{eᵢ}`
  have hmul : ∀ (L : List (ℕ × ℕ)) (acc : ℤ) ω,
      (Comp.iterate prim.mulPowPass L acc).out ω =
        some (acc * ((L.map fun pe => (pe.1 : ℤ) ^ pe.2).prod)) := by
    intro L
    induction L with
    | nil => intro acc ω; simp [Comp.iterate_nil, Comp.out, Comp.pure]
    | cons pe L ih =>
      intro acc ω
      rw [Comp.out_iterate_cons]
      have : (prim.mulPowPass pe acc).out (evens ω) = some (acc * (pe.1 : ℤ) ^ pe.2) := by
        simp only [mulPowPass, Comp.out_bind, prim.out_powC, Option.bind_some, DetCost.out_run]
      rw [this, Option.bind_some, ih]
      simp [mul_assoc]
  have hprodL : ((groupL ps).map fun pe => (pe.1 : ℤ) ^ pe.2).prod = N := by
    unfold groupL
    rw [List.map_map]
    have e1 : ((ps.toFinset.sort (· ≤ ·)).map ((fun pe : ℕ × ℕ => (pe.1 : ℤ) ^ pe.2) ∘
        fun p => (p, ps.count p))).prod = ∏ p ∈ ps.toFinset, ((p : ℤ) ^ ps.count p) := by
      rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]; rfl
    rw [e1, ← hprod, Finset.prod_list_count ps]
    push_cast; rfl
  simp only [finishC, finishLC, Comp.out_bind]
  rw [haks _ hmem, Option.bind_some, hmul, Option.bind_some, one_mul, hprodL]
  simp [Comp.out, Comp.pure, groupL_eq_facList hp hprod]

/-- **Step (1) of `Factor(N)`** (Definition 6.1, PDF p. 44): "If `N ≤ N_alg = 2^{10000}`, factor
`N` completely by deterministic trial division up to `N`, certify each prime factor by AKS, check
that the product equals `N`, and return." The trial division is an overwrite loop of at most
`lg N` passes (each pass strips one prime factor, so `Ω(N) < lg N` passes suffice). -/
@[glue_allow lg rCount]
noncomputable def baseC (N : ℕ) : Comp (List (ℕ × ℕ)) :=
  Comp.iterate prim.basePass (List.range (lg N)) (N, []) >>=ᶜ fun s => prim.finishC N s.2

theorem ok_baseC (N : ℕ) : (prim.baseC N).Ok :=
  Comp.ok_bind (Comp.ok_iterate prim.ok_basePass _ _) fun _ => prim.ok_finishC _ _

/-- The trial-division loop of step (1) on `N ≥ 1` ends with a list of primes whose product is
`N`. -/
theorem baseFold_spec {N : ℕ} (hN : 1 ≤ N) :
    (∀ p ∈ ((List.range (lg N)).foldl (fun s _ => baseStep s) (N, [])).2, p.Prime) ∧
      ((List.range (lg N)).foldl (fun s _ => baseStep s) (N, [])).2.prod = N := by
  let I : ℕ × List ℕ → Prop := fun s => (∀ p ∈ s.2, p.Prime) ∧ s.2.prod * s.1 = N ∧ 1 ≤ s.1
  have key := foldl_halving (fun _ s => baseStep s) I (fun s => s.1 ≤ 1) (fun s => s.1)
    (fun _ s hs hd => by simp only [baseStep, if_pos hd]; exact ⟨hs, hd⟩)
    (fun _ s hs hd => by
      obtain ⟨m, ps⟩ := s
      simp only at hd hs ⊢
      have hm : 2 ≤ m := by omega
      simp only [baseStep, if_neg hd, find?_minFac hm]
      have hp := Nat.minFac_prime (by omega : m ≠ 1)
      have hdvd := Nat.minFac_dvd m
      have hle : 2 * (m / m.minFac) ≤ m := by
        calc 2 * (m / m.minFac) ≤ m.minFac * (m / m.minFac) :=
              Nat.mul_le_mul_right _ hp.two_le
          _ = m := Nat.mul_div_cancel' hdvd
      refine ⟨⟨?_, ?_, ?_⟩, Or.inr hle⟩
      · intro p hp'
        rcases List.mem_cons.1 hp' with rfl | h
        · exact hp
        · exact hs.1 p h
      · show (m.minFac :: ps).prod * (m / m.minFac) = N
        rw [List.prod_cons, mul_comm m.minFac, mul_assoc, Nat.mul_div_cancel' hdvd]
        exact hs.2.1
      · exact Nat.div_pos (Nat.minFac_le (by omega)) hp.pos)
    (fun s hs _ => hs.2.2)
    (List.range (lg N)) (N, []) ⟨by simp, by simp, hN⟩ (Or.inr (lt_two_pow_lg N))
  set s := (List.range (lg N)).foldl (fun s x => baseStep s) (N, [])
  have hs1 : s.1 = 1 := by have := key.1.2.2; have := key.2; omega
  have hprod : s.2.prod = N := by have := key.1.2.1; rw [hs1, mul_one] at this; exact this
  exact ⟨key.1.1, hprod⟩

theorem out_baseC {N : ℕ} (hN : 1 ≤ N) (ω : ℕ → Bool) :
    (prim.baseC N).out ω = some (facList N) := by
  obtain ⟨hp, hprod⟩ := baseFold_spec hN
  rw [baseC, Comp.out_bind, Comp.out_iterate_foldl _ (fun _ s => baseStep s) (prim.out_basePass),
    Option.bind_some]
  exact prim.out_finishC hp hprod _

/-! ### `SingleSplit(N)` and the search for `d*` -/

variable (fac : ℕ → Comp (List (ℕ × ℕ)))

open Classical in
/-- **The parameters of Definition 2.7 and the test `ParamsValid(N)`** (Definition 6.1, PDF p. 45:
"Compute the parameters of Definition 2.7 and test `ParamsValid(N)`"), charged as Lemma 2.8 (PDF
p. 12) states it: "all algorithmic quantities in Definition 2.7 (…, testing `ParamsValid(N)`, …)
are deterministically computable in `(ln N)^{O(1)}` bit operations and `(ln N)^{O(1)}` space"
(the field `params` of `StatedStepCosts`). Returns the record `Params.ofN N` (Definition 2.7;
`Params.ofN_spec`) and the bit `ParamsValid(N)`; the caller holds the record (its bits are
`Params.storedBits`). -/
@[stated_cost params,
  glue_ledger "(IntegerFactorization.Params.ofN, Decidable.decide@Bool)"
  "field params (costs.md §B, parameters row)"]
noncomputable def paramsC [sc : StatedStepCosts prim.C] (N : ℕ) : Comp (Params × Bool) :=
  prim.polyLogC (sc.params N) (Params.ofN N, decide (Params.ofN N).Valid)

/-- **`SingleSplit(N)`** (Definition 6.1, PDF p. 45): "Compute the parameters of Definition 2.7
and test `ParamsValid(N)`. If `ParamsValid(N)` is false, find and return `min{t ≥ 3 : t | N}` by
deterministic trial division. Otherwise, run the randomized outer-phase loop below interleaved
step-for-step (1 transition for 1 transition) with a deterministic background thread performing
trial division of `N` by odd integers `3, 5, 7, …, N − 2`."
The parameters and the test are the charged step `paramsC`; the record it returns is held (and
its bits counted) while the phase loop, which reads it, runs. -/
noncomputable def singleSplitC [StatedStepCosts prim.C] (N : ℕ) : Comp ℕ :=
  prim.paramsC N >>=ᶜ fun pv =>
    if pv.2 then race (PhaseC.phaseC prim pv.1 fac) (prim.bgC N)
    else prim.minDivC N

/-- `B = B(N₂)` (Definition 2.7(2); Definition 6.1 (2), PDF p. 45: "Otherwise compute
`B = B(N₂)` (Definition 2.7)"), charged as Lemma 2.8 (PDF p. 12) states it: "all algorithmic
quantities in Definition 2.7 … are deterministically computable in `(ln N)^{O(1)}` bit operations
and `(ln N)^{O(1)}` space" (the field `smoothnessBound` of `StatedStepCosts`). -/
@[stated_cost smoothnessBound,
  glue_ledger "IntegerFactorization.Params.B" "field smoothnessBound (costs.md §B, parameters row)"]
noncomputable def paramBC [sc : StatedStepCosts prim.C] (N2 : ℕ) : Comp ℕ :=
  prim.polyLogC (sc.smoothnessBound N2) (Params.ofN N2).B

/-- The search for `d*` of one worklist item `N₂` (Definition 6.1 (2), PDF p. 45): "If
`N₂ ≤ N_alg`, set `d* := min{t ≥ 3 : t | N₂}`. Otherwise compute `B = B(N₂)` (Definition 2.7)
and trial-divide `N₂` by all odd `3 ≤ t ≤ min(B, N₂ − 2)`. If a divisor `1 < d* < N₂` is found,
… Otherwise invoke `d* ← SingleSplit(N₂)`." `B` is charged as one Lemma 2.8 quantity
(`paramBC`). Inside `SingleSplit(N₂)` the recursive `Factor` is `Factor(m)` for `m < N₂` (every
call of Definition 6.1 Step 3 and of `DescentTree` is on `m ≤ ⌊½√N₂⌋`, Lemma 4.6(1), PDF p. 40);
the restriction is how Lean sees that the recursion terminates, and it makes the cost of
`SingleSplit(N₂)` a function of `N₂` alone. -/
@[glue_allow HSub.hSub@Nat rLin,
  glue_allow Min.min@Nat rLin,
  glue_allow Nalg rConst,
  glue_allow oddList rCount]
noncomputable def findDivC [StatedStepCosts prim.C] (N2 : ℕ) : Comp ℕ :=
  if N2 ≤ Nalg then prim.minDivC N2 else
  prim.paramBC N2 >>=ᶜ fun B =>
    prim.trialDivC N2 (oddList (min B (N2 - 2))) >>=ᶜ fun o => match o with
      | some d => Comp.pure d
      | none => prim.singleSplitC (fun m => if m < N2 then fac m else Comp.pure []) N2

theorem ok_singleSplitC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok)
    (N : ℕ) : (prim.singleSplitC fac N).Ok := by
  refine Comp.ok_bind (prim.ok_polyLogC _ _) fun pv => ?_
  split
  · exact ⟨meas_race (PhaseC.ok_phaseC prim _ fac hfac).1 (prim.ok_bgC N).1,
      returns_race _ _ (prim.ok_bgC N).2⟩
  · exact prim.ok_minDivC N

theorem ok_findDivC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok)
    (N2 : ℕ) : (prim.findDivC fac N2).Ok := by
  unfold findDivC
  split
  · exact prim.ok_minDivC N2
  · refine Comp.ok_bind (prim.ok_polyLogC _ _) fun B =>
      Comp.ok_bind (prim.ok_trialDivC _ _) fun o => ?_
    rcases o with _ | d
    · exact prim.ok_singleSplitC _ (fun m => by
        split_ifs
        · exact hfac m
        · exact Comp.ok_pure _) N2
    · exact Comp.ok_pure _

/-- **`SingleSplit(N)` returns a proper divisor** of an odd composite `N ≥ 3`, on every coin
sequence: the fallback and the background thread by trial division, the outer phase by its zero
error (`PhaseC.phaseC_proper`). -/
theorem allOut_singleSplitC [StatedStepCosts prim.C] {N : ℕ} (ho : Odd N) (h3 : 3 ≤ N)
    (hnp : ¬ N.Prime) :
    (prim.singleSplitC fac N).AllOut fun d => 1 < d ∧ d < N ∧ d ∣ N := by
  refine Comp.allOut_det_bind (v := (Params.ofN N, _)) (fun ω => rfl) ?_
  split
  · intro ω y hy
    rcases out_race _ _ hy with ⟨k, hk⟩ | hb
    · have := PhaseC.phaseC_proper prim (Params.ofN N) fac _ y hk
      exact this
    · exact prim.allOut_bgC ho h3 hnp ω y hb
  · exact prim.allOut_minDivC ho h3 hnp

theorem allOut_findDivC [StatedStepCosts prim.C] {N2 : ℕ} (ho : Odd N2) (h3 : 3 ≤ N2)
    (hnp : ¬ N2.Prime) :
    (prim.findDivC fac N2).AllOut fun d => 1 < d ∧ d < N2 ∧ d ∣ N2 := by
  unfold findDivC
  split
  · exact prim.allOut_minDivC ho h3 hnp
  · refine Comp.allOut_bind_any fun B => ?_
    refine Comp.allOut_bind (R := fun o => ∀ d, o = some d → 1 < d ∧ d < N2 ∧ d ∣ N2)
      (fun ω o ho' d hd => ?_) fun o ho' => ?_
    · rw [prim.out_trialDivC] at ho'
      cases ho'
      have hmem := mem_oddList (List.mem_of_find?_eq_some hd)
      have hdvd : d ∣ N2 := by simpa using List.find?_some hd
      exact ⟨by omega, by omega, hdvd⟩
    · rcases o with _ | d
      · exact prim.allOut_singleSplitC _ ho h3 hnp
      · exact Comp.allOut_pure (ho' d rfl)

/-- Every value trial division with fallback `1` returns is `≤ max 1 n`. -/
theorem allOut_getD_le {n : ℕ} {ts : List ℕ} (hts : ∀ t ∈ ts, t ≤ n) :
    (prim.trialDivC n ts >>=ᶜ fun o => Comp.pure (o.getD 1)).AllOut (· ≤ max 1 n) := by
  refine Comp.allOut_det_bind (fun ω => prim.out_trialDivC n ts ω) (Comp.allOut_pure ?_)
  rcases h : ts.find? (fun t => decide (t ∣ n)) with _ | t
  · simp
  · simp only [Option.getD_some]
    exact le_trans (hts t (List.mem_of_find?_eq_some h)) (le_max_right _ _)

/-- Every value the search for `d*` returns is `≤ max 1 N₂` (on every coin sequence, with no
hypothesis on `N₂`). -/
theorem allOut_findDivC_le [StatedStepCosts prim.C]
    (N2 : ℕ) : (prim.findDivC fac N2).AllOut (· ≤ max 1 N2) := by
  have hmin : (prim.minDivC N2).AllOut (· ≤ max 1 N2) :=
    prim.allOut_getD_le fun t ht => by rw [List.mem_range'_1] at ht; omega
  unfold findDivC
  split
  · exact hmin
  · refine Comp.allOut_bind_any fun B => ?_
    refine Comp.allOut_bind (R := fun o => ∀ d, o = some d → d ≤ max 1 N2)
      (fun ω o ho' d hd => ?_) fun o ho' => ?_
    · rw [prim.out_trialDivC] at ho'
      cases ho'
      have := mem_oddList (List.mem_of_find?_eq_some hd)
      omega
    · rcases o with _ | d
      · refine Comp.allOut_det_bind (v := (Params.ofN N2, _)) (fun ω => rfl) ?_
        split
        · intro ω y hy
          rcases out_race _ _ hy with ⟨k, hk⟩ | hb
          · have := PhaseC.phaseC_proper prim (Params.ofN N2)
              (fun m => if m < N2 then fac m else Comp.pure []) _ y hk
            exact le_trans (le_of_lt this.2.1) (le_max_right _ _)
          · exact prim.allOut_getD_le (fun t ht => by have := mem_oddList ht; omega) ω y hb
        · exact hmin
      · exact Comp.allOut_pure (ho' d rfl)

/-! ### The worklist -/

/-- **The worklist of `Factor`** (Definition 6.1 (2), PDF pp. 44–45) on one popped item `N₁`:
"Extract `N₁ = N₂^{k₂}` deterministically (Section 2.1; `k₂ ∈ ℕ`, `N₂ ≥ 3` not a perfect power).
Test `N₂` by AKS; if prime, insert `k₂` copies of `N₂` into `O` and continue. [Search for `d*`.]
… verify deterministically that `1 < d* < N₂` and `d* | N₂`, and push `k₂` copies of `d*` and
`k₂` copies of `N₂/d*` onto `W`." Returns the primes this item contributes to `O`. Each pushed
copy is popped and processed on its own (by recursion; the `k₂` pairs of copies form an overwrite
loop whose state is the part of `O` collected so far). -/
@[glue_allow HAppend.hAppend@List rMove,
  glue_allow HDiv.hDiv@Nat rQuot,
  glue_allow List.replicate rMove]
noncomputable def procC [StatedStepCosts prim.C] (N1 : ℕ) : Comp (List ℕ) :=
  if 3 ≤ N1 then
    prim.ppExtC N1 >>=ᶜ fun x =>
      if hx : 2 ≤ x.1 ∧ x.1 ≤ N1 then
        (prim.aks x.1 hx.1).run >>=ᶜ fun isP =>
          if isP then Comp.pure (List.replicate x.2 x.1)
          else prim.findDivC fac x.1 >>=ᶜ fun d => prim.dvdC d x.1 >>=ᶜ fun ok =>
            if hd : 1 < d ∧ d < x.1 ∧ ok = true then
              Comp.iterate (fun (_ : ℕ) (acc : List ℕ) =>
                procC d >>=ᶜ fun a => procC (x.1 / d) >>=ᶜ fun b => Comp.pure (acc ++ a ++ b))
                (List.range x.2) []
            else Comp.pure []
      else Comp.pure []
  else Comp.pure []
termination_by N1
decreasing_by
  · omega
  · exact lt_of_lt_of_le (Nat.div_lt_self (by omega) hd.1) hx.2

theorem ok_procC [StatedStepCosts prim.C]
    (hfac : ∀ m, (fac m).Ok) : ∀ N1, (prim.procC fac N1).Ok := by
  intro N1
  induction N1 using Nat.strong_induction_on with
  | _ N1 ih =>
  rw [procC]
  split_ifs with h3
  · refine Comp.ok_bind (prim.ok_ppExtC _) fun x => ?_
    split_ifs with hx
    · refine Comp.ok_bind (DetCost.ok_run _) fun isP => ?_
      split_ifs
      · exact Comp.ok_pure _
      · refine Comp.ok_bind (prim.ok_findDivC fac hfac _) fun d =>
          Comp.ok_bind (prim.ok_dvdC _ _) fun ok => ?_
        split_ifs with hd
        · exact Comp.ok_iterate (fun _ _ => Comp.ok_bind (ih d (by omega)) fun _ =>
            Comp.ok_bind (ih _ (lt_of_lt_of_le (Nat.div_lt_self (by omega) hd.1) hx.2)) fun _ =>
              Comp.ok_pure _) _ _
        · exact Comp.ok_pure _
    · exact Comp.ok_pure _
  · exact Comp.ok_pure _

/-- `k` passes that each append primes with product `n₀` multiply the product by `n₀^k`. -/
theorem allOut_iterate_mul {γ : Type} {pass : γ → List ℕ → Comp (List ℕ)} (n0 : ℕ)
    (h : ∀ x acc, (∀ p ∈ acc, p.Prime) →
      (pass x acc).AllOut fun r => (∀ p ∈ r, p.Prime) ∧ r.prod = acc.prod * n0) :
    ∀ (l : List γ) (acc : List ℕ), (∀ p ∈ acc, p.Prime) →
      (Comp.iterate pass l acc).AllOut fun r =>
        (∀ p ∈ r, p.Prime) ∧ r.prod = acc.prod * n0 ^ l.length
  | [], acc, hacc => Comp.allOut_pure ⟨hacc, by simp⟩
  | x :: l, acc, hacc => fun ω r hr => by
    rw [Comp.out_iterate_cons] at hr
    obtain ⟨r1, h1, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨hp1, hprod1⟩ := h x acc hacc _ _ h1
    obtain ⟨hp, hprod⟩ := allOut_iterate_mul n0 h l r1 hp1 _ _ hr
    refine ⟨hp, ?_⟩
    rw [hprod, hprod1, List.length_cons, pow_succ]
    ring

/-- **The worklist is correct**: an odd item `N₁` contributes primes with product `N₁`, on every
coin sequence. -/
theorem allOut_procC [StatedStepCosts prim.C] : ∀ N1, Odd N1 →
    (prim.procC fac N1).AllOut fun O => (∀ p ∈ O, p.Prime) ∧ O.prod = N1 := by
  intro N1
  induction N1 using Nat.strong_induction_on with
  | _ N1 ih =>
  intro hodd
  rw [procC]
  split_ifs with h3
  · intro ω O hO
    rw [Comp.out_bind] at hO
    obtain ⟨n0, k0, hx, hpow, h2, hk, -⟩ := prim.out_ppExtC (by omega : 2 ≤ N1) (evens ω)
    rw [hx, Option.bind_some] at hO
    have hle : n0 ≤ N1 := by
      rw [← hpow]
      calc n0 = n0 ^ 1 := (pow_one n0).symm
        _ ≤ n0 ^ k0 := Nat.pow_le_pow_right (by omega) hk
    have hodd0 : Odd n0 := Odd.of_dvd_nat hodd (hpow ▸ dvd_pow_self n0 (by omega))
    simp only [dif_pos (⟨h2, hle⟩ : 2 ≤ n0 ∧ n0 ≤ N1)] at hO
    rw [Comp.out_bind, DetCost.out_run, Option.bind_some] at hO
    by_cases hP : n0.Prime
    · rw [if_pos (decide_eq_true hP)] at hO
      simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at hO
      subst hO
      refine ⟨fun p hp => ?_, by rw [List.prod_replicate, hpow]⟩
      rw [List.eq_of_mem_replicate hp]
      exact hP
    · rw [if_neg (fun h => hP (of_decide_eq_true h))] at hO
      revert hO
      suffices h : (prim.findDivC fac n0 >>=ᶜ fun d => prim.dvdC d n0 >>=ᶜ fun ok =>
          if h : 1 < d ∧ d < n0 ∧ ok = true then
            Comp.iterate (fun (_ : ℕ) (acc : List ℕ) =>
              prim.procC fac d >>=ᶜ fun a => prim.procC fac (n0 / d) >>=ᶜ fun b =>
                Comp.pure (acc ++ a ++ b)) (List.range k0) []
          else Comp.pure []).AllOut fun O => (∀ p ∈ O, p.Prime) ∧ O.prod = N1 from h _ O
      have hnp : ¬ n0.Prime := hP
      have h30 : 3 ≤ n0 := by
        rcases Nat.eq_or_lt_of_le h2 with h | h
        · subst h; exact absurd Nat.prime_two hnp
        · omega
      refine Comp.allOut_bind (prim.allOut_findDivC fac hodd0 h30 hnp) fun d hd => ?_
      refine Comp.allOut_det_bind (fun ω => prim.out_dvdC d n0 ω) ?_
      rw [dif_pos ⟨hd.1, hd.2.1, decide_eq_true (Int.natCast_dvd_natCast.2 hd.2.2)⟩]
      have hdo : Odd d := Odd.of_dvd_nat hodd0 hd.2.2
      have hqo : Odd (n0 / d) := Odd.of_dvd_nat hodd0 (Nat.div_dvd_of_dvd hd.2.2)
      have hlt : n0 / d < N1 := lt_of_lt_of_le (Nat.div_lt_self (by omega) hd.1) hle
      have key := allOut_iterate_mul n0 (pass := fun (_ : ℕ) (acc : List ℕ) =>
          prim.procC fac d >>=ᶜ fun a => prim.procC fac (n0 / d) >>=ᶜ fun b =>
            Comp.pure (acc ++ a ++ b))
        (fun _ acc hacc => Comp.allOut_bind (ih d (by omega) hdo) fun a ha =>
          Comp.allOut_bind (ih _ hlt hqo) fun b hb => Comp.allOut_pure ⟨fun p hp => by
            simp only [List.mem_append] at hp
            rcases hp with (hp | hp) | hp
            · exact hacc p hp
            · exact ha.1 p hp
            · exact hb.1 p hp, by
            rw [List.prod_append, List.prod_append, ha.2, hb.2, mul_assoc,
              Nat.mul_div_cancel' hd.2.2]⟩)
        (List.range k0) [] (by simp)
      intro ω' r hr
      obtain ⟨hp, hprod⟩ := key ω' r hr
      exact ⟨hp, by rw [hprod, List.length_range, List.prod_nil, one_mul, hpow]⟩
  · have : N1 = 1 := by obtain ⟨k, rfl⟩ := hodd; omega
    exact Comp.allOut_pure ⟨by simp, by simp [this]⟩

/-! ### `Factor(N)` -/

/-- **`Factor(N)`** (Definition 6.1, PDF pp. 44–45): "(1) If `N ≤ N_alg = 2^{10000}`, factor `N`
completely by deterministic trial division up to `N`, certify each prime factor by AKS, check
that the product equals `N`, and return. (2) Strip off `2^{v₂(N)}`. Initialize a worklist
`W := {N/2^{v₂(N)}}` (if `> 1`) and a multiset `O` of certified primes holding `v₂(N)` copies of
`2`. While `W ≠ ∅`, pop an element `N₁ ∈ W`: … (3) Sort and group `O` as `p₁^{e₁} ⋯ p_k^{e_k}`,
verify AKS primality of each `pᵢ` and exact multiplication `∏ pᵢ^{eᵢ} = N`, and return."
The recursive `Factor` calls inside the outer phases are `Factor(m)` for `m < N` (module
docstring). -/
@[glue_allow HAppend.hAppend@List rMove, glue_allow List.replicate rMove, glue_allow Nalg rConst]
noncomputable def factorC [StatedStepCosts prim.C] (N : ℕ) : Comp (List (ℕ × ℕ)) :=
  if N ≤ Nalg then prim.baseC N else
  prim.strip2C N >>=ᶜ fun s =>
    prim.procC (fun m => if m < N then factorC m else Comp.pure []) s.1 >>=ᶜ fun O =>
      prim.finishC N (List.replicate s.2 2 ++ O)
termination_by N
decreasing_by assumption

/-- `Factor(m)` for `m < N`: the recursive `Factor` the outer phases inside `Factor(N)` call. -/
noncomputable def facBelow [StatedStepCosts prim.C] (N : ℕ) : ℕ → Comp (List (ℕ × ℕ)) :=
  fun m => if m < N then prim.factorC m else Comp.pure []

theorem factorC_eq [StatedStepCosts prim.C] (N : ℕ) : prim.factorC N =
    if N ≤ Nalg then prim.baseC N else
    prim.strip2C N >>=ᶜ fun s => prim.procC (prim.facBelow N) s.1 >>=ᶜ fun O =>
      prim.finishC N (List.replicate s.2 2 ++ O) := by
  rw [factorC]; rfl

/-- **`Factor` returns a value on every coin sequence and is measurable**, for every input. -/
theorem ok_factorC [StatedStepCosts prim.C] : ∀ N, (prim.factorC N).Ok := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  have hfac : ∀ m, (prim.facBelow N m).Ok := by
    intro m
    unfold facBelow
    split_ifs with h
    · exact ih m h
    · exact Comp.ok_pure _
  rw [factorC_eq]
  split_ifs
  · exact prim.ok_baseC N
  · exact Comp.ok_bind (prim.ok_strip2C N) fun s =>
      Comp.ok_bind (prim.ok_procC _ hfac _) fun O => prim.ok_finishC _ _

/-- **Zero error** (PDF p. 46): whenever `Factor(N)` returns, it returns the sorted prime
factorization of `N`. -/
theorem allOut_factorC [StatedStepCosts prim.C] {N : ℕ}
    (hN : 1 ≤ N) : (prim.factorC N).AllOut (· = facList N) := by
  rw [factorC_eq]
  split_ifs
  · exact Comp.allOut_of_out (prim.out_baseC hN)
  · intro ω r hr
    rw [Comp.out_bind] at hr
    obtain ⟨m, v, hs, hmv, hodd⟩ := prim.out_strip2C hN (evens ω)
    rw [hs, Option.bind_some, Comp.out_bind] at hr
    obtain ⟨O, hO, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨hp, hprod⟩ := prim.allOut_procC _ m hodd _ _ hO
    have hp' : ∀ p ∈ List.replicate v 2 ++ O, p.Prime := by
      intro p hp'
      rcases List.mem_append.1 hp' with h | h
      · rw [List.eq_of_mem_replicate h]; exact Nat.prime_two
      · exact hp p h
    have hprod' : (List.replicate v 2 ++ O).prod = N := by
      rw [List.prod_append, List.prod_replicate, hprod, ← hmv, mul_comm]
    rw [prim.out_finishC hp' hprod'] at hr
    exact (Option.some.inj hr).symm

/-- The recursive `Factor` of the outer phases inside `Factor(N)` meets `FacSpec` for every
`N₂ ≤ N`. -/
theorem facSpec_facBelow [StatedStepCosts prim.C] {N N2 : ℕ}
    (h : N2 ≤ N) : FacSpec (prim.facBelow N) N2 := by
  intro m hm2 hm ω
  have hlt : m < N := lt_of_lt_of_le hm h
  have hok := (prim.ok_factorC m).2 ω
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (Comp.out_isSome (prim.ok_factorC m).2 ω)
  simp only [facBelow, if_pos hlt]
  rw [hr, prim.allOut_factorC (by omega) ω r hr]


/-! ### Time bounds on every coin sequence -/

theorem detFin_divC (a b : ℤ) : (prim.divC a b).DetFin := by
  unfold divC; split
  · exact Comp.detFin_pure _
  · exact Comp.DetCost.detFin_run _

theorem detFin_dvdC (p n : ℤ) : (prim.dvdC p n).DetFin :=
  Comp.detFin_bind (prim.detFin_divC _ _) fun _ => Comp.detFin_pure _

theorem detFin_powC (a : ℤ) (k : ℕ) : (prim.powC a k).DetFin :=
  Comp.detFin_iterate (fun _ _ => Comp.DetCost.detFin_run _) _ _

theorem detFin_polyLogC {α : Type} {N : ℕ}
    (k : StatedCost (prim.C * lg N ^ prim.C) (prim.C * lg N ^ prim.C)) (v : α) :
    (prim.polyLogC k v).DetFin :=
  Comp.detFin_charge _ _ _

theorem detFin_tdPass (n t : ℕ) (s : Option ℕ) : (prim.tdPass n t s).DetFin := by
  cases s with
  | some d => exact Comp.detFin_pure _
  | none =>
    show (prim.dvdC t n >>=ᶜ fun b => Comp.pure (if b then some t else none)).DetFin
    exact Comp.detFin_bind (prim.detFin_dvdC _ _) fun _ => Comp.detFin_pure _

theorem detFin_trialDivC (n : ℕ) (ts : List ℕ) : (prim.trialDivC n ts).DetFin :=
  Comp.detFin_iterate (prim.detFin_tdPass n) _ _

theorem detFin_minDivC (n : ℕ) : (prim.minDivC n).DetFin :=
  Comp.detFin_bind (prim.detFin_trialDivC _ _) fun _ => Comp.detFin_pure _

theorem detFin_bgC (n : ℕ) : (prim.bgC n).DetFin :=
  Comp.detFin_bind (prim.detFin_trialDivC _ _) fun _ => Comp.detFin_pure _

theorem detFin_strip2C (N : ℕ) : (prim.strip2C N).DetFin := by
  refine Comp.detFin_bind (Comp.detFin_iterate (fun u s => ?_) _ _) fun _ => Comp.detFin_pure _
  obtain ⟨m, v, _ | _⟩ := s
  · show (prim.divC m 2 >>=ᶜ fun qr =>
      Comp.pure (if qr.2 = 0 then (qr.1.toNat, v + 1, false) else (m, v, true))).DetFin
    exact Comp.detFin_bind (prim.detFin_divC _ _) fun _ => Comp.detFin_pure _
  · exact Comp.detFin_pure _

theorem detFin_ppExtC (N1 : ℕ) : (prim.ppExtC N1).DetFin := by
  refine Comp.detFin_bind (Comp.detFin_iterate (fun u s => ?_) _ _) fun _ => Comp.detFin_pure _
  unfold ppPass
  split_ifs
  · exact Comp.detFin_pure _
  · refine Comp.detFin_bind (Comp.DetCost.detFin_run _) fun v => ?_
    split
    · exact Comp.detFin_pure _
    · exact Comp.detFin_bind (Comp.DetCost.detFin_run _) fun _ => Comp.detFin_pure _
  · exact Comp.detFin_pure _

theorem detFin_finishLC (N : ℕ) (L : List (ℕ × ℕ)) : (prim.finishLC N L).DetFin := by
  refine Comp.detFin_bind (Comp.detFin_iterate (fun pe ok => ?_) _ _) fun _ =>
    Comp.detFin_bind (Comp.detFin_iterate (fun pe acc => ?_) _ _) fun _ => Comp.detFin_pure _
  · unfold aksPass
    split_ifs
    · exact Comp.detFin_bind (Comp.DetCost.detFin_run _) fun _ => Comp.detFin_pure _
    · exact Comp.detFin_pure _
  · exact Comp.detFin_bind (prim.detFin_powC _ _) fun _ => Comp.DetCost.detFin_run _

theorem detFin_baseC (N : ℕ) : (prim.baseC N).DetFin := by
  refine Comp.detFin_bind (Comp.detFin_iterate (fun u s => ?_) _ _) fun _ =>
    prim.detFin_finishLC _ _
  unfold basePass
  split_ifs
  · exact Comp.detFin_pure _
  · exact Comp.detFin_bind (prim.detFin_trialDivC _ _) fun _ => Comp.detFin_pure _

theorem timeBdd_singleSplitC [StatedStepCosts prim.C]
    (N : ℕ) : (prim.singleSplitC fac N).TimeBdd := by
  refine Comp.timeBdd_bind_detFin (prim.detFin_polyLogC _ _) fun pv => ?_
  split
  · exact timeBdd_race (prim.detFin_bgC N).timeBdd
  · exact (prim.detFin_minDivC N).timeBdd

theorem timeBdd_findDivC [StatedStepCosts prim.C] (N2 : ℕ) : (prim.findDivC fac N2).TimeBdd := by
  unfold findDivC
  split
  · exact (prim.detFin_minDivC N2).timeBdd
  · refine Comp.timeBdd_bind_detFin (prim.detFin_polyLogC _ _) fun B =>
      Comp.timeBdd_bind_detFin (prim.detFin_trialDivC _ _) fun o => ?_
    rcases o with _ | d
    · exact prim.timeBdd_singleSplitC _ N2
    · exact (Comp.detFin_pure _).timeBdd

theorem timeBdd_procC [StatedStepCosts prim.C] : ∀ N1, (prim.procC fac N1).TimeBdd := by
  intro N1
  induction N1 using Nat.strong_induction_on with
  | _ N1 ih =>
  rw [procC]
  split_ifs with h3
  · refine Comp.timeBdd_bind_detFin (prim.detFin_ppExtC _) fun x => ?_
    split_ifs with hx
    · refine Comp.timeBdd_bind_detFin (Comp.DetCost.detFin_run _) fun isP => ?_
      split_ifs
      · exact (Comp.detFin_pure _).timeBdd
      · refine Comp.timeBdd_bind_reach (fun d => d ≤ max 1 x.1) (prim.timeBdd_findDivC fac _)
          (prim.allOut_findDivC_le fac x.1) ?_
        -- the verification and the passes, uniformly over the candidates `d ≤ max 1 x.1`
        have hd : ∀ d ∈ Finset.range (max 1 x.1 + 1), (prim.dvdC d x.1 >>=ᶜ fun ok =>
            if h : 1 < d ∧ d < x.1 ∧ ok = true then
            Comp.iterate (fun (_ : ℕ) (acc : List ℕ) =>
              prim.procC fac d >>=ᶜ fun a => prim.procC fac (x.1 / d) >>=ᶜ fun b =>
                Comp.pure (acc ++ a ++ b)) (List.range x.2) []
            else Comp.pure []).TimeBdd := by
          intro d _
          refine Comp.timeBdd_bind_detFin (prim.detFin_dvdC _ _) fun ok => ?_
          split_ifs with hd
          · obtain ⟨Td, hTd⟩ := ih d (by omega)
            obtain ⟨Tq, hTq⟩ := ih (x.1 / d)
              (lt_of_lt_of_le (Nat.div_lt_self (by omega) hd.1) hx.2)
            have hpass : ∀ (u : ℕ) (acc : List ℕ) ω, (prim.procC fac d >>=ᶜ fun a =>
                prim.procC fac (x.1 / d) >>=ᶜ fun b => Comp.pure (acc ++ a ++ b)).time ω ≤
                  ((Td + Tq : ℕ) : ℕ∞) := by
              intro u acc ω
              have := Comp.time_bind_le (c := prim.procC fac d)
                (f := fun a => prim.procC fac (x.1 / d) >>=ᶜ fun b => Comp.pure (acc ++ a ++ b))
                (t₁ := Td) (t₂ := Tq) hTd (fun _ a _ ω' =>
                (Comp.time_bind_le (c := prim.procC fac (x.1 / d))
                  (f := fun b => Comp.pure (acc ++ a ++ b)) (t₁ := Tq) (t₂ := 0) hTq
                  (fun _ _ _ _ => by simp [Comp.time, Comp.pure]) ω').trans (by simp)) ω
              exact this.trans (by push_cast; rfl)
            refine ⟨x.2 * (Td + Tq), fun ω => ?_⟩
            refine (Comp.time_iterate_le _ (fun _ => True) (fun _ => ((Td + Tq : ℕ) : ℕ∞))
              (fun _ _ _ _ _ _ => trivial) (fun u acc _ ω => hpass u acc ω)
              (List.range x.2) [] trivial ω).trans ?_
            simp [mul_add]
          · exact (Comp.detFin_pure _).timeBdd
        obtain ⟨T, hT⟩ := Comp.exists_bound_finset _ _ hd
        exact ⟨T, fun d hd' ω => hT d (Finset.mem_range.2 (by omega)) ω⟩
    · exact (Comp.detFin_pure _).timeBdd
  · exact (Comp.detFin_pure _).timeBdd

/-- **`Factor(N)` halts within one finite time on every coin sequence** (Step 1, PDF p. 46: "halts
deterministically within `C₁ N (log₂ N)³` transitions for every `N ≥ 2`"; that bound, with one
constant for all `N`, is `exists_factorC_time_le`, `Sec6/FactorWorstTimeC.lean`). -/
theorem timeBdd_factorC [StatedStepCosts prim.C] (N : ℕ) : (prim.factorC N).TimeBdd := by
  rw [factorC_eq]
  split_ifs with hN
  · exact (prim.detFin_baseC N).timeBdd
  · obtain ⟨v, t, hv⟩ := prim.detFin_strip2C N
    obtain ⟨m, k, hmk, hprod, hodd⟩ := prim.out_strip2C (by omega : 1 ≤ N) (fun _ => false)
    rw [(hv _).1] at hmk
    cases hmk
    refine Comp.timeBdd_bind_reach (· = (m, k)) ⟨t, fun ω => (hv ω).2⟩
      (fun ω x hx => by rw [(hv ω).1] at hx; exact (Option.some.inj hx).symm) ?_
    obtain ⟨T₁, h₁⟩ := prim.timeBdd_procC (prim.facBelow N) m
    obtain ⟨w, T₂, h₂⟩ := prim.detFin_finishLC N (facList N)
    refine ⟨T₁ + T₂, fun x hx ω => ?_⟩
    subst hx
    have := Comp.time_bind_le (c := prim.procC (prim.facBelow N) m)
      (f := fun O => prim.finishC N (List.replicate k 2 ++ O)) (t₁ := T₁) (t₂ := T₂) h₁
      (fun ω' O hO ω'' => by
      obtain ⟨hp, hpr⟩ := prim.allOut_procC _ m hodd ω' O hO
      have hp' : ∀ p ∈ List.replicate k 2 ++ O, p.Prime := by
        intro p hp'
        rcases List.mem_append.1 hp' with h | h
        · rw [List.eq_of_mem_replicate h]; exact Nat.prime_two
        · exact hp p h
      have hprod' : (List.replicate k 2 ++ O).prod = N := by
        rw [List.prod_append, List.prod_replicate, hpr, ← hprod, mul_comm]
      show (prim.finishLC N (groupL (List.replicate k 2 ++ O))).time ω'' ≤ T₂
      rw [groupL_eq_facList hp' hprod']
      exact (h₂ ω'').2) ω
    exact_mod_cast this

end Primitives

/-! ### Step 1 of the proof of Theorem 1.1 -/

/-- **`Factor(N)` halts on every coin sequence**: it returns a value within one finite time on
every coin sequence (`timeBdd_factorC`; Step 1, PDF p. 46). -/
theorem halts_factorC (prim : Primitives) [StatedStepCosts prim.C]
    (N : ℕ) : (prim.factorC N).Halts := fun ω => by
  obtain ⟨T, hT⟩ := prim.timeBdd_factorC N
  exact lt_of_le_of_lt (hT ω) (ENat.coe_lt_top T)

/-- **Proof of Theorem 1.1, Step 1** (PDF p. 46): "Every prime factor output by `Factor(N)`
is certified deterministically by AKS, and `∏ pᵢ^{eᵢ} = N` is verified directly, ensuring zero
error. … either the `ParamsValid(N₂)` fallback or the interleaved background trial-division thread
halts deterministically … on every coin tape `ω ∈ {0,1}^ℕ`." `Factor(N)` returns a value on every
coin sequence and is measurable, and for `N ≥ 2` it returns on every coin sequence exactly the
sorted prime factorization of `N` (it halts, in finite time, by `halts_factorC`). -/
theorem factorC_returns_meas_out_eq (prim : Primitives) [StatedStepCosts prim.C] :
    (∀ N, (prim.factorC N).Returns) ∧ (∀ N, (prim.factorC N).Meas) ∧
      ∀ N, 2 ≤ N → ∀ ω, (prim.factorC N).out ω = some (facList N) := by
  refine ⟨fun N => (prim.ok_factorC N).2, fun N => (prim.ok_factorC N).1, fun N hN ω => ?_⟩
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (Comp.out_isSome (prim.ok_factorC N).2 ω)
  rw [hr, prim.allOut_factorC (by omega) ω r hr]

/-- **Proof of Theorem 1.1, Step 3** (PDF pp. 47–48) for the outer phase `SingleSplit(N)`
runs inside `Factor(M)` (`M ≥ N`, the phase's recursive `Factor` being `facBelow M`): for large
odd composite `N`, not a prime power, free of prime factors `≤ B`, one outer phase returns a
proper divisor with probability `> 1/3`. -/
theorem phaseC_facBelow_one_third (hC : ClassicalInputs) (prim : Primitives)
    [StatedStepCosts prim.C] :
    ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Odd N → ¬ N.Prime → ¬ IsPrimePow N →
      (∀ p, p.Prime → p ∣ N → (Params.ofN N).B < p) → ∀ M, N ≤ M →
        1 / 3 < (PhaseC.phaseC prim (Params.ofN N) (prim.facBelow M)).outProb
          fun o => ∃ d, o = some d ∧ Phase.Proper N d := by
  obtain ⟨N₀, h⟩ := PhaseC.phaseC_one_third hC
  refine ⟨max N₀ (Nalg + 1), fun N hN hodd hnp hpp hB M hM => ?_⟩
  have hspec := Params.ofN_spec N (by omega)
  have hP := h (Params.ofN N) hspec (le_trans (le_max_left _ _) hN)
  exact hP hodd hnp hpp hB prim _ (prim.facSpec_facBelow hM) (fun m => by
    unfold Primitives.facBelow
    split_ifs
    · exact prim.ok_factorC m
    · exact Comp.ok_pure _)

end IntegerFactorization

namespace IntegerFactorization

/-- **`Factor`** (Definition 6.1, PDF p. 44): the paper's name for `Primitives.factorC`, the
algorithm Theorem 1.1 is about (`Statement.lean`), with the §2.1 primitives `prim` and the costs
`sc` of the steps whose cost the paper states (`StatedStepCosts`). -/
noncomputable abbrev Factor (prim : Primitives) (sc : StatedStepCosts prim.C) :
    ℕ → Comp (List (ℕ × ℕ)) := prim.factorC

end IntegerFactorization
