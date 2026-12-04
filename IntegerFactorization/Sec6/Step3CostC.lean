module

public import IntegerFactorization.Sec6.Step3DetC
public import IntegerFactorization.Sec6.PhaseOneThirdC
public import IntegerFactorization.Asymp.Numeric
public import IntegerFactorization.Sec6.FactorCostC

@[expose] public section

/-!
# Step 3 of the outer phase: expected time and worst-case space (PDF pp. 45–49)

Step 4 of the proof of Theorem 1.1 (PDF p. 49): "Step 3 (smooth-ratio calls): At most
`M_cap ≤ L_N(1/3, 21.15)` iterations, each calling `Factor` on at most two integers in
`[2, ⌊½√N⌋]`. … Step 3 (descent trees): At most `2r₀M_cap` calls to `DescentTree`, each visiting
at most `exp((ln ln N)²)` nodes (Lemma 4.6(1)), running at most `T_try ≤ L_N(1/3, 2.05)` trials
per node, and calling `Factor` on at most `r + 3 ≤ ln ln N` integers in `[2, N^{1/10}]` per
trial." Step 2 (PDF p. 47): "Step 3 stores at most `R_tot ≤ 4dB ≤ L_N(1/3, 18.1)` accepted
relations, each carrying `O(R_tot ln N)` bits of parity data and the `2r₀` descent outputs,
totaling `O(R_tot² ln N) ≤ L_N(1/3, 37)` bits. Each `DescentTree` call uses stack depth
`≤ ⌈J/2⌉` with `O(ln N)` bits per frame, overwritten between calls. … every recursive call
`Factor(M)` satisfies `2 ≤ M ≤ ⌊½√N⌋` and reuses a single recursive tape segment."

## The judgment `TSP`

`c.TSP p e s R R'`: if `p` holds, `c` is measurable with expected time `≤ e` and its outputs
satisfy `R ∧ R'` almost surely; and on every coin sequence `c` returns a value in space `≤ s` with
an output satisfying `R'`. The premise `p` carries an almost-sure fact about the values a
continuation receives (the trees' `TreeOK`), which the expected-time part may use and the worst-case
part may not. `TSP.bind` and `tsp_iterate` compose it along `bind` and the overwrite loop.
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α β : Type}

/-- Expected time (under the premise `p`) and worst-case space together. -/
def TSP (c : Comp α) (p : Prop) (e : ℝ≥0∞) (s : ℕ∞) (R R' : α → Prop) : Prop :=
  (p → c.TB e (fun x => R x ∧ R' x)) ∧ c.SB s R'

theorem TSP.mono {c : Comp α} {p p' : Prop} {e e' : ℝ≥0∞} {s s' : ℕ∞} {R R' Q Q' : α → Prop}
    (h : c.TSP p e s R R') (hp : p' → p) (he : e ≤ e') (hs : s ≤ s')
    (hR : ∀ x, R' x → R x → Q x) (hR' : ∀ x, R' x → Q' x) : c.TSP p' e' s' Q Q' :=
  ⟨fun h' => (h.1 (hp h')).mono he fun x hx => ⟨hR x hx.2 hx.1, hR' x hx.2⟩,
    h.2.mono hs hR'⟩

theorem tsp_pure {a : α} {p : Prop} {R R' : α → Prop} (h' : R' a) (h : p → R a) :
    (Comp.pure a).TSP p 0 0 R R' :=
  ⟨fun hp => tb_pure ⟨h hp, h'⟩, sb_pure h'⟩

theorem tsp_pure_any {a : α} {p : Prop} {e : ℝ≥0∞} {s : ℕ∞} {R R' : α → Prop} (h' : R' a)
    (h : p → R a) : (Comp.pure a).TSP p e s R R' :=
  (tsp_pure h' h).mono id zero_le zero_le (fun _ _ h => h) fun _ h => h

theorem TSP.ite {q : Prop} [Decidable q] {a b : Comp α} {p : Prop} {e : ℝ≥0∞} {s : ℕ∞}
    {R R' : α → Prop} (ha : q → a.TSP p e s R R') (hb : ¬ q → b.TSP p e s R R') :
    (if q then a else b).TSP p e s R R' := by
  split
  · next h => exact ha h
  · next h => exact hb h

/-- **`bind`**: times add; the value (`≤ b` bits on every coin sequence) is held while the
continuation runs; the continuation's expected-time part may use the first part's almost-sure
property `Q`. -/
theorem TSP.bind [Sized α] {c : Comp α} {f : α → Comp β} {p : Prop} {e₁ e₂ : ℝ≥0∞}
    {s₁ s₂ : ℕ∞} {b : ℕ} {Q Q' : α → Prop} {R R' : β → Prop} (hc : c.TSP p e₁ s₁ Q Q')
    (hfm : ∀ x, (f x).Meas) (hb : ∀ x, Q' x → Sized.bits x ≤ b)
    (hf : ∀ x, Q' x → (f x).TSP (p ∧ Q x) e₂ s₂ R R') :
    (c >>=ᶜ f).TSP p (e₁ + e₂) (max s₁ (b + s₂)) R R' := by
  refine ⟨fun hp => ?_, ?_⟩
  · exact (hc.1 hp).bind hfm fun x hx => (hf x hx.2).1 ⟨hp, hx.1⟩
  · exact hc.2.bind (le_max_left _ _) fun x hx =>
      ⟨s₂, le_trans (add_le_add (by exact_mod_cast hb x hx) le_rfl) (le_max_right _ _),
        (hf x hx).2⟩

/-- `bind` with the bounds stated by the caller. -/
theorem TSP.bind_le [Sized α] {c : Comp α} {f : α → Comp β} {p : Prop} {e₁ e₂ e : ℝ≥0∞}
    {s₁ s₂ s : ℕ∞} {b : ℕ} {Q Q' : α → Prop} {R R' : β → Prop} (hc : c.TSP p e₁ s₁ Q Q')
    (hfm : ∀ x, (f x).Meas) (hb : ∀ x, Q' x → Sized.bits x ≤ b)
    (hf : ∀ x, Q' x → (f x).TSP (p ∧ Q x) e₂ s₂ R R') (he : e₁ + e₂ ≤ e) (hs : s₁ ≤ s)
    (hs' : (b : ℕ∞) + s₂ ≤ s) : (c >>=ᶜ f).TSP p e s R R' :=
  (hc.bind hfm hb hf).mono id he (max_le hs hs') (fun _ _ h => h) fun _ h => h

/-- A bound on every coin sequence (`Bnd`) for a measurable computation. -/
theorem tsp_of_bnd {c : Comp α} {t s : ℕ} {Q : α → Prop} (h : c.Bnd t s Q) (hm : c.Meas)
    (p : Prop) : c.TSP p (t : ℝ≥0∞) (s : ℕ∞) (fun _ => True) Q :=
  ⟨fun _ => (h.tb hm).mono le_rfl fun _ hx => ⟨trivial, hx⟩, h.sb⟩

/-- An `EBnd` (expected time, space on every coin sequence). -/
theorem tsp_of_ebnd {c : Comp α} {e : ℝ≥0∞} {s : ℕ} {Q : α → Prop} (h : c.EBnd e s Q)
    (p : Prop) : c.TSP p e (s : ℕ∞) (fun _ => True) Q :=
  ⟨fun _ => h.tb.mono le_rfl fun _ hx => ⟨trivial, hx⟩, h.sb⟩

/-- **The overwrite loop with an indexed invariant** (`I n`, `I' n` after `n` passes, at most `K`
passes in all): expected time `|xs| e`, space `S`. -/
theorem tsp_iterate {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (hs : ∀ x s, (step x s).Meas)
    (ok : γ → Prop) (I I' : ℕ → σ → Prop) (e : ℝ≥0∞) (S : ℕ∞) (K : ℕ)
    (h : ∀ n x s, ok x → n < K → I' n s → ∃ sp : ℕ∞, (Sized.bits s : ℕ∞) + sp ≤ S ∧
      (step x s).TSP (I n s) e sp (I (n + 1)) (I' (n + 1))) :
    ∀ (xs : List γ) (n : ℕ) (s : σ), (∀ x ∈ xs, ok x) → n + xs.length ≤ K → I' n s →
      (iterate step xs s).TSP (I n s) (xs.length * e) S (I (n + xs.length))
        (I' (n + xs.length))
  | [], n, s, _, _, hI' => by
    rw [iterate_nil]
    exact tsp_pure_any (by simpa using hI') (by simp)
  | x :: xs, n, s, hok, hlen, hI' => by
    simp only [List.length_cons] at hlen ⊢
    obtain ⟨sp, hsp, hb⟩ := h n x s (hok x (by simp)) (by omega) hI'
    have ih : ∀ s', I' (n + 1) s' → (iterate step xs s').TSP (I (n + 1) s') (xs.length * e) S
        (I (n + 1 + xs.length)) (I' (n + 1 + xs.length)) := fun s' hs' =>
      tsp_iterate hs ok I I' e S K h xs (n + 1) s' (fun y hy => hok y (by simp [hy]))
        (by omega) hs'
    have hn : n + (xs.length + 1) = n + 1 + xs.length := by omega
    rw [hn]
    refine ⟨fun hI => ?_, fun ω => ?_⟩
    · have hb1 := hb.1 hI
      refine ⟨meas_iterate step hs _ _, ?_, ?_⟩
      · rw [expTime_iterate_cons step hs]
        have : ((xs.length + 1 : ℕ) : ℝ≥0∞) * e = e + (xs.length : ℝ≥0∞) * e := by
          push_cast; ring
        rw [this]
        exact add_le_add hb1.2.1 (lintegral_elim_le_of_aeOut hb1.2.2
          (fun s' => (iterate step xs s').expTime) fun s' hs' => ((ih s' hs'.2).1 hs'.1).2.1)
      · have e' : (iterate step (x :: xs) s).outProb
            (fun v => ¬ (I (n + 1 + xs.length) v ∧ I' (n + 1 + xs.length) v)) =
            (step x s >>=ᶜ iterate step xs).outProb
              (fun v => ¬ (I (n + 1 + xs.length) v ∧ I' (n + 1 + xs.length) v)) := by
          unfold outProb
          simp only [out_iterate_eq_bind]
        unfold AEOut
        rw [e']
        exact aeOut_bind (hs x s) hb1.2.2 fun s' hs' => ((ih s' hs'.2).1 hs'.1).2.2
    · obtain ⟨s', k, h1, h2, h3⟩ := hb.2 (evens ω)
      obtain ⟨s'', k', g1, g2, g3⟩ := (ih s' h2).2 (odds ω)
      refine ⟨s'', overCost s s' k k', ?_, g2, ?_⟩
      · simp [iterate_cons, seqWith_eq, seqRest, h1, g1]
      · exact max_le ((add_le_add le_rfl h3).trans hsp) g3

end Comp

namespace PhaseC

open _root_.IntegerFactorization.Comp Primitives Phase CollectCost LapCost

variable (prim : Primitives) {P : Params} (σ : Setup P) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- A recursive call `Factor(m)`, `2 ≤ m ≤ ⌊½√N⌋` (`FacB`): expected time `≤ S₁`, space `≤ T`,
output `facList m`. -/
theorem tsp_fac {N : ℕ} {S₁ S₂ : ℝ≥0∞} {T : ℕ∞} (hfac : FacB fac N S₁ S₂ T) {m : ℕ}
    (h2 : 2 ≤ m) (hm : (m : ℝ) ≤ √(N : ℝ) / 2) (p : Prop) :
    (fac m).TSP p S₁ T (fun _ => True) (· = facList m) := by
  refine ⟨fun _ => ⟨(hfac.ok m).1, hfac.time₁ m h2 hm,
    aeOut_of_allOut fun ω v hv => ⟨trivial, hfac.out m h2 hm ω v hv⟩⟩, fun ω => ?_⟩
  rcases h : fac m ω with _ | ⟨x, k⟩
  · have := (hfac.ok m).2 ω; rw [h] at this; cases this
  · refine ⟨x, k, rfl, hfac.out m h2 hm ω x (by simp [Comp.out, h]), ?_⟩
    have := le_iSup (fun ω => (fac m).space ω) ω
    simp only [Comp.space, h, Option.elim_some] at this
    exact this.trans (hfac.space m h2 hm)

theorem bits_dout_ok {α : Type} [Sized α] (a : α) : Sized.bits (DOut.ok a) = 1 + Sized.bits a :=
  rfl

theorem bits_dout_split {α : Type} [Sized α] (g : ℕ) :
    Sized.bits (DOut.split g : DOut α) = 1 + Sized.bits g := rfl

theorem bits_dout_fail {α : Type} [Sized α] : Sized.bits (DOut.fail : DOut α) = 1 := rfl

/-- The bit bound `⌈L_N(1/3, 0.1)⌉` of a returned tree (`TreeOKAll`). -/
noncomputable def Kt (P : Params) : ℕ := ⌈L13 P.N 0.1⌉₊

theorem bits_tree_le {t : TreeOut} (h : σ.X.TreeOKAll t) : Sized.bits t ≤ Kt P := by
  have hN : σ.X.C.N = P.N := by
    show σ.C.P.N = P.N; rw [σ.hP]
  have := h.2.1
  rw [hN] at this
  exact Nat.cast_le.1 (le_trans this (Nat.le_ceil _))

/-- The trees' invariants: on every coin sequence the length, roots `≤ Q₀` and `TreeOKAll`,
and every split a proper divisor. -/
def TreesI (n : ℕ) (st : DOut (List (ℕ × TreeOut))) : Prop :=
  (∀ acc, st = .ok acc → acc.length = n ∧ ∀ y ∈ acc, y.1 ≤ P.Q0 ∧ σ.X.TreeOKAll y.2) ∧
    DSplitP P.N st

/-- The trees' almost-sure invariant `TreeOK`. -/
def TreesA (st : DOut (List (ℕ × TreeOut))) : Prop :=
  ∀ acc, st = .ok acc → ∀ y ∈ acc, σ.X.TreeOK y.2

theorem treesI_fail (n : ℕ) : TreesI σ n .fail := ⟨fun _ h => (by cases h), fun _ h => by cases h⟩

theorem treesI_split (n : ℕ) {d : ℕ} (h : DSplitP P.N (DOut.split d : DOut (List (ℕ × TreeOut)))) :
    TreesI σ n (.split d) := ⟨fun _ h => (by cases h), h⟩

theorem treesA_fail : TreesA σ .fail := fun _ h => by cases h

theorem treesA_split (d : ℕ) : TreesA σ (.split d) := fun _ h => by cases h

/-- **The `2r₀` descent trees of a trial** (`treesC`): one `DescentTree(q₀)` per root, each in
expected time `≤ e_d` and space `≤ s_d`, the results held (`≤ (|qs| + 3)(K_t + L + 4)` bits). -/
theorem tsp_treesC [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) {L : ℕ} {e_d : ℝ≥0∞} {s_d : ℕ∞}
    (hN : P.N < 2 ^ L)
    (hd : ∀ q, q.Prime → P.Q0 / 2 < q → q ≤ P.Q0 →
      (σ.X.descentTreeC prim fac q).TSP σ.X.DescHyp e_d s_d
        (fun o => ∀ t, o = .ok t → σ.X.TreeOK t)
        (fun o => (∀ t, o = .ok t → σ.X.TreeOKAll t) ∧ DSplitP P.N o))
    (qs : List ℕ) (hqs : ∀ q ∈ qs, q.Prime ∧ P.Q0 / 2 < q ∧ q ≤ P.Q0) :
    (treesC prim σ fac qs).TSP σ.X.DescHyp (qs.length * e_d)
      (s_d + ((qs.length + 3) * (Kt P + L + 4) : ℕ)) (TreesA σ) (TreesI σ qs.length) := by
  set K := Kt P
  set B := (qs.length + 3) * (K + L + 4)
  have hB3 : 3 * (K + L + 4) ≤ B := Nat.mul_le_mul_right _ (by omega)
  have hQ0 : P.Q0 < 2 ^ L := lt_of_le_of_lt (Params.Q0_le_N (P := P)) hN
  have hbody_ok : ∀ q, (Comp.bindDC (σ.X.descentTreeC prim fac q) fun t =>
      Comp.pure (DOut.ok [(q, t)])).Ok := fun q =>
    Comp.ok_bindDC (σ.X.ok_descentTreeC prim hfac q) fun _ => Comp.ok_pure _
  have hs : ∀ q (st : DOut (List (ℕ × TreeOut))), (Comp.seqPass (fun q =>
      Comp.bindDC (σ.X.descentTreeC prim fac q) fun t => Comp.pure (DOut.ok [(q, t)])) q st).Meas :=
    fun q st => (Comp.ok_seqPass hbody_ok q st).1
  have hbitsT : ∀ (q : ℕ) (t : TreeOut), q ≤ P.Q0 → σ.X.TreeOKAll t →
      Sized.bits (q, t) ≤ L + 1 + K := fun q t hq ht => by
    have h1 := LapCost.bits_nat_le (lt_of_le_of_lt hq hQ0)
    have h2 := bits_tree_le σ ht
    show Sized.bits q + Sized.bits t ≤ _; omega
  have hcast : ∀ a : ℕ, a ≤ B → (a : ℕ∞) ≤ s_d + (B : ℕ∞) := fun a h =>
    le_trans (by exact_mod_cast h) le_add_self
  have hit := tsp_iterate hs (fun q => q.Prime ∧ P.Q0 / 2 < q ∧ q ≤ P.Q0)
    (fun _ st => σ.X.DescHyp ∧ TreesA σ st) (TreesI σ) e_d (s_d + (B : ℕ∞)) qs.length
    (fun n q st hq hn hst => by
      rcases st with _ | d | acc
      · refine ⟨0, ?_, tsp_pure_any (treesI_fail σ _) fun h => ⟨h.1, treesA_fail σ⟩⟩
        rw [bits_dout_fail, add_zero]
        exact hcast 1 (by omega)
      · have hd' := hst.2 d rfl
        refine ⟨0, ?_, tsp_pure_any (treesI_split σ _ hst.2) fun h => ⟨h.1, treesA_split σ d⟩⟩
        rw [bits_dout_split, add_zero]
        have := LapCost.bits_nat_le (lt_trans hd'.2.1 hN)
        exact hcast _ (by omega)
      · obtain ⟨hlen, hacc⟩ := hst.1 acc rfl
        have hbacc : Sized.bits acc ≤ acc.length * (L + 1 + K) + 1 :=
          LapCost.bits_list_le fun y hy => hbitsT y.1 y.2 (hacc y hy).1 (hacc y hy).2
        refine ⟨s_d + ((K + L + 2 + (K + L + 4) : ℕ) : ℕ∞), ?_, ?_⟩
        · rw [bits_dout_ok, add_left_comm, ← Nat.cast_add]
          refine add_le_add le_rfl ((Nat.cast_le (α := ℕ∞)).2 ?_)
          have h1 : acc.length * (L + 1 + K) ≤ qs.length * (K + L + 4) := by
            rw [hlen]
            exact le_trans (Nat.mul_le_mul_right _ hn.le) (Nat.mul_le_mul_left _ (by omega))
          have h2 : (qs.length + 3) * (K + L + 4) = qs.length * (K + L + 4) + 3 * (K + L + 4) :=
            by ring
          omega
        · obtain ⟨hpq, hq1, hq2⟩ := hq
          have hdq := hd q hpq hq1 hq2
          have hsum : ((K + L + 2 : ℕ) : ℕ∞) ≤ s_d + ((K + L + 2 + (K + L + 4) : ℕ) : ℕ∞) :=
            le_trans (by exact_mod_cast (by omega)) le_add_self
          have hsum' : ((K + L + 4 : ℕ) : ℕ∞) ≤ s_d + ((K + L + 2 + (K + L + 4) : ℕ) : ℕ∞) :=
            le_trans (by exact_mod_cast (by omega)) le_add_self
          unfold Comp.seqPass Comp.bindDC
          refine TSP.bind_le (b := K + L + 4) (e₁ := e_d) (e₂ := 0) (s₂ := 0)
            (Q := fun o => ∀ r, o = .ok r → ∀ y ∈ r, σ.X.TreeOK y.2)
            (Q' := fun o => (∀ r, o = .ok r → r.length = 1 ∧ ∀ y ∈ r, y.1 = q ∧
              σ.X.TreeOKAll y.2) ∧ DSplitP P.N o) ?_ (fun o => ?_) (fun o ho => ?_)
            (fun o ho => ?_) (by simp) le_rfl (by rw [add_zero]; exact hsum')
          · -- the body `bindDC (DescentTree q) (fun t => ok [(q, t)])`
            refine (TSP.bind_le (b := K + L + 2) (e₂ := 0) (s₂ := 0) hdq (fun o => ?_)
              (fun o ho => ?_) (fun o ho => ?_) (by simp) le_self_add
              (by rw [add_zero]; exact hsum)).mono (fun h => h.1) le_rfl le_rfl
              (fun _ _ h => h) fun _ h => h
            · rcases o with _ | g | t <;> exact meas_pure _
            · rcases o with _ | g | t
              · rw [bits_dout_fail]; omega
              · rw [bits_dout_split]
                have := LapCost.bits_nat_le (lt_trans (ho.2 g rfl).2.1 hN); omega
              · rw [bits_dout_ok]; have := bits_tree_le σ (ho.1 t rfl); omega
            · rcases o with _ | g | t
              · exact tsp_pure ⟨fun _ h => (by cases h), fun _ h => by cases h⟩
                  fun _ _ h => by cases h
              · exact tsp_pure ⟨fun _ h => (by cases h), fun d hd => by cases hd; exact ho.2 g rfl⟩
                  fun _ _ h => by cases h
              · refine tsp_pure ⟨fun r hr => ?_, fun _ h => by cases h⟩ fun h r hr => ?_
                · cases hr
                  exact ⟨rfl, fun y hy => by
                    rw [List.mem_singleton.1 hy]; exact ⟨rfl, ho.1 t rfl⟩⟩
                · cases hr
                  intro y hy; rw [List.mem_singleton.1 hy]; exact h.2 t rfl
          · rcases o with _ | g | r <;> exact meas_pure _
          · rcases o with _ | g | r
            · rw [bits_dout_fail]; omega
            · rw [bits_dout_split]
              have := LapCost.bits_nat_le (lt_trans (ho.2 g rfl).2.1 hN); omega
            · rw [bits_dout_ok]
              obtain ⟨h1, h2⟩ := ho.1 r rfl
              have := LapCost.bits_list_le (l := r) (b := L + 1 + K) fun y hy =>
                hbitsT y.1 y.2 (by rw [(h2 y hy).1]; exact hq2) (h2 y hy).2
              rw [h1] at this; omega
          · rcases o with _ | g | r
            · exact tsp_pure (treesI_fail σ _) fun h => ⟨h.1.1, treesA_fail σ⟩
            · exact tsp_pure (treesI_split σ _ ho.2) fun h => ⟨h.1.1, treesA_split σ g⟩
            · obtain ⟨h1, h2⟩ := ho.1 r rfl
              refine tsp_pure ⟨fun acc' hacc' => ?_, fun _ h => by cases h⟩
                fun h => ⟨h.1.1, fun acc' hacc' => ?_⟩
              · cases hacc'
                refine ⟨by simp [hlen, h1], fun y hy => ?_⟩
                rcases List.mem_append.1 hy with hy | hy
                · exact hacc y hy
                · rw [(h2 y hy).1]; exact ⟨hq2, (h2 y hy).2⟩
              · cases hacc'
                intro y hy
                rcases List.mem_append.1 hy with hy | hy
                · exact h.1.2 acc rfl y hy
                · exact h.2 r rfl y hy)
    qs 0 (.ok []) hqs (by simp) ⟨fun acc h => by cases h; simp, fun _ h => by cases h⟩
  exact TSP.mono hit (fun hd => ⟨hd, fun acc h => by cases h; simp⟩) le_rfl le_rfl
    (fun _ _ h => h.2) fun _ h => by simpa using h

/-! ### The trial's first steps -/

theorem bnd_and_out {α : Type} {c : Comp α} {t s : ℕ} {Q : α → Prop} {v : α}
    (h : c.Bnd t s Q) (hv : ∀ ω, c.out ω = some v) : c.Bnd t s (fun x => x = v ∧ Q x) :=
  fun ω => by
    obtain ⟨x, k, h1, h2, h3, h4⟩ := h ω
    have := hv ω
    simp only [Comp.out, h1, Option.map_some, Option.some.injEq] at this
    exact ⟨x, k, h1, ⟨this, h2⟩, h3, h4⟩

theorem bnd_and_allOut {α : Type} {c : Comp α} {t s : ℕ} {Q Q' : α → Prop}
    (h : c.Bnd t s Q) (h' : c.AllOut Q') : c.Bnd t s (fun x => Q x ∧ Q' x) :=
  fun ω => by
    obtain ⟨x, k, h1, h2, h3, h4⟩ := h ω
    exact ⟨x, k, h1, ⟨h2, h' ω x (by simp [Comp.out, h1])⟩, h3, h4⟩

/-- The draw `z_m` from the bound `N − 1` (`drawZTail`): the capped §2.1 draw and one addition;
`z_m` below `2^{C L + 1}`. -/
theorem ebnd_drawZTail {L : ℕ} (hL : lg P.N ≤ L) :
    (drawZTail prim (P := P) (P.N - 1)).EBnd
      ((prim.C * L + prim.C * (prim.C * L + 1) ^ 2 : ℕ) : ℝ≥0∞)
      (prim.C * L + prim.C * (prim.C * L + 1))
      (fun o => ∀ z, o = some z → z < 2 ^ (prim.C * L + 1)) := by
  have hlg : lg (P.N - 1) ≤ L := le_trans (lg_mono (Nat.sub_le _ _)) hL
  have hCL : prim.C * lg (P.N - 1) ≤ prim.C * L := Nat.mul_le_mul_left _ hlg
  set E := prim.C * L + 1
  have hE1 : 1 ≤ E := by omega
  unfold drawZTail
  refine (EBnd.bind (b := prim.C * lg (P.N - 1)) (e₂ := ((prim.C * E ^ 2 : ℕ) : ℝ≥0∞))
    (s₂ := prim.C * E) (prim.ebnd_drawU _ _) (fun o => ?_) (fun o ho => ⟨ho, ?_⟩)).mono ?_ ?_
    fun _ h => h
  · rcases o with _ | u
    · exact meas_pure _
    · exact (Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _).1
  · rcases o with _ | u
    · exact (ebnd_pure (by intro z hz; cases hz)).mono zero_le (Nat.zero_le _) fun _ h => h
    · have hu : u < 2 ^ (prim.C * L) := by
        have h1 : Sized.bits (some u) = 1 + Sized.bits u := rfl
        exact lt_pow_mono (nat_lt_of_bits (show Sized.bits u ≤ prim.C * lg (P.N - 1) by omega))
          hCL
      have hu' : ((u : ℕ) : ℤ).natAbs < 2 ^ E := by simpa using lt_pow_mono hu (by omega)
      have h1 : ((1 : ℤ)).natAbs < 2 ^ E := by simpa using Nat.one_lt_two_pow (by omega)
      refine (Bnd.bind_le (b := prim.C * E) (t₂ := 0) (s₂ := 0) (prim.bnd_add hE1 hu' h1)
        (fun x hx => ⟨hx.2, bnd_pure ?_⟩) (by omega) le_rfl (by omega)).ebnd
        (Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _).1
      intro z hz
      cases hz
      rw [hx.1]
      have : (u : ℤ) + 1 = ((u + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this, Int.toNat_natCast]
      exact lt_of_le_of_lt (Nat.succ_le_of_lt hu) (Nat.pow_lt_pow_right (by norm_num) (by omega))
  · push_cast
    gcongr
  · exact max_le (by omega) (by omega)

/-- The cost of `drawZC`, with the bound from the bits of the draw: the bound `N − 1` by one
§2.1 subtraction (time `C L²`, space `C L`, held while the draw runs), the capped draw and one
addition; `z_m` below `2^{C L + 1}`. -/
theorem ebnd_drawZC_bits {L : ℕ} (hL : lg P.N ≤ L) :
    (drawZC prim (P := P)).EBnd
      ((prim.C * L ^ 2 + (prim.C * L + prim.C * (prim.C * L + 1) ^ 2) : ℕ) : ℝ≥0∞)
      (prim.C * L + (prim.C * L + prim.C * (prim.C * L + 1)))
      (fun o => ∀ z, o = some z → z < 2 ^ (prim.C * L + 1)) := by
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hN : ((P.N : ℕ) : ℤ).natAbs < 2 ^ L := by
    simpa using (LapCost.lt_two_pow_lg P.N).trans_le (Nat.pow_le_pow_right (by norm_num) hL)
  have h1 : ((1 : ℤ)).natAbs < 2 ^ L := by simpa using Nat.one_lt_two_pow (by omega)
  have hnm := (prim.bnd_subC hL1 hN h1).ebnd (prim.meas_subC _ _)
  have hdr : (((P.N : ℕ) : ℤ) - 1).toNat = P.N - 1 := by omega
  unfold drawZC
  refine (EBnd.bind (b := prim.C * L) (e₂ := ((prim.C * L + prim.C * (prim.C * L + 1) ^ 2 : ℕ) :
    ℝ≥0∞)) (s₂ := prim.C * L + prim.C * (prim.C * L + 1)) hnm
    (fun nm => (ok_drawZTail prim _).1) (fun nm hnm' => ⟨hnm'.2, ?_⟩)).mono ?_ ?_ fun _ h => h
  · rw [hnm'.1, hdr]
    exact ebnd_drawZTail prim hL
  · push_cast; exact le_rfl
  · exact max_le (by omega) (by omega)

/-- `z_m ∼ Unif({1, …, N − 1})` (`drawZC`): the bound `N − 1` by one §2.1 subtraction, the capped
draw and one addition; `z_m < N` (`drawZC_mem`). -/
theorem ebnd_drawZC {L : ℕ} (hL : lg P.N ≤ L) :
    (drawZC prim (P := P)).EBnd
      ((prim.C * L ^ 2 + (prim.C * L + prim.C * (prim.C * L + 1) ^ 2) : ℕ) : ℝ≥0∞)
      (prim.C * L + (prim.C * L + prim.C * (prim.C * L + 1)))
      (fun o => ∀ z, o = some z → z < P.N) :=
  (ebnd_drawZC_bits prim hL |>.and_out fun ω o ho z hz =>
    (drawZC_mem prim ω z (hz ▸ ho)).2).mono le_rfl le_rfl fun _ h => h.2

/-- `w_m = z_m² mod N` (`sqModC`), `z_m² < 2^E`, `N < 2^E`. -/
theorem bnd_sqModC {z E : ℕ} (hE1 : 1 ≤ E) (hz : z < 2 ^ E) (hzz : z * z < 2 ^ E)
    (hN : P.N < 2 ^ E) (hN0 : 0 < P.N) :
    (sqModC prim (P := P) z).Bnd (2 * (prim.C * E ^ 2)) (2 * W prim.C E)
      (fun w => w < P.N) := by
  have hz' : ((z : ℕ) : ℤ).natAbs < 2 ^ E := by simpa using hz
  have hN' : ((P.N : ℕ) : ℤ).natAbs < 2 ^ E := by simpa using hN
  have hCW := C_mul_le_W prim.C E
  unfold sqModC
  refine Bnd.bind_le (b := prim.C * E) (t₂ := prim.C * E ^ 2) (s₂ := W prim.C E)
    (prim.bnd_mul hE1 hz' hz') (fun zz hzz' => ⟨hzz'.2, ?_⟩) (by omega) (by omega) (by omega)
  have hzzE : zz.natAbs < 2 ^ E := by
    rw [hzz'.1]; simpa [Int.natAbs_mul] using hzz
  refine Bnd.bind_le (b := W prim.C E) (t₂ := 0) (s₂ := 0) (prim.bnd_divC hE1 hzzE hN')
    (fun qr hqr => ⟨hqr ▸ bits_divmod_le_W _ hzzE hN', bnd_pure ?_⟩) (by omega) hCW
    (by omega)
  rw [hqr]
  have h1 := Int.emod_nonneg zz (show ((P.N : ℕ) : ℤ) ≠ 0 by exact_mod_cast hN0.ne')
  have h2 := Int.emod_lt_of_pos zz (show (0 : ℤ) < ((P.N : ℕ) : ℤ) by exact_mod_cast hN0)
  simp only
  omega

theorem sqrtHalf_le (P : Params) : (P.sqrtHalf : ℝ) ≤ √(P.N : ℝ) / 2 := by
  unfold Params.sqrtHalf
  calc ((Nat.sqrt P.N / 2 : ℕ) : ℝ) ≤ (Nat.sqrt P.N : ℝ) / 2 := Nat.cast_div_le
    _ ≤ √(P.N : ℝ) / 2 := by gcongr; exact Real.nat_sqrt_le_real_sqrt

theorem facList_bits {m L : ℕ} (hm : m < 2 ^ L) (hL : 1 ≤ L) :
    (facList m).length ≤ L ∧ (∀ e ∈ facList m, e.1 < 2 ^ L) ∧
      Sized.bits (facList m) ≤ L * (2 * L + 2) + 1 := by
  have hlen : (facList m).length ≤ L := by
    rw [length_facList]
    exact le_trans (card_primeFactors_le_lg m) (lg_le_of_lt hL hm)
  have he : ∀ e ∈ facList m, e.1 < 2 ^ L ∧ e.2 < 2 ^ L := by
    intro e he
    obtain ⟨hp, he2⟩ := mem_facList.1 he
    have hm0 : m ≠ 0 := (Nat.mem_primeFactors.1 hp).2.2
    have h1 : e.1 ≤ m := Nat.le_of_mem_primeFactors hp
    refine ⟨lt_of_le_of_lt h1 hm, ?_⟩
    rw [he2]
    exact lt_of_le_of_lt (le_trans (factorization_le_lg (Nat.mem_primeFactors.1 hp).1 m)
      (lg_le_of_lt hL hm)) Nat.lt_two_pow_self
  refine ⟨hlen, fun e h => (he e h).1, ?_⟩
  have := LapCost.bits_list_le (l := facList m) (b := 2 * L + 2) fun e h => by
    have h1 := LapCost.bits_nat_le (he e h).1
    have h2 := LapCost.bits_nat_le (he e h).2
    show Sized.bits e.1 + Sized.bits e.2 ≤ _; omega
  have h2 := Nat.mul_le_mul_right (2 * L + 2) hlen
  omega

end PhaseC

/-! ### One trial -/

namespace CollectCost

/-- The operand bound of the trial's arithmetic outside the parity vector. -/
def ET (C L : ℕ) : ℕ := 2 * (C * L + L + 2) + L * L + 3 * L + 3

/-- One primitive call on such operands. -/
def uT (C L : ℕ) : ℕ := C * ET C L ^ 2

/-- The operand bounds of the parity vector (`E_h`, `E₁`, `E_c` of `bnd_parityC`), and the
bound `n = 2r₀ (K_t + 1)` on its per-relation lists. -/
noncomputable def Eh (P : Params) (L : ℕ) : ℕ := L + (P.d + 1) * (PhaseC.Kt P + 2)
noncomputable def nT (P : Params) : ℕ := 2 * P.r0 * (PhaseC.Kt P + 1)
noncomputable def E1 (C : ℕ) (P : Params) (L : ℕ) : ℕ := (C + 2) * Eh P L + nT P + PhaseC.Kt P
noncomputable def Ec (P : Params) (L Kc : ℕ) : ℕ := L + PhaseC.Kt P + Kc + 2

/-- The parity vector's time and space (`bnd_parityC`, `D_row` entries). -/
noncomputable def tPar (C : ℕ) (P : Params) (L Kc Dr : ℕ) : ℕ :=
  Dr * (nT P * ((4 * P.d + Eh P L + 6) * (C * E1 C P L ^ 2))) +
    2 * Lch P * (nT P * (7 * (C * Ec P L Kc ^ 3)))
noncomputable def sPar (C : ℕ) (P : Params) (L Kc Dr : ℕ) : ℕ :=
  Dr + 5 + (nT P + 10) * W C (E1 C P L + Ec P L Kc)

/-- A bound on every value a trial holds. -/
noncomputable def Htr (C : ℕ) (P : Params) (L Dr : ℕ) : ℕ :=
  W C (ET C L) + (L * (2 * L + 2) + 1) + (2 * P.r0 * (L + 1 + PhaseC.Kt P) + 2) + Dr + 1

/-- A bound on the space of every step of a trial, besides `Factor`'s `T`. -/
noncomputable def Smx (C : ℕ) (P : Params) (L Kc Dr Sd : ℕ) : ℕ :=
  C * L + (C * L + C * (C * L + 1)) + 2 * W C (ET C L) + 2 * (4 * C + 50) * L +
    12 * W C (ET C L) +
    (Sd + (2 * P.r0 + 3) * (PhaseC.Kt P + L + 4)) + W C (ET C L) + sPar C P L Kc Dr

/-- **The expected time of one trial** (PDF p. 49): the draw, the gcds, `w_m`, Lagrange–Gauss,
two calls `Factor` on `[2, ⌊½√N⌋]` (`S₁` each), the verification, `2r₀` descent trees (`e_d`
each), and the split check or the parity vector. -/
noncomputable def eTr (C : ℕ) (P : Params) (L Kc Dr : ℕ) (S₁ e_d : ℝ≥0∞) : ℝ≥0∞ :=
  ((C * L ^ 2 + (C * L + C * (C * L + 1) ^ 2) : ℕ) : ℝ≥0∞) + ((uT C L : ℕ) + ((2 * uT C L : ℕ) +
    ((2600 * C * L ^ 3 : ℕ) + ((uT C L : ℕ) + ((uT C L : ℕ) + (S₁ + (S₁ +
    (((6 * L + 4) * uT C L : ℕ) + (((2 * P.r0 : ℕ) : ℝ≥0∞) * e_d +
    ((uT C L : ℕ) + (tPar C P L Kc Dr : ℕ)))))))))))

theorem sT_step {H k A : ℕ} {T : ℕ∞} :
    (H : ℕ∞) + (((k * H + A : ℕ) : ℕ∞) + T) ≤ (((k + 1) * H + A : ℕ) : ℕ∞) + T :=
  le_of_eq (by push_cast; ring)

theorem sT_le {a A : ℕ} {T : ℕ∞} (h : a ≤ A) : (a : ℕ∞) ≤ (A : ℕ∞) + T :=
  le_trans (Nat.cast_le.2 h) le_self_add

theorem sT_le_T {A : ℕ} {T : ℕ∞} : T ≤ (A : ℕ∞) + T := le_add_self

theorem sT_add_add_le_add {a b A : ℕ} {T : ℕ∞} (h : a + b ≤ A) :
    (a : ℕ∞) + T + (b : ℕ∞) ≤ (A : ℕ∞) + T := by
  rw [add_right_comm, ← Nat.cast_add]; exact natE_add_le _ h

end CollectCost

namespace PhaseC

open _root_.IntegerFactorization.Comp Primitives Phase CollectCost LapCost

variable (prim : Primitives) {P : Params} (σ : Setup P) (fac : ℕ → Comp (List (ℕ × ℕ)))

/-- What an accepted record satisfies on every coin sequence: `w_m < N`; `|A_m| = |B_m| = r₀`
with roots `≤ Q₀`; `2r₀` trees with roots `≤ Q₀`, each `TreeOKAll`; a parity vector of length
`D_row`. -/
def RecI (Dr : ℕ) (a : Acc) : Prop :=
  a.1 < P.N ∧ a.2.1.1.1.length = P.r0 ∧ a.2.1.1.2.length = P.r0 ∧
    (∀ q ∈ a.2.1.1.1 ++ a.2.1.1.2, q ≤ P.Q0) ∧ a.2.1.2.length = 2 * P.r0 ∧
    (∀ y ∈ a.2.1.2, y.1 ≤ P.Q0 ∧ σ.X.TreeOKAll y.2) ∧ a.2.2.length = Dr

/-- A trial's outcome on every coin sequence: splits are proper divisors; `z_m < N`; an
accepted record satisfies `RecI`. -/
def TrI (Dr : ℕ) (o : TrOut) : Prop :=
  TrSplitOK P.N o ∧ (∀ z, o = .reject z → z < P.N) ∧
    ∀ z a, o = .accept z a → z < P.N ∧ RecI σ Dr a

/-- A trial's outcome almost surely: an accepted record's trees are `TreeOK`. -/
def TrA (o : TrOut) : Prop := ∀ z a, o = .accept z a → ∀ y ∈ a.2.1.2, σ.X.TreeOK y.2

theorem trI_restart (Dr : ℕ) : TrI σ Dr .restart :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ _ h => by cases h⟩

theorem trI_split {Dr g : ℕ} (h : Proper P.N g) : TrI σ Dr (.split g) :=
  ⟨fun _ h' => (by cases h'; exact h), fun _ h => (by cases h), fun _ _ h => by cases h⟩

theorem trI_reject {Dr z : ℕ} (h : z < P.N) : TrI σ Dr (.reject z) :=
  ⟨fun _ h' => (by cases h'), fun _ h' => (by cases h'; exact h), fun _ _ h => by cases h⟩

theorem trA_ne {o : TrOut} (h : ∀ z a, o ≠ .accept z a) : TrA σ o := fun z a h' => absurd h' (h z a)

macro "ok_rep" : tactic => `(tactic| repeat (first
   | exact Comp.ok_pure _
   | exact DetCost.ok_run _
   | exact Primitives.ok_gcdC _ _ _
   | exact Primitives.ok_dvdC _ _ _
   | exact PhaseC.ok_sqModC _ _
   | exact ⟨Primitives.meas_lgOutC _ _ _, Primitives.returns_lgOutC _ _ _⟩
   | exact PhaseC.ok_relCheckC _ _ _ _ _
   | exact PhaseC.ok_parityC _ _ _ _ _ _
   | exact PhaseC.ok_treesC _ _ _ ‹_› _
   | exact ‹∀ m, (_ : Comp _).Ok› _
   | (refine Comp.ok_bind ?_ fun _ => ?_)
   | split))

/-! #### The trial, piece by piece -/

/-- `D_row = 3 + π(B) + |F₁(B)| + |F₂(B)| + 2L_ch` from the stored lists. -/
noncomputable def Drw (P : Params) (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) : ℕ :=
  3 + ps.length + fb₁.length + fb₂.length + 2 * Lch P

/-- After the descent trees: the split check, or the parity vector and the accepted record. -/
noncomputable def tTrees (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) (z w : ℕ)
    (fa fb : List (ℕ × ℕ)) (o : DOut (List (ℕ × TreeOut))) : Comp TrOut :=
  match o with
  | .fail => Comp.pure (.reject z)
  | .split d => prim.dvdC d P.N >>=ᶜ fun b =>
      if b = true ∧ 1 < d ∧ d < P.N then Comp.pure (.split d) else Comp.pure (.reject z)
  | .ok ts =>
    parityC prim σ ps fb₁ fb₂ (relOf (fa.map Prod.fst) (fb.map Prod.fst) ts) >>=ᶜ fun pv =>
      Comp.pure (.accept z (w, ((fa.map Prod.fst, fb.map Prod.fst), ts), pv))

/-- From the verification on. -/
noncomputable def tRel [StatedStepCosts prim.C] (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) (z w : ℕ)
    (v : ℤ × ℤ)
    (fa fb : List (ℕ × ℕ)) : Comp TrOut :=
  relCheckC prim σ v fa fb >>=ᶜ fun ok => if ok = false then Comp.pure (.reject z) else
    treesC prim σ fac (fa.map Prod.fst ++ fb.map Prod.fst) >>=ᶜ fun o =>
      tTrees prim σ ps fb₁ fb₂ z w fa fb o

/-- From the two calls `Factor(x₁)`, `Factor(y₁)` on. -/
noncomputable def tFac [StatedStepCosts prim.C] (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) (z w : ℕ)
    (v : ℤ × ℤ) :
    Comp TrOut :=
  fac v.1.toNat >>=ᶜ fun fa => fac v.2.toNat >>=ᶜ fun fb => tRel prim σ fac ps fb₁ fb₂ z w v fa fb

/-- From `gcd(x₁, N)`, `gcd(y₁, N)` on. -/
noncomputable def tV [StatedStepCosts prim.C] (s : ℤ) (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ))
    (z w : ℕ) (v : ℤ × ℤ) :
    Comp TrOut :=
  prim.gcdC v.1 P.N >>=ᶜ fun g₁ => prim.gcdC v.2 P.N >>=ᶜ fun g₂ =>
    if 1 < g₁ ∧ g₁ < P.N then Comp.pure (.split g₁) else
    if 1 < g₂ ∧ g₂ < P.N then Comp.pure (.split g₂) else
    if ¬ (2 ≤ v.1 ∧ v.1 ≤ s ∧ 2 ≤ v.2 ∧ v.2 ≤ s ∧ g₁ = 1 ∧ g₂ = 1) then
      Comp.pure (.reject z) else
    tFac prim σ fac ps fb₁ fb₂ z w v

/-- From `gcd(z_m, N)` on. -/
noncomputable def tZ [StatedStepCosts prim.C] (s : ℤ) (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ))
    (z : ℕ) : Comp TrOut :=
  prim.gcdC z P.N >>=ᶜ fun g =>
    if 1 < g ∧ g < P.N then Comp.pure (.split g) else if 1 < g then Comp.pure .restart else
    sqModC prim (P := P) z >>=ᶜ fun w => prim.lgOutC P.N w >>=ᶜ fun v =>
      tV prim σ fac s ps fb₁ fb₂ z w v

theorem trialC_eq [StatedStepCosts prim.C] (s : ℤ) (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) :
    trialC prim σ fac s ps fb₁ fb₂ = (drawZC prim (P := P) >>=ᶜ fun oz => match oz with
      | none => Comp.pure .restart
      | some z => tZ prim σ fac s ps fb₁ fb₂ z) := rfl

theorem ok_tTrees (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) (z w : ℕ) (fa fb : List (ℕ × ℕ))
    (o : DOut (List (ℕ × TreeOut))) : (tTrees prim σ ps fb₁ fb₂ z w fa fb o).Ok := by
  unfold tTrees; ok_rep

theorem ok_tRel [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) (ps : List ℕ)
    (fb₁ fb₂ : List (ℕ × ℕ)) (z w : ℕ)
    (v : ℤ × ℤ) (fa fb : List (ℕ × ℕ)) : (tRel prim σ fac ps fb₁ fb₂ z w v fa fb).Ok :=
  Comp.ok_bind (ok_relCheckC prim σ _ _ _) fun ok => by
    split
    · exact Comp.ok_pure _
    · exact Comp.ok_bind (ok_treesC prim σ fac hfac _) fun o => ok_tTrees prim σ _ _ _ _ _ _ _ _

theorem ok_tFac [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) (ps : List ℕ)
    (fb₁ fb₂ : List (ℕ × ℕ)) (z w : ℕ)
    (v : ℤ × ℤ) : (tFac prim σ fac ps fb₁ fb₂ z w v).Ok :=
  Comp.ok_bind (hfac _) fun _ => Comp.ok_bind (hfac _) fun _ =>
    ok_tRel prim σ fac hfac _ _ _ _ _ _ _ _

theorem ok_tV [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) (s : ℤ) (ps : List ℕ)
    (fb₁ fb₂ : List (ℕ × ℕ))
    (z w : ℕ) (v : ℤ × ℤ) : (tV prim σ fac s ps fb₁ fb₂ z w v).Ok := by
  unfold tV
  refine Comp.ok_bind (prim.ok_gcdC _ _) fun _ => Comp.ok_bind (prim.ok_gcdC _ _) fun _ => ?_
  split
  · exact Comp.ok_pure _
  split
  · exact Comp.ok_pure _
  split
  · exact Comp.ok_pure _
  · exact ok_tFac prim σ fac hfac _ _ _ _ _ _

theorem ok_tZ [StatedStepCosts prim.C] (hfac : ∀ m, (fac m).Ok) (s : ℤ) (ps : List ℕ)
    (fb₁ fb₂ : List (ℕ × ℕ))
    (z : ℕ) : (tZ prim σ fac s ps fb₁ fb₂ z).Ok := by
  unfold tZ
  refine Comp.ok_bind (prim.ok_gcdC _ _) fun _ => ?_
  split
  · exact Comp.ok_pure _
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (ok_sqModC prim _) fun _ =>
      Comp.ok_bind ⟨prim.meas_lgOutC _ _, prim.returns_lgOutC _ _⟩ fun _ =>
        ok_tV prim σ fac hfac _ _ _ _ _ _ _

/-- The hypotheses of the trial's bounds: `Factor` (`FacB`), `N < 2^L`, `s = ⌊½√N⌋`, the
descent trees' bounds (`e_d`, `S_d + T`), and the bit sizes of the stored data. -/
structure TrialHyp [StatedStepCosts prim.C] (S₁ S₂ : ℝ≥0∞) (T : ℕ∞) (L Kc Sd : ℕ) (e_d : ℝ≥0∞)
    (s : ℤ)
    (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) : Prop where
  facB : FacB fac P.N S₁ S₂ T
  N2 : 2 ≤ P.N
  NL : P.N < 2 ^ L
  lgL : lg P.N ≤ L
  s : s = (P.sqrtHalf : ℤ)
  d : ∀ q, q.Prime → P.Q0 / 2 < q → q ≤ P.Q0 →
    (σ.X.descentTreeC prim fac q).TSP σ.X.DescHyp e_d ((Sd : ℕ∞) + T)
      (fun o => ∀ t, o = .ok t → σ.X.TreeOK t)
      (fun o => (∀ t, o = .ok t → σ.X.TreeOKAll t) ∧ DSplitP P.N o)
  cf : ∀ ι i, (σ.X.cf ι i).natAbs < 2 ^ L
  cd : ∀ ι, (cdS σ ι).natAbs < 2 ^ L
  g₀ : σ.C.g₀ < 2 ^ L
  g₁ : σ.C.g₁ < 2 ^ L
  ps : ∀ p ∈ ps, p < 2 ^ L
  fb₁ : ∀ e ∈ fb₁, e.1 < 2 ^ L
  fb₂ : ∀ e ∈ fb₂, e.1 < 2 ^ L
  ch : ∀ ι j, (chars σ ι j).1 < 2 ^ Kc ∧ (chars σ ι j).2 < 2 ^ Kc

/-- The numeric facts the trial's bounds use. -/
theorem trial_nums (C L Kc Sd : ℕ) (P : Params) (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ))
    (hL1 : 1 ≤ L) :
    1 ≤ ET C L ∧ L + 1 ≤ ET C L ∧ 2 * (C * L + 1) ≤ ET C L ∧ L * L + 3 * L + 3 ≤ ET C L ∧
    W C (ET C L) ≤ Htr C P L (Drw P ps fb₁ fb₂) ∧
    Drw P ps fb₁ fb₂ + 1 ≤ Htr C P L (Drw P ps fb₁ fb₂) ∧
    L * (2 * L + 2) + 1 ≤ Htr C P L (Drw P ps fb₁ fb₂) ∧
    2 * P.r0 * (L + 1 + Kt P) + 2 ≤ Htr C P L (Drw P ps fb₁ fb₂) ∧
    C * L + C * (C * L + 1) ≤ Smx C P L Kc (Drw P ps fb₁ fb₂) Sd ∧
    12 * W C (ET C L) ≤ Smx C P L Kc (Drw P ps fb₁ fb₂) Sd ∧
    2 * (4 * C + 50) * L ≤ Smx C P L Kc (Drw P ps fb₁ fb₂) Sd ∧
    Sd + (2 * P.r0 + 3) * (Kt P + L + 4) ≤ Smx C P L Kc (Drw P ps fb₁ fb₂) Sd ∧
    sPar C P L Kc (Drw P ps fb₁ fb₂) ≤ Smx C P L Kc (Drw P ps fb₁ fb₂) Sd ∧
    C * ET C L ≤ W C (ET C L) ∧ 2 * ET C L + 2 ≤ W C (ET C L) := by
  have hLL : L ≤ L * L := Nat.le_mul_self L
  refine ⟨by unfold ET; omega, by unfold ET; omega, by unfold ET; omega, by unfold ET; omega,
    by unfold Htr; omega, by unfold Htr; omega, by unfold Htr; omega, by unfold Htr; omega,
    by unfold Smx; omega, by unfold Smx; omega, by unfold Smx; omega, by unfold Smx; omega,
    by unfold Smx; omega, C_mul_le_W _ _, by unfold W; omega⟩

/-- **Stage 11**: the split check, or the parity vector (PDF p. 46) and the accepted record. -/
theorem tsp_tTrees [StatedStepCosts prim.C] {S₁ S₂ : ℝ≥0∞} {T : ℕ∞} {L Kc Sd : ℕ}
    {e_d : ℝ≥0∞} {s : ℤ} {ps : List ℕ}
    {fb₁ fb₂ : List (ℕ × ℕ)} (h : TrialHyp prim σ fac S₁ S₂ T L Kc Sd e_d s ps fb₁ fb₂)
    {z w m₁ m₂ : ℕ} (hz : z < P.N) (hw : w < P.N)
    (hshape : RelShape P (facList m₁) (facList m₂)) {o : DOut (List (ℕ × TreeOut))}
    (ho : TreesI σ ((facList m₁).map Prod.fst ++ (facList m₂).map Prod.fst).length o)
    {p : Prop} (hp : p → TreesA σ o) :
    (tTrees prim σ ps fb₁ fb₂ z w (facList m₁) (facList m₂) o).TSP p
      ((uT prim.C L : ℕ) + (tPar prim.C P L Kc (Drw P ps fb₁ fb₂) : ℕ))
      (((1 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd : ℕ) :
        ℕ∞) + T)
      (TrA σ) (TrI σ (Drw P ps fb₁ fb₂)) := by
  obtain ⟨hE1, hLE, hCLE, hEr, hWH, hDH, hFH, hTH, hAd, hAW, hAlg, hAt, hAp, hCW, hW2⟩ :=
    trial_nums prim.C L Kc Sd P ps fb₁ fb₂ (le_trans (le_max_left _ _) h.lgL)
  have hNE : P.N < 2 ^ ET prim.C L := lt_pow_mono h.NL (by omega)
  have hN' : ((P.N : ℕ) : ℤ).natAbs < 2 ^ ET prim.C L := by simpa using hNE
  have hqlen : ((facList m₁).map Prod.fst ++ (facList m₂).map Prod.fst).length = 2 * P.r0 := by
    simp only [List.length_append, List.length_map, hshape.2.1, hshape.2.2.1]; ring
  rw [hqlen] at ho
  unfold tTrees
  rcases o with _ | d | ts
  · exact tsp_pure_any (trI_reject σ hz) fun _ => trA_ne σ fun _ _ h => by cases h
  · have hd' := ho.2 d rfl
    have hdE : ((d : ℕ) : ℤ).natAbs < 2 ^ ET prim.C L := by simpa using lt_trans hd'.2.1 hNE
    refine TSP.bind_le (b := 1) (e₂ := 0) (s₂ := 0)
      (tsp_of_bnd (prim.bnd_dvdC hE1 hdE hN') (prim.ok_dvdC _ _).1 _) (fun b => ?_)
      (fun b _ => le_rfl) (fun b _ => ?_) ?_ (sT_le (by omega))
      (le_trans (by simp) (sT_le (show 1 ≤ 1 * _ + _ by omega)))
    · refine (show Comp.Ok _ from ?_).1; ok_rep
    · exact TSP.ite (fun _ => tsp_pure (trI_split σ hd') fun _ => trA_ne σ
        fun _ _ h => by cases h) fun _ => tsp_pure (trI_reject σ hz) fun _ => trA_ne σ
        fun _ _ h => by cases h
    · rw [add_zero]; exact le_self_add
  · obtain ⟨hl, hy⟩ := ho.1 ts rfl
    have hts : ∀ x ∈ ts, Sized.bits x.2 ≤ Kt P := fun x hx => bits_tree_le σ (hy x hx).2
    have hEh : L + (P.d + 1) * (Kt P + 2) ≤ Eh P L := le_rfl
    have hd1 : σ.C.d = P.d := by show σ.C.P.d = P.d; rw [σ.hP]
    have hE₁ : (prim.C + 1) * Eh P L ≤ E1 prim.C P L := by
      unfold E1; nlinarith
    have hn : ts.length * (Kt P + 1) * 2 ^ (Kt P + Eh P L) < 2 ^ E1 prim.C P L := by
      rw [hl]
      have h1 : 2 * P.r0 * (Kt P + 1) = nT P := rfl
      rw [h1]
      calc nT P * 2 ^ (Kt P + Eh P L) < 2 ^ nT P * 2 ^ (Kt P + Eh P L) :=
            Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
        _ = 2 ^ (nT P + (Kt P + Eh P L)) := by rw [← pow_add]
        _ ≤ 2 ^ E1 prim.C P L := Nat.pow_le_pow_right (by norm_num) (by unfold E1; nlinarith)
    have hpar := bnd_parityC prim σ ps fb₁ fb₂ ((facList m₁).map Prod.fst)
      ((facList m₂).map Prod.fst) ts h.cf h.cd h.ps h.fb₁ h.fb₂ h.ch hts
      (by rw [hd1]; exact le_rfl) hE₁ hn (show L + Kt P + Kc + 1 ≤ Ec P L Kc by unfold Ec; omega)
      (show 2 ≤ Ec P L Kc by unfold Ec; omega)
    rw [hl, hd1] at hpar
    set n := 2 * P.r0 * (Kt P + 1) with hn_def
    set U₁ := prim.C * E1 prim.C P L ^ 2
    set X := n * ((4 * P.d + Eh P L + 6) * U₁)
    set Y := n * (7 * (prim.C * Ec P L Kc ^ 3))
    have hX1 : n * U₁ ≤ X := Nat.mul_le_mul_left n (Nat.le_mul_of_pos_left U₁ (by omega))
    have hX2 : n * ((Eh P L + 1) * U₁) ≤ X :=
      Nat.mul_le_mul_left n (Nat.mul_le_mul_right U₁ (by omega))
    have hps : ps.length * (n * ((Eh P L + 1) * U₁)) ≤ ps.length * X :=
      Nat.mul_le_mul_left _ hX2
    have htP : tPar prim.C P L Kc (Drw P ps fb₁ fb₂) = (Drw P ps fb₁ fb₂) * X +
        2 * Lch P * Y := rfl
    have e1 : (Drw P ps fb₁ fb₂) * X = 3 * X + ps.length * X + fb₁.length * X +
        fb₂.length * X + Lch P * X + Lch P * X := by unfold Drw; ring
    have e2 : 2 * Lch P * Y = Lch P * Y + Lch P * Y := by ring
    have htime : 3 * (n * U₁) + ps.length * (n * ((Eh P L + 1) * U₁)) + fb₁.length * X +
        fb₂.length * X + Lch P * Y + Lch P * Y ≤ tPar prim.C P L Kc (Drw P ps fb₁ fb₂) := by
      rw [htP]; omega
    have hspace : 3 + ps.length + fb₁.length + fb₂.length + 2 * Lch P + 5 +
        (n + 10) * W prim.C (E1 prim.C P L + Ec P L Kc) = sPar prim.C P L Kc (Drw P ps fb₁ fb₂) :=
      rfl
    refine TSP.bind_le (b := Htr prim.C P L (Drw P ps fb₁ fb₂)) (e₂ := 0) (s₂ := 0)
      (tsp_of_bnd (hpar.mono htime le_rfl fun _ h => h) (ok_parityC prim σ _ _ _ _).1 _)
      (fun pv => meas_pure _) (fun pv hpv => ?_) (fun pv hpv => ?_) ?_
      (sT_le (by rw [hspace]; omega)) (by rw [add_zero]; exact sT_le (by omega))
    · rw [bits_zmod2_list, hpv]; unfold Drw at hDH ⊢; omega
    · refine tsp_pure ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun z' a ha => ?_⟩
        fun hp' z' a ha y hy => ?_
      · cases ha
        refine ⟨hz, hw, by simp [hshape.2.1], by simp [hshape.2.2.1], fun q hq =>
          (hshape.2.2.2.2 q hq).2, hl, hy, hpv⟩
      · cases ha
        exact (hp hp'.1) ts rfl y hy
    · rw [add_zero]; exact le_trans (Nat.cast_le.2 le_rfl) le_add_self

/-- **Stages 9–10**: the verification (PDF p. 45) and the `2r₀` descent trees. -/
theorem tsp_tRel [StatedStepCosts prim.C] {S₁ S₂ : ℝ≥0∞} {T : ℕ∞} {L Kc Sd : ℕ} {e_d : ℝ≥0∞}
    {s : ℤ} {ps : List ℕ}
    {fb₁ fb₂ : List (ℕ × ℕ)} (h : TrialHyp prim σ fac S₁ S₂ T L Kc Sd e_d s ps fb₁ fb₂)
    {z w m₁ m₂ : ℕ} (hz : z < P.N) (hw : w < P.N) (hm₁ : m₁ < 2 ^ L)
    (hm₂ : m₂ < 2 ^ L) (v : ℤ × ℤ) (p : Prop) (hpd : p → σ.X.DescHyp) :
    (tRel prim σ fac ps fb₁ fb₂ z w v (facList m₁) (facList m₂)).TSP p
      ((((6 * L + 4) * uT prim.C L : ℕ) : ℝ≥0∞) + (((2 * P.r0 : ℕ) : ℝ≥0∞) * e_d +
        ((uT prim.C L : ℕ) + (tPar prim.C P L Kc (Drw P ps fb₁ fb₂) : ℕ))))
      (((3 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd : ℕ) :
        ℕ∞) + T)
      (TrA σ) (TrI σ (Drw P ps fb₁ fb₂)) := by
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) h.lgL
  obtain ⟨hE1, hLE, hCLE, hEr, hWH, hDH, hFH, hTH, hAd, hAW, hAlg, hAt, hAp, hCW, hW2⟩ :=
    trial_nums prim.C L Kc Sd P ps fb₁ fb₂ hL1
  have hfa := facList_bits hm₁ hL1
  have hfb := facList_bits hm₂ hL1
  have hrel := (bnd_and_out (bnd_relCheckC prim σ (v := v) hfa.2.1 hfb.2.1 hfa.1 hfb.1
    h.NL h.g₀ h.g₁ h.cd) (out_relCheckC prim σ v _ _)).mono
    (Nat.mul_le_mul_left _ (U_mono prim.C hEr)) (Nat.mul_le_mul_left _ (W_mono prim.C hEr))
    fun _ h => h
  unfold tRel
  refine TSP.bind_le (b := Htr prim.C P L (Drw P ps fb₁ fb₂))
    (s₂ := (((2 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd :
      ℕ) : ℕ∞) + T))
    (tsp_of_bnd hrel (ok_relCheckC prim σ _ _ _).1 _) (fun ok => ?_) (fun ok _ => ?_)
    (fun ok hok => ?_) le_rfl (sT_le (by omega)) sT_step
  · refine (show Comp.Ok _ from ?_).1
    split
    · exact Comp.ok_pure _
    · exact Comp.ok_bind (ok_treesC prim σ fac h.facB.ok _) fun o =>
        ok_tTrees prim σ _ _ _ _ _ _ _ _
  · show 1 ≤ _; omega
  refine TSP.ite (fun _ => tsp_pure_any (trI_reject σ hz)
    fun _ => trA_ne σ fun _ _ h => by cases h) fun hok' => ?_
  have hcheck : RelCheckV σ v (facList m₁) (facList m₂) := by
    have : ok = true := by simpa using hok'
    rw [hok.1] at this
    exact @of_decide_eq_true _ (Classical.propDecidable _) this
  have hshape := hcheck.2.2.2.2
  have hqlen : ((facList m₁).map Prod.fst ++ (facList m₂).map Prod.fst).length = 2 * P.r0 := by
    simp only [List.length_append, List.length_map, hshape.2.1, hshape.2.2.1]; ring
  have hqs : ∀ q ∈ (facList m₁).map Prod.fst ++ (facList m₂).map Prod.fst,
      q.Prime ∧ P.Q0 / 2 < q ∧ q ≤ P.Q0 := by
    intro q hq
    refine ⟨?_, hshape.2.2.2.2 q hq⟩
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      exact (Nat.mem_primeFactors.1 (mem_facList.1 he).1).1
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      exact (Nat.mem_primeFactors.1 (mem_facList.1 he).1).1
  have htr := (tsp_treesC prim σ fac h.facB.ok h.NL h.d _ hqs).mono (p' := p ∧ True)
    (fun hh => hpd hh.1) (le_of_eq (by rw [hqlen])) le_rfl (fun _ _ h => h) fun _ h => h
  refine TSP.bind_le (b := Htr prim.C P L (Drw P ps fb₁ fb₂))
    (s₂ := (((1 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd :
      ℕ) : ℕ∞) + T)) htr (fun o => (ok_tTrees prim σ _ _ _ _ _ _ _ o).1)
    (fun o ho => ?_) (fun o ho => ?_) le_rfl (sT_add_add_le_add (by rw [hqlen]; omega)) sT_step
  · rcases o with _ | d | ts
    · show 1 ≤ _; omega
    · have := LapCost.bits_nat_le (lt_trans (ho.2 d rfl).2.1 h.NL)
      show 1 + Sized.bits d ≤ _; omega
    · obtain ⟨hl, hy⟩ := ho.1 ts rfl
      have := LapCost.bits_list_le (l := ts) (b := L + 1 + Kt P) fun y h' => by
        have h1 := LapCost.bits_nat_le (lt_of_le_of_lt (hy y h').1 (lt_of_le_of_lt
            (Params.Q0_le_N (P := P)) h.NL))
        have h2 := bits_tree_le σ (hy y h').2
        show Sized.bits y.1 + Sized.bits y.2 ≤ _; omega
      rw [hl, hqlen] at this
      show 1 + Sized.bits ts ≤ _; omega
  · exact tsp_tTrees prim σ fac h hz hw hshape ho fun hp' => hp'.2

/-- **Stages 7–8**: `Factor(x₁)`, `Factor(y₁)`, `2 ≤ x₁, y₁ ≤ ⌊½√N⌋` (PDF p. 49). -/
theorem tsp_tFac [StatedStepCosts prim.C] {S₁ S₂ : ℝ≥0∞} {T : ℕ∞} {L Kc Sd : ℕ} {e_d : ℝ≥0∞}
    {s : ℤ} {ps : List ℕ}
    {fb₁ fb₂ : List (ℕ × ℕ)} (h : TrialHyp prim σ fac S₁ S₂ T L Kc Sd e_d s ps fb₁ fb₂)
    {z w : ℕ} (hz : z < P.N) (hw : w < P.N) {v : ℤ × ℤ}
    (hv : 2 ≤ v.1 ∧ v.1 ≤ s ∧ 2 ≤ v.2 ∧ v.2 ≤ s) (p : Prop) (hpd : p → σ.X.DescHyp) :
    (tFac prim σ fac ps fb₁ fb₂ z w v).TSP p
      (S₁ + (S₁ + ((((6 * L + 4) * uT prim.C L : ℕ) : ℝ≥0∞) + (((2 * P.r0 : ℕ) : ℝ≥0∞) * e_d +
        ((uT prim.C L : ℕ) + (tPar prim.C P L Kc (Drw P ps fb₁ fb₂) : ℕ))))))
      (((5 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd : ℕ) :
        ℕ∞) + T)
      (TrA σ) (TrI σ (Drw P ps fb₁ fb₂)) := by
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) h.lgL
  obtain ⟨hE1, hLE, hCLE, hEr, hWH, hDH, hFH, hTH, hAd, hAW, hAlg, hAt, hAp, hCW, hW2⟩ :=
    trial_nums prim.C L Kc Sd P ps fb₁ fb₂ hL1
  obtain ⟨hx2, hxs, hy2, hys⟩ := hv
  have hs := h.s
  have hsN : P.sqrtHalf ≤ P.N := le_trans (Nat.div_le_self _ _) (Nat.sqrt_le_self _)
  have hm₁ : v.1.toNat ≤ P.sqrtHalf := by rw [hs] at hxs; omega
  have hm₂ : v.2.toNat ≤ P.sqrtHalf := by rw [hs] at hys; omega
  have hm₁r : (v.1.toNat : ℝ) ≤ √(P.N : ℝ) / 2 :=
    le_trans (by exact_mod_cast hm₁) (sqrtHalf_le P)
  have hm₂r : (v.2.toNat : ℝ) ≤ √(P.N : ℝ) / 2 :=
    le_trans (by exact_mod_cast hm₂) (sqrtHalf_le P)
  have hm₁L : v.1.toNat < 2 ^ L := lt_of_le_of_lt (hm₁.trans hsN) h.NL
  have hm₂L : v.2.toNat < 2 ^ L := lt_of_le_of_lt (hm₂.trans hsN) h.NL
  unfold tFac
  refine TSP.bind_le (b := Htr prim.C P L (Drw P ps fb₁ fb₂))
    (s₂ := (((4 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd :
      ℕ) : ℕ∞) + T))
    (tsp_fac fac h.facB (by omega) hm₁r _)
    (fun fa => (Comp.ok_bind (h.facB.ok _) fun _ =>
      ok_tRel prim σ fac h.facB.ok _ _ _ _ _ _ _ _).1)
    (fun fa hfa => by rw [hfa]; have := (facList_bits hm₁L hL1).2.2; omega)
    (fun fa hfa => ?_) le_rfl sT_le_T sT_step
  subst hfa
  refine TSP.bind_le (b := Htr prim.C P L (Drw P ps fb₁ fb₂))
    (s₂ := (((3 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd :
      ℕ) : ℕ∞) + T))
    (tsp_fac fac h.facB (by omega) hm₂r _)
    (fun fb => (ok_tRel prim σ fac h.facB.ok _ _ _ _ _ _ _ _).1)
    (fun fb hfb => by rw [hfb]; have := (facList_bits hm₂L hL1).2.2; omega)
    (fun fb hfb => ?_) le_rfl sT_le_T sT_step
  subst hfb
  exact tsp_tRel prim σ fac h hz hw hm₁L hm₂L v _ fun hh => hpd hh.1.1

/-- **Stages 5–6**: `gcd(x₁, N)`, `gcd(y₁, N)` and the checks of Step 3(b) (PDF p. 45). -/
theorem tsp_tV [StatedStepCosts prim.C] {S₁ S₂ : ℝ≥0∞} {T : ℕ∞} {L Kc Sd : ℕ} {e_d : ℝ≥0∞} {s : ℤ}
    {ps : List ℕ}
    {fb₁ fb₂ : List (ℕ × ℕ)} (h : TrialHyp prim σ fac S₁ S₂ T L Kc Sd e_d s ps fb₁ fb₂)
    {z w : ℕ} (hz : z < P.N) (hw : w < P.N) {v : ℤ × ℤ}
    (hv : v.1.natAbs ≤ P.N + 1 ∧ v.2.natAbs ≤ P.N + 1) (p : Prop) (hpd : p → σ.X.DescHyp) :
    (tV prim σ fac s ps fb₁ fb₂ z w v).TSP p
      ((uT prim.C L : ℕ) + ((uT prim.C L : ℕ) +
        (S₁ + (S₁ + ((((6 * L + 4) * uT prim.C L : ℕ) : ℝ≥0∞) + (((2 * P.r0 : ℕ) : ℝ≥0∞) * e_d +
        ((uT prim.C L : ℕ) + (tPar prim.C P L Kc (Drw P ps fb₁ fb₂) : ℕ))))))))
      (((7 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd : ℕ) :
        ℕ∞) + T)
      (TrA σ) (TrI σ (Drw P ps fb₁ fb₂)) := by
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) h.lgL
  obtain ⟨hE1, hLE, hCLE, hEr, hWH, hDH, hFH, hTH, hAd, hAW, hAlg, hAt, hAp, hCW, hW2⟩ :=
    trial_nums prim.C L Kc Sd P ps fb₁ fb₂ hL1
  have hNE : P.N < 2 ^ ET prim.C L := lt_pow_mono h.NL (by omega)
  have hN' : ((P.N : ℕ) : ℤ).natAbs < 2 ^ ET prim.C L := by simpa using hNE
  have hN1 : P.N + 1 < 2 ^ (L + 1) := by have := h.NL; rw [pow_succ]; omega
  have hv1 : v.1.natAbs < 2 ^ ET prim.C L := lt_pow_mono (lt_of_le_of_lt hv.1 hN1) hLE
  have hv2 : v.2.natAbs < 2 ^ ET prim.C L := lt_pow_mono (lt_of_le_of_lt hv.2 hN1) hLE
  unfold tV
  refine TSP.bind_le (b := Htr prim.C P L (Drw P ps fb₁ fb₂))
    (s₂ := (((6 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd :
      ℕ) : ℕ∞) + T))
    (tsp_of_bnd (bnd_and_allOut (prim.bnd_gcdC hE1 hv1 hN') (allOut_gcdC prim v.1 P.N))
      (prim.ok_gcdC _ _).1 _) (fun g₁ => ?_) (fun g₁ hg₁ => ?_)
    (fun g₁ hg₁ => ?_) le_rfl (sT_le (by omega)) sT_step
  · refine (show Comp.Ok _ from ?_).1
    refine Comp.ok_bind (prim.ok_gcdC _ _) fun _ => ?_
    split
    · exact Comp.ok_pure _
    split
    · exact Comp.ok_pure _
    split
    · exact Comp.ok_pure _
    · exact ok_tFac prim σ fac h.facB.ok _ _ _ _ _ _
  · have := LapCost.bits_nat_le (lt_of_le_of_lt (Nat.le_of_dvd (by have := h.N2; omega) hg₁.2) hNE)
    omega
  refine TSP.bind_le (b := Htr prim.C P L (Drw P ps fb₁ fb₂))
    (s₂ := (((5 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd :
      ℕ) : ℕ∞) + T))
    (tsp_of_bnd (bnd_and_allOut (prim.bnd_gcdC hE1 hv2 hN') (allOut_gcdC prim v.2 P.N))
      (prim.ok_gcdC _ _).1 _) (fun g₂ => ?_) (fun g₂ hg₂ => ?_)
    (fun g₂ hg₂ => ?_) le_rfl (sT_le (by omega)) sT_step
  · refine (show Comp.Ok _ from ?_).1
    split
    · exact Comp.ok_pure _
    split
    · exact Comp.ok_pure _
    split
    · exact Comp.ok_pure _
    · exact ok_tFac prim σ fac h.facB.ok _ _ _ _ _ _
  · have := LapCost.bits_nat_le (lt_of_le_of_lt (Nat.le_of_dvd (by have := h.N2; omega) hg₂.2) hNE)
    omega
  refine TSP.ite (fun hh => tsp_pure_any (trI_split σ (proper_of_gcd hh hg₁.2))
    fun _ => trA_ne σ fun _ _ h => by cases h) fun _ => ?_
  refine TSP.ite (fun hh => tsp_pure_any (trI_split σ (proper_of_gcd hh hg₂.2))
    fun _ => trA_ne σ fun _ _ h => by cases h) fun _ => ?_
  refine TSP.ite (fun _ => tsp_pure_any (trI_reject σ hz)
    fun _ => trA_ne σ fun _ _ h => by cases h) fun hchk => ?_
  push_neg at hchk
  exact tsp_tFac prim σ fac h hz hw ⟨hchk.1, hchk.2.1, hchk.2.2.1, hchk.2.2.2.1⟩ _
    fun hh => hpd hh.1.1

/-- **Stages 2–4**: `gcd(z_m, N)`, `w_m = z_m² mod N`, Lagrange–Gauss (PDF p. 45). -/
theorem tsp_tZ [StatedStepCosts prim.C] {S₁ S₂ : ℝ≥0∞} {T : ℕ∞} {L Kc Sd : ℕ} {e_d : ℝ≥0∞} {s : ℤ}
    {ps : List ℕ}
    {fb₁ fb₂ : List (ℕ × ℕ)} (h : TrialHyp prim σ fac S₁ S₂ T L Kc Sd e_d s ps fb₁ fb₂)
    {z : ℕ} (hz : z < P.N) (p : Prop) (hpd : p → σ.X.DescHyp) :
    (tZ prim σ fac s ps fb₁ fb₂ z).TSP p
      ((uT prim.C L : ℕ) + ((2 * uT prim.C L : ℕ) + ((2600 * prim.C * L ^ 3 : ℕ) +
        ((uT prim.C L : ℕ) + ((uT prim.C L : ℕ) +
        (S₁ + (S₁ + ((((6 * L + 4) * uT prim.C L : ℕ) : ℝ≥0∞) + (((2 * P.r0 : ℕ) : ℝ≥0∞) * e_d +
        ((uT prim.C L : ℕ) + (tPar prim.C P L Kc (Drw P ps fb₁ fb₂) : ℕ)))))))))))
      (((10 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd : ℕ) :
        ℕ∞) + T)
      (TrA σ) (TrI σ (Drw P ps fb₁ fb₂)) := by
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) h.lgL
  obtain ⟨hE1, hLE, hCLE, hEr, hWH, hDH, hFH, hTH, hAd, hAW, hAlg, hAt, hAp, hCW, hW2⟩ :=
    trial_nums prim.C L Kc Sd P ps fb₁ fb₂ hL1
  have hNE : P.N < 2 ^ ET prim.C L := lt_pow_mono h.NL (by omega)
  have hN' : ((P.N : ℕ) : ℤ).natAbs < 2 ^ ET prim.C L := by simpa using hNE
  have hzE : z < 2 ^ (prim.C * L + 1) :=
    lt_pow_mono (hz.trans h.NL) (Nat.le_succ_of_le (Nat.le_mul_of_pos_left L prim.one_le_C))
  have hz' : ((z : ℕ) : ℤ).natAbs < 2 ^ ET prim.C L := by simpa using lt_pow_mono hzE (by omega)
  have hN2 := h.N2
  unfold tZ
  refine TSP.bind_le (b := Htr prim.C P L (Drw P ps fb₁ fb₂))
    (s₂ := (((9 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd :
      ℕ) : ℕ∞) + T))
    (tsp_of_bnd (bnd_and_allOut (prim.bnd_gcdC hE1 hz' hN') (allOut_gcdC prim z P.N))
      (prim.ok_gcdC _ _).1 _) (fun g => ?_) (fun g hg => ?_)
    (fun g hg => ?_) le_rfl (sT_le (by omega)) sT_step
  · refine (show Comp.Ok _ from ?_).1
    split
    · exact Comp.ok_pure _
    split
    · exact Comp.ok_pure _
    · exact Comp.ok_bind (ok_sqModC prim _) fun _ =>
        Comp.ok_bind ⟨prim.meas_lgOutC _ _, prim.returns_lgOutC _ _⟩ fun _ =>
          ok_tV prim σ fac h.facB.ok _ _ _ _ _ _ _
  · have := LapCost.bits_nat_le (lt_of_le_of_lt (Nat.le_of_dvd (by omega) hg.2) hNE); omega
  refine TSP.ite (fun hh => tsp_pure_any (trI_split σ (proper_of_gcd hh hg.2))
    fun _ => trA_ne σ fun _ _ h => by cases h) fun _ => ?_
  refine TSP.ite (fun _ => tsp_pure_any (trI_restart σ _)
    fun _ => trA_ne σ fun _ _ h => by cases h) fun _ => ?_
  have hzz : z * z < 2 ^ ET prim.C L := by
    have := Nat.mul_lt_mul'' hzE hzE
    rw [← pow_add] at this
    exact lt_pow_mono this (by omega)
  refine TSP.bind_le (b := Htr prim.C P L (Drw P ps fb₁ fb₂))
    (s₂ := (((8 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd :
      ℕ) : ℕ∞) + T))
    (tsp_of_bnd (bnd_sqModC prim hE1 (lt_pow_mono hzE (by omega)) hzz hNE (by omega))
      (ok_sqModC prim z).1 _)
    (fun w => (Comp.ok_bind ⟨prim.meas_lgOutC _ _, prim.returns_lgOutC _ _⟩ fun _ =>
          ok_tV prim σ fac h.facB.ok _ _ _ _ _ _ _).1) (fun w hw => ?_)
    (fun w hw => ?_) le_rfl (sT_le (by omega)) sT_step
  · have := LapCost.bits_nat_le (lt_trans hw hNE); omega
  refine TSP.bind_le (b := Htr prim.C P L (Drw P ps fb₁ fb₂))
    (s₂ := (((7 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd :
      ℕ) : ℕ∞) + T))
    (tsp_of_bnd (prim.bnd_lgOutC hw hN2 h.NL) (prim.meas_lgOutC _ _) _)
    (fun v => (ok_tV prim σ fac h.facB.ok _ _ _ _ _ _ _).1)
    (fun v hv => ?_) (fun v hv => ?_) le_rfl (sT_le (by omega)) sT_step
  · have hN1 : P.N + 1 < 2 ^ (L + 1) := by have := h.NL; rw [pow_succ]; omega
    exact le_trans (bits_pair_le_W (lt_pow_mono (lt_of_le_of_lt hv.1 hN1) hLE)
      (lt_pow_mono (lt_of_le_of_lt hv.2 hN1) hLE)) hWH
  · exact tsp_tV prim σ fac h hz hw hv _ fun hh => hpd hh.1.1.1

/-- **One trial of Step 3** (`trialC`, PDF pp. 45–46): expected time `eTr` (PDF p. 49), space
`11 H + S_max + T` (PDF p. 47): every value it holds is `≤ H` bits, every step's space is
`≤ S_max` besides the one recursive `Factor` tape `T`. -/
theorem tsp_trialC [StatedStepCosts prim.C] {S₁ S₂ : ℝ≥0∞} {T : ℕ∞} {L Kc Sd : ℕ} {e_d : ℝ≥0∞}
    {s : ℤ} {ps : List ℕ}
    {fb₁ fb₂ : List (ℕ × ℕ)} (h : TrialHyp prim σ fac S₁ S₂ T L Kc Sd e_d s ps fb₁ fb₂)
    (p : Prop) (hpd : p → σ.X.DescHyp) :
    (trialC prim σ fac s ps fb₁ fb₂).TSP p (eTr prim.C P L Kc (Drw P ps fb₁ fb₂) S₁ e_d)
      (((11 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd : ℕ) :
        ℕ∞) + T)
      (TrA σ) (TrI σ (Drw P ps fb₁ fb₂)) := by
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) h.lgL
  obtain ⟨hE1, hLE, hCLE, hEr, hWH, hDH, hFH, hTH, hAd, hAW, hAlg, hAt, hAp, hCW, hW2⟩ :=
    trial_nums prim.C L Kc Sd P ps fb₁ fb₂ hL1
  rw [trialC_eq]
  unfold eTr
  refine TSP.bind_le (b := Htr prim.C P L (Drw P ps fb₁ fb₂))
    (s₂ := (((10 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd :
      ℕ) : ℕ∞) + T))
    (tsp_of_ebnd (ebnd_drawZC prim h.lgL) p) (fun oz => ?_) (fun oz hoz => ?_)
    (fun oz hoz => ?_) le_rfl (sT_le (by omega)) sT_step
  · rcases oz with _ | z
    · exact meas_pure _
    · exact (ok_tZ prim σ fac h.facB.ok _ _ _ _ _).1
  · rcases oz with _ | z
    · show 1 + 0 ≤ _; omega
    · have := LapCost.bits_nat_le (lt_pow_mono ((hoz z rfl).trans h.NL)
        (show L ≤ ET prim.C L by omega))
      show 1 + Sized.bits z ≤ _; omega
  rcases oz with _ | z
  · exact tsp_pure_any (trI_restart σ _) fun _ => trA_ne σ fun _ _ h => by cases h
  · exact tsp_tZ prim σ fac h (hoz z rfl) _ fun hh => hpd hh.1

end PhaseC

/-! ### The collection loop and Step 3 -/

namespace CollectCost

/-- Bits of an accepted record `a` (`RecI`) and of a stored `(m, a)`, `m < M_cap`. -/
noncomputable def BrecA (P : Params) (L Dr : ℕ) : ℕ :=
  (L + 1) + 2 * (P.r0 * (L + 1) + 1) + (2 * P.r0 * (L + 1 + PhaseC.Kt P) + 1) + (Dr + 1)
noncomputable def Brec (P : Params) (L M Dr : ℕ) : ℕ := lg M + 1 + BrecA P L Dr

/-- Bits of the loop state `ok (zs, acc)`, `|zs| ≤ M_cap`, `|acc| ≤ R_tot`. -/
noncomputable def Bst (C : ℕ) (P : Params) (L M R Dr : ℕ) : ℕ :=
  3 + L + M * (C * L + 2) + R * Brec P L M Dr

/-- Bits of a trial's outcome. -/
noncomputable def Hto (C : ℕ) (P : Params) (L Dr : ℕ) : ℕ := 1 + (C * L + 2) + BrecA P L Dr

end CollectCost

namespace PhaseC

open _root_.IntegerFactorization.Comp Primitives Phase CollectCost LapCost

variable (prim : Primitives) {P : Params} (σ : Setup P) (fac : ℕ → Comp (List (ℕ × ℕ)))

theorem bits_rec_le {L Dr : ℕ} (hNL : P.N < 2 ^ L) {a : Acc} (h : RecI σ Dr a) :
    Sized.bits a ≤ BrecA P L Dr := by
  obtain ⟨hw, hA, hB, hq, hts, hy, hpv⟩ := h
  have hQ : P.Q0 < 2 ^ L := lt_of_le_of_lt (Params.Q0_le_N (P := P)) hNL
  have h1 := LapCost.bits_nat_le (lt_trans hw hNL)
  have hA' := LapCost.bits_list_le (l := a.2.1.1.1) (b := L + 1) fun q hq' =>
    LapCost.bits_nat_le (lt_of_le_of_lt (hq q (List.mem_append_left _ hq')) hQ)
  have hB' := LapCost.bits_list_le (l := a.2.1.1.2) (b := L + 1) fun q hq' =>
    LapCost.bits_nat_le (lt_of_le_of_lt (hq q (List.mem_append_right _ hq')) hQ)
  have ht' := LapCost.bits_list_le (l := a.2.1.2) (b := L + 1 + Kt P) fun y hy' => by
    have h1 := LapCost.bits_nat_le (lt_of_le_of_lt (hy y hy').1 hQ)
    have h2 := bits_tree_le σ (hy y hy').2
    show Sized.bits y.1 + Sized.bits y.2 ≤ _; omega
  have hp' := bits_zmod2_list a.2.2
  rw [hA] at hA'; rw [hB] at hB'; rw [hts] at ht'; rw [hpv] at hp'
  have : Sized.bits a = Sized.bits a.1 + ((Sized.bits a.2.1.1.1 + Sized.bits a.2.1.1.2) +
      Sized.bits a.2.1.2 + Sized.bits a.2.2) := rfl
  rw [this]; unfold BrecA; nlinarith

/-- The loop's invariant on every coin sequence after `n` passes. -/
def LoopI (M R Dr n : ℕ) (st : LSt) : Prop :=
  (∀ zs acc, st = .ok (zs, acc) → zs.length ≤ n ∧ acc.length ≤ R ∧ (∀ z ∈ zs, z < P.N) ∧
    ∀ x ∈ acc, x.1 < M ∧ RecI σ Dr x.2) ∧ SplitOK P.N st

/-- The loop's almost-sure invariant: every stored tree is `TreeOK`. -/
def LoopA (st : LSt) : Prop :=
  ∀ zs acc, st = .ok (zs, acc) → ∀ x ∈ acc, ∀ y ∈ x.2.2.1.2, σ.X.TreeOK y.2

theorem bits_loop_le {L M R Dr n : ℕ} (hNL : P.N < 2 ^ L) (hn : n ≤ M) {st : LSt}
    (h : LoopI σ M R Dr n st) :
    Sized.bits st ≤ Bst prim.C P L M R Dr := by
  rcases st with _ | g | ⟨zs, acc⟩
  · show 1 ≤ _; unfold Bst; omega
  · have hg := h.2 g rfl
    have := LapCost.bits_nat_le (lt_trans hg.2.1 hNL)
    show 1 + Sized.bits g ≤ _
    unfold Bst; omega
  · obtain ⟨hz, ha, hzs, hacc⟩ := h.1 zs acc rfl
    have hCL : L ≤ prim.C * L := Nat.le_mul_of_pos_left L prim.one_le_C
    have h1 := LapCost.bits_list_le (l := zs) (b := prim.C * L + 2) fun z hz' => by
      have := LapCost.bits_nat_le (lt_trans (hzs z hz') hNL); omega
    have h2 := LapCost.bits_list_le (l := acc) (b := Brec P L M Dr) fun x hx => by
      have hm := LapCost.bits_nat_le (lt_of_lt_of_le (hacc x hx).1 (LapCost.lt_two_pow_lg M).le)
      have := bits_rec_le σ hNL (hacc x hx).2
      show Sized.bits x.1 + Sized.bits x.2 ≤ _; unfold Brec; omega
    have h3 : zs.length * (prim.C * L + 2) ≤ M * (prim.C * L + 2) :=
      Nat.mul_le_mul_right _ (hz.trans hn)
    have h4 : acc.length * Brec P L M Dr ≤ R * Brec P L M Dr := Nat.mul_le_mul_right _ ha
    show 1 + (Sized.bits zs + Sized.bits acc) ≤ _
    unfold Bst; omega

/-- **One pass `m` of Step 3** (`collectPass`): a trial unless `R_tot` relations are accepted;
the state (`≤ B_st` bits) is held while the trial runs. -/
theorem tsp_collectPass [StatedStepCosts prim.C] {S₁ S₂ : ℝ≥0∞} {T : ℕ∞} {L Kc Sd : ℕ} {e_d : ℝ≥0∞}
    {s : ℤ}
    {ps : List ℕ} {fb₁ fb₂ : List (ℕ × ℕ)}
    (h : TrialHyp prim σ fac S₁ S₂ T L Kc Sd e_d s ps fb₁ fb₂) {M R : ℕ} (n m : ℕ)
    (hm : m < M) (hn : n < M) (st : LSt)
    (hst : LoopI σ M R (Drw P ps fb₁ fb₂) n st) :
    ∃ sp : ℕ∞, (Sized.bits st : ℕ∞) + sp ≤ ((Bst prim.C P L M R (Drw P ps fb₁ fb₂) +
        (11 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd +
          Hto prim.C P L (Drw P ps fb₁ fb₂)) : ℕ) : ℕ∞) + T ∧
      (collectPass prim σ fac s ps fb₁ fb₂ R m st).TSP (σ.X.DescHyp ∧ LoopA σ st)
        (eTr prim.C P L Kc (Drw P ps fb₁ fb₂) S₁ e_d) sp (fun st' => σ.X.DescHyp ∧ LoopA σ st')
        (LoopI σ M R (Drw P ps fb₁ fb₂) (n + 1)) := by
  have hNL := h.NL
  refine ⟨((11 * Htr prim.C P L (Drw P ps fb₁ fb₂) + Smx prim.C P L Kc (Drw P ps fb₁ fb₂) Sd +
    Hto prim.C P L (Drw P ps fb₁ fb₂) : ℕ) : ℕ∞) + T, ?_, ?_⟩
  · rw [← add_assoc, ← Nat.cast_add]
    exact natE_add_le _ (by have := bits_loop_le prim σ hNL hn.le hst; omega)
  rcases st with _ | g | ⟨zs, acc⟩
  · exact tsp_pure_any ⟨fun _ _ h => (by cases h), splitOK_fail _⟩
      fun hp => ⟨hp.1, fun _ _ h => by cases h⟩
  · exact tsp_pure_any ⟨fun _ _ h => (by cases h), hst.2⟩ fun hp => ⟨hp.1, fun _ _ h => by cases h⟩
  obtain ⟨hz, ha, hzs, hacc⟩ := hst.1 zs acc rfl
  by_cases hR : R ≤ acc.length
  · simp only [collectPass, hR, ↓reduceIte]
    exact tsp_pure_any ⟨fun zs' acc' h' => (by
      cases h'; exact ⟨by omega, ha, hzs, hacc⟩), splitOK_ok _ _⟩ fun hp => hp
  simp only [collectPass, hR, ↓reduceIte]
  have hHto : ∀ t : TrOut, TrI σ (Drw P ps fb₁ fb₂) t →
      Sized.bits t ≤ Hto prim.C P L (Drw P ps fb₁ fb₂) := by
    intro t ht
    rcases t with _ | g | z | ⟨z, a⟩
    · show 1 ≤ _; unfold Hto; omega
    · have := LapCost.bits_nat_le (lt_trans (ht.1 g rfl).2.1 hNL)
      show 1 + Sized.bits g ≤ _; unfold Hto BrecA; omega
    · have := LapCost.bits_nat_le (lt_trans (ht.2.1 z rfl) hNL)
      have hCL : L ≤ prim.C * L := Nat.le_mul_of_pos_left L prim.one_le_C
      show 1 + Sized.bits z ≤ _; unfold Hto; omega
    · obtain ⟨hz', ha'⟩ := ht.2.2 z a rfl
      have hCL : L ≤ prim.C * L := Nat.le_mul_of_pos_left L prim.one_le_C
      have h1 := LapCost.bits_nat_le (lt_trans hz' hNL)
      have h2 := bits_rec_le σ hNL ha'
      show 1 + Sized.bits z + Sized.bits a ≤ _; unfold Hto; omega
  refine TSP.bind_le (b := Hto prim.C P L (Drw P ps fb₁ fb₂)) (e₂ := 0) (s₂ := 0)
    (tsp_trialC prim σ fac h _ And.left) (fun t => ?_) hHto (fun t ht => ?_) (by simp)
    (natE_add_le _ (by omega)) (by rw [add_zero]; exact sT_le (by omega))
  · rcases t with _ | g | z | ⟨z, a⟩ <;> exact meas_pure _
  rcases t with _ | g | z | ⟨z, a⟩
  · exact tsp_pure ⟨fun _ _ h => (by cases h), splitOK_fail _⟩
      fun hp => ⟨hp.1.1, fun _ _ h => by cases h⟩
  · exact tsp_pure ⟨fun _ _ h => (by cases h), splitOK_split (ht.1 g rfl)⟩
      fun hp => ⟨hp.1.1, fun _ _ h => by cases h⟩
  · refine tsp_pure ⟨fun zs' acc' h' => ?_, splitOK_ok _ _⟩
      fun hp => ⟨hp.1.1, fun zs' acc' h' => ?_⟩
    · cases h'
      refine ⟨by simp; omega, ha, fun z' hz' => ?_, hacc⟩
      rcases List.mem_append.1 hz' with hz' | hz'
      · exact hzs z' hz'
      · rw [List.mem_singleton.1 hz']; exact ht.2.1 z rfl
    · cases h'; exact hp.1.2 zs acc rfl
  · obtain ⟨hz', ha'⟩ := ht.2.2 z a rfl
    refine tsp_pure ⟨fun zs' acc' h' => ?_, splitOK_ok _ _⟩
      fun hp => ⟨hp.1.1, fun zs' acc' h' => ?_⟩
    · cases h'
      refine ⟨by simp; omega, by simp; omega, fun z' hz'' => ?_, fun x hx => ?_⟩
      · rcases List.mem_append.1 hz'' with hz'' | hz''
        · exact hzs z' hz''
        · rw [List.mem_singleton.1 hz'']; exact hz'
      · rcases List.mem_append.1 hx with hx | hx
        · exact hacc x hx
        · rw [List.mem_singleton.1 hx]; exact ⟨hm, ha'⟩
    · cases h'
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hp.1.2 zs acc rfl x hx
      · rw [List.mem_singleton.1 hx]; exact hp.2 z a rfl

/-- What Step 3 returns on every coin sequence: on `ok (zs, acc)`, `|zs| ≤ M_cap`,
`|acc| = R_tot`, `z_m < N`, every record indexed below `M_cap` and satisfying `RecI`; every split
a proper divisor. -/
def S3I (M R Dr : ℕ) (st : LSt) : Prop :=
  (∀ zs acc, st = .ok (zs, acc) → zs.length ≤ M ∧ acc.length = R ∧ (∀ z ∈ zs, z < P.N) ∧
    ∀ x ∈ acc, x.1 < M ∧ RecI σ Dr x.2) ∧ SplitOK P.N st

/-- **Step 3** (`step3C`, PDF pp. 45–46): `⌊½√N⌋`, then `M_cap` passes. -/
theorem tsp_step3C [StatedStepCosts prim.C] {S₁ S₂ : ℝ≥0∞} {T : ℕ∞} {L Kc Sd : ℕ} {e_d : ℝ≥0∞}
    (D : SetupData P)
    (h : TrialHyp prim D.1 fac S₁ S₂ T L Kc Sd e_d (P.sqrtHalf : ℤ) D.2.2.1 D.2.2.2.1
      D.2.2.2.2) :
    (step3C prim fac D).TSP D.1.X.DescHyp
      ((((L + 3) * (3 * (prim.C * (2 * L + 2) ^ 2)) : ℕ) : ℝ≥0∞) +
        ((D.2.1.2 : ℕ) : ℝ≥0∞) * eTr prim.C P L Kc (Drw P D.2.2.1 D.2.2.2.1 D.2.2.2.2) S₁ e_d)
      (((9 * W prim.C (2 * L + 2) + (L + 1) +
        (Bst prim.C P L D.2.1.2 D.2.1.1 (Drw P D.2.2.1 D.2.2.2.1 D.2.2.2.2) +
        (11 * Htr prim.C P L (Drw P D.2.2.1 D.2.2.2.1 D.2.2.2.2) +
          Smx prim.C P L Kc (Drw P D.2.2.1 D.2.2.2.1 D.2.2.2.2) Sd +
          Hto prim.C P L (Drw P D.2.2.1 D.2.2.2.1 D.2.2.2.2))) : ℕ) : ℕ∞) + T)
      (LoopA D.1) (S3I D.1 D.2.1.2 D.2.1.1 (Drw P D.2.2.1 D.2.2.2.1 D.2.2.2.2))
    := by
  set Dr := Drw P D.2.2.1 D.2.2.2.1 D.2.2.2.2
  set M := D.2.1.2
  set R := D.2.1.1
  set X := 11 * Htr prim.C P L Dr + Smx prim.C P L Kc Dr Sd + Hto prim.C P L Dr
  have hNL := h.NL
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) h.lgL
  have hXN : D.1.X.C.N = P.N := by show D.1.C.P.N = P.N; rw [D.1.hP]
  have hXP : D.1.X.C.P.sqrtHalf = P.sqrtHalf := by show D.1.C.P.sqrtHalf = _; rw [D.1.hP]
  have hsq := bnd_and_out (prim.bnd_sqrtHalfC D.1.X (L := L) (E := 2 * L + 2)
    (by rw [hXN]; have := h.N2; omega) (by rw [hXN]; exact hNL) le_rfl)
    (D.1.X.out_sqrtHalfC prim)
  unfold step3C
  refine TSP.bind_le (b := L + 1) (s₂ := (((Bst prim.C P L M R Dr + X : ℕ) : ℕ∞) + T))
    (tsp_of_bnd hsq (D.1.X.ok_sqrtHalfC prim).1 _) (fun s => ?_) (fun s hs => ?_)
    (fun s hs => ?_) le_rfl (sT_le (by omega))
    (by rw [← add_assoc, ← Nat.cast_add]; exact natE_add_le _ (by omega))
  · refine (Comp.ok_bind (Comp.ok_iterate (ok_collectPass prim D.1 fac h.facB.ok _ _ _ _ _) _ _)
      fun st => ?_).1
    rcases st with _ | g | ⟨zs, acc⟩
    · exact Comp.ok_pure _
    · exact Comp.ok_pure _
    · dsimp only; split <;> exact Comp.ok_pure _
  · have hs' : s = (P.sqrtHalf : ℤ) := hs.1.trans (congrArg (fun n : ℕ => (n : ℤ)) hXP)
    rw [hs']
    have hsN : P.sqrtHalf ≤ P.N := le_trans (Nat.div_le_self _ _) (Nat.sqrt_le_self _)
    exact bits_int_le (by simpa using lt_of_le_of_lt hsN hNL) |>.trans (by omega)
  have hs' : s = (P.sqrtHalf : ℤ) := hs.1.trans (congrArg (fun n : ℕ => (n : ℤ)) hXP)
  subst hs'
  have hit := tsp_iterate (fun m st => (ok_collectPass prim D.1 fac h.facB.ok _ _ _ _ R m st).1)
    (fun m => m < M) (fun _ st => D.1.X.DescHyp ∧ LoopA D.1 st)
    (LoopI D.1 M R Dr)
    (eTr prim.C P L Kc Dr S₁ e_d) (((Bst prim.C P L M R Dr + X : ℕ) : ℕ∞) + T) M
    (fun n m st hm hn hst => tsp_collectPass prim D.1 fac h n m hm hn st hst)
    (List.range M) 0 (.ok ([], [])) (fun m hm => List.mem_range.1 hm) (by simp)
    ⟨fun zs acc h' => by cases h'; simp, splitOK_ok _ _⟩
  rw [List.length_range, zero_add] at hit
  refine TSP.bind_le (b := Bst prim.C P L M R Dr) (e₂ := 0) (s₂ := 0)
    (hit.mono (fun hd => ⟨hd.1, fun zs acc h' => by cases h'; simp⟩) le_rfl le_rfl
      (fun _ _ h => h.2) fun _ h => h) (fun st => ?_)
    (fun st hst => bits_loop_le prim D.1 hNL le_rfl hst)
    (fun st hst => ?_) (by simp) le_rfl (by rw [add_zero]; exact sT_le (by omega))
  · rcases st with _ | g | ⟨zs, acc⟩
    · exact meas_pure _
    · exact meas_pure _
    · dsimp only; split <;> exact meas_pure _
  rcases st with _ | g | ⟨zs, acc⟩
  · exact tsp_pure ⟨fun _ _ h => (by cases h), splitOK_fail _⟩ fun _ _ _ h => by cases h
  · exact tsp_pure ⟨fun _ _ h => (by cases h), hst.2⟩ fun _ _ _ h => by cases h
  obtain ⟨hz, ha, hzs, hacc⟩ := hst.1 zs acc rfl
  dsimp only
  split
  · exact tsp_pure ⟨fun _ _ h => (by cases h), splitOK_fail _⟩ fun _ _ _ h => by cases h
  · next hlt =>
    exact tsp_pure ⟨fun zs' acc' h' => (by cases h'; exact ⟨hz, by omega, hzs, hacc⟩),
      splitOK_ok _ _⟩ fun hp => hp.2

end PhaseC

namespace CollectCost

open PhaseC

/-! ### The statements -/

/-- The trial's deterministic expected-time part (`eTr` without the `Factor` and descent calls). -/
noncomputable def natTr (C : ℕ) (P : Params) (L Kc Dr : ℕ) : ℕ :=
  (C * L ^ 2 + (C * L + C * (C * L + 1) ^ 2)) + uT C L + 2 * uT C L + 2600 * C * L ^ 3 + uT C L +
    uT C L +
    (6 * L + 4) * uT C L + uT C L + tPar C P L Kc Dr

theorem eTr_eq (C : ℕ) (P : Params) (L Kc Dr : ℕ) (S₁ e_d : ℝ≥0∞) :
    eTr C P L Kc Dr S₁ e_d = ((natTr C P L Kc Dr : ℕ) : ℝ≥0∞) + 2 * S₁ +
      ((2 * P.r0 : ℕ) : ℝ≥0∞) * e_d := by
  unfold eTr natTr; push_cast; ring

/-- The space of Step 3 besides `T` (`tsp_step3C`). -/
noncomputable def S3nat (C : ℕ) (P : Params) (L Kc M R Dr Sd : ℕ) : ℕ :=
  9 * W C (2 * L + 2) + (L + 1) + (Bst C P L M R Dr + (11 * Htr C P L Dr + Smx C P L Kc Dr Sd +
    Hto C P L Dr))

end CollectCost

open CollectCost PhaseC

/-- **What Step 3 uses about the stored data `D` of Steps 1–2** (every field holds on every coin
sequence of Steps 1–2): the descent context's every-coin-sequence hypotheses `DescHypAll`;
`R_tot = D_row + 3` with `D_row = 3 + |primes ≤ B| + |F₁(B)| + |F₂(B)| + 2L_ch` as stored
(PDF p. 45); `R_tot ≤ L_N(1/3, 18.1)` and `M_cap ≤ L_N(1/3, 21.15)` (PDF pp. 47, 49); the
stored primes and factor-base primes, `g₀, g₁`, and the coefficients of `f₁, f₂` at most `N`;
the characters' `ℓ, s` at most `x_ch`. -/
structure Step3HypAll {P : Params} (D : SetupData P) : Prop where
  desc : D.1.X.DescHypAll
  rtot : D.2.1.1 = 3 + D.2.2.1.length + D.2.2.2.1.length + D.2.2.2.2.length + 2 * Lch P + 3
  rtot_le : (D.2.1.1 : ℝ) ≤ L13 P.N 18.1
  mcap_le : (D.2.1.2 : ℝ) ≤ L13 P.N 21.15
  ps_le : ∀ p ∈ D.2.2.1, p ≤ P.N
  fb_le : ∀ e ∈ D.2.2.2.1 ++ D.2.2.2.2, e.1 ≤ P.N
  g₀_le : D.1.C.g₀ ≤ P.N
  g₁_le : D.1.C.g₁ ≤ P.N
  coeff_le : ∀ ι i, (D.1.C.coeff (D.1.X.vec ι) i).natAbs ≤ P.N
  ch_le : ∀ ι j, (Phase.chars D.1 ι j).1 ≤ P.xch ∧ (Phase.chars D.1 ι j).2 ≤ P.xch

/-- The hypotheses of the expected-time bound: those of `Step3HypAll` (every coin sequence of
Steps 1–2) and the descent context's almost-sure hypotheses `DescHyp` (Definition 4.1's
hypotheses and `c̃⁽ι⁾ ∈ B̃`, from the laws of the Step 1 draws), which the expected time of
`DescentTree` uses (`descentTreeC_tb`). -/
def Step3Hyp {P : Params} (D : SetupData P) : Prop := Step3HypAll D ∧ D.1.X.DescHyp

/-- **What Step 3 returns, on every coin sequence**: every split is a proper divisor of `N`; on
`ok (zs, acc)`: `R_tot` accepted records and `≤ M_cap` sealed `z_m`; each record `(m, w_m,
(A_m, B_m), trees, v_m)` has `m < M_cap`, `w_m < N`, `|A_m| = |B_m| = r₀` with roots `≤ Q₀`,
`2r₀` trees with roots `≤ Q₀`, each `TreeOKAll`, and a parity vector of length `D_row = R_tot − 3`;
`zs` has `≤ L_N(1/3, 21.2)` bits and `acc` `≤ L_N(1/3, 37)` bits; every sealed `z_m` is
`< 2^{⌈L_N(1/3, 0.1)⌉}` (every sealed `z_m < N`, `S3I`, from `PhaseC.drawZC_mem`). -/
def Step3OutAll {P : Params} (D : SetupData P) (st : LSt) : Prop :=
  PhaseC.SplitOK P.N st ∧ ∀ zs acc, st = .ok (zs, acc) →
    acc.length = D.2.1.1 ∧ zs.length ≤ D.2.1.2 ∧
    (∀ x ∈ acc, x.1 < D.2.1.2 ∧ x.2.1 < P.N ∧ x.2.2.1.1.1.length = P.r0 ∧
      x.2.2.1.1.2.length = P.r0 ∧ (∀ q ∈ x.2.2.1.1.1 ++ x.2.2.1.1.2, q ≤ P.Q0) ∧
      x.2.2.1.2.length = 2 * P.r0 ∧ (∀ y ∈ x.2.2.1.2, y.1 ≤ P.Q0 ∧ D.1.X.TreeOKAll y.2) ∧
      x.2.2.2.length = D.2.1.1 - 3) ∧
    (Sized.bits zs : ℝ) ≤ L13 P.N 21.2 ∧ (Sized.bits acc : ℝ) ≤ L13 P.N 37 ∧
    ∀ z ∈ zs, z < 2 ^ ⌈L13 P.N 0.1⌉₊

/-- **What Step 3 returns, almost surely**: `Step3OutAll`, and every stored tree is `TreeOK`
(its pairs primitive in `[1, N]²`). -/
def Step3Out {P : Params} (D : SetupData P) (st : LSt) : Prop :=
  Step3OutAll D st ∧ ∀ zs acc, st = .ok (zs, acc) → ∀ x ∈ acc, ∀ y ∈ x.2.2.1.2, D.1.X.TreeOK y.2


/-! ### The counts, as monomials -/

namespace CollectCost

/-- `G` bounds the small parameters `lg N, d, r₀, L_ch, C`. -/
noncomputable def Gp (C : ℕ) (P : Params) (L : ℕ) : ℕ := L + P.d + P.r0 + Lch P + C + 1

theorem arith_tPar {Dr R nT A C E1 Lc Ec G K Kc : ℕ} (h1 : Dr ≤ R) (h2 : nT ≤ 4 * G * K)
    (h3 : A ≤ 17 * G * K) (h4 : C ≤ G) (h5 : E1 ≤ 26 * G ^ 2 * K) (h6 : Lc ≤ G)
    (h7 : Ec ≤ 5 * G * K * Kc) :
    Dr * (nT * (A * (C * E1 ^ 2))) + 2 * Lc * (nT * (7 * (C * Ec ^ 3))) ≤
      45968 * (G ^ 7 * (R * K ^ 4)) + 7000 * (G ^ 6 * (K ^ 4 * Kc ^ 3)) :=
  calc Dr * (nT * (A * (C * E1 ^ 2))) + 2 * Lc * (nT * (7 * (C * Ec ^ 3)))
      ≤ R * ((4 * G * K) * ((17 * G * K) * (G * (26 * G ^ 2 * K) ^ 2))) +
          2 * G * ((4 * G * K) * (7 * (G * (5 * G * K * Kc) ^ 3))) := by gcongr
    _ = 45968 * (G ^ 7 * (R * K ^ 4)) + 7000 * (G ^ 6 * (K ^ 4 * Kc ^ 3)) := by ring

theorem arith_uT {C E G : ℕ} (h1 : C ≤ G) (h2 : E ≤ 15 * G ^ 2) : C * E ^ 2 ≤ 225 * G ^ 5 :=
  calc C * E ^ 2 ≤ G * (15 * G ^ 2) ^ 2 := by gcongr
    _ = 225 * G ^ 5 := by ring

theorem arith_rest {C L u G : ℕ} (hG1 : 1 ≤ G) (hC : C ≤ G) (hL : L ≤ G) (hu : u ≤ 225 * G ^ 5) :
    (C * L ^ 2 + (C * L + C * (C * L + 1) ^ 2)) + u + 2 * u + 2600 * C * L ^ 3 + u + u +
      (6 * L + 4) * u + u ≤ 7000 * G ^ 6 := by
  have h0 : C * L ^ 2 ≤ G * G ^ 2 := by gcongr
  have e0 : G * G ^ 2 = G ^ 3 := by ring
  have p3 : G ^ 3 ≤ G ^ 6 := Nat.pow_le_pow_right hG1 (by norm_num)
  have h1 : C * L + C * (C * L + 1) ^ 2 ≤ G * G + G * (G * G + G * G) ^ 2 := by
    gcongr; nlinarith
  have h2 : 2600 * C * L ^ 3 ≤ 2600 * G * G ^ 3 := by gcongr
  have h3 : (6 * L + 4) * u ≤ (10 * G) * (225 * G ^ 5) := by gcongr; omega
  have e1 : G * G + G * (G * G + G * G) ^ 2 = G ^ 2 + 4 * G ^ 5 := by ring
  have e2 : 2600 * G * G ^ 3 = 2600 * G ^ 4 := by ring
  have e3 : (10 * G) * (225 * G ^ 5) = 2250 * G ^ 6 := by ring
  have p2 : G ^ 2 ≤ G ^ 6 := Nat.pow_le_pow_right hG1 (by norm_num)
  have p4 : G ^ 4 ≤ G ^ 6 := Nat.pow_le_pow_right hG1 (by norm_num)
  have p5 : G ^ 5 ≤ G ^ 6 := Nat.pow_le_pow_right hG1 (by norm_num)
  omega

/-- Facts on `G`. -/
theorem Gp_facts (C : ℕ) (P : Params) (L : ℕ) :
    1 ≤ Gp C P L ∧ L ≤ Gp C P L ∧ C ≤ Gp C P L ∧ P.d + 1 ≤ Gp C P L ∧ P.r0 ≤ Gp C P L ∧
      Lch P ≤ Gp C P L := by
  unfold Gp; omega

theorem ET_le (C L G : ℕ) (hL : L ≤ G) (hC : C ≤ G) (hG1 : 1 ≤ G) : ET C L ≤ 15 * G ^ 2 := by
  have h1 : C * L ≤ G * G := Nat.mul_le_mul hC hL
  have h2 : L * L ≤ G * G := Nat.mul_le_mul hL hL
  have h3 : G ≤ G * G := Nat.le_mul_self G
  have e : G ^ 2 = G * G := sq G
  unfold ET; omega

theorem atoms_le (C : ℕ) (P : Params) (L Kc : ℕ) (hK : 1 ≤ PhaseC.Kt P) (hKc : 1 ≤ Kc) :
    Eh P L ≤ 7 * Gp C P L * PhaseC.Kt P ∧ nT P ≤ 4 * Gp C P L * PhaseC.Kt P ∧
      4 * P.d + Eh P L + 6 ≤ 17 * Gp C P L * PhaseC.Kt P ∧
      E1 C P L ≤ 26 * Gp C P L ^ 2 * PhaseC.Kt P ∧
      Ec P L Kc ≤ 5 * Gp C P L * PhaseC.Kt P * Kc := by
  obtain ⟨hG1, hLG, hCG, hdG, hrG, hlG⟩ := Gp_facts C P L
  generalize Gp C P L = G at *
  generalize hKd : PhaseC.Kt P = K at *
  have hGK : G ≤ G * K := Nat.le_mul_of_pos_right _ hK
  have hEh : Eh P L ≤ 7 * G * K := by
    have h1 := Nat.mul_le_mul hdG (show K + 2 ≤ 3 * K by omega)
    have e : G * (3 * K) = 3 * (G * K) := by ring
    have e2 : 7 * G * K = 7 * (G * K) := by ring
    unfold Eh; rw [hKd]; omega
  have hnT : nT P ≤ 4 * G * K := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hrG) (show K + 1 ≤ 2 * K by omega)
    have e : 2 * G * (2 * K) = 4 * G * K := by ring
    unfold nT; rw [hKd]; omega
  have h4 : 4 * P.d + Eh P L + 6 ≤ 17 * G * K := by
    have e2 : 7 * G * K = 7 * (G * K) := by ring
    have e3 : 17 * G * K = 17 * (G * K) := by ring
    have : 1 ≤ G * K := by nlinarith
    omega
  have hE1 : E1 C P L ≤ 26 * G ^ 2 * K := by
    have h1 : (C + 2) * Eh P L ≤ (3 * G) * (7 * G * K) := Nat.mul_le_mul (by omega) hEh
    have h2 : G * K ≤ G ^ 2 * K := Nat.mul_le_mul_right _ (by nlinarith)
    have e1 : (3 * G) * (7 * G * K) = 21 * (G ^ 2 * K) := by ring
    have e2 : 4 * G * K = 4 * (G * K) := by ring
    have e3 : 26 * G ^ 2 * K = 26 * (G ^ 2 * K) := by ring
    have h3 : K ≤ G * K := by nlinarith
    unfold E1; rw [hKd]; omega
  have hEc : Ec P L Kc ≤ 5 * G * K * Kc := by
    have h1 : G ≤ G * K * Kc := le_trans hGK (Nat.le_mul_of_pos_right _ hKc)
    have h2 : K ≤ G * K * Kc := by nlinarith
    have h3 : Kc ≤ G * K * Kc := by nlinarith
    have h4 : 1 ≤ G * K * Kc := by nlinarith
    have e : 5 * G * K * Kc = 5 * (G * K * Kc) := by ring
    unfold Ec; rw [hKd]; omega
  exact ⟨hEh, hnT, h4, hE1, hEc⟩

theorem natTr_le (C : ℕ) (P : Params) {L Kc Dr R : ℕ} (hK : 1 ≤ PhaseC.Kt P)
    (hKc : 1 ≤ Kc) (hDr : Dr ≤ R) :
    natTr C P L Kc Dr ≤ 7000 * Gp C P L ^ 6 + (45968 * (Gp C P L ^ 7 * (R * PhaseC.Kt P ^ 4)) +
      7000 * (Gp C P L ^ 6 * (PhaseC.Kt P ^ 4 * Kc ^ 3))) := by
  obtain ⟨hG1, hLG, hCG, hdG, hrG, hlG⟩ := Gp_facts C P L
  obtain ⟨hEh, hnT, h4, hE1, hEc⟩ := atoms_le C P L Kc hK hKc
  have hET := ET_le C L _ hLG hCG hG1
  have hu := arith_uT hCG hET
  have hr := arith_rest hG1 hCG hLG hu
  have ht := arith_tPar hDr hnT h4 hCG hE1 hlG hEc
  have e : natTr C P L Kc Dr = ((C * L ^ 2 + (C * L + C * (C * L + 1) ^ 2)) + uT C L +
      2 * uT C L + 2600 * C * L ^ 3 + uT C L + uT C L + (6 * L + 4) * uT C L + uT C L) +
      (Dr * (nT P * ((4 * P.d + Eh P L + 6) * (C * E1 C P L ^ 2))) +
        2 * Lch P * (nT P * (7 * (C * Ec P L Kc ^ 3)))) := rfl
  rw [e]
  exact add_le_add hr ht


theorem W_le' {C G E : ℕ} (hC : C ≤ G) (hG : 1 ≤ G) (hE : 1 ≤ E) : W C E ≤ 5 * G * E := by
  have h1 : C * E ≤ G * E := Nat.mul_le_mul_right _ hC
  have h2 : E ≤ G * E := Nat.le_mul_of_pos_left _ hG
  have e : 5 * G * E = 5 * (G * E) := by ring
  unfold W; omega

theorem ts_le (C : ℕ) (P : Params) (L : ℕ) :
    (L + 3) * (3 * (C * (2 * L + 2) ^ 2)) ≤ 192 * Gp C P L ^ 4 := by
  obtain ⟨hG1, hLG, hCG, -, -, -⟩ := Gp_facts C P L
  calc (L + 3) * (3 * (C * (2 * L + 2) ^ 2)) ≤ (4 * Gp C P L) * (3 * (Gp C P L *
        (4 * Gp C P L) ^ 2)) := by gcongr <;> omega
    _ = 192 * Gp C P L ^ 4 := by ring

theorem BrecA_le (C : ℕ) (P : Params) (L Dr : ℕ) (hK : 1 ≤ PhaseC.Kt P) :
    BrecA P L Dr ≤ Dr + 16 * (Gp C P L ^ 2 * PhaseC.Kt P) := by
  obtain ⟨hG1, hLG, hCG, hdG, hrG, hlG⟩ := Gp_facts C P L
  generalize Gp C P L = G at *
  generalize hKd : PhaseC.Kt P = K at *
  have h1 : P.r0 * (L + 1) ≤ G * (2 * G) := Nat.mul_le_mul hrG (by omega)
  have hGK1 := Nat.le_mul_of_pos_right G hK
  have hGK2 := Nat.le_mul_of_pos_left K hG1
  have e0 : 3 * G * K = 3 * (G * K) := by ring
  have h2 : 2 * P.r0 * (L + 1 + K) ≤ 2 * G * (3 * G * K) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e1 : G * (2 * G) = 2 * G ^ 2 := by ring
  have e2 : 2 * G * (3 * G * K) = 6 * (G ^ 2 * K) := by ring
  have h3 : G ^ 2 ≤ G ^ 2 * K := Nat.le_mul_of_pos_right _ hK
  have h4 : G ≤ G ^ 2 := by nlinarith
  have h5 : 1 ≤ G ^ 2 := by nlinarith
  unfold BrecA; rw [hKd]; omega

theorem Htr_le (C : ℕ) (P : Params) (L Dr : ℕ) (hK : 1 ≤ PhaseC.Kt P) :
    Htr C P L Dr ≤ Dr + 100 * (Gp C P L ^ 3 * PhaseC.Kt P) := by
  obtain ⟨hG1, hLG, hCG, hdG, hrG, hlG⟩ := Gp_facts C P L
  have hET := ET_le C L _ hLG hCG hG1
  have hW := W_le' (E := ET C L) hCG hG1 (by unfold ET; omega)
  generalize Gp C P L = G at *
  generalize hKd : PhaseC.Kt P = K at *
  have h1 : 5 * G * ET C L ≤ 5 * G * (15 * G ^ 2) := Nat.mul_le_mul_left _ hET
  have e1 : 5 * G * (15 * G ^ 2) = 75 * G ^ 3 := by ring
  have h2 : L * (2 * L + 2) ≤ G * (4 * G) := Nat.mul_le_mul hLG (by omega)
  have e2 : G * (4 * G) = 4 * G ^ 2 := by ring
  have hGK1 := Nat.le_mul_of_pos_right G hK
  have hGK2 := Nat.le_mul_of_pos_left K hG1
  have e0 : 3 * G * K = 3 * (G * K) := by ring
  have h3 : 2 * P.r0 * (L + 1 + K) ≤ 2 * G * (3 * G * K) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e3 : 2 * G * (3 * G * K) = 6 * (G ^ 2 * K) := by ring
  have h4 : G ^ 2 ≤ G ^ 3 := Nat.pow_le_pow_right hG1 (by norm_num)
  have h5 : G ^ 2 * K ≤ G ^ 3 * K := Nat.mul_le_mul_right _ h4
  have h6 : G ^ 3 ≤ G ^ 3 * K := Nat.le_mul_of_pos_right _ hK
  have h7 : 1 ≤ G ^ 2 := by nlinarith
  unfold Htr; rw [hKd]; omega

theorem Hto_le (C : ℕ) (P : Params) (L Dr : ℕ) (hK : 1 ≤ PhaseC.Kt P) :
    Hto C P L Dr ≤ Dr + 20 * (Gp C P L ^ 2 * PhaseC.Kt P) := by
  obtain ⟨hG1, hLG, hCG, hdG, hrG, hlG⟩ := Gp_facts C P L
  have hB := BrecA_le C P L Dr hK
  have h1 : C * L ≤ Gp C P L ^ 2 := by rw [sq]; exact Nat.mul_le_mul hCG hLG
  have h2 : Gp C P L ^ 2 ≤ Gp C P L ^ 2 * PhaseC.Kt P := Nat.le_mul_of_pos_right _ hK
  have h3 : 1 ≤ Gp C P L ^ 2 := Nat.one_le_pow _ _ (by omega)
  unfold Hto; omega

theorem sPar_le (C : ℕ) (P : Params) (L Kc Dr : ℕ) (hK : 1 ≤ PhaseC.Kt P) (hKc : 1 ≤ Kc) :
    sPar C P L Kc Dr ≤ Dr + 5 + 2170 * (Gp C P L ^ 4 * PhaseC.Kt P ^ 2 * Kc) := by
  obtain ⟨hG1, hLG, hCG, hdG, hrG, hlG⟩ := Gp_facts C P L
  obtain ⟨hEh, hnT, h4, hE1, hEc⟩ := atoms_le C P L Kc hK hKc
  have hW := W_le' (E := E1 C P L + Ec P L Kc) hCG hG1 (by unfold Ec; omega)
  generalize Gp C P L = G at *
  generalize PhaseC.Kt P = K at *
  have hs : E1 C P L + Ec P L Kc ≤ 31 * (G ^ 2 * K * Kc) := by
    have a1 : 26 * G ^ 2 * K ≤ 26 * (G ^ 2 * K * Kc) := by
      have := Nat.le_mul_of_pos_right (G ^ 2 * K) hKc; nlinarith
    have a2 : 5 * G * K * Kc ≤ 5 * (G ^ 2 * K * Kc) := by
      have : G ≤ G ^ 2 := by nlinarith
      have := Nat.mul_le_mul_right (K * Kc) this; nlinarith
    omega
  have hn : nT P + 10 ≤ 14 * (G * K) := by
    have : 1 ≤ G * K := by nlinarith
    have e : 4 * G * K = 4 * (G * K) := by ring
    omega
  calc sPar C P L Kc Dr = Dr + 5 + (nT P + 10) * W C (E1 C P L + Ec P L Kc) := rfl
    _ ≤ Dr + 5 + (14 * (G * K)) * (5 * G * (31 * (G ^ 2 * K * Kc))) := by
        gcongr
        exact le_trans hW (Nat.mul_le_mul_left _ hs)
    _ = Dr + 5 + 2170 * (G ^ 4 * K ^ 2 * Kc) := by ring

theorem Z_facts {G K Kc : ℕ} (hG1 : 1 ≤ G) (hK : 1 ≤ K) (hKc : 1 ≤ Kc) :
    1 ≤ G ^ 4 * K ^ 2 * Kc ∧ G ≤ G ^ 4 * K ^ 2 * Kc ∧ G ^ 2 ≤ G ^ 4 * K ^ 2 * Kc ∧
      G ^ 3 ≤ G ^ 4 * K ^ 2 * Kc ∧ G ^ 2 * K ≤ G ^ 4 * K ^ 2 * Kc ∧
      G ^ 3 * K ≤ G ^ 4 * K ^ 2 * Kc := by
  have hK2 : K ≤ K ^ 2 := by nlinarith
  have h1 : G ≤ G ^ 4 := by nlinarith [Nat.pow_le_pow_right hG1 (show 1 ≤ 4 by norm_num)]
  have h2 : G ^ 2 ≤ G ^ 4 := Nat.pow_le_pow_right hG1 (by norm_num)
  have h3 : G ^ 3 ≤ G ^ 4 := Nat.pow_le_pow_right hG1 (by norm_num)
  have hA : G ^ 4 ≤ G ^ 4 * K ^ 2 * Kc :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) (Nat.le_mul_of_pos_right _ hKc)
  have hB : G ^ 4 * K ≤ G ^ 4 * K ^ 2 * Kc :=
    le_trans (Nat.mul_le_mul_left _ hK2) (Nat.le_mul_of_pos_right _ hKc)
  refine ⟨le_trans (Nat.one_le_pow _ _ (by omega)) hA, le_trans h1 hA, le_trans h2 hA,
    le_trans h3 hA, le_trans (Nat.mul_le_mul_right _ h2) hB,
    le_trans (Nat.mul_le_mul_right _ h3) hB⟩

theorem Smx_le (C : ℕ) (P : Params) (L Kc Dr Sd : ℕ) (hK : 1 ≤ PhaseC.Kt P) (hKc : 1 ≤ Kc) :
    Smx C P L Kc Dr Sd ≤ Sd + 2 * Dr + 5 +
      3500 * (Gp C P L ^ 4 * PhaseC.Kt P ^ 2 * Kc) := by
  obtain ⟨hG1, hLG, hCG, hdG, hrG, hlG⟩ := Gp_facts C P L
  have hS := sPar_le C P L Kc Dr hK hKc
  have hET := ET_le C L _ hLG hCG hG1
  have hWE := W_le' (E := ET C L) hCG hG1 (by unfold ET; omega)
  have hCL : C * L ≤ Gp C P L ^ 2 := by rw [sq]; exact Nat.mul_le_mul hCG hLG
  generalize Gp C P L = G at *
  generalize hKd : PhaseC.Kt P = K at *
  obtain ⟨z0, z1, z2, z3, z4, z5⟩ := Z_facts hG1 hK hKc
  have hWE' : 5 * G * ET C L ≤ 75 * G ^ 3 := by
    have := Nat.mul_le_mul_left (5 * G) hET
    have e : 5 * G * (15 * G ^ 2) = 75 * G ^ 3 := by ring
    omega
  have a1 : C * (C * L + 1) ≤ G * (G ^ 2 + 1) := Nat.mul_le_mul hCG (by omega)
  have e1 : G * (G ^ 2 + 1) = G ^ 3 + G := by ring
  have a2 : 2 * (4 * C + 50) * L ≤ (108 * G) * G := Nat.mul_le_mul (by omega) hLG
  have e2 : (108 * G) * G = 108 * G ^ 2 := by ring
  have a3 : (2 * P.r0 + 3) * (K + L + 4) ≤ (5 * G) * (6 * (G * K)) := by
    have hGK1 := Nat.le_mul_of_pos_right G hK
    have hGK2 := Nat.le_mul_of_pos_left K hG1
    exact Nat.mul_le_mul (by omega) (by omega)
  have e3 : (5 * G) * (6 * (G * K)) = 30 * (G ^ 2 * K) := by ring
  unfold Smx; rw [hKd]; omega

theorem S3nat_le (C : ℕ) (P : Params) (L Kc M R Dr Sd : ℕ) (hK : 1 ≤ PhaseC.Kt P)
    (hKc : 1 ≤ Kc) (hDr : Dr ≤ R) :
    S3nat C P L Kc M R Dr Sd ≤ R * R + R * (lg M + 1) + Sd +
      6000 * (Gp C P L ^ 4 * PhaseC.Kt P ^ 2 * Kc) * (R + M + 1) := by
  obtain ⟨hG1, hLG, hCG, hdG, hrG, hlG⟩ := Gp_facts C P L
  have hH := Htr_le C P L Dr hK
  have hO := Hto_le C P L Dr hK
  have hA := Smx_le C P L Kc Dr Sd hK hKc
  have hW2 := W_le' (E := 2 * L + 2) hCG hG1 (by omega)
  have hRB : R * Brec P L M Dr ≤ R * (lg M + 1) + R * R +
      R * (16 * (Gp C P L ^ 2 * PhaseC.Kt P)) := by
    have hB := BrecA_le C P L Dr hK
    have : R * Brec P L M Dr ≤ R * ((lg M + 1) + R + 16 * (Gp C P L ^ 2 * PhaseC.Kt P)) :=
      Nat.mul_le_mul_left _ (by unfold Brec; omega)
    have e : R * ((lg M + 1) + R + 16 * (Gp C P L ^ 2 * PhaseC.Kt P)) = R * (lg M + 1) +
        R * R + R * (16 * (Gp C P L ^ 2 * PhaseC.Kt P)) := by ring
    omega
  have hCL : C * L ≤ Gp C P L ^ 2 := by rw [sq]; exact Nat.mul_le_mul hCG hLG
  generalize Gp C P L = G at *
  generalize PhaseC.Kt P = K at *
  obtain ⟨z0, z1, z2, z3, z4, z5⟩ := Z_facts hG1 hK hKc
  generalize hZ : G ^ 4 * K ^ 2 * Kc = Z at *
  have hW2' : 5 * G * (2 * L + 2) ≤ 20 * G ^ 2 := by
    have := Nat.mul_le_mul_left (5 * G) (show 2 * L + 2 ≤ 4 * G by omega)
    have e : 5 * G * (4 * G) = 20 * G ^ 2 := by ring
    omega
  have hM : M * (C * L + 2) ≤ M * (3 * Z) := Nat.mul_le_mul_left _ (by omega)
  have hRZ : R * (16 * (G ^ 2 * K)) ≤ R * (16 * Z) := Nat.mul_le_mul_left _ (by omega)
  have hRZ' : R ≤ R * Z := Nat.le_mul_of_pos_right _ z0
  have e1 : 6000 * Z * (R + M + 1) = 6000 * (R * Z) + 6000 * (M * Z) + 6000 * Z := by ring
  have e2 : M * (3 * Z) = 3 * (M * Z) := by ring
  have e3 : R * (16 * Z) = 16 * (R * Z) := by ring
  unfold S3nat Bst
  omega

theorem RBrec_le (C : ℕ) (P : Params) (L M R Dr : ℕ) (hK : 1 ≤ PhaseC.Kt P) (hDr : Dr ≤ R) :
    R * Brec P L M Dr + 1 ≤ R * R + R * (lg M + 1) + 16 * (Gp C P L ^ 2 * PhaseC.Kt P) * R + 1 := by
  have hB := BrecA_le C P L Dr hK
  have : R * Brec P L M Dr ≤ R * (lg M + 1 + R + 16 * (Gp C P L ^ 2 * PhaseC.Kt P)) :=
    Nat.mul_le_mul_left _ (by unfold Brec; omega)
  nlinarith


/-! ### The numerical facts -/

theorem L13_pow' (x a : ℝ) (n : ℕ) : L13 x a ^ n = L13 x (n * a) := by
  unfold L13; rw [← Real.exp_nat_mul]; ring_nf

theorem one_le_L13' {x a : ℝ} (hx : 0 ≤ Lambda13 x) (ha : 0 ≤ a) : 1 ≤ L13 x a :=
  Real.one_le_exp (mul_nonneg ha hx)

/-- The parameters' sizes for `P = Params.ofN N`, `N` large: `G ≤ (C + 70)(ln N + 1)²`,
`1 ≤ K_t ≤ 2 L_N(1/3, 0.1)`, `K_ch + 1 ≤ L_N(1/3, 3/5)`. -/
theorem atoms_ev (C : ℕ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Nalg < N →
    1 ≤ Real.log N ∧ 0 ≤ Lambda13 N ∧
    (Gp C (Params.ofN N) (lg N) : ℝ) ≤ ((C : ℝ) + 70) * (Real.log N + 1) ^ 2 ∧
    1 ≤ PhaseC.Kt (Params.ofN N) ∧ (PhaseC.Kt (Params.ofN N) : ℝ) ≤ 2 * L13 N 0.1 ∧
    ((Params.ofN N).Kch + 1 : ℝ) ≤ L13 N (3 / 5) := by
  obtain ⟨NL, hLg⟩ := Params.evLargeN
  refine ⟨NL, fun N hN hNa => ?_⟩
  set P := Params.ofN N
  have hP : P.Spec := Params.ofN_spec N hNa
  have hPN : P.N = N := rfl
  clear_value P
  have hL : LargeN P.N := hLg P hP (by rw [hPN]; exact hN)
  rw [hPN] at hL
  clear hNa hN hLg
  have hlog : (10 : ℝ) ^ 4 ≤ Real.log N := hL.logN
  have hl1 : 1 ≤ Real.log N := by linarith
  have hlam : 0 ≤ Lambda13 (N : ℝ) := by linarith [hL.lam]
  have he : Real.exp 1 ≤ Real.log N := by
    have := Real.exp_one_lt_d9; linarith
  have hL1 : 1 ≤ L13 (N : ℝ) 0.1 := one_le_L13' hlam (by norm_num)
  have hKt1 : 1 ≤ PhaseC.Kt P := by
    unfold PhaseC.Kt; exact Nat.one_le_iff_ne_zero.2 (by
      rw [hPN]; exact (Nat.ceil_pos.2 (by linarith)).ne')
  have hKt2 : (PhaseC.Kt P : ℝ) ≤ 2 * L13 N 0.1 := by
    unfold PhaseC.Kt; rw [hPN]
    have := Nat.ceil_lt_add_one (show 0 ≤ L13 (N : ℝ) 0.1 by linarith)
    linarith
  have hKc := Params.Kch_le hP (by rw [hPN]; exact hL)
  rw [hPN] at hKc
  refine ⟨hl1, hlam, ?_, hKt1, hKt2, hKc⟩
  -- the small parameters
  have hlg : (lg N : ℝ) ≤ 2 * Real.log N + 1 := by
    unfold lg
    have := size_le_two_log_add_one N
    rcases le_total 1 (Nat.size N) with h | h
    · rw [max_eq_right h]; exact this
    · rw [max_eq_left h]; push_cast; linarith
  have hd := (Params.d_near hP (by rw [hPN]; exact hL)).2
  have hUps : Ups (N : ℝ) ≤ Real.log N := Ups_le_log he
  rw [hPN] at hd
  have hΥ := abs_le.1 hP.Υh_near
  rw [hPN] at hΥ
  have hU := hL.U
  have hΥ0 : (0 : ℚ) ≤ P.Υh := by
    have : (0 : ℝ) ≤ P.Υh := by linarith
    exact_mod_cast this
  have hr := (Params.r0_bounds hΥ0).2
  have hL1h := abs_le.1 hP.L1h_near
  rw [hPN] at hL1h
  have hLch : (Lch P : ℝ) ≤ 4 * ((Real.log N + 2) ^ 2 + 1) + 40 := by
    unfold Lch
    have h1 := Nat.ceil_lt_add_one (show (0 : ℚ) ≤ (P.L1h + 1) ^ 2 by positivity)
    have h1' : (⌈(P.L1h + 1) ^ 2⌉₊ : ℝ) < ((P.L1h : ℝ) + 1) ^ 2 + 1 := by exact_mod_cast h1
    have hsq : ((P.L1h : ℝ) + 1) ^ 2 ≤ (Real.log N + 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    push_cast
    nlinarith
  have hr' : (P.r0 : ℝ) ≤ 1.5 * Real.log N + 2.5 := by linarith
  have hd' : (P.d : ℝ) ≤ Real.log N / 2 + 2 := by linarith
  have hC : (C : ℝ) ≤ C * (Real.log N + 1) ^ 2 :=
    le_mul_of_one_le_right (by positivity) (by nlinarith)
  have hsq : (Real.log N + 2) ^ 2 ≤ 4 * (Real.log N + 1) ^ 2 := by nlinarith
  have hl2 : Real.log N + 1 ≤ (Real.log N + 1) ^ 2 := by nlinarith
  unfold Gp
  push_cast
  nlinarith


theorem ev_term (K : ℝ) (k : ℕ) {a b : ℝ} (hab : a < b) {m : ℝ} (hm : 0 < m) :
    ∀ᶠ N : ℕ in Filter.atTop, K * (Real.log N + 1) ^ k * L13 N a ≤ L13 N b / m := by
  filter_upwards [eventually_polylog_mul_L13_le (K * m) k hab] with N h
  rw [le_div_iff₀ hm]; nlinarith

theorem ev_of (P : ℕ → Prop) (h : ∀ᶠ N : ℕ in Filter.atTop, P N) : ∃ N₀, ∀ N, N₀ ≤ N → P N :=
  Filter.eventually_atTop.1 h

/-- `lg M + 1 ≤ 43 (ln N + 1)` for `M ≤ L_N(1/3, 21.15)`, `ln N ≥ 1`. -/
theorem lgM_le {N M : ℕ} (hl : 1 ≤ Real.log N) (hM : (M : ℝ) ≤ L13 N 21.15) :
    (lg M : ℝ) + 1 ≤ 43 * (Real.log N + 1) := by
  have hΛ := Lambda13_le_log hl
  unfold lg
  rcases Nat.eq_zero_or_pos M with rfl | hM0
  · have : (Nat.size 0) = 0 := Nat.size_zero
    rw [this]; push_cast; simp; linarith
  have h1 := size_le_two_log_add_one M
  have h2 : Real.log M ≤ 21.15 * Lambda13 N := by
    have := Real.log_le_log (by exact_mod_cast hM0) hM
    unfold L13 at this; rwa [Real.log_exp] at this
  have h3 : ((max 1 (Nat.size M) : ℕ) : ℝ) ≤ 2 * Real.log M + 1 + 1 := by
    rcases le_total 1 (Nat.size M) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]
      have : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM0)
      push_cast; linarith
  linarith


/-- **The expected-time numerics** (PDF p. 49): the trials' deterministic part,
`M_cap (L_N(1/3, 18.5) + L_N(1/3, 2.35)) (ln N)^{O(1)}`, and the descent trees' constant part
`2r₀ M_cap L_N(1/3, 2.1)`, fit in `L_N(1/3, 40)`; `2 M_cap ≤ L_N(1/3, 21.2)`;
`2r₀ M_cap L_N(1/3, 2.1) ≤ L_N(1/3, 23.3)`. -/
theorem num_time (C : ℕ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Nalg < N →
    ∀ (R M Dr : ℕ), Dr ≤ R → (R : ℝ) ≤ L13 N 18.1 → (M : ℝ) ≤ L13 N 21.15 →
      (((lg N + 3) * (3 * (C * (2 * lg N + 2) ^ 2)) + M * natTr C (Params.ofN N) (lg N)
          ((Params.ofN N).Kch + 1) Dr : ℕ) : ℝ) +
        2 * (Params.ofN N).r0 * M * L13 N 2.1 ≤ L13 N 40 ∧
      2 * (M : ℝ) ≤ L13 N 21.2 ∧
      2 * ((Params.ofN N).r0 : ℝ) * M * L13 N 2.1 ≤ L13 N 23.3 := by
  obtain ⟨N₁, hat⟩ := atoms_ev C
  set c : ℝ := (C : ℝ) + 70 with hc
  obtain ⟨N₂, hev⟩ := ev_of _ ((((((ev_term (192 * c ^ 4) 8 (show (0 : ℝ) < 40 by norm_num)
    (show (0 : ℝ) < 5 by norm_num)).and (ev_term (7000 * c ^ 6) 12
      (show (21.15 : ℝ) < 40 by norm_num) (show (0 : ℝ) < 5 by norm_num))).and
    (ev_term (735488 * c ^ 7) 14 (show (39.65 : ℝ) < 40 by norm_num)
      (show (0 : ℝ) < 5 by norm_num))).and
    (ev_term (112000 * c ^ 6) 12 (show (23.35 : ℝ) < 40 by norm_num)
      (show (0 : ℝ) < 5 by norm_num))).and
    (ev_term (2 * c) 2 (show (23.25 : ℝ) < 40 by norm_num) (show (0 : ℝ) < 5 by norm_num))).and
    ((ev_term 2 0 (show (21.15 : ℝ) < 21.2 by norm_num) (show (0 : ℝ) < 1 by norm_num)).and
      (ev_term (2 * c) 2 (show (23.25 : ℝ) < 23.3 by norm_num) (show (0 : ℝ) < 1 by norm_num))))
  refine ⟨max N₁ N₂, fun N hN hNa R M Dr hDr hR hM => ?_⟩
  obtain ⟨⟨⟨⟨⟨f1, f2⟩, f3⟩, f4⟩, f5⟩, f6, f7⟩ := hev N (le_trans (le_max_right _ _) hN)
  obtain ⟨hl1, hlam, hG, hK1, hK2, hKc⟩ := hat N (le_trans (le_max_left _ _) hN) hNa
  set P := Params.ofN N
  set ℓ := Real.log N + 1
  set gb := c * ℓ ^ 2 with hgb
  set A := L13 N 0.1
  have hA0 : 0 ≤ A := (L13_pos _ _).le
  have hnat := natTr_le C P (L := lg N) (Kc := P.Kch + 1) hK1 (by omega) hDr
  have hts := ts_le C P (lg N)
  have hr0 := (Gp_facts C P (lg N)).2.2.2.2.1
  set g := Gp C P (lg N)
  set K := PhaseC.Kt P
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hnat' : (natTr C P (lg N) (P.Kch + 1) Dr : ℝ) ≤ 7000 * gb ^ 6 +
      (45968 * (gb ^ 7 * (L13 N 18.1 * (2 * A) ^ 4)) +
        7000 * (gb ^ 6 * ((2 * A) ^ 4 * L13 N (3 / 5) ^ 3))) := by
    have h : (natTr C P (lg N) (P.Kch + 1) Dr : ℝ) ≤ 7000 * (g : ℝ) ^ 6 +
        (45968 * ((g : ℝ) ^ 7 * (R * (K : ℝ) ^ 4)) +
          7000 * ((g : ℝ) ^ 6 * ((K : ℝ) ^ 4 * ((P.Kch + 1 : ℕ) : ℝ) ^ 3))) := by
      exact_mod_cast hnat
    refine h.trans ?_
    have hKc' : ((P.Kch + 1 : ℕ) : ℝ) ≤ L13 N (3 / 5) := by push_cast; exact hKc
    have h181 : 0 ≤ L13 (N : ℝ) 18.1 := (L13_pos _ _).le
    gcongr
  have hts' : (((lg N + 3) * (3 * (C * (2 * lg N + 2) ^ 2)) : ℕ) : ℝ) ≤ 192 * gb ^ 4 := by
    have h : (((lg N + 3) * (3 * (C * (2 * lg N + 2) ^ 2)) : ℕ) : ℝ) ≤ 192 * (g : ℝ) ^ 4 := by
      exact_mod_cast hts
    exact h.trans (by gcongr)
  have hr0' : (P.r0 : ℝ) ≤ gb := le_trans (by exact_mod_cast hr0) hG
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hLa : L13 N 21.15 * L13 N 18.1 * A ^ 4 = L13 N 39.65 := by
    rw [L13_pow', L13_mul, L13_mul]; norm_num
  have hLb : L13 N 21.15 * A ^ 4 * L13 N (3 / 5) ^ 3 = L13 N 23.35 := by
    rw [L13_pow', L13_pow', L13_mul, L13_mul]; norm_num
  have hLc : L13 N 21.15 * L13 N 2.1 = L13 N 23.25 := by rw [L13_mul]; norm_num
  have hL0 : L13 N 0 = 1 := by simp [L13]
  have hpow0 : ℓ ^ 0 = 1 := pow_zero _
  have h21 : 0 ≤ L13 (N : ℝ) 2.1 := (L13_pos _ _).le
  have h3 : 2 * (P.r0 : ℝ) * M * L13 N 2.1 ≤ 2 * c * ℓ ^ 2 * L13 N 23.25 := by
    calc 2 * (P.r0 : ℝ) * M * L13 N 2.1 ≤ 2 * gb * L13 N 21.15 * L13 N 2.1 := by
          gcongr
      _ = 2 * c * ℓ ^ 2 * (L13 N 21.15 * L13 N 2.1) := by rw [hgb]; ring
      _ = 2 * c * ℓ ^ 2 * L13 N 23.25 := by rw [hLc]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_mul M]
    have hMN := mul_le_mul hM hnat' (Nat.cast_nonneg _) (L13_pos _ _).le
    calc (((lg N + 3) * (3 * (C * (2 * lg N + 2) ^ 2)) : ℕ) : ℝ) +
          (M : ℝ) * (natTr C P (lg N) (P.Kch + 1) Dr : ℝ) + 2 * (P.r0 : ℝ) * M * L13 N 2.1
        ≤ 192 * gb ^ 4 + L13 N 21.15 * (7000 * gb ^ 6 +
          (45968 * (gb ^ 7 * (L13 N 18.1 * (2 * A) ^ 4)) +
            7000 * (gb ^ 6 * ((2 * A) ^ 4 * L13 N (3 / 5) ^ 3)))) +
          2 * c * ℓ ^ 2 * L13 N 23.25 := add_le_add (add_le_add hts' hMN) h3
      _ = 192 * c ^ 4 * ℓ ^ 8 * L13 N 0 + 7000 * c ^ 6 * ℓ ^ 12 * L13 N 21.15 +
          735488 * c ^ 7 * ℓ ^ 14 * (L13 N 21.15 * L13 N 18.1 * A ^ 4) +
          112000 * c ^ 6 * ℓ ^ 12 * (L13 N 21.15 * A ^ 4 * L13 N (3 / 5) ^ 3) +
          2 * c * ℓ ^ 2 * L13 N 23.25 := by rw [hL0, hgb]; ring
      _ = 192 * c ^ 4 * ℓ ^ 8 * L13 N 0 + 7000 * c ^ 6 * ℓ ^ 12 * L13 N 21.15 +
          735488 * c ^ 7 * ℓ ^ 14 * L13 N 39.65 + 112000 * c ^ 6 * ℓ ^ 12 * L13 N 23.35 +
          2 * c * ℓ ^ 2 * L13 N 23.25 := by rw [hLa, hLb]
      _ ≤ L13 N 40 / 5 + L13 N 40 / 5 + L13 N 40 / 5 + L13 N 40 / 5 + L13 N 40 / 5 := by
          gcongr
      _ = L13 N 40 := by ring
  · calc 2 * (M : ℝ) ≤ 2 * ℓ ^ 0 * L13 N 21.15 := by rw [hpow0]; linarith
      _ ≤ L13 N 21.2 / 1 := f6
      _ = L13 N 21.2 := by ring
  · exact h3.trans (by simpa using f7)


/-- Step 3's space numerics: `S3nat ≤ L_N(1/3, 37.3)`. -/
theorem num_space1 (C : ℕ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Nalg < N →
    ∀ (R M Dr : ℕ), Dr ≤ R → (R : ℝ) ≤ L13 N 18.1 → (M : ℝ) ≤ L13 N 21.15 →
      (S3nat C (Params.ofN N) (lg N) ((Params.ofN N).Kch + 1) M R Dr
        ⌈L13 N 0.1⌉₊ : ℝ) ≤ L13 N 37.3 := by
  obtain ⟨N₁, hat⟩ := atoms_ev C
  obtain ⟨N₂, hev⟩ := ev_of _ ((((ev_term 1 0 (show (36.2 : ℝ) < 37.3 by norm_num)
    (show (0 : ℝ) < 4 by norm_num)).and (ev_term 43 1 (show (18.1 : ℝ) < 37.3 by norm_num)
      (show (0 : ℝ) < 4 by norm_num))).and
    (ev_term 2 0 (show (0.1 : ℝ) < 37.3 by norm_num) (show (0 : ℝ) < 4 by norm_num))).and
    (ev_term (72000 * ((C : ℝ) + 70) ^ 4) 8 (show (21.95 : ℝ) < 37.3 by norm_num)
      (show (0 : ℝ) < 4 by norm_num)))
  refine ⟨max N₁ N₂, fun N hN hNa R M Dr hDr hR hM => ?_⟩
  obtain ⟨⟨⟨s1, s2⟩, s3⟩, s4⟩ := hev N (le_trans (le_max_right _ _) hN)
  obtain ⟨hl1, hlam, hG, hK1, hK2, hKc⟩ := hat N (le_trans (le_max_left _ _) hN) hNa
  clear hNa hat hev hN
  have hS := S3nat_le C (Params.ofN N) (lg N) ((Params.ofN N).Kch + 1) M R Dr
    ⌈L13 N 0.1⌉₊ hK1 (by omega) hDr
  generalize Params.ofN N = P at *
  generalize hgd : Gp C P (lg N) = g at *
  generalize PhaseC.Kt P = K at *
  have hS' : (S3nat C P (lg N) (P.Kch + 1) M R Dr ⌈L13 N 0.1⌉₊ : ℝ) ≤
      (R : ℝ) * R + R * ((lg M : ℝ) + 1) + (⌈L13 N 0.1⌉₊ : ℝ) +
        6000 * ((g : ℝ) ^ 4 * (K : ℝ) ^ 2 * ((P.Kch : ℝ) + 1)) * (R + M + 1) := by
    exact_mod_cast hS
  have hA0 : 0 ≤ L13 (N : ℝ) 0.1 := (L13_pos _ _).le
  have hA1 : 1 ≤ L13 (N : ℝ) 0.1 := one_le_L13' hlam (by norm_num)
  have h35 : 0 ≤ L13 (N : ℝ) (3 / 5) := (L13_pos _ _).le
  have h181 : 0 ≤ L13 (N : ℝ) 18.1 := (L13_pos _ _).le
  have h2115 : 1 ≤ L13 (N : ℝ) 21.15 := one_le_L13' hlam (by norm_num)
  have hRM : L13 (N : ℝ) 18.1 ≤ L13 N 21.15 := L13_mono_of_nonneg hlam (by norm_num)
  have hlgM := lgM_le hl1 hM
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hceil : (⌈L13 N 0.1⌉₊ : ℝ) ≤ 2 * Real.log N ^ 0 * L13 N 0.1 := by
    have := Nat.ceil_lt_add_one hA0; rw [pow_zero]; linarith
  have hZ : (g : ℝ) ^ 4 * (K : ℝ) ^ 2 * ((P.Kch : ℝ) + 1) ≤
      (((C : ℝ) + 70) * (Real.log N + 1) ^ 2) ^ 4 * (2 * L13 N 0.1) ^ 2 * L13 N (3 / 5) := by
    gcongr
  have hRM1 : (R : ℝ) + M + 1 ≤ 3 * L13 N 21.15 := by linarith
  have hRR : (R : ℝ) * R ≤ 1 * (Real.log N + 1) ^ 0 * L13 N 36.2 := by
    rw [pow_zero, one_mul, one_mul, show (36.2 : ℝ) = 18.1 + 18.1 by norm_num, ← L13_mul]
    exact mul_le_mul hR hR hR0 h181
  have hRl : (R : ℝ) * ((lg M : ℝ) + 1) ≤ 43 * (Real.log N + 1) ^ 1 * L13 N 18.1 := by
    rw [pow_one]
    calc (R : ℝ) * ((lg M : ℝ) + 1) ≤ L13 N 18.1 * (43 * (Real.log N + 1)) :=
          mul_le_mul hR hlgM (by positivity) h181
      _ = _ := by ring
  have hL4 : L13 (N : ℝ) 0.1 ^ 2 * L13 N (3 / 5) * L13 N 21.15 = L13 N 21.95 := by
    rw [L13_pow', L13_mul, L13_mul]; norm_num
  have hZ' : 6000 * ((g : ℝ) ^ 4 * (K : ℝ) ^ 2 * ((P.Kch : ℝ) + 1)) * (R + M + 1) ≤
      72000 * ((C : ℝ) + 70) ^ 4 * (Real.log N + 1) ^ 8 * L13 N 21.95 := by
    calc 6000 * ((g : ℝ) ^ 4 * (K : ℝ) ^ 2 * ((P.Kch : ℝ) + 1)) * (R + M + 1)
        ≤ 6000 * ((((C : ℝ) + 70) * (Real.log N + 1) ^ 2) ^ 4 * (2 * L13 N 0.1) ^ 2 *
            L13 N (3 / 5)) * (3 * L13 N 21.15) := by gcongr
      _ = 72000 * ((C : ℝ) + 70) ^ 4 * (Real.log N + 1) ^ 8 *
            (L13 (N : ℝ) 0.1 ^ 2 * L13 N (3 / 5) * L13 N 21.15) := by ring
      _ = _ := by rw [hL4]
  have hceil' : (⌈L13 N 0.1⌉₊ : ℝ) ≤ 2 * (Real.log N + 1) ^ 0 * L13 N 0.1 := by
    rw [pow_zero] at hceil ⊢; exact hceil
  calc (S3nat C P (lg N) (P.Kch + 1) M R Dr ⌈L13 N 0.1⌉₊ : ℝ)
      ≤ 1 * (Real.log N + 1) ^ 0 * L13 N 36.2 + 43 * (Real.log N + 1) ^ 1 * L13 N 18.1 +
        2 * (Real.log N + 1) ^ 0 * L13 N 0.1 +
        72000 * ((C : ℝ) + 70) ^ 4 * (Real.log N + 1) ^ 8 * L13 N 21.95 := by
        linarith only [hS', hRR, hRl, hceil', hZ']
    _ ≤ L13 N 37.3 / 4 + L13 N 37.3 / 4 + L13 N 37.3 / 4 + L13 N 37.3 / 4 := by gcongr
    _ = L13 N 37.3 := by ring

/-- The sealed array's bits: `M_cap (C lg N + 2) + 1 ≤ L_N(1/3, 21.2)`. -/
theorem num_space2 (C : ℕ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Nalg < N → ∀ M : ℕ,
    (M : ℝ) ≤ L13 N 21.15 → ((M * (C * lg N + 2) + 1 : ℕ) : ℝ) ≤ L13 N 21.2 := by
  obtain ⟨N₁, hat⟩ := atoms_ev C
  obtain ⟨N₂, hev⟩ := ev_of _ (ev_term (2 * C + 3) 1 (show (21.15 : ℝ) < 21.2 by norm_num)
    (show (0 : ℝ) < 1 by norm_num))
  refine ⟨max N₁ N₂, fun N hN hNa M hM => ?_⟩
  have s5 := hev N (le_trans (le_max_right _ _) hN)
  obtain ⟨hl1, hlam, -, -, -, -⟩ := hat N (le_trans (le_max_left _ _) hN) hNa
  clear hNa hat hev hN
  have h2115 : 1 ≤ L13 (N : ℝ) 21.15 := one_le_L13' hlam (by norm_num)
  have hlg : (lg N : ℝ) ≤ 2 * Real.log N + 1 := by
    unfold lg
    have := size_le_two_log_add_one N
    rcases le_total 1 (Nat.size N) with h | h
    · rw [max_eq_right h]; exact this
    · rw [max_eq_left h]; push_cast; linarith
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have h1 : (C : ℝ) * lg N + 2 ≤ (2 * C + 2) * (Real.log N + 1) := by nlinarith
  push_cast
  calc (M : ℝ) * (C * lg N + 2) + 1 ≤ L13 N 21.15 * ((2 * C + 2) * (Real.log N + 1)) +
        L13 N 21.15 := by gcongr
    _ ≤ (2 * C + 3) * (Real.log N + 1) ^ 1 * L13 N 21.15 := by rw [pow_one]; nlinarith
    _ ≤ L13 N 21.2 / 1 := s5
    _ = L13 N 21.2 := by ring

/-- The stored records' bits: `R_tot B_rec + 1 ≤ L_N(1/3, 37)`. -/
theorem num_space3 (C : ℕ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Nalg < N →
    ∀ (R M Dr : ℕ), Dr ≤ R → (R : ℝ) ≤ L13 N 18.1 → (M : ℝ) ≤ L13 N 21.15 →
      ((R * Brec (Params.ofN N) (lg N) M Dr + 1 : ℕ) : ℝ) ≤ L13 N 37 := by
  obtain ⟨N₁, hat⟩ := atoms_ev C
  obtain ⟨N₂, hev⟩ := ev_of _ ((((ev_term 1 0 (show (36.2 : ℝ) < 37 by norm_num)
      (show (0 : ℝ) < 4 by norm_num)).and (ev_term 43 1 (show (18.1 : ℝ) < 37 by norm_num)
      (show (0 : ℝ) < 4 by norm_num))).and
    (ev_term (32 * ((C : ℝ) + 70) ^ 2) 4 (show (18.2 : ℝ) < 37 by norm_num)
      (show (0 : ℝ) < 4 by norm_num))).and
    (ev_term 1 0 (show (0 : ℝ) < 37 by norm_num) (show (0 : ℝ) < 4 by norm_num)))
  refine ⟨max N₁ N₂, fun N hN hNa R M Dr hDr hR hM => ?_⟩
  obtain ⟨⟨⟨r1, r2⟩, r3⟩, r4⟩ := hev N (le_trans (le_max_right _ _) hN)
  obtain ⟨hl1, hlam, hG, hK1, hK2, hKc⟩ := hat N (le_trans (le_max_left _ _) hN) hNa
  clear hNa hat hev hN
  have hB := RBrec_le C (Params.ofN N) (lg N) M R Dr hK1 hDr
  generalize Params.ofN N = P at *
  generalize Gp C P (lg N) = g at *
  generalize PhaseC.Kt P = K at *
  have hB' : ((R * Brec P (lg N) M Dr + 1 : ℕ) : ℝ) ≤ (R : ℝ) * R + R * ((lg M : ℝ) + 1) +
      16 * ((g : ℝ) ^ 2 * (K : ℝ)) * R + 1 := by exact_mod_cast hB
  have h181 : 0 ≤ L13 (N : ℝ) 18.1 := (L13_pos _ _).le
  have hA0 : 0 ≤ L13 (N : ℝ) 0.1 := (L13_pos _ _).le
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hlgM := lgM_le hl1 hM
  have hRR : (R : ℝ) * R ≤ 1 * (Real.log N + 1) ^ 0 * L13 N 36.2 := by
    rw [pow_zero, one_mul, one_mul, show (36.2 : ℝ) = 18.1 + 18.1 by norm_num, ← L13_mul]
    exact mul_le_mul hR hR hR0 h181
  have hRl : (R : ℝ) * ((lg M : ℝ) + 1) ≤ 43 * (Real.log N + 1) ^ 1 * L13 N 18.1 := by
    rw [pow_one]
    calc (R : ℝ) * ((lg M : ℝ) + 1) ≤ L13 N 18.1 * (43 * (Real.log N + 1)) :=
          mul_le_mul hR hlgM (by positivity) h181
      _ = _ := by ring
  have hL5 : L13 (N : ℝ) 0.1 * L13 N 18.1 = L13 N 18.2 := by rw [L13_mul]; norm_num
  have hGK : 16 * ((g : ℝ) ^ 2 * (K : ℝ)) * R ≤
      32 * ((C : ℝ) + 70) ^ 2 * (Real.log N + 1) ^ 4 * L13 N 18.2 := by
    calc 16 * ((g : ℝ) ^ 2 * (K : ℝ)) * R ≤ 16 * ((((C : ℝ) + 70) * (Real.log N + 1) ^ 2) ^ 2 *
          (2 * L13 N 0.1)) * L13 N 18.1 := by gcongr
      _ = 32 * ((C : ℝ) + 70) ^ 2 * (Real.log N + 1) ^ 4 * (L13 (N : ℝ) 0.1 * L13 N 18.1) := by
          ring
      _ = _ := by rw [hL5]
  have h1 : (1 : ℝ) = 1 * (Real.log N + 1) ^ 0 * L13 N 0 := by simp [L13]
  calc ((R * Brec P (lg N) M Dr + 1 : ℕ) : ℝ)
      ≤ 1 * (Real.log N + 1) ^ 0 * L13 N 36.2 + 43 * (Real.log N + 1) ^ 1 * L13 N 18.1 +
        32 * ((C : ℝ) + 70) ^ 2 * (Real.log N + 1) ^ 4 * L13 N 18.2 +
        1 * (Real.log N + 1) ^ 0 * L13 N 0 := by linarith only [hB', hRR, hRl, hGK, h1]
    _ ≤ L13 N 37 / 4 + L13 N 37 / 4 + L13 N 37 / 4 + L13 N 37 / 4 := by gcongr
    _ = L13 N 37 := by ring

end CollectCost

open CollectCost

/-- The numerical facts behind Step 3's bounds, for large `N` (PDF pp. 47, 49). -/
theorem collect_cost_numeric (prim : Primitives) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → Nalg < N →
    ∀ (R M Dr : ℕ), Dr ≤ R → (R : ℝ) ≤ L13 N 18.1 → (M : ℝ) ≤ L13 N 21.15 →
      ((((L13 N 2.1) : ℝ)) ≥ 0) ∧
      (((lg N + 3) * (3 * (prim.C * (2 * lg N + 2) ^ 2)) + M * natTr prim.C (Params.ofN N) (lg N)
          ((Params.ofN N).Kch + 1) Dr : ℕ) : ℝ) +
        2 * (Params.ofN N).r0 * M * L13 N 2.1 ≤ L13 N 40 ∧
      2 * (M : ℝ) ≤ L13 N 21.2 ∧
      2 * ((Params.ofN N).r0 : ℝ) * M * L13 N 2.1 ≤ L13 N 23.3 ∧
      (S3nat prim.C (Params.ofN N) (lg N) ((Params.ofN N).Kch + 1) M R Dr
        ⌈L13 N 0.1⌉₊ : ℝ) ≤ L13 N 37.3 ∧
      ((M * (prim.C * lg N + 2) + 1 : ℕ) : ℝ) ≤ L13 N 21.2 ∧
      ((R * Brec (Params.ofN N) (lg N) M Dr + 1 : ℕ) : ℝ) ≤ L13 N 37 := by
  obtain ⟨N₁, h1⟩ := num_time prim.C
  obtain ⟨N₂, h2⟩ := num_space1 prim.C
  obtain ⟨N₃, h3⟩ := num_space2 prim.C
  obtain ⟨N₄, h4⟩ := num_space3 prim.C
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN hNa R M Dr hDr hR hM => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h1 N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN) hNa
    R M Dr hDr hR hM
  exact ⟨(L13_pos _ _).le, a1, a2, a3,
    h2 N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN) hNa R M Dr hDr hR hM,
    h3 N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN) hNa M hM,
    h4 N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN) hNa R M Dr hDr hR hM⟩

theorem ennreal_time_bound {ts M natp r0 : ℕ} {a A40 A21 A23 : ℝ} (ha : 0 ≤ a)
    (h1 : ((ts + M * natp : ℕ) : ℝ) + 2 * r0 * M * a ≤ A40) (h2 : 2 * (M : ℝ) ≤ A21)
    (h3 : 2 * (r0 : ℝ) * M * a ≤ A23) (S₁ S₂ : ℝ≥0∞) :
    ((ts : ℕ) : ℝ≥0∞) + ((M : ℕ) : ℝ≥0∞) * (((natp : ℕ) : ℝ≥0∞) + 2 * S₁ +
      ((2 * r0 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal a * (1 + S₂))) ≤
      ENNReal.ofReal A40 + ENNReal.ofReal A21 * S₁ + ENNReal.ofReal A23 * S₂ := by
  have hb : 0 ≤ 2 * (r0 : ℝ) * M * a := by positivity
  have e1 : ((2 * r0 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) * ENNReal.ofReal a =
      ENNReal.ofReal (2 * r0 * M * a) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    simp [ENNReal.ofReal_natCast]
  have e2 : ((ts : ℕ) : ℝ≥0∞) + ((M : ℕ) : ℝ≥0∞) * ((natp : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal ((ts + M * natp : ℕ) : ℝ) := by
    rw [ENNReal.ofReal_natCast]; push_cast; ring
  have e3 : ((M : ℕ) : ℝ≥0∞) * 2 = ENNReal.ofReal (2 * (M : ℝ)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]; simp [mul_comm]
  calc ((ts : ℕ) : ℝ≥0∞) + ((M : ℕ) : ℝ≥0∞) * (((natp : ℕ) : ℝ≥0∞) + 2 * S₁ +
        ((2 * r0 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal a * (1 + S₂)))
      = (((ts : ℕ) : ℝ≥0∞) + ((M : ℕ) : ℝ≥0∞) * ((natp : ℕ) : ℝ≥0∞) +
          ((2 * r0 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) * ENNReal.ofReal a) +
        ((M : ℕ) : ℝ≥0∞) * 2 * S₁ +
        ((2 * r0 : ℕ) : ℝ≥0∞) * (M : ℝ≥0∞) * ENNReal.ofReal a * S₂ := by ring
    _ = (ENNReal.ofReal ((ts + M * natp : ℕ) : ℝ) + ENNReal.ofReal (2 * r0 * M * a)) +
        ENNReal.ofReal (2 * (M : ℝ)) * S₁ + ENNReal.ofReal (2 * r0 * M * a) * S₂ := by
      rw [e1, e2, e3]
    _ ≤ ENNReal.ofReal A40 + ENNReal.ofReal A21 * S₁ + ENNReal.ofReal A23 * S₂ := by
      refine add_le_add (add_le_add ?_ (by gcongr)) (by gcongr)
      rw [← ENNReal.ofReal_add (by positivity) hb]; exact ENNReal.ofReal_le_ofReal h1

/-- From the loop's output invariant to `Step3OutAll`. -/
theorem step3OutAll_of_S3I (prim : Primitives) {N : ℕ} (D : SetupData (Params.ofN N))
    (hD : Step3HypAll D) {st : LSt}
    (hst : S3I D.1 D.2.1.2 D.2.1.1
      (Drw (Params.ofN N) D.2.2.1 D.2.2.2.1 D.2.2.2.2) st)
    (h5 : ((D.2.1.2 * (prim.C * lg N + 2) + 1 : ℕ) : ℝ) ≤ L13 N 21.2)
    (h6 : ((D.2.1.1 * Brec (Params.ofN N) (lg N) D.2.1.2
      (Drw (Params.ofN N) D.2.2.1 D.2.2.2.1 D.2.2.2.2) + 1 : ℕ) : ℝ) ≤ L13 N 37)
    (h7 : prim.C * lg N + 1 ≤ ⌈L13 N 0.1⌉₊) :
    Step3OutAll D st := by
  have hNL : N < 2 ^ lg N := LapCost.lt_two_pow_lg N
  have hDr : Drw (Params.ofN N) D.2.2.1 D.2.2.2.1 D.2.2.2.2 = D.2.1.1 - 3 := by
    rw [hD.rtot]; unfold Drw; omega
  refine ⟨hst.2, fun zs acc h => ?_⟩
  obtain ⟨hz, ha, hzs, hacc⟩ := hst.1 zs acc h
  have hCL : lg N ≤ prim.C * lg N := Nat.le_mul_of_pos_left _ prim.one_le_C
  refine ⟨ha, hz, fun x hx => ?_, ?_, ?_, fun z hz' =>
    lt_of_lt_of_le ((hzs z hz').trans hNL)
      (Nat.pow_le_pow_right (by norm_num) ((hCL.trans (Nat.le_succ _)).trans h7))⟩
  · obtain ⟨hm, hw, hA, hB, hq, hts, hy, hpv⟩ := hacc x hx
    exact ⟨hm, hw, hA, hB, hq, hts, hy, hpv.trans hDr⟩
  · have h1 := LapCost.bits_list_le (l := zs) (b := prim.C * lg N + 2) fun z hz' => by
      have := LapCost.bits_nat_le ((hzs z hz').trans hNL); omega
    have h3 : zs.length * (prim.C * lg N + 2) ≤ D.2.1.2 * (prim.C * lg N + 2) :=
      Nat.mul_le_mul_right _ hz
    exact le_trans (by exact_mod_cast (show Sized.bits zs ≤ D.2.1.2 * (prim.C * lg N + 2) + 1
      by omega)) h5
  · have h2 := LapCost.bits_list_le (l := acc)
      (b := Brec (Params.ofN N) (lg N) D.2.1.2
        (Drw (Params.ofN N) D.2.2.1 D.2.2.2.1 D.2.2.2.2)) fun x hx => by
      have hm := LapCost.bits_nat_le (lt_of_lt_of_le (hacc x hx).1 (LapCost.lt_two_pow_lg _).le)
      have := bits_rec_le D.1 hNL (hacc x hx).2
      show Sized.bits x.1 + Sized.bits x.2 ≤ _; unfold Brec; omega
    rw [ha] at h2
    exact le_trans (by exact_mod_cast h2) h6

/-- The trial's hypotheses for `P = Params.ofN N` from `Step3HypAll` and the descent trees'
bounds (`descentTreeC_tb` under `DescHyp`, `descentTreeC_sb_of_descHypBox` under `DescHypAll`,
`allOut_descentTreeC_split`). -/
theorem trialHyp_ofN (prim : Primitives) [StatedStepCosts prim.C] {N : ℕ}
    (hNt : Classical.choose (DescCtx.descentTreeC_tb prim) ≤ N)
    (hNs : Classical.choose (DescCtx.descentTreeC_sb_of_descHypBox prim) ≤ N) (hSS : SSIn N)
    (D : SetupData (Params.ofN N)) (hD : Step3HypAll D) (fac : ℕ → Comp (List (ℕ × ℕ)))
    {S₁ S₂ : ℝ≥0∞} {T : ℕ∞} (hfac : FacB fac N S₁ S₂ T) :
    TrialHyp prim D.1 fac S₁ S₂ T (lg N) ((Params.ofN N).Kch + 1) ⌈L13 N 0.1⌉₊
      (ENNReal.ofReal (L13 N 2.1) * (1 + S₂)) ((Params.ofN N).sqrtHalf : ℤ) D.2.2.1
      D.2.2.2.1 D.2.2.2.2 := by
  have htb := Classical.choose_spec (DescCtx.descentTreeC_tb prim)
  have hsb := Classical.choose_spec (DescCtx.descentTreeC_sb_of_descHypBox prim)
  have hP : (Params.ofN N).Spec := Params.ofN_spec N hSS.1
  have hXP : D.1.X.C.P = Params.ofN N := D.1.hP
  have hXN : D.1.X.C.N = N := by show D.1.C.P.N = N; rw [D.1.hP]; rfl
  have hN2 : 2 ≤ N := by have := hSS.1; unfold Nalg at this; omega
  have hNL : N < 2 ^ lg N := LapCost.lt_two_pow_lg N
  have hXS : D.1.X.C.P.Spec := by rw [hXP]; exact hP
  have hfacX : FacB fac D.1.X.C.N S₁ S₂ T := by rw [hXN]; exact hfac
  have hd : ∀ q, q.Prime → (Params.ofN N).Q0 / 2 < q → q ≤ (Params.ofN N).Q0 →
      (D.1.X.descentTreeC prim fac q).TSP D.1.X.DescHyp (ENNReal.ofReal (L13 N 2.1) * (1 + S₂))
        ((⌈L13 N 0.1⌉₊ : ℕ∞) + T) (fun o => ∀ t, o = .ok t → D.1.X.TreeOK t)
        (fun o => (∀ t, o = .ok t → D.1.X.TreeOKAll t) ∧ DSplitP (Params.ofN N).N o) := by
    intro q hq hq1 hq2
    have hq1' : D.1.X.C.P.Q0 / 2 < q := by rw [hXP]; exact hq1
    have hq2' : q ≤ D.1.X.C.P.Q0 := by rw [hXP]; exact hq2
    have hs := hsb D.1.X hXS (by rw [hXN]; exact hNs) hD.desc.box fac S₁ S₂ T hfacX q hq hq1' hq2'
    have hsp : (D.1.X.descentTreeC prim fac q).AllOut (DSplitP (Params.ofN N).N) := by
      have := D.1.X.allOut_descentTreeC_split prim fac q
      rw [hXP] at this; exact this
    rw [hXN] at hs
    refine ⟨fun hDH => ?_, hs.and_allOut hsp⟩
    have ht := htb D.1.X hXS (by rw [hXN]; exact hNt) hDH fac S₁ S₂ T hfacX q hq hq1' hq2'
    rw [hXN] at ht
    exact ht.and_aeOut (Comp.aeOut_of_allOut fun ω v hv => ⟨hs.allOut ω v hv, hsp ω v hv⟩)
  have hcf : ∀ ι i, (D.1.X.cf ι i).natAbs < 2 ^ lg N := by
    intro ι i
    unfold DescCtx.cf
    split
    · exact lt_of_le_of_lt (hD.coeff_le ι _) hNL
    · simpa using Nat.one_le_two_pow
  have hcd : ∀ ι, (Phase.cdS D.1 ι).natAbs < 2 ^ lg N := fun ι =>
    lt_of_le_of_lt (hD.coeff_le ι _) hNL
  have hch : ∀ ι j, (Phase.chars D.1 ι j).1 < 2 ^ ((Params.ofN N).Kch + 1) ∧
      (Phase.chars D.1 ι j).2 < 2 ^ ((Params.ofN N).Kch + 1) := by
    intro ι j
    have h := hD.ch_le ι j
    have : (Params.ofN N).xch < 2 ^ ((Params.ofN N).Kch + 1) := by
      show 2 ^ (Params.ofN N).Kch < _; rw [pow_succ]; have := Nat.one_le_two_pow
        (n := (Params.ofN N).Kch); omega
    exact ⟨lt_of_le_of_lt h.1 this, lt_of_le_of_lt h.2 this⟩
  exact ⟨hfac, hN2, hNL, le_rfl, rfl, hd, hcf, hcd, lt_of_le_of_lt hD.g₀_le hNL,
    lt_of_le_of_lt hD.g₁_le hNL, fun p hp => lt_of_le_of_lt (hD.ps_le p hp) hNL,
    fun e he => lt_of_le_of_lt (hD.fb_le e (List.mem_append_left _ he)) hNL,
    fun e he => lt_of_le_of_lt (hD.fb_le e (List.mem_append_right _ he)) hNL, hch⟩

/-- The bits of a sealed `z_m` (`< 2^{C lg N + 1}`, the §2.1 uniform draw) are at most
`⌈L_N(1/3, 0.1)⌉` for large `N`: `C lg N + 1 ≤ (2C + 1)(ln N + 1) ≤ L_N(1/3, 0.1)`. -/
theorem ev_zbits (C : ℕ) : ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → C * lg N + 1 ≤ ⌈L13 N 0.1⌉₊ := by
  obtain ⟨N₀, h⟩ := Filter.eventually_atTop.1
    (polylog_le_L13 (2 * C + 1) 1 (show (0 : ℝ) < 0.1 by norm_num))
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have h1 := h N (le_of_max_le_left hN)
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hlg := lg_le_log N hN1
  have hl2 : (1 / 2 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
  have hlN : 0 ≤ log (N : ℝ) := log_nonneg (by exact_mod_cast hN1)
  have hdiv : log (N : ℝ) / log 2 ≤ 2 * log N := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have key : ((C * lg N + 1 : ℕ) : ℝ) ≤ L13 N 0.1 := by
    push_cast
    have : (C : ℝ) * lg N ≤ C * (2 * log N + 1) := mul_le_mul_of_nonneg_left (by linarith) hC0
    have h1' : (2 * (C : ℝ) + 1) * (log N + 1) ^ 1 ≤ L13 N 0.1 := h1
    nlinarith
  exact Nat.cast_le.1 (key.trans (Nat.le_ceil _))

/-- **Step 3, expected time and worst-case space together** (PDF pp. 47, 49). -/
theorem step3C_tsp (prim : Primitives) [StatedStepCosts prim.C] : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N →
    SSIn N → ∀ (D : SetupData (Params.ofN N)), Step3HypAll D →
    ∀ (fac : ℕ → Comp (List (ℕ × ℕ))) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞), FacB fac N S₁ S₂ T →
    (PhaseC.step3C prim fac D).TSP D.1.X.DescHyp
      (ENNReal.ofReal (L13 N 40) + ENNReal.ofReal (L13 N 21.2) * S₁ +
        ENNReal.ofReal (L13 N 23.3) * S₂)
      ((⌈L13 N 37.3⌉₊ : ℕ∞) + T) (LoopA D.1) (Step3OutAll D) := by
  obtain ⟨N₀, hnum⟩ := collect_cost_numeric prim
  obtain ⟨N₇, hz7⟩ := ev_zbits prim.C
  refine ⟨max (max (max (Classical.choose (DescCtx.descentTreeC_tb prim))
    (Classical.choose (DescCtx.descentTreeC_sb_of_descHypBox prim))) N₀) N₇,
    fun N hN' hSS D hD fac S₁ S₂ T hfac => ?_⟩
  have h7 := hz7 N (le_of_max_le_right hN')
  have hN := le_of_max_le_left hN'
  have hTH := trialHyp_ofN prim (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN) hSS D hD fac hfac
  have h3 := tsp_step3C prim fac D hTH
  have hDr : Drw (Params.ofN N) D.2.2.1 D.2.2.2.1 D.2.2.2.2 ≤ D.2.1.1 := by
    rw [hD.rtot]; unfold Drw; omega
  obtain ⟨ha, n1, n2, n3, n4, n5, n6⟩ := hnum N (le_trans (le_max_right _ _) hN) hSS.1
    D.2.1.1 D.2.1.2 _ hDr hD.rtot_le hD.mcap_le
  refine h3.mono id ?_ ?_ (fun _ _ h => h) fun st hst => ?_
  · rw [eTr_eq]
    exact ennreal_time_bound (ts := (lg N + 3) * (3 * (prim.C * (2 * lg N + 2) ^ 2)))
      (M := D.2.1.2) (natp := natTr prim.C (Params.ofN N) (lg N) ((Params.ofN N).Kch + 1)
        (Drw (Params.ofN N) D.2.2.1 D.2.2.2.1 D.2.2.2.2)) (r0 := (Params.ofN N).r0)
      ha n1 n2 n3 S₁ S₂
  · exact add_le_add (Nat.cast_le.2 (Nat.cast_le.1 (le_trans n4 (Nat.le_ceil _)))) le_rfl
  · exact step3OutAll_of_S3I prim D hD hst n5 n6 h7

/-- **Step 3, expected time** (PDF p. 49, Step 4 of the proof of Theorem 1.1): "Step 3
(smooth-ratio calls): At most `M_cap ≤ L_N(1/3, 21.15)` iterations, each calling `Factor` on at
most two integers in `[2, ⌊½√N⌋]`" (`L_N(1/3, 21.2) S₁`); "Step 3 (descent trees): At most
`2r₀M_cap` calls to `DescentTree`" (`2r₀ M_cap L_N(1/3, 2.1)(1 + S₂) ≤ L_N(1/3, 23.3)(1 + S₂)`);
the rest of every trial, the parity vector's `D_row` coordinates included, is at most
`L_N(1/3, 18.5)` per trial, `L_N(1/3, 40)` in all. -/
theorem step3C_tb (prim : Primitives) [StatedStepCosts prim.C] : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
    ∀ (D : SetupData (Params.ofN N)), Step3Hyp D →
    ∀ (fac : ℕ → Comp (List (ℕ × ℕ))) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞), FacB fac N S₁ S₂ T →
    (PhaseC.step3C prim fac D).TB
      (ENNReal.ofReal (L13 N 40) + ENNReal.ofReal (L13 N 21.2) * S₁ +
        ENNReal.ofReal (L13 N 23.3) * S₂)
      (Step3Out D) := by
  obtain ⟨N₁, h⟩ := step3C_tsp prim
  exact ⟨N₁, fun N hN hSS D hD fac S₁ S₂ T hfac =>
    ((h N hN hSS D hD.1 fac S₁ S₂ T hfac).1 hD.2).mono le_rfl fun _ hx => ⟨hx.2, hx.1⟩⟩

/-- **Step 3, worst-case space** (PDF p. 47, Step 2 of the proof of Theorem 1.1): "Step 3 stores
at most `R_tot ≤ L_N(1/3, 18.1)` accepted relations, each carrying `O(R_tot ln N)` bits of parity
data and the `2r₀` descent outputs, totaling … `≤ L_N(1/3, 37)` bits. Each `DescentTree` call
uses stack depth `≤ ⌈J/2⌉` with `O(ln N)` bits per frame, overwritten between calls. … every
recursive call `Factor(M)` satisfies `2 ≤ M ≤ ⌊½√N⌋` and reuses a single recursive tape segment"
(the one `+ T`). -/
theorem step3C_sb (prim : Primitives) [StatedStepCosts prim.C] : ∃ N₁ : ℕ, ∀ N, N₁ ≤ N → SSIn N →
    ∀ (D : SetupData (Params.ofN N)), Step3HypAll D →
    ∀ (fac : ℕ → Comp (List (ℕ × ℕ))) (S₁ S₂ : ℝ≥0∞) (T : ℕ∞), FacB fac N S₁ S₂ T →
    (PhaseC.step3C prim fac D).SB ((⌈L13 N 37.3⌉₊ : ℕ∞) + T) (Step3OutAll D) := by
  obtain ⟨N₁, h⟩ := step3C_tsp prim
  exact ⟨N₁, fun N hN hSS D hD fac S₁ S₂ T hfac => (h N hN hSS D hD fac S₁ S₂ T hfac).2⟩

end IntegerFactorization
