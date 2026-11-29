import IntegerFactorization.Sec6.Step3DetC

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
satisfy `R ∧ R'` almost surely; and on every coin sequence `c` halts in space `≤ s` with an output
satisfying `R'`. The premise `p` carries an almost-sure fact about the values a continuation
receives (the trees' `TreeOK`), which the expected-time part may use and the worst-case part may
not. `TSP.bind` and `tsp_iterate` compose it along `bind` and the overwrite loop.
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

theorem tsp_pure' {a : α} {p : Prop} {e : ℝ≥0∞} {s : ℕ∞} {R R' : α → Prop} (h' : R' a)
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
    exact tsp_pure' (by simpa using hI') (by simp)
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

open _root_.IntegerFactorization.Comp Primitives Phase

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

theorem bits_nat_lt {a L : ℕ} (h : a < 2 ^ L) : Sized.bits a ≤ L + 1 := LapCost.bits_nat_le h

theorem Q0_le_N (P : Params) : P.Q0 ≤ P.N := Nat.findGreatest_le _

/-- The bit bound `⌈L_N(1/3, 0.1)⌉` of a returned tree (`TreeOKAll`). -/
noncomputable def Kt (P : Params) : ℕ := ⌈L13 P.N 0.1⌉₊

theorem bits_tree_le {t : TreeOut} (h : σ.X.TreeOKAll t) : Sized.bits t ≤ Kt P := by
  have hN : σ.X.C.N = P.N := by
    show σ.C.P.N = P.N; rw [σ.hP]
  have := h.2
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
theorem tsp_treesC (hfac : ∀ m, (fac m).Ok) {L : ℕ} {e_d : ℝ≥0∞} {s_d : ℕ∞}
    (hN : P.N < 2 ^ L)
    (hd : ∀ q, q.Prime → P.Q0 / 2 < q → q ≤ P.Q0 →
      (σ.X.descentTreeC prim fac q).TSP True e_d s_d
        (fun o => ∀ t, o = .ok t → σ.X.TreeOK t)
        (fun o => (∀ t, o = .ok t → σ.X.TreeOKAll t) ∧ DSplitP P.N o))
    (qs : List ℕ) (hqs : ∀ q ∈ qs, q.Prime ∧ P.Q0 / 2 < q ∧ q ≤ P.Q0) :
    (treesC prim σ fac qs).TSP True (qs.length * e_d)
      (s_d + ((qs.length + 3) * (Kt P + L + 4) : ℕ)) (TreesA σ) (TreesI σ qs.length) := by
  set K := Kt P
  set B := (qs.length + 3) * (K + L + 4)
  have hB3 : 3 * (K + L + 4) ≤ B := Nat.mul_le_mul_right _ (by omega)
  have hQ0 : P.Q0 < 2 ^ L := lt_of_le_of_lt (Q0_le_N P) hN
  have hbody_ok : ∀ q, (Comp.bindDC (σ.X.descentTreeC prim fac q) fun t =>
      Comp.pure (DOut.ok [(q, t)])).Ok := fun q =>
    Comp.ok_bindDC (σ.X.ok_descentTreeC prim hfac q) fun _ => Comp.ok_pure _
  have hs : ∀ q (st : DOut (List (ℕ × TreeOut))), (Comp.seqPass (fun q =>
      Comp.bindDC (σ.X.descentTreeC prim fac q) fun t => Comp.pure (DOut.ok [(q, t)])) q st).Meas :=
    fun q st => (Comp.ok_seqPass hbody_ok q st).1
  have hbitsT : ∀ (q : ℕ) (t : TreeOut), q ≤ P.Q0 → σ.X.TreeOKAll t →
      Sized.bits (q, t) ≤ L + 1 + K := fun q t hq ht => by
    have h1 := bits_nat_lt (lt_of_le_of_lt hq hQ0)
    have h2 := bits_tree_le σ ht
    show Sized.bits q + Sized.bits t ≤ _; omega
  have hcast : ∀ a : ℕ, a ≤ B → (a : ℕ∞) ≤ s_d + (B : ℕ∞) := fun a h =>
    le_trans (by exact_mod_cast h) le_add_self
  have hit := tsp_iterate hs (fun q => q.Prime ∧ P.Q0 / 2 < q ∧ q ≤ P.Q0)
    (fun _ st => TreesA σ st) (TreesI σ) e_d (s_d + (B : ℕ∞)) qs.length
    (fun n q st hq hn hst => by
      rcases st with _ | d | acc
      · refine ⟨0, ?_, tsp_pure' (treesI_fail σ _) fun _ => treesA_fail σ⟩
        rw [bits_dout_fail, add_zero]
        exact hcast 1 (by omega)
      · have hd' := hst.2 d rfl
        refine ⟨0, ?_, tsp_pure' (treesI_split σ _ hst.2) fun _ => treesA_split σ d⟩
        rw [bits_dout_split, add_zero]
        have := bits_nat_lt (lt_trans hd'.2.1 hN)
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
              (by rw [add_zero]; exact hsum)).mono (fun _ => trivial) le_rfl le_rfl
              (fun _ _ h => h) fun _ h => h
            · rcases o with _ | g | t <;> exact meas_pure _
            · rcases o with _ | g | t
              · rw [bits_dout_fail]; omega
              · rw [bits_dout_split]
                have := bits_nat_lt (lt_trans (ho.2 g rfl).2.1 hN); omega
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
              have := bits_nat_lt (lt_trans (ho.2 g rfl).2.1 hN); omega
            · rw [bits_dout_ok]
              obtain ⟨h1, h2⟩ := ho.1 r rfl
              have := LapCost.bits_list_le (l := r) (b := L + 1 + K) fun y hy =>
                hbitsT y.1 y.2 (by rw [(h2 y hy).1]; exact hq2) (h2 y hy).2
              rw [h1] at this; omega
          · rcases o with _ | g | r
            · exact tsp_pure (treesI_fail σ _) fun _ => treesA_fail σ
            · exact tsp_pure (treesI_split σ _ ho.2) fun _ => treesA_split σ g
            · obtain ⟨h1, h2⟩ := ho.1 r rfl
              refine tsp_pure ⟨fun acc' hacc' => ?_, fun _ h => by cases h⟩
                fun h acc' hacc' => ?_
              · cases hacc'
                refine ⟨by simp [hlen, h1], fun y hy => ?_⟩
                rcases List.mem_append.1 hy with hy | hy
                · exact hacc y hy
                · rw [(h2 y hy).1]; exact ⟨hq2, (h2 y hy).2⟩
              · cases hacc'
                intro y hy
                rcases List.mem_append.1 hy with hy | hy
                · exact h.1 acc rfl y hy
                · exact h.2 r rfl y hy)
    qs 0 (.ok []) hqs (by simp) ⟨fun acc h => by cases h; simp, fun _ h => by cases h⟩
  exact TSP.mono hit (fun _ => fun acc h => by cases h; simp) le_rfl le_rfl
    (fun _ _ h => h) fun _ h => by simpa using h

end PhaseC

end IntegerFactorization
