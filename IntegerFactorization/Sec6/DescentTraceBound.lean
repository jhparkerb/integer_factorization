import IntegerFactorization.Sec6.DescentTraceBase

/-!
# Lemma 4.6(1): the trace bookkeeping

Generic lemmas for proving statements of the form "every atom of a traced law has at most `n`
nodes and all its `Factor` arguments lie in `[2, T]`" by structural recursion over the
combinators of `Sec6/DescentTrace.lean`.
-/

namespace IntegerFactorization

open Real

namespace DTrace

/-- `Ok T n t`: the trace `t` visits at most `n` nodes and every `Factor` argument lies in
`[2, T]`. -/
def Ok (T : ℝ) (n : ℕ) (t : DTrace) : Prop :=
  t.nodes ≤ n ∧ ∀ m ∈ t.fargs, 2 ≤ m ∧ (m : ℝ) ≤ T

variable {T : ℝ} {a b : ℕ} {s t : DTrace}

theorem Ok.mono (h : Ok T a t) (hab : a ≤ b) : Ok T b t := ⟨h.1.trans hab, h.2⟩

theorem ok_nil : Ok T 0 nil := ⟨le_rfl, fun m hm => by simp [DTrace.nil] at hm⟩

theorem ok_node : Ok T 1 node := ⟨le_rfl, fun m hm => by simp [DTrace.node] at hm⟩

theorem Ok.app (hs : Ok T a s) (ht : Ok T b t) : Ok T (a + b) (s.app t) := by
  have h1 := hs.1
  have h2 := ht.1
  refine ⟨by simp only [DTrace.app]; omega, ?_⟩
  intro m hm
  simp only [DTrace.app, List.mem_append] at hm
  exact hm.elim (hs.2 m) (ht.2 m)

theorem ok_fpos {m : ℤ} (h : 2 ≤ m → (m : ℝ) ≤ T) : Ok T 0 (fpos m) := by
  refine ⟨le_rfl, fun k hk => ?_⟩
  by_cases h2 : 2 ≤ m
  · simp only [fpos, h2, ite_true, List.mem_singleton] at hk
    subst hk
    have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg (by omega)
    refine ⟨by omega, ?_⟩
    have h' := h h2
    rw [← this] at h'
    exact_mod_cast h'
  · simp [fpos, h2] at hk

theorem ok_fposList {l : List ℤ} (h : ∀ m ∈ l, 2 ≤ m → (m : ℝ) ≤ T) : Ok T 0 (fposList l) := by
  induction l with
  | nil => exact ok_nil
  | cons x xs ih =>
    have := (ok_fpos (h x (by simp))).app (ih fun m hm => h m (by simp [hm]))
    simpa [fposList] using this

end DTrace

namespace DistT

variable {α β : Type} {T : ℝ} {a b : ℕ}

/-- Every atom of `d` has an `Ok T n` trace and a value satisfying `Q`. -/
def OkAll (T : ℝ) (n : ℕ) (Q : α → Prop) (d : DistT α) : Prop :=
  d.All fun x => DTrace.Ok T n x.2 ∧ Q x.1

theorem OkAll.mono {Q Q' : α → Prop} {d : DistT α} (h : OkAll T a Q d) (hab : a ≤ b)
    (hQ : ∀ x, Q x → Q' x) : OkAll T b Q' d :=
  fun x hx => ⟨(h x hx).1.mono hab, hQ _ (h x hx).2⟩

theorem okAll_ret {Q : α → Prop} {x : α} (h : Q x) : OkAll T 0 Q (ret x) :=
  Dist.all_pure ⟨DTrace.ok_nil, h⟩

theorem OkAll.log {Q : α → Prop} {d : DistT α} {t : DTrace} (ht : DTrace.Ok T a t)
    (h : OkAll T b Q d) : OkAll T (a + b) Q (log t d) := by
  intro z hz
  simp only [DistT.log, Dist.map, List.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨ht.app (h x hx).1, (h x hx).2⟩

theorem okAll_lift {Q : α → Prop} {d : Dist α} (h : d.All Q) : OkAll T 0 Q (lift d) := by
  intro z hz
  simp only [DistT.lift, Dist.map, List.mem_map] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨DTrace.ok_nil, h x hx⟩

theorem OkAll.ite {c : Prop} [Decidable c] {Q : α → Prop} {d₁ d₂ : DistT α}
    (h₁ : c → OkAll T a Q d₁) (h₂ : ¬ c → OkAll T a Q d₂) :
    OkAll T a Q (if c then d₁ else d₂) := Dist.all_ite h₁ h₂

theorem OkAll.bind {P : α → Prop} {Q : β → Prop} {d : DistT α} {f : α → DistT β}
    (hd : OkAll T a P d) (hf : ∀ y, P y → OkAll T b Q (f y)) :
    OkAll T (a + b) Q (DistT.bind d f) := by
  intro z hz
  simp only [DistT.bind, DistT.log, Dist.bind, Dist.map, List.mem_flatMap, List.mem_map] at hz
  obtain ⟨x, hx, y, ⟨y', hy', rfl⟩, rfl⟩ := hz
  have h1 := hd x hx
  have h2 := hf x.2.1 h1.2 y' hy'
  exact ⟨h1.1.app h2.1, h2.2⟩

theorem okAll_ret' {Q : α → Prop} {x : α} (h : Q x) : OkAll T a Q (ret x) :=
  (okAll_ret h).mono (Nat.zero_le _) fun _ h => h

end DistT

namespace DOut

variable {α β : Type} {T : ℝ} {a b : ℕ}

theorem okAll_bindDT {P : α → Prop} {Q : DOut β → Prop} {d : DistT (DOut α)}
    {f : α → DistT (DOut β)} (hQ : Q .fail ∧ ∀ g, Q (.split g))
    (hd : DistT.OkAll T a (fun r => ∀ v, r = .ok v → P v) d)
    (hf : ∀ v, P v → DistT.OkAll T b Q (f v)) : DistT.OkAll T (a + b) Q (bindDT d f) := by
  refine DistT.OkAll.bind hd fun y hy => ?_
  cases y with
  | fail => exact DistT.okAll_ret' hQ.1
  | split g => exact DistT.okAll_ret' (hQ.2 g)
  | ok v => exact hf v (hy v rfl)

theorem okAll_okTrue {γ : Type} {d : DistT (DOut γ)} (h : DistT.OkAll T a (fun _ => True) d) :
    DistT.OkAll T a (fun r => ∀ v, r = .ok v → True) d :=
  h.mono le_rfl fun _ _ _ _ => trivial

theorem okAll_seqListT {γ : Type} {l : List γ} {f : γ → DistT (DOut (List β))}
    (h : ∀ x ∈ l, DistT.OkAll T b (fun _ => True) (f x)) :
    DistT.OkAll T (l.length * b) (fun _ => True) (seqListT l f) := by
  induction l with
  | nil => exact DistT.okAll_ret' trivial
  | cons x xs ih =>
    have h1 := okAll_okTrue (h x (by simp))
    have h2 := okAll_okTrue (ih fun y hy => h y (by simp [hy]))
    have : DistT.OkAll T (b + (xs.length * b + 0)) (fun _ => True) (seqListT (x :: xs) f) := by
      unfold seqListT
      exact okAll_bindDT (P := fun _ => True) (Q := fun _ => True) ⟨trivial, fun _ => trivial⟩ h1
        fun r _ => okAll_bindDT (P := fun _ => True) (Q := fun _ => True)
          ⟨trivial, fun _ => trivial⟩ h2 fun rs _ => DistT.okAll_ret' trivial
    refine (this.mono ?_ fun _ h => h)
    simp [List.length_cons, Nat.add_mul]
    omega

end DOut

theorem okAll_trialLoopT {α : Type} {T : ℝ} {P : α → Prop} {tr : DistT (TrialStep α)}
    (h : DistT.OkAll T 0 (fun s => ∀ w, s = .accept w → P w) tr) (n : ℕ) :
    DistT.OkAll T 0 (fun r => ∀ w, r = .ok w → P w) (trialLoopT n tr) := by
  induction n with
  | zero => exact DistT.okAll_ret' (fun w hw => by cases hw)
  | succ n ih =>
    have := DistT.OkAll.bind (Q := fun r : DOut α => ∀ w, r = .ok w → P w) (b := 0) h
      (f := fun y => match y with
        | .skip => trialLoopT n tr
        | .fail => DistT.ret .fail
        | .split g => DistT.ret (.split g)
        | .accept a => DistT.ret (.ok a))
      fun y hy => by
        cases y with
        | skip => exact ih
        | fail => exact DistT.okAll_ret' (fun w hw => by cases hw)
        | split g => exact DistT.okAll_ret' (fun w hw => by cases hw)
        | accept a => exact DistT.okAll_ret' (fun w hw => by cases hw; exact hy a rfl)
    exact this

namespace DescCtx

variable (X : DescCtx) {T : ℝ} {a : ℕ}

theorem okAll_childGateT {β : Type} {p : ℕ} {w : ℤ × ℤ} {call : DistT (DOut β)}
    {Q : DOut β → Prop} (hQ : Q .fail ∧ ∀ g, Q (.split g)) (h : DistT.OkAll T a Q call) :
    DistT.OkAll T a Q (X.childGateT p w call) := by
  unfold childGateT
  dsimp only
  refine DistT.OkAll.ite (fun _ => DistT.okAll_ret' (hQ.2 _)) fun _ => ?_
  refine DistT.OkAll.ite (fun _ => DistT.okAll_ret' hQ.1) fun _ => ?_
  exact DistT.OkAll.ite (fun _ => DistT.okAll_ret' hQ.1) fun _ => h

end DescCtx

/-! ### The bound function and the child count -/

/-- `nodeBd L m = ∑_{r ≤ m} L^r`: the size of an `L`-ary tree of depth `m`. -/
def nodeBd (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => 1 + L * nodeBd L m

theorem nodeBd_pos (L m : ℕ) : 1 ≤ nodeBd L m := by
  cases m <;> simp [nodeBd]

theorem nodeBd_mono (L : ℕ) : Monotone (nodeBd L) := by
  refine monotone_nat_of_le_succ fun m => ?_
  induction m with
  | zero => simp [nodeBd]
  | succ m ih => simp only [nodeBd]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _

theorem nodeBd_lt_pow {L : ℕ} (hL : 2 ≤ L) (m : ℕ) : nodeBd L m + 1 ≤ L ^ (m + 1) := by
  induction m with
  | zero => simpa [nodeBd] using hL
  | succ m ih =>
    simp only [nodeBd, pow_succ] at ih ⊢
    nlinarith

theorem mem_childPrimes {n : ℤ} {lo hi : ℕ} {c : ℤ} {p : ℕ} :
    p ∈ DescCtx.childPrimes n lo hi c ↔ p ∈ Finset.Ioc lo hi ∧ p.Prime ∧ (p : ℤ) ∣ n ∧
      ¬ (p : ℤ) ∣ c ∧ Odd (n.natAbs.factorization p) := by
  classical
  unfold DescCtx.childPrimes
  rw [Finset.mem_sort, Finset.mem_filter]

theorem childPrimes_length_le (n : ℤ) (lo hi : ℕ) (c : ℤ) :
    (DescCtx.childPrimes n lo hi c).length ≤ n.natAbs.primeFactors.card := by
  classical
  unfold DescCtx.childPrimes
  rw [Finset.length_sort]
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨-, hpp, hpd, -, hodd⟩ := Finset.mem_filter.1 hp
  have hne : n.natAbs ≠ 0 := by
    intro h0
    rw [h0] at hodd
    simp at hodd
  exact Nat.mem_primeFactors.2 ⟨hpp, Int.natCast_dvd.1 hpd, hne⟩

theorem two_pow_card_primeFactors_le {n : ℕ} (hn : 0 < n) : 2 ^ n.primeFactors.card ≤ n := by
  calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ n.primeFactors, p :=
        Finset.prod_le_prod' fun p hp => (Nat.mem_primeFactors.1 hp).1.two_le
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem children_count_le {A B' : ℤ} (hA : 1 ≤ A) (hB : 1 ≤ B') {N : ℕ}
    (hN : A.natAbs * B'.natAbs ≤ N) (lo hi : ℕ) (c c' : ℤ) :
    (DescCtx.childPrimes A lo hi c).length + (DescCtx.childPrimes B' lo hi c').length ≤
      Nat.log 2 N := by
  have hA0 : 0 < A.natAbs := by omega
  have hB0 : 0 < B'.natAbs := by omega
  have h1 := childPrimes_length_le A lo hi c
  have h2 := childPrimes_length_le B' lo hi c'
  have h3 : 2 ^ (A.natAbs.primeFactors.card + B'.natAbs.primeFactors.card) ≤ N := by
    rw [pow_add]
    exact (Nat.mul_le_mul (two_pow_card_primeFactors_le hA0)
      (two_pow_card_primeFactors_le hB0)).trans hN
  exact (Nat.add_le_add h1 h2).trans (Nat.le_log_of_pow_le (by norm_num) h3)

/-! ### The trial steps -/

theorem Dist.all_uniform {α : Type} {s : Finset α} {Q : α → Prop} (h : ∀ a ∈ s, Q a) :
    (Dist.uniform s).All Q := by
  intro x hx
  simp only [Dist.uniform, List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact h a (Finset.mem_toList.1 ha)

namespace DescCtx

variable (X : DescCtx)

/-- A box point with both coordinates in `[0, Q]`. -/
def Small (Q : ℕ) (w : ℤ × ℤ) : Prop := 0 ≤ w.1 ∧ w.1 ≤ Q ∧ 0 ≤ w.2 ∧ w.2 ≤ Q

/-- The facts about the parameters and the polynomials that the trace bound uses (all proved
for large `N` in `descentTraceGood`). -/
structure TraceGood (T : ℝ) : Prop where
  J4 : 4 ≤ X.C.P.J
  ycap_le : ∀ j, X.C.P.ycap j ≤ X.C.P.Q0
  ladder : ∀ j p, j < X.C.P.J → X.C.P.B < p → p ≤ X.C.P.ycap j →
    ∃ j', j + 2 ≤ j' ∧ j' < X.C.P.J ∧ X.C.P.InBucket j' p
  bucket_eq : ∀ j q, j < X.C.P.J → X.C.P.InBucket j q → X.C.P.bucket q = j
  box : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → ∀ w ∈ X.C.P.Bq q, Small X.C.P.Q0 w
  Q0sq : ((X.C.P.Q0 * X.C.P.Q0 : ℕ) : ℝ) ≤ T
  fs_le : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → ∀ w ∈ X.C.P.Bq q, ∀ s, (X.fs s w : ℝ) ≤ T
  nrat_le : ∀ q₀, X.C.P.B < q₀ → q₀ ≤ X.C.P.Q0 → ∀ w ∈ X.C.P.Bq q₀,
    (((w.1 * (X.C.g₁ : ℤ) - w.2 * (X.C.g₀ : ℤ)) / (q₀ : ℤ) : ℤ) : ℝ) ≤ T

/-- What an accepted pair of a node trial satisfies. -/
def AccP (ι : Side) (q : ℕ) (w : ℤ × ℤ) : Prop :=
  w ∈ X.C.P.Bq q ∧ 1 ≤ X.fs ι w / q ∧ X.fs ι w / q ≤ (X.C.P.sqrtHalf : ℤ) ∧
    1 ≤ X.fs ι.other w ∧ X.fs ι.other w ≤ (X.C.P.sqrtHalf : ℤ)

theorem delta_le {T : ℝ} (hG : X.TraceGood T) {D : AncestorData} (t : Fin D.r) {w : ℤ × ℤ}
    (hw : Small X.C.P.Q0 w) (ha : Small X.C.P.Q0 (D.astar t)) :
    ((D.Δ t w : ℕ) : ℝ) ≤ T := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  obtain ⟨h5, h6, h7, h8⟩ := ha
  have e1 : (D.astar t).2 * w.1 ≤ (X.C.P.Q0 : ℤ) * X.C.P.Q0 := mul_le_mul h8 h2 h1 (by positivity)
  have e2 : (D.astar t).1 * w.2 ≤ (X.C.P.Q0 : ℤ) * X.C.P.Q0 := mul_le_mul h6 h4 h3 (by positivity)
  have e3 : 0 ≤ (D.astar t).2 * w.1 := mul_nonneg h7 h1
  have e4 : 0 ≤ (D.astar t).1 * w.2 := mul_nonneg h5 h3
  have : D.Δ t w ≤ X.C.P.Q0 * X.C.P.Q0 := by
    unfold AncestorData.Δ
    zify
    rw [abs_le]
    constructor <;> nlinarith
  exact le_trans (by exact_mod_cast this) hG.Q0sq

open Classical in
theorem okAll_nodeTrialT {T : ℝ} (hG : X.TraceGood T) (ι : Side) (j q rq : ℕ) (H : List HEntry)
    (hq1 : X.C.P.B < q) (hq2 : q ≤ X.C.P.Q0) (hH : ∀ e ∈ H, Small X.C.P.Q0 e.1) :
    DistT.OkAll T 0 (fun s => ∀ w, s = .accept w → X.AccP ι q w) (X.nodeTrialT ι j q rq H) := by
  unfold nodeTrialT
  dsimp only
  have hr : ∀ {s : TrialStep (ℤ × ℤ)}, (∀ w, s = .accept w → False) →
      DistT.OkAll T 0 (fun s => ∀ w, s = .accept w → X.AccP ι q w) (DistT.ret s) :=
    fun h => DistT.okAll_ret' (fun w hw => (h w hw).elim)
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun _ => ?_
  refine DistT.OkAll.bind (a := 0) (b := 0) (P := fun w => w ∈ X.C.P.latBox q rq)
    (DistT.okAll_lift (Dist.all_uniform fun a ha => ha)) fun w hw => ?_
  have hwB : w ∈ X.C.P.Bq q := (Finset.mem_filter.1 hw).1
  have hws := hG.box q hq1 hq2 w hwB
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun _ => ?_
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun _ => ?_
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun _ => ?_
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun hcond => ?_
  refine DistT.OkAll.log (a := 0) (b := 0) (DTrace.ok_fposList ?_) ?_
  · intro m hm hm2
    simp only [List.mem_map] at hm
    obtain ⟨t, -, rfl⟩ := hm
    have hD := X.delta_le hG t hws (hH _ (List.getElem_mem _))
    have h1 : (ancData q rq H).Δ' t w ≤ (ancData q rq H).Δ t w := Nat.div_le_self _ _
    have h2 : (((ancData q rq H).Δ' t w : ℕ) : ℝ) ≤ ((ancData q rq H).Δ t w : ℕ) := by
      exact_mod_cast h1
    rw [Int.cast_natCast]
    exact h2.trans hD
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun _ => ?_
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun hdvd => ?_
  have hdvd' : (q : ℤ) ∣ X.fs ι w := not_not.1 hdvd
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun hrange => ?_
  have hrange' := not_not.1 hrange
  obtain ⟨hr1, hr2, hr3, hr4⟩ := hrange'
  have hCle : X.fs ι w / q ≤ X.fs ι w := by
    have e := Int.mul_ediv_cancel' hdvd'
    have hq : (1 : ℤ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    nlinarith
  have hC1 : 2 ≤ X.fs ι w / q → ((X.fs ι w / q : ℤ) : ℝ) ≤ T := fun _ =>
    (Int.cast_le.2 hCle).trans (hG.fs_le q hq1 hq2 w hwB ι)
  have hC2 : 2 ≤ X.fs ι.other w → ((X.fs ι.other w : ℤ) : ℝ) ≤ T := fun _ =>
    hG.fs_le q hq1 hq2 w hwB ι.other
  refine DistT.OkAll.log (a := 0) (b := 0)
    (DTrace.Ok.app (DTrace.ok_fpos hC1) (DTrace.ok_fpos hC2)) ?_
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun _ => ?_
  refine DistT.okAll_lift (Dist.all_map fun b => ?_)
  cases b
  · intro w' hw'; cases hw'
  · intro w' hw'
    cases hw'
    exact ⟨hwB, hr1, hr2, hr3, hr4⟩

theorem Side.other_ne (ι : Side) : ι.other ≠ ι := by cases ι <;> simp [Side.other]

theorem Cside_self (ι : Side) (q : ℕ) (w : ℤ × ℤ) : X.Cside ι q w ι = X.fs ι w / q := by
  simp [Cside]

theorem Cside_other (ι : Side) (q : ℕ) (w : ℤ × ℤ) : X.Cside ι q w ι.other = X.fs ι.other w := by
  simp [Cside, Side.other_ne]

theorem sqrtHalf_mul_le (P : Params) : P.sqrtHalf * P.sqrtHalf ≤ P.N := by
  unfold Params.sqrtHalf
  exact (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)).trans (Nat.sqrt_le _)

/-- A node has at most `⌊log₂ N⌋` children. -/
theorem kids_length_le {ι : Side} {q : ℕ} {w : ℤ × ℤ} (h : X.AccP ι q w) (lo hi : ℕ) :
    ((childPrimes (X.Cside ι q w ι) lo hi (X.cds ι)).map fun p => (ι, p)).length +
      ((childPrimes (X.Cside ι q w ι.other) lo hi (X.cds ι.other)).map fun p =>
        (ι.other, p)).length ≤ Nat.log 2 X.C.P.N := by
  obtain ⟨-, h1, h2, h3, h4⟩ := h
  rw [X.Cside_self, X.Cside_other]
  simp only [List.length_map]
  have e1 : (X.fs ι w / q).natAbs ≤ X.C.P.sqrtHalf := by
    generalize X.fs ι w / (q : ℤ) = A at h1 h2
    omega
  have e2 : (X.fs ι.other w).natAbs ≤ X.C.P.sqrtHalf := by
    generalize X.fs ι.other w = A at h3 h4
    omega
  exact children_count_le (N := X.C.P.N) h1 h3 ((Nat.mul_le_mul e1 e2).trans (sqrtHalf_mul_le _))
    lo hi (X.cds ι) (X.cds ι.other)

open Classical in
theorem okAll_algNodeT {T : ℝ} (hG : X.TraceGood T) (fuel : ℕ) :
    ∀ (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ), X.C.P.B < q → q ≤ X.C.P.Q0 →
      (∀ e ∈ H, Small X.C.P.Q0 e.1) →
      DistT.OkAll T (nodeBd (Nat.log 2 X.C.P.N) ((X.C.P.J - X.C.P.bucket q) / 2))
        (fun _ => True) (X.algNodeT fuel ι q rq H σ) := by
  induction fuel with
  | zero => intro ι q rq H σ _ _ _; exact DistT.okAll_ret' trivial
  | succ fuel ih =>
    intro ι q rq H σ hq1 hq2 hH
    unfold algNodeT
    dsimp only
    set L := Nat.log 2 X.C.P.N with hL
    set m := (X.C.P.J - X.C.P.bucket q) / 2 with hm
    have hpos := nodeBd_pos L m
    refine (DistT.OkAll.log (a := 1) (b := nodeBd L m - 1) DTrace.ok_node ?_).mono (by omega)
      (fun _ h => h)
    refine DistT.OkAll.ite (fun _ => DistT.okAll_ret' trivial) fun _ => ?_
    refine DistT.OkAll.ite (fun _ => DistT.okAll_ret' trivial) fun _ => ?_
    refine DistT.OkAll.ite (fun _ => DistT.okAll_ret' trivial) fun _ => ?_
    refine (DOut.okAll_bindDT (P := X.AccP ι q) (Q := fun _ => True) (a := 0) (b := nodeBd L m - 1)
      ⟨trivial, fun _ => trivial⟩
      (okAll_trialLoopT (X.okAll_nodeTrialT hG ι _ q rq H hq1 hq2 hH) _) fun w hw => ?_).mono
      (by omega) fun _ h => h
    refine DistT.OkAll.ite (fun hj => ?_) fun _ => DistT.okAll_ret' trivial
    have hjJ : X.C.P.bucket q < X.C.P.J := by omega
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hb : nodeBd L m - 1 = L * nodeBd L m' := by rw [hm']; simp [nodeBd]
    rw [hb]
    refine (DOut.okAll_bindDT (P := fun _ => True) (Q := fun _ => True) (a := L * nodeBd L m')
      (b := 0) ⟨trivial, fun _ => trivial⟩ (DOut.okAll_okTrue ?_)
      fun rs _ => DistT.okAll_ret' trivial).mono (by omega) fun _ h => h
    refine (DOut.okAll_seqListT (b := nodeBd L m') ?_).mono
      (Nat.mul_le_mul_right _ (by rw [List.length_append]; exact X.kids_length_le hw _ _))
      fun _ h => h
    intro k hk
    have hkp : X.C.P.B < k.2 ∧ k.2 ≤ X.C.P.ycap (X.C.P.bucket q) := by
      simp only [List.mem_append, List.mem_map] at hk
      rcases hk with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
        simpa [Finset.mem_Ioc] using (mem_childPrimes.1 hp).1
    obtain ⟨j', hj2, hjJ', hbk⟩ := hG.ladder _ k.2 hjJ hkp.1 hkp.2
    have hbeq := hG.bucket_eq j' k.2 hjJ' hbk
    refine X.okAll_childGateT ⟨trivial, fun _ => trivial⟩
      ((ih k.1 k.2 _ _ _ hkp.1 (hkp.2.trans (hG.ycap_le _)) ?_).mono (nodeBd_mono L ?_)
        fun _ h => h)
    · intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hH e he
      · exact hG.box q hq1 hq2 w hw.1
    · rw [hbeq]; omega

/-- What an accepted root trial satisfies. -/
def AccRoot (q₀ : ℕ) (x : (ℤ × ℤ) × ℤ) : Prop :=
  x.1 ∈ X.C.P.Bq q₀ ∧ 1 ≤ X.fs .one x.1 ∧ X.fs .one x.1 ≤ (X.C.P.sqrtHalf : ℤ)

open Classical in
theorem okAll_rootTrialT {T : ℝ} (hG : X.TraceGood T) (q₀ : ℕ) (hq1 : X.C.P.B < q₀)
    (hq2 : q₀ ≤ X.C.P.Q0) :
    DistT.OkAll T 0 (fun s => ∀ x, s = .accept x → X.AccRoot q₀ x) (X.rootTrialT q₀) := by
  have hr : ∀ {s : TrialStep ((ℤ × ℤ) × ℤ)}, (∀ x, s = .accept x → False) →
      DistT.OkAll T 0 (fun s => ∀ x, s = .accept x → X.AccRoot q₀ x) (DistT.ret s) :=
    fun h => DistT.okAll_ret' (fun w hw => (h w hw).elim)
  unfold rootTrialT
  dsimp only
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun _ => ?_
  refine DistT.OkAll.bind (a := 0) (b := 0)
    (P := fun w => w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀))
    (DistT.okAll_lift (Dist.all_uniform fun a ha => ha)) fun w hw => ?_
  have hwB : w ∈ X.C.P.Bq q₀ := (Finset.mem_filter.1 hw).1
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun _ => ?_
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun _ => ?_
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun _ => ?_
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun hrange => ?_
  obtain ⟨-, -, hn1, hn2, -⟩ := not_not.1 hrange
  have hf1 : 2 ≤ X.fs .one w → ((X.fs .one w : ℤ) : ℝ) ≤ T := fun _ =>
    hG.fs_le q₀ hq1 hq2 w hwB .one
  have hf2 : 2 ≤ (w.1 * (X.C.g₁ : ℤ) - w.2 * (X.C.g₀ : ℤ)) / (q₀ : ℤ) →
      (((w.1 * (X.C.g₁ : ℤ) - w.2 * (X.C.g₀ : ℤ)) / (q₀ : ℤ) : ℤ) : ℝ) ≤ T := fun _ =>
    hG.nrat_le q₀ hq1 hq2 w hwB
  refine DistT.OkAll.log (a := 0) (b := 0) (DTrace.Ok.app (DTrace.ok_fpos hf2)
    (DTrace.ok_fpos hf1)) ?_
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun _ => ?_
  refine DistT.OkAll.ite (fun _ => hr fun w hw => by cases hw) fun _ => ?_
  refine DistT.okAll_lift (Dist.all_map fun b => ?_)
  cases b
  · intro w' hw'; cases hw'
  · intro w' hw'
    cases hw'
    exact ⟨hwB, hn1, hn2⟩

theorem root_kids_length_le {A : ℤ} (h1 : 1 ≤ A) (h2 : A ≤ (X.C.P.sqrtHalf : ℤ)) (lo hi : ℕ)
    (c : ℤ) : (childPrimes A lo hi c).length ≤ Nat.log 2 X.C.P.N := by
  have hA : 0 < A.natAbs := by omega
  have hle : A.natAbs ≤ X.C.P.N := by
    have : X.C.P.sqrtHalf ≤ X.C.P.N :=
      (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
    omega
  exact (childPrimes_length_le A lo hi c).trans
    (Nat.le_log_of_pow_le (by norm_num) ((two_pow_card_primeFactors_le hA).trans hle))

open Classical in
theorem okAll_descentTreeT {T : ℝ} (hG : X.TraceGood T) (q₀ : ℕ) (hq1 : X.C.P.B < q₀)
    (hq2 : q₀ ≤ X.C.P.Q0) :
    DistT.OkAll T (nodeBd (Nat.log 2 X.C.P.N) (X.C.P.J / 2)) (fun _ => True)
      (X.descentTreeT q₀) := by
  unfold descentTreeT
  dsimp only
  set L := Nat.log 2 X.C.P.N with hL
  have hJ := hG.J4
  have hb : nodeBd L (X.C.P.J / 2) = 1 + L * nodeBd L ((X.C.P.J - 2) / 2) := by
    rw [show X.C.P.J / 2 = (X.C.P.J - 2) / 2 + 1 by omega]; rfl
  rw [hb]
  refine DistT.OkAll.log (a := 1) (b := L * nodeBd L ((X.C.P.J - 2) / 2)) DTrace.ok_node ?_
  refine DistT.OkAll.ite (fun _ => DistT.okAll_ret' trivial) fun _ => ?_
  refine (DOut.okAll_bindDT (P := X.AccRoot q₀) (Q := fun _ => True) (a := 0)
    (b := L * nodeBd L ((X.C.P.J - 2) / 2)) ⟨trivial, fun _ => trivial⟩
    (okAll_trialLoopT (X.okAll_rootTrialT hG q₀ hq1 hq2) _) fun x hx => ?_).mono (by omega)
    fun _ h => h
  obtain ⟨hxB, hx1, hx2⟩ := hx
  have hf : 2 ≤ X.fs .two x.1 → ((X.fs .two x.1 : ℤ) : ℝ) ≤ T := fun _ =>
    hG.fs_le q₀ hq1 hq2 x.1 hxB .two
  refine (DistT.OkAll.log (a := 0) (b := L * nodeBd L ((X.C.P.J - 2) / 2))
    (DTrace.ok_fpos hf) ?_).mono (by omega) fun _ h => h
  refine (DOut.okAll_bindDT (P := fun _ => True) (Q := fun _ => True)
    (a := L * nodeBd L ((X.C.P.J - 2) / 2)) (b := 0) ⟨trivial, fun _ => trivial⟩
    (DOut.okAll_okTrue ?_) fun rs _ => DistT.okAll_ret' trivial).mono (by omega) fun _ h => h
  refine (DOut.okAll_seqListT (b := nodeBd L ((X.C.P.J - 2) / 2)) ?_).mono
    (Nat.mul_le_mul_right _ (X.root_kids_length_le hx1 hx2 _ _ _)) fun _ h => h
  intro p hp
  have hpp := (mem_childPrimes.1 hp).1
  rw [Finset.mem_Ioc] at hpp
  have hY2 : X.C.P.Y 2 = X.C.P.ycap 0 := by
    unfold Params.ycap; rw [show min (0 + 2) X.C.P.J = 2 by omega]
  obtain ⟨j', hj2, hjJ', hbk⟩ := hG.ladder 0 p (by omega) hpp.1 (hY2 ▸ hpp.2)
  have hbeq := hG.bucket_eq j' p hjJ' hbk
  refine X.okAll_childGateT ⟨trivial, fun _ => trivial⟩
    ((okAll_algNodeT X hG _ _ _ _ _ _ hpp.1 (hpp.2.trans (hY2 ▸ hG.ycap_le 0)) ?_).mono
      (nodeBd_mono L ?_) fun _ h => h)
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    exact hG.box q₀ hq1 hq2 _ hxB
  · rw [hbeq]; omega

end DescCtx

end IntegerFactorization
