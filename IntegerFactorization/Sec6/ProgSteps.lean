import IntegerFactorization.Sec6.Step3
import IntegerFactorization.Sec6.ProgLaw

/-!
# `step_6_1` and `step_6_3` from the per-procedure program laws

`Sec6/Machine.lean` states `step_6_1` and `step_6_3` upstream of `Sec6/ProgLaw.lean`, so they cannot
be proved there. This file (downstream of both `ProgLaw` and `Step3`) proves them from the
per-procedure laws `factorP_lawSpec`, `phaseP_lawSpec` and the abstract `0.36` result, under the
names `step_6_1_of_laws` and `step_6_3_of_laws` with the same statements.
-/

namespace IntegerFactorization

open Model Real IntegerFactorization.Phase
open scoped ENNReal

/-! ### Coin-prefix dependence of `exec` -/

theorem exec_prefix (procs : List Stmt) : ∀ (f : ℕ) (s : Stmt) (fr : Frame) (pos : ℕ)
    (o : Outcome) (ω ω' : ℕ → Bool), exec procs ω f s fr pos = some o →
    (∀ k, k < o.pos → ω' k = ω k) → pos ≤ o.pos ∧ exec procs ω' f s fr pos = some o := by
  intro f
  induction f with
  | zero => intro s fr pos o ω ω' h; simp [exec] at h
  | succ f ih =>
    intro s fr pos o ω ω' h hω
    cases s with
    | skip => simp only [exec, Option.some.injEq] at h; subst h; exact ⟨le_rfl, by simp [exec]⟩
    | assign x e =>
      simp only [exec, Option.some.injEq] at h; subst h; exact ⟨le_rfl, by simp [exec]⟩
    | set a i e =>
      simp only [exec, Option.some.injEq] at h; subst h; exact ⟨le_rfl, by simp [exec]⟩
    | push a e =>
      simp only [exec, Option.some.injEq] at h; subst h; exact ⟨le_rfl, by simp [exec]⟩
    | pop a => simp only [exec, Option.some.injEq] at h; subst h; exact ⟨le_rfl, by simp [exec]⟩
    | clear a =>
      simp only [exec, Option.some.injEq] at h; subst h; exact ⟨le_rfl, by simp [exec]⟩
    | primeTest x e =>
      simp only [exec, Option.some.injEq] at h; subst h; exact ⟨le_rfl, by simp [exec]⟩
    | coin x =>
      simp only [exec, Option.some.injEq] at h; subst h
      have := hω pos (by simp)
      exact ⟨Nat.le_succ _, by simp [exec, this]⟩
    | seq s t =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨o₁, h₁, o₂, h₂, h₃⟩ := h
      have h₃' := Option.some.inj h₃; subst h₃'
      obtain ⟨hp₂, e₂⟩ := ih t o₁.fr o₁.pos o₂ ω ω' h₂ hω
      obtain ⟨hp₁, e₁⟩ := ih s fr pos o₁ ω ω' h₁
        fun k hk => hω k (lt_of_lt_of_le hk hp₂)
      refine ⟨le_trans hp₁ hp₂, ?_⟩
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff]
      exact ⟨o₁, e₁, o₂, e₂, rfl⟩
    | ite c s t =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨o₁, h₁, h₃⟩ := h
      have h₃' := Option.some.inj h₃; subst h₃'
      obtain ⟨hp₁, e₁⟩ := ih _ fr pos o₁ ω ω' h₁ hω
      refine ⟨hp₁, ?_⟩
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff]
      exact ⟨o₁, e₁, rfl⟩
    | «while» c body =>
      simp only [exec] at h
      split_ifs at h with hc
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
        obtain ⟨o₁, h₁, o₂, h₂, h₃⟩ := h
        have h₃' := Option.some.inj h₃; subst h₃'
        obtain ⟨hp₂, e₂⟩ := ih _ o₁.fr o₁.pos o₂ ω ω' h₂ hω
        obtain ⟨hp₁, e₁⟩ := ih body fr pos o₁ ω ω' h₁
          fun k hk => hω k (lt_of_lt_of_le hk hp₂)
        refine ⟨le_trans hp₁ hp₂, ?_⟩
        simp only [exec, if_pos hc, Option.bind_eq_bind, Option.bind_eq_some_iff]
        exact ⟨o₁, e₁, o₂, e₂, rfl⟩
      · have h₃' := Option.some.inj h; subst h₃'
        exact ⟨le_rfl, by simp only [exec, if_neg hc]⟩
    | call p args arrArgs rets arrRets =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨o₁, h₁, h₃⟩ := h
      have h₃' := Option.some.inj h₃; subst h₃'
      obtain ⟨hp₁, e₁⟩ := ih _ _ pos o₁ ω ω' h₁ hω
      refine ⟨hp₁, ?_⟩
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff]
      exact ⟨o₁, e₁, rfl⟩

/-! ### Positivity of coin cylinders -/

theorem coinMeasure_cylinder_pos (ω : ℕ → Bool) (n : ℕ) :
    0 < coinMeasure {ω' | ∀ k, k < n → ω' k = ω k} := by
  have hset : {ω' : ℕ → Bool | ∀ k, k < n → ω' k = ω k} =
      MeasureTheory.cylinder (Finset.range n)
        ({fun i : Finset.range n => ω i} : Set (∀ _ : Finset.range n, Bool)) := by
    ext ω'
    simp only [Set.mem_setOf_eq, MeasureTheory.cylinder, Set.mem_preimage, Set.mem_singleton_iff,
      funext_iff, Finset.restrict, Subtype.forall, Finset.mem_range]
  rw [hset]
  refine lt_of_lt_of_eq ?_ (MeasureTheory.Measure.infinitePi_cylinder
    (μ := fun _ : ℕ => ProbabilityTheory.bernoulliMeasure true false
      (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval))
    (measurableSet_singleton _)).symm
  rw [MeasureTheory.Measure.pi_singleton]
  rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  classical
  rw [ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton _)]
  cases ω i <;> simp [unitInterval.toNNReal, unitInterval.symm]
  all_goals
    apply ENNReal.coe_ne_zero.2
    intro h
    have := congrArg Subtype.val h
    norm_num at this

/-! ### Runs from the canonical outcome -/

theorem execRun_some {procs : List Stmt} {ω : ℕ → Bool} {s : Stmt} {fr : Frame} {pos : ℕ}
    {o : Outcome} (h : execRun procs ω s fr pos = some o) :
    ∃ f, exec procs ω f s fr pos = some o := by
  classical
  unfold execRun at h
  split_ifs at h with hh
  exact ⟨Nat.find hh, h⟩

theorem run_of_exec (p : Prog) (input : List ℤ) (ω : ℕ → Bool) {f : ℕ} {o : Outcome}
    (h : exec p.procs ω f (p.procs.getD p.main .skip) ⟨input, []⟩ 0 = some o) :
    p.run input ω = some ⟨o.fr.getAr 0, o.time, o.space⟩ := by
  classical
  have hf : (p.runFuel input ω f).isSome := by
    simp only [Prog.runFuel, h, Option.map_some, Option.isSome_some]
  have hH : p.Halts input ω := ⟨f, hf⟩
  unfold Prog.run
  rw [dif_pos hH]
  obtain ⟨o₀, ho₀⟩ := Option.isSome_iff_exists.1 (Nat.find_spec hH)
  have hle := Nat.find_min' hH hf
  simp only [Prog.runFuel, Option.map_eq_some_iff] at ho₀
  obtain ⟨o₁, h₁, -⟩ := ho₀
  have := exec_mono p.procs ω _ h₁ hle
  rw [h] at this
  obtain rfl := Option.some.inj this
  simp only [Prog.runFuel, h₁, Option.map_some]

theorem prob_eq_zero_of_forall {α : Type} {d : Dist α} {P : α → Prop}
    (h : ∀ x ∈ d.atoms, ¬ P x.2) : d.prob P = 0 := by
  classical
  unfold Dist.prob Dist.expect
  refine List.sum_eq_zero fun a ha => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  simp [h x hx]

/-! ### `step_6_1` -/

/-- **T6.1** from the program law `factorP_lawSpec`: finite worst-case space forces every coin
sequence to halt, and the bad outputs form an open (cylinder-union) null set, hence are empty. -/
theorem step_6_1_of_laws (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∀ N : ℕ, 2 ≤ N → ∀ ω, ∃ r, (factorProgram pp).factorP.run [(N : ℤ)] ω = some r ∧
      encodeOut r.out = encodeFactorization N := by
  classical
  intro N hN ω₀
  obtain ⟨d, T, S, hS, hL, hAll⟩ := factorP_lawSpec pp K hpp N hN
  set p := (factorProgram pp).factorP with hp
  have hhalt : ∀ ω, ∃ o, execRun p.procs ω (p.procs.getD p.main .skip) ⟨[(N : ℤ)], []⟩ 0 =
      some o := by
    intro ω
    by_contra hno
    push Not at hno
    have hnone : execRun p.procs ω (p.procs.getD p.main .skip) ⟨[(N : ℤ)], []⟩ 0 = none := by
      cases h : execRun p.procs ω (p.procs.getD p.main .skip) ⟨[(N : ℤ)], []⟩ 0 with
      | none => rfl
      | some o => exact absurd h (hno o)
    have h2 : (⊤ : ℝ≥0∞) ≤ S := by
      calc (⊤ : ℝ≥0∞) = (outSpace p.procs ω (p.procs.getD p.main .skip) ⟨[(N : ℤ)], []⟩ 0 :
              ℝ≥0∞) := by
              unfold outSpace; rw [hnone]; simp
        _ ≤ ⨆ ω, (outSpace p.procs ω (p.procs.getD p.main .skip) ⟨[(N : ℤ)], []⟩ 0 : ℝ≥0∞) :=
            le_iSup (fun ω => (outSpace p.procs ω (p.procs.getD p.main .skip)
              ⟨[(N : ℤ)], []⟩ 0 : ℝ≥0∞)) ω
        _ ≤ S := hL.space_le
    exact absurd hS (not_lt.2 h2)
  obtain ⟨o, ho⟩ := hhalt ω₀
  obtain ⟨f, hf⟩ := execRun_some ho
  refine ⟨_, run_of_exec p _ ω₀ hf, ?_⟩
  by_contra hbad
  have hnull := hL.prob_eq fun x => encodeOut x ≠ encodeFactorization N
  rw [prob_eq_zero_of_forall (P := fun x => encodeOut x ≠ encodeFactorization N)
    fun x hx hne => hne (hAll x hx), ENNReal.ofReal_zero] at hnull
  have hsub : {ω' : ℕ → Bool | ∀ k, k < o.pos → ω' k = ω₀ k} ⊆
      {ω | ∃ o', execRun p.procs ω (p.procs.getD p.main .skip) ⟨[(N : ℤ)], []⟩ 0 = some o' ∧
        encodeOut (o'.fr.getAr 0) ≠ encodeFactorization N} := by
    intro ω' hω'
    obtain ⟨-, he⟩ := exec_prefix p.procs f _ _ 0 o ω₀ ω' hf hω'
    exact ⟨o, execRun_eq_of_exec he, hbad⟩
  exact absurd (MeasureTheory.measure_mono_null hsub hnull)
    (coinMeasure_cylinder_pos ω₀ o.pos).ne'

/-! ### `step_6_3` -/

/-- **T6.3** from `phaseP_lawSpec` and the `0.36` abstract result. -/
theorem step_6_3_of_laws (hC : ClassicalInputs) (pp : ParamProgs) (K : ℝ) (hpp : pp.Good K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Odd N → ¬ N.Prime → ¬ IsPrimePow N →
      (∀ p, p.Prime → p ∣ N → (pp.toParams N).B < p) →
      (1 / 3 : ℝ≥0∞) < (factorProgram pp).phaseP.prob [(N : ℤ)]
        {o | ∃ d : ℕ, o = [(d : ℤ)] ∧ 1 < d ∧ d < N ∧ d ∣ N} := by
  classical
  obtain ⟨N₁, h1⟩ := phaseP_lawSpec pp K hpp
  obtain ⟨N₂, h2⟩ := Phase.step_6_3_abstract_036 hC
  refine ⟨max (max N₁ N₂) (Nalg + 1), fun N hN hodd hnp hpp' hB => ?_⟩
  have hN₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNa : Nalg < N := by
    have key : ∀ M N' : ℕ, M + 1 ≤ N' → M < N' := fun M N' h => h
    exact key Nalg N (le_trans (le_max_right (max N₁ N₂) (Nalg + 1)) hN)
  have hSpec : (pp.toParams N).Spec := (hpp N hNa).1
  have : NeZero (pp.toParams N).N := ⟨by
    have := hSpec.four_le_N; omega⟩
  obtain ⟨palg, hpalg, fin, d, T, S, hsam, hadm, hlaw, -, hsucc⟩ := h1 N hN₁ hodd hnp hpp' hB
  have h36 := h2 (pp.toParams N) hSpec hN₂ hodd hnp hpp' hB palg hpalg fin hadm hsam
  have hprob : Prog.prob (factorProgram pp).phaseP [(N : ℤ)]
      {o | ∃ d : ℕ, o = [(d : ℤ)] ∧ 1 < d ∧ d < N ∧ d ∣ N} =
      ENNReal.ofReal (d.prob fun o => ∃ g : ℕ, o = [(g : ℤ)] ∧ Proper N g) := by
    have := probFr_eq_of_lawSpec hlaw {o | ∃ d : ℕ, o = [(d : ℤ)] ∧ 1 < d ∧ d < N ∧ d ∣ N}
    have e : (fun o : List ℤ => o ∈ {o : List ℤ | ∃ d : ℕ, o = [(d : ℤ)] ∧ 1 < d ∧ d < N ∧ d ∣ N})
        = fun o => ∃ g : ℕ, o = [(g : ℤ)] ∧ Proper N g := by
      funext o
      simp only [Set.mem_ofPred_eq, Proper, and_assoc]
    rw [e] at this
    exact this
  rw [hprob]
  have h13 : (1 / 3 : ℝ≥0∞) = ENNReal.ofReal (1 / 3) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [h13, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
  linarith only [h36, hsucc]

end IntegerFactorization
