import IntegerFactorization.Sec6.DescentLawFor

/-!
# The law of the sampler `unif` (program-semantics work, Sec. 6)

`FP.unifS` from the frame `⟨[K, cap], []⟩` (`1 ≤ K`) realizes the capped uniform draw: the
output array is `[x]` with `x` uniform on `[0, K)` after at most `cap` attempts of
`nb = size (K - 1)` coins each, `[]` otherwise (`unifOut`). The proof: the loop computing `nb`
is deterministic (`lawEx_nbLoop`); the attempt loop is `lawEx_while_fin` on the finite state
space `US`, whose bounded iterate is computed against `unifGo` (`iter_us`).
-/

namespace IntegerFactorization.Model

open scoped ENNReal
open IntegerFactorization

theorem size_div_two (t : ℕ) : Nat.size (t / 2) = Nat.size t - 1 := by
  have key : ∀ n, Nat.size (t / 2) ≤ n ↔ Nat.size t ≤ n + 1 := fun n => by
    rw [Nat.size_le, Nat.size_le, Nat.div_lt_iff_lt_mul (by norm_num), pow_succ]
  apply le_antisymm
  · have := (key (Nat.size t - 1)).2
    by_cases h : Nat.size t = 0
    · have ht : t = 0 := Nat.size_eq_zero.1 h
      subst ht
      simp
    · exact this (by omega)
  · have := (key (Nat.size (t / 2))).1 le_rfl
    omega

/-! ### The loop computing `nb = size (K - 1)` -/

def nbRepr (K cap : ℤ) (a : ℕ × ℕ) : Frame := ⟨[K, cap, (a.2 : ℤ), (a.1 : ℤ)], []⟩

noncomputable def nbStep (a : ℕ × ℕ) : Dist (ℕ × ℕ) := Dist.pure (a.1 / 2, a.2 + 1)

theorem nbGuard_ne (K cap : ℤ) (a : ℕ × ℕ) :
    evalE (nbRepr K cap a) (.lt (.const 0) (.var 3)) ≠ 0 ↔ 0 < a.1 := by
  simp [evalE, nbRepr, Frame.getSc]

theorem iter_nbStep (K cap : ℤ) : ∀ (k : ℕ) (a : ℕ × ℕ), Nat.size a.1 ≤ k →
    Dist.iter nbStep (fun a => evalE (nbRepr K cap a) (.lt (.const 0) (.var 3)) ≠ 0) k a =
      Dist.pure (0, a.2 + Nat.size a.1) := by
  intro k
  induction k with
  | zero =>
    rintro ⟨t, n⟩ h
    have : t = 0 := Nat.size_eq_zero.1 (by simpa using h)
    subst this
    simp [Dist.iter]
  | succ k ih =>
    rintro ⟨t, n⟩ h
    by_cases ht : 0 < t
    · have hc := (nbGuard_ne K cap (t, n)).2 ht
      rw [Dist.iter_succ_of_cont (step := nbStep) (a := (t, n))
        (cont := fun a => evalE (nbRepr K cap a) (.lt (.const 0) (.var 3)) ≠ 0) hc, nbStep,
        Dist.pure_bind_eq]
      have h2 : Nat.size (t / 2) = Nat.size t - 1 := size_div_two t
      have h3 : 0 < Nat.size t := Nat.size_pos.2 ht
      rw [ih (t / 2, n + 1) (by simp only at h ⊢; omega)]
      have : n + 1 + (Nat.size t - 1) = n + Nat.size t := by omega
      simp only [h2, this]
    · have ht0 : t = 0 := by omega
      subst ht0
      have hc : ¬ evalE (nbRepr K cap (0, n)) (.lt (.const 0) (.var 3)) ≠ 0 :=
        fun h' => by simpa using (nbGuard_ne K cap (0, n)).1 h'
      rw [Dist.iter_of_not_cont (step := nbStep) (a := (0, n))
        (cont := fun a => evalE (nbRepr K cap a) (.lt (.const 0) (.var 3)) ≠ 0) hc]
      simp

/-- The loop computing `nb = size t0` (a deterministic loop). -/
theorem lawEx_nbLoop (procs : List Stmt) (K cap : ℤ) (t0 : ℕ) :
    LawEx procs (.while (.lt (.const 0) (.var 3))
      (.seq (.assign 3 (.div (.var 3) (.const 2))) (.assign 2 (.add (.var 2) (.const 1)))))
      ⟨[K, cap, 0, (t0 : ℤ)], []⟩ (fun o => o.fr)
      (Dist.pure ⟨[K, cap, (Nat.size t0 : ℤ), 0], []⟩) := by
  have hfin : {a : ℕ × ℕ | ∃ k, Nat.size a.1 ≤ k ∧ a.2 + Nat.size a.1 = Nat.size t0}.Finite := by
    refine ((Set.finite_Iio (2 ^ Nat.size t0)).prod (Set.finite_Iic (Nat.size t0))).subset ?_
    rintro ⟨t, n⟩ ⟨k, h1, h2⟩
    have h1' : Nat.size t ≤ k := h1
    have h2' : n + Nat.size t = Nat.size t0 := h2
    exact ⟨Nat.size_le.1 (by omega), show n ≤ Nat.size t0 by omega⟩
  have hstop : ∀ a : ℕ × ℕ, (Nat.size a.1 ≤ 0 ∧ a.2 + Nat.size a.1 = Nat.size t0) →
      evalE (nbRepr K cap a) (.lt (.const 0) (.var 3)) = 0 := by
    intro a h
    have : a.1 = 0 := Nat.size_eq_zero.1 (by omega)
    simp [evalE, nbRepr, Frame.getSc, this]
  have hbody : ∀ a : ℕ × ℕ, (∃ k, Nat.size a.1 ≤ k + 1 ∧ a.2 + Nat.size a.1 = Nat.size t0) →
      evalE (nbRepr K cap a) (.lt (.const 0) (.var 3)) ≠ 0 →
      LawEx procs (.seq (.assign 3 (.div (.var 3) (.const 2)))
        (.assign 2 (.add (.var 2) (.const 1)))) (nbRepr K cap a) (fun o => o.fr)
        ((nbStep a).map (nbRepr K cap)) := by
    intro a _ _
    rw [nbStep, Dist.map_pure]
    refine lawEx_assign_seq frameProj_fr
      (fr' := ⟨[K, cap, (a.2 : ℤ), ((a.1 / 2 : ℕ) : ℤ)], []⟩) ?_ ?_
    · simp [nbRepr, evalE, Frame.setSc, setPad, Frame.getSc]
    · have := lawEx_assign procs 2 (.add (.var 2) (.const 1))
        ⟨[K, cap, (a.2 : ℤ), ((a.1 / 2 : ℕ) : ℤ)], []⟩
      convert this using 2
      simp [nbRepr, evalE, Frame.setSc, setPad, Frame.getSc]
  have hall : ∀ (k : ℕ) (a : ℕ × ℕ),
      (Nat.size a.1 ≤ k + 1 ∧ a.2 + Nat.size a.1 = Nat.size t0) →
      evalE (nbRepr K cap a) (.lt (.const 0) (.var 3)) ≠ 0 →
      (nbStep a).All (fun a' => Nat.size a'.1 ≤ k ∧ a'.2 + Nat.size a'.1 = Nat.size t0) := by
    intro k a h hc
    have h0 : 0 < a.1 := (nbGuard_ne K cap a).1 hc
    have h3 := Nat.size_pos.2 h0
    have h2 := size_div_two a.1
    obtain ⟨h4, h5⟩ := h
    rw [nbStep]
    exact Dist.all_pure ⟨show Nat.size (a.1 / 2) ≤ k by omega,
      show a.2 + 1 + Nat.size (a.1 / 2) = Nat.size t0 by omega⟩
  have key := lawEx_while_fin (procs := procs) (c := .lt (.const 0) (.var 3))
    (body := .seq (.assign 3 (.div (.var 3) (.const 2))) (.assign 2 (.add (.var 2) (.const 1))))
    (nbRepr K cap) nbStep (fun k a => Nat.size a.1 ≤ k ∧ a.2 + Nat.size a.1 = Nat.size t0)
    hfin hstop hbody hall (Nat.size t0) (t0, 0) ⟨le_rfl, by simp⟩
  rw [iter_nbStep K cap _ (t0, 0) le_rfl, Dist.map_pure] at key
  simpa [nbRepr] using key

/-! ### The attempt loop -/

/-- State of the attempt loop: `fresh` for the frame before the first attempt, then
`(x, att, got, c)`. -/
structure US where
  fresh : Bool
  x : ℕ
  att : ℕ
  got : ℕ
  c : ℕ

def usRepr (K cap nb : ℕ) (a : US) : Frame :=
  if a.fresh then ⟨[(K : ℤ), (cap : ℤ), (nb : ℤ), 0, 0, 0, 0], []⟩
  else ufr K cap nb a.x a.att a.got a.c nb

noncomputable def usStep (K nb : ℕ) (a : US) : Dist US :=
  (bitsLaw nb).map fun y => ⟨false, y, a.att + 1, if y < K then 1 else a.got,
    if nb = 0 then a.c else y % 2⟩

def usGuard : Expr := .mul (.eq (.var 6) (.const 0)) (.lt (.var 5) (.var 1))

def UInv (cap nb k : ℕ) (a : US) : Prop :=
  a.att ≤ cap ∧ cap - a.att ≤ k ∧ a.x < 2 ^ nb ∧ a.got ≤ 1 ∧ a.c ≤ 1 ∧
    (a.fresh = true → a.x = 0 ∧ a.att = 0 ∧ a.got = 0 ∧ a.c = 0)

theorem usGuard_ne (K cap nb : ℕ) (a : US) (hf : a.fresh = true → a.att = 0 ∧ a.got = 0) :
    evalE (usRepr K cap nb a) usGuard ≠ 0 ↔ a.got = 0 ∧ a.att < cap := by
  by_cases h : a.fresh = true
  · obtain ⟨h1, h2⟩ := hf h
    simp [usRepr, usGuard, evalE, Frame.getSc, h, h1, h2]
  · simp [usRepr, usGuard, evalE, Frame.getSc, ufr, h, and_comm]

/-- One attempt: the statement. -/
def attBody : Stmt :=
  .seq (.assign 4 (.const 0)) (.seq (forS 8 (.const 0) (.var 2)
      (.seq (.coin 7) (.assign 4 (.add (.mul (.const 2) (.var 4)) (.var 7)))))
    (.seq (.ite (.lt (.var 4) (.var 0)) (.assign 6 (.const 1)) .skip)
      (.assign 5 (.add (.var 5) (.const 1)))))

/-- The tail of an attempt (accept if below `K`, count the attempt) is deterministic. -/
theorem lawEx_attTail (procs : List Stmt) (f : Frame) :
    LawEx procs (.seq (.ite (.lt (.var 4) (.var 0)) (.assign 6 (.const 1)) .skip)
      (.assign 5 (.add (.var 5) (.const 1)))) f (fun o => o.fr)
      (Dist.pure (((if f.getSc 4 < f.getSc 0 then f.setSc 6 1 else f)).setSc 5
        ((if f.getSc 4 < f.getSc 0 then f.setSc 6 1 else f).getSc 5 + 1))) := by
  have hc : evalE f (.lt (.var 4) (.var 0)) ≠ 0 ↔ f.getSc 4 < f.getSc 0 := by
    simp only [evalE]
    split_ifs with h <;> simp [h]
  by_cases hlt : f.getSc 4 < f.getSc 0
  · simp only [hlt, ite_true]
    refine lawEx_seq_dl frameProj_fr (fr₁ := f.setSc 6 1) (lawEx_ite frameProj_fr ?_) ?_
    · rw [ite_eq_left (hc.2 hlt)]
      simpa [evalE] using lawEx_assign procs 6 (.const 1) f
    · simpa [evalE] using lawEx_assign procs 5 (.add (.var 5) (.const 1)) (f.setSc 6 1)
  · simp only [hlt, ite_false]
    refine lawEx_seq_dl frameProj_fr (fr₁ := f) (lawEx_ite frameProj_fr ?_) ?_
    · rw [ite_eq_right (fun h => hlt (hc.1 h))]
      exact lawEx_skip procs f
    · simpa [evalE] using lawEx_assign procs 5 (.add (.var 5) (.const 1)) f

/-- One attempt of `unif` from a frame whose registers `4` and `8` are reset to `ufr`. -/
theorem lawEx_attempt_core (procs : List Stmt) (K cap nb : ℕ) (fr : Frame) (att got c0 : ℕ)
    (hc : c0 ≤ 1) (hfr : (fr.setSc 4 0).setSc 8 0 = ufr K cap nb 0 att got c0 0) :
    LawEx procs attBody fr (fun o => o.fr)
      ((bitsLaw nb).map fun y : ℕ => ufr K cap nb y ((att + 1 : ℕ) : ℤ)
        ((if y < K then 1 else got : ℕ) : ℤ) ((if nb = 0 then c0 else y % 2 : ℕ) : ℤ) nb) := by
  unfold attBody
  refine lawEx_assign_seq frameProj_fr (fr' := fr.setSc 4 0) (by simp [evalE]) ?_
  refine lawEx_seq_dr (lawEx_forS procs K cap nb att got c0 hc (fr.setSc 4 0) hfr)
    (fun y => ?_)
  convert lawEx_attTail procs (ufr K cap nb y att got ((if nb = 0 then c0 else y % 2 : ℕ) : ℤ) nb)
    using 2
  by_cases hy : y < K
  · simp [ufr, Frame.getSc, Frame.setSc, setPad, hy]
  · simp [ufr, Frame.getSc, Frame.setSc, setPad, hy]

/-- One attempt from a state of the attempt loop. -/
theorem lawEx_attempt (procs : List Stmt) (K cap nb : ℕ) (a : US)
    (hf : a.fresh = true → a.x = 0 ∧ a.att = 0 ∧ a.got = 0 ∧ a.c = 0) (hc : a.c ≤ 1) :
    LawEx procs attBody (usRepr K cap nb a) (fun o => o.fr)
      ((usStep K nb a).map (usRepr K cap nb)) := by
  rw [usStep, Dist.map_map]
  by_cases h : a.fresh = true
  · obtain ⟨hx, ha, hg, hcc⟩ := hf h
    have := lawEx_attempt_core procs K cap nb (usRepr K cap nb a) 0 0 0 (Nat.zero_le _)
      (by simp [usRepr, h, ufr, Frame.setSc, setPad])
    convert this using 2
    funext y
    simp [usRepr, ufr, ha, hg, hcc, Function.comp_def]
  · have := lawEx_attempt_core procs K cap nb (usRepr K cap nb a) a.att a.got a.c hc
      (by simp [usRepr, h, ufr, Frame.setSc, setPad])
    convert this using 2
    funext y
    simp [usRepr, ufr]

theorem lawEx_usLoop (procs : List Stmt) (K cap nb : ℕ) :
    ∀ (k : ℕ) (a : US), UInv cap nb k a →
      LawEx procs (.while usGuard attBody) (usRepr K cap nb a) (fun o => o.fr)
        ((Dist.iter (usStep K nb) (fun a => evalE (usRepr K cap nb a) usGuard ≠ 0) k a).map
          (usRepr K cap nb)) := by
  have hf : ∀ k a, UInv cap nb k a → a.fresh = true → a.att = 0 ∧ a.got = 0 :=
    fun k a h hfr => ⟨(h.2.2.2.2.2 hfr).2.1, (h.2.2.2.2.2 hfr).2.2.1⟩
  refine lawEx_while_fin (usRepr K cap nb) (usStep K nb) (UInv cap nb) ?_ ?_ ?_ ?_
  · have hsub : {a : US | ∃ k, UInv cap nb k a} ⊆
        (fun t : Bool × ℕ × ℕ × ℕ × ℕ => US.mk t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2) ''
          (Set.univ ×ˢ Set.Iio (2 ^ nb) ×ˢ Set.Iic cap ×ˢ Set.Iic 1 ×ˢ Set.Iic 1) := by
      rintro a ⟨k, h1, h2, h3, h4, h5, h6⟩
      exact ⟨(a.fresh, a.x, a.att, a.got, a.c), ⟨trivial, h3, h1, h4, h5⟩, rfl⟩
    exact (Set.Finite.image _ (Set.finite_univ.prod ((Set.finite_Iio _).prod
      ((Set.finite_Iic cap).prod ((Set.finite_Iic 1).prod (Set.finite_Iic 1)))))).subset hsub
  · intro a h
    by_contra hne
    have := (usGuard_ne K cap nb a (hf 0 a h)).1 hne
    have := h.1
    have := h.2.1
    omega
  · intro a ⟨k, hk⟩ _
    exact lawEx_attempt procs K cap nb a hk.2.2.2.2.2 hk.2.2.2.2.1
  · intro k a h hc z hz
    have hc' := (usGuard_ne K cap nb a (hf _ a h)).1 hc
    simp only [usStep, Dist.map, List.mem_map] at hz
    obtain ⟨y, hy, rfl⟩ := hz
    have hy2 := all_bitsAcc nb 0 y hy
    have h1 := h.1
    have h2 := h.2.1
    have h4 := h.2.2.2.1
    have h5 := h.2.2.2.2.1
    refine ⟨by simp only; omega, by simp only; omega, ?_, ?_, ?_, fun h => by simp at h⟩
    · simp only; simpa using hy2.2
    · simp only; split_ifs <;> omega
    · simp only; split_ifs <;> omega

/-- The output of the attempt loop: the accepted value, if any. -/
def usOut (a : US) : Option ℕ := if a.fresh = false ∧ a.got ≠ 0 then some a.x else none

theorem not_cont_of_got (K cap nb : ℕ) {z : US} (hz : z.fresh = false) (h : z.got ≠ 0) :
    ¬ evalE (usRepr K cap nb z) usGuard ≠ 0 := fun hne =>
  h ((usGuard_ne K cap nb z (fun h' => by simp [hz] at h')).1 hne).1

theorem uinv_step {cap nb k K : ℕ} {a : US} (h : UInv cap nb (k + 1) a) (hlt : a.att < cap)
    {y : ℕ} (hy : y < 2 ^ nb) :
    UInv cap nb k ⟨false, y, a.att + 1, if y < K then 1 else a.got,
      if nb = 0 then a.c else y % 2⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by simp only; omega, by simp only; omega, hy, ?_, ?_, fun h => by simp at h⟩
  · simp only; split_ifs <;> omega
  · simp only; split_ifs <;> omega

/-- The attempt loop computes `unifGo`: after `k ≥ cap - att` iterations the accepted value is
that of `cap - att` capped attempts. -/
theorem iter_us (K cap nb : ℕ) :
    ∀ (k : ℕ) (a : US), UInv cap nb k a → a.got = 0 →
      (Dist.iter (usStep K nb) (fun a => evalE (usRepr K cap nb a) usGuard ≠ 0) k a).map usOut =
        unifGo K nb (cap - a.att) := by
  have hf : ∀ k a, UInv cap nb k a → a.fresh = true → a.att = 0 ∧ a.got = 0 :=
    fun k a h hfr => ⟨(h.2.2.2.2.2 hfr).2.1, (h.2.2.2.2.2 hfr).2.2.1⟩
  intro k
  induction k with
  | zero =>
    intro a hI hg
    have hnc : ¬ evalE (usRepr K cap nb a) usGuard ≠ 0 := fun hne => by
      have := (usGuard_ne K cap nb a (hf 0 a hI)).1 hne
      have := hI.1
      have := hI.2.1
      omega
    rw [Dist.iter_of_not_cont (step := usStep K nb) (a := a)
      (cont := fun a => evalE (usRepr K cap nb a) usGuard ≠ 0) hnc, Dist.map_pure]
    have : cap - a.att = 0 := by have := hI.2.1; omega
    simp [this, unifGo, usOut, hg]
  | succ k ih =>
    intro a hI hg
    by_cases hc : evalE (usRepr K cap nb a) usGuard ≠ 0
    · have hlt : a.att < cap := ((usGuard_ne K cap nb a (hf _ a hI)).1 hc).2
      obtain ⟨r, hr⟩ : ∃ r, cap - a.att = r + 1 := ⟨cap - a.att - 1, by omega⟩
      rw [Dist.iter_succ_of_cont (step := usStep K nb) (a := a)
        (cont := fun a => evalE (usRepr K cap nb a) usGuard ≠ 0) hc, usStep, Dist.bind_map_eq,
        Dist.map_bind, hr, unifGo]
      refine Dist.bind_congr_supp fun y hy' => ?_
      have hy2 : y < 2 ^ nb := by
        have := Dist.all_iff_supp.1 (all_bitsAcc nb 0) y hy'
        simpa using this.2
      by_cases hy : y < K
      · simp only [hy, ite_true]
        rw [Dist.iter_of_not_cont (step := usStep K nb)
          (cont := fun a => evalE (usRepr K cap nb a) usGuard ≠ 0)
          (not_cont_of_got K cap nb (z := ⟨false, y, a.att + 1, 1,
            if nb = 0 then a.c else y % 2⟩) rfl Nat.one_ne_zero), Dist.map_pure]
        simp [usOut]
      · simp only [hy, ite_false]
        have hu := uinv_step (K := K) hI hlt hy2
        simp only [hy, ite_false] at hu
        rw [ih _ hu hg]
        congr 1
        simp only
        omega
    · have h0 : cap - a.att = 0 := by
        by_contra hne
        exact hc ((usGuard_ne K cap nb a (hf _ a hI)).2 ⟨hg, by have := hI.1; omega⟩)
      rw [Dist.iter_of_not_cont (step := usStep K nb) (a := a)
        (cont := fun a => evalE (usRepr K cap nb a) usGuard ≠ 0) hc, Dist.map_pure]
      simp [h0, unifGo, usOut, hg]

/-! ### Assembly -/

theorem lawEx_proj {β : Type} {procs : List Stmt} {s : Stmt} {fr fr' : Frame} (g : Frame → β)
    (h : LawEx procs s fr (fun o => o.fr) (Dist.pure fr')) :
    LawEx procs s fr (fun o => g o.fr) (Dist.pure (g fr')) := by
  simpa [Dist.map_pure] using h.map g

/-- The tail of `unif`: output `[x]` if a value was accepted (`got ≠ 0`), else `[]`. -/
theorem lawEx_unifTail (procs : List Stmt) (f : Frame) :
    LawEx procs (.seq (.clear 0) (.ite (.var 6) (.push 0 (.var 4)) .skip)) f
      (fun o => o.fr.getAr 0)
      (Dist.pure (if f.getSc 6 ≠ 0 then [f.getSc 4] else [])) := by
  have hproj : FrameProj (fun o : Outcome => o.fr.getAr 0) := fun o o' h => by simp [h]
  refine lawEx_seq_dl hproj (lawEx_clear procs 0 f) (lawEx_ite hproj ?_)
  by_cases h6 : f.getSc 6 ≠ 0
  · have hc : evalE (f.setAr 0 []) (.var 6) ≠ 0 := by simpa [evalE] using h6
    rw [ite_eq_left hc]
    have := lawEx_proj (fun g => g.getAr 0) (lawEx_push procs 0 (.var 4) (f.setAr 0 []))
    simpa [evalE, h6] using this
  · have hc : ¬ evalE (f.setAr 0 []) (.var 6) ≠ 0 := by simpa [evalE] using h6
    rw [ite_eq_right hc]
    have := lawEx_proj (fun g => g.getAr 0) (lawEx_skip procs (f.setAr 0 []))
    simpa [h6] using this

/-- **Procedure `unif` (9).** From the call frame `⟨[K, cap], []⟩` with `K ≥ 1`, `unifS` realizes
the capped uniform draw: the output array is `[x]`, `x` uniform on `[0, K)`, after at most `cap`
attempts of `size (K - 1)` coins each, and `[]` on timeout. -/
theorem lawEx_unifS (procs : List Stmt) (K cap : ℕ) (hK : 1 ≤ K) :
    LawEx procs FP.unifS ⟨[(K : ℤ), (cap : ℤ)], []⟩ (fun o => o.fr.getAr 0)
      ((unifGo K (Nat.size (K - 1)) cap).map fun o => o.elim [] fun x => [(x : ℤ)]) := by
  have hproj : FrameProj (fun o : Outcome => o.fr.getAr 0) := fun o o' h => by simp [h]
  have hK1 : ((K - 1 : ℕ) : ℤ) = (K : ℤ) - 1 := by omega
  unfold FP.unifS
  simp only [FP.seqs]
  refine lawEx_assign_seq hproj (fr' := ⟨[(K : ℤ), (cap : ℤ), 0], []⟩)
    (by simp [evalE, Frame.setSc, setPad]) ?_
  refine lawEx_assign_seq hproj (fr' := ⟨[(K : ℤ), (cap : ℤ), 0, ((K - 1 : ℕ) : ℤ)], []⟩)
    (by simp [evalE, Frame.setSc, setPad, Frame.getSc, hK1]) ?_
  refine lawEx_seq_dl hproj (fr₁ := ⟨[(K : ℤ), (cap : ℤ), (Nat.size (K - 1) : ℤ), 0], []⟩)
    (lawEx_nbLoop procs K cap (K - 1)) ?_
  refine lawEx_assign_seq hproj
    (fr' := ⟨[(K : ℤ), (cap : ℤ), (Nat.size (K - 1) : ℤ), 0, 0, 0], []⟩)
    (by simp [evalE, Frame.setSc, setPad]) ?_
  refine lawEx_assign_seq hproj
    (fr' := ⟨[(K : ℤ), (cap : ℤ), (Nat.size (K - 1) : ℤ), 0, 0, 0, 0], []⟩)
    (by simp [evalE, Frame.setSc, setPad]) ?_
  have e0 : usRepr K cap (Nat.size (K - 1)) ⟨true, 0, 0, 0, 0⟩ =
      ⟨[(K : ℤ), (cap : ℤ), (Nat.size (K - 1) : ℤ), 0, 0, 0, 0], []⟩ := by simp [usRepr]
  have hI : UInv cap (Nat.size (K - 1)) cap ⟨true, 0, 0, 0, 0⟩ :=
    ⟨by simp, by simp, by simp, by simp, by simp, fun _ => by simp⟩
  have hloop := lawEx_usLoop procs K cap (Nat.size (K - 1)) cap _ hI
  rw [e0] at hloop
  have hfin := lawEx_seq_dr' hproj hloop
    (h := fun a => if (usRepr K cap (Nat.size (K - 1)) a).getSc 6 ≠ 0 then
      [(usRepr K cap (Nat.size (K - 1)) a).getSc 4] else [])
    (fun a => lawEx_unifTail procs (usRepr K cap (Nat.size (K - 1)) a))
  have hout : (Dist.iter (usStep K (Nat.size (K - 1)))
      (fun a => evalE (usRepr K cap (Nat.size (K - 1)) a) usGuard ≠ 0) cap
      ⟨true, 0, 0, 0, 0⟩).map (fun a =>
        if (usRepr K cap (Nat.size (K - 1)) a).getSc 6 ≠ 0 then
          [(usRepr K cap (Nat.size (K - 1)) a).getSc 4] else []) =
      (unifGo K (Nat.size (K - 1)) cap).map fun o => o.elim [] fun x => [(x : ℤ)] := by
    have h1 := iter_us K cap (Nat.size (K - 1)) cap ⟨true, 0, 0, 0, 0⟩ hI rfl
    simp only [Nat.sub_zero] at h1
    rw [← h1, Dist.map_map]
    congr 1
    funext a
    by_cases hf : a.fresh = true
    · simp [usRepr, hf, usOut, Frame.getSc]
    · by_cases hg : a.got = 0 <;> simp [usRepr, hf, usOut, ufr, Frame.getSc, hg]
  rw [hout] at hfin
  exact hfin

end IntegerFactorization.Model
