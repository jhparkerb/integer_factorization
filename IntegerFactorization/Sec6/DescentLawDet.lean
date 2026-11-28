import IntegerFactorization.Sec6.DescentLawStage

/-!
# Deterministic statements (program-semantics work, Sec. 6)

`DetE procs s f f'`: the statement `s` run from `f` realizes the point mass at `f'` (as a `LawEx`).
Rules: `assign`, `push`, `clear`, `skip`, `seq`, `ite`, `while` (with a variant) and `forS`.
-/

namespace IntegerFactorization.Model

open scoped ENNReal

/-- `s`, run from `f`, deterministically ends in `f'`. -/
def DetE (procs : List Stmt) (s : Stmt) (f f' : Frame) : Prop :=
  LawEx procs s f (fun o => o.fr) (Dist.pure f')

namespace DetE

variable {procs : List Stmt}

theorem assign (x : ℕ) (e : Expr) (f : Frame) :
    DetE procs (.assign x e) f (f.setSc x (evalE f e)) :=
  lawEx_assign procs x e f

theorem clear (a : ℕ) (f : Frame) : DetE procs (.clear a) f (f.setAr a []) := lawEx_clear procs a f

theorem push (a : ℕ) (e : Expr) (f : Frame) :
    DetE procs (.push a e) f (f.setAr a (f.getAr a ++ [evalE f e])) := lawEx_push procs a e f

theorem skip (f : Frame) : DetE procs .skip f f := lawEx_skip procs f

theorem seq {s t : Stmt} {f f₁ f' : Frame} (h1 : DetE procs s f f₁) (h2 : DetE procs t f₁ f') :
    DetE procs (.seq s t) f f' := lawEx_seq_dl frameProj_fr h1 h2

theorem ite {c : Expr} {s t : Stmt} {f f' : Frame}
    (h : DetE procs (if evalE f c ≠ 0 then s else t) f f') : DetE procs (.ite c s t) f f' :=
  lawEx_ite frameProj_fr h

theorem ite_pos {c : Expr} {s t : Stmt} {f f' : Frame} (hc : evalE f c ≠ 0)
    (h : DetE procs s f f') : DetE procs (.ite c s t) f f' :=
  ite (by rw [ite_eq_left hc]; exact h)

theorem ite_neg {c : Expr} {s t : Stmt} {f f' : Frame} (hc : evalE f c = 0)
    (h : DetE procs t f f') : DetE procs (.ite c s t) f f' :=
  ite (by rw [ite_eq_right (not_not.2 hc)]; exact h)

theorem seqs_cons {s : Stmt} {rest : List Stmt} (hr : rest ≠ []) {f f₁ f' : Frame}
    (h1 : DetE procs s f f₁) (h2 : DetE procs (FP.seqs rest) f₁ f') :
    DetE procs (FP.seqs (s :: rest)) f f' := by
  rw [FP_seqs_cons_ne s rest hr]; exact h1.seq h2

theorem seqs_nil (f : Frame) : DetE procs (FP.seqs []) f f := skip f

theorem when_pos {c : Expr} {s : Stmt} {f f' : Frame} (hc : evalE f c ≠ 0)
    (h : DetE procs s f f') : DetE procs (FP.when c s) f f' := ite_pos hc h

theorem when_neg {c : Expr} {s : Stmt} {f : Frame} (hc : evalE f c = 0) :
    DetE procs (FP.when c s) f f := ite_neg hc (skip f)

theorem map {s : Stmt} {f f' : Frame} (h : DetE procs s f f') {β : Type} (g : Frame → β) :
    LawEx procs s f (fun o => g o.fr) (Dist.pure (g f')) := by
  have := LawEx.map h g
  simpa [Dist.map_pure] using this

/-- **Deterministic `while`**, by a variant. -/
theorem while_ {c : Expr} {body : Stmt} {J : Frame → Prop} (μ : Frame → ℕ)
    (hbody : ∀ f, J f → evalE f c ≠ 0 → ∃ f₁, DetE procs body f f₁ ∧ J f₁ ∧ μ f₁ < μ f) :
    ∀ f, J f → ∃ f', DetE procs (.while c body) f f' ∧ J f' ∧ evalE f' c = 0 := by
  intro f
  induction' hn : μ f using Nat.strong_induction_on with n ih generalizing f
  intro hJ
  by_cases h0 : evalE f c = 0
  · exact ⟨f, ⟨_, _, lawSpec_while_exit h0⟩, hJ, h0⟩
  · obtain ⟨f₁, hb, hJ₁, hμ⟩ := hbody f hJ h0
    obtain ⟨f', hw, hJ', hc'⟩ := ih (μ f₁) (hn ▸ hμ) f₁ rfl hJ₁
    refine ⟨f', ?_, hJ', hc'⟩
    obtain ⟨T, S, hd⟩ := (hb.seq hw : DetE procs (.seq body (.while c body)) f f')
    exact ⟨_, max f.size S, (lawSpec_while_step frameProj_fr h0 hd).mono le_rfl
      (by rw [natCast_max])⟩

/-- **Deterministic `for`.** The invariant `I n` holds at the frame with counter `n`. -/
theorem for_ {v : ℕ} {lo hi : Expr} {body : Stmt} (I : ℕ → Frame → Prop) (L H : ℕ) (hLH : L ≤ H)
    (f : Frame) (hlo : evalE f lo = L) (hI0 : I L (f.setSc v L))
    (hv : ∀ n f, I n f → f.getSc v = n ∧ evalE f hi = H)
    (hbody : ∀ n f, L ≤ n → n < H → I n f → ∃ f₁, DetE procs body f f₁ ∧ f₁.getSc v = n ∧
      evalE f₁ hi = H ∧ I (n + 1) (f₁.setSc v ((n + 1 : ℕ) : ℤ))) :
    ∃ f', DetE procs (forS v lo hi body) f f' ∧ I H f' := by
  have hw := while_ (procs := procs) (c := .lt (.var v) hi)
    (body := .seq body (.assign v (.add (.var v) (.const 1))))
    (J := fun f => ∃ n, L ≤ n ∧ n ≤ H ∧ I n f) (fun f => H - (f.getSc v).toNat) ?_
    (f.setSc v L) ⟨L, le_rfl, hLH, hI0⟩
  · obtain ⟨f', hd, ⟨n, hLn, hnH, hI⟩, hc⟩ := hw
    refine ⟨f', ?_, ?_⟩
    · exact (assign v lo f).seq (by rw [hlo]; exact hd)
    · obtain ⟨h1, h2⟩ := hv n f' hI
      have : ¬ n < H := by
        intro hlt
        simp [evalE, h1, h2] at hc
        omega
      have : n = H := by omega
      exact this ▸ hI
  · rintro f ⟨n, hLn, hnH, hI⟩ hc
    obtain ⟨h1, h2⟩ := hv n f hI
    have hlt : n < H := by
      by_contra hn
      simp [evalE, h1, h2] at hc
      omega
    obtain ⟨f₁, hb, hf1, hh1, hI1⟩ := hbody n f hLn hlt hI
    refine ⟨f₁.setSc v (evalE f₁ (.add (.var v) (.const 1))), hb.seq (assign _ _ _),
      ⟨n + 1, by omega, by omega, ?_⟩, ?_⟩
    · have : evalE f₁ (.add (.var v) (.const 1)) = ((n + 1 : ℕ) : ℤ) := by
        simp [evalE, hf1]
      rw [this]; exact hI1
    · simp [evalE, hf1, h1]
      omega

end DetE

end IntegerFactorization.Model
