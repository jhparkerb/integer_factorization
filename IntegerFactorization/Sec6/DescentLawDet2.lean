import IntegerFactorization.Sec6.DescentLawDet

/-!
# Deterministic straight-line code, calls and `setOut` (program-semantics work, Sec. 6)
-/

namespace IntegerFactorization.Model

open scoped ENNReal

namespace DetE

variable {procs : List Stmt}

/-- One assignment step. -/
def stepA (f : Frame) (p : ℕ × Expr) : Frame := f.setSc p.1 (evalE f p.2)

/-- A list of assignments, as a `seqs`. -/
theorem assigns : ∀ (l : List (ℕ × Expr)) (f : Frame), l ≠ [] →
    DetE procs (FP.seqs (l.map fun p => Stmt.assign p.1 p.2)) f (l.foldl stepA f) := by
  intro l
  induction l with
  | nil => intro f h; exact absurd rfl h
  | cons p rest ih =>
    intro f _
    by_cases hr : rest = []
    · subst hr
      exact assign p.1 p.2 f
    · simp only [List.map_cons, List.foldl_cons]
      exact seqs_cons (by simpa using hr) (assign p.1 p.2 f) (ih _ hr)


theorem detRun_assigns : ∀ (l : List (ℕ × Expr)) (f : Frame),
    DetRun procs (l.map fun p => Stmt.assign p.1 p.2) f (l.foldl stepA f) := by
  intro l
  induction l with
  | nil => intro f; rfl
  | cons p rest ih => intro f; exact ⟨_, assign p.1 p.2 f, ih _⟩

/-- A deterministic prefix (as a `DetRun`) of a `seqs` list. -/
theorem seqs_run {tl : List Stmt} (htl : tl ≠ []) :
    ∀ (l : List Stmt) {f f₁ f' : Frame}, DetRun procs l f f₁ →
      DetE procs (FP.seqs tl) f₁ f' → DetE procs (FP.seqs (l ++ tl)) f f' := by
  intro l
  induction l with
  | nil => intro f f₁ f' h ht; subst h; simpa using ht
  | cons s ss ih =>
    intro f f₁ f' h ht
    obtain ⟨f₂, hs, hrest⟩ := h
    have hne : ss ++ tl ≠ [] := fun h0 => htl (List.append_eq_nil_iff.1 h0).2
    rw [List.cons_append, FP_seqs_cons_ne s _ hne]
    exact DetE.seq hs (ih hrest ht)

/-- A call of a procedure realizing a deterministic body, output array copied to `o`. -/
theorem call_out {p : ℕ} {args arrArgs : List ℕ} {o : ℕ} {fr f' : Frame}
    (h : DetE procs (procs.getD p .skip) (calleeFrame fr args arrArgs) f') :
    DetE procs (.call p args arrArgs [] [o]) fr (fr.setAr o (f'.getAr 0)) := by
  have h1 := lawEx_call_out (procs := procs) (p := p) (args := args) (arrArgs := arrArgs)
    (rets := []) (arrRets := [o]) (fr := fr) (g := fun f => f.getAr 0)
    (ρ := fun l => fr.setAr o l) (fun c => retFrame_out fr c o) (proj := fun f => f)
    (dg := Dist.pure (f'.getAr 0)) (by simpa [Dist.map_pure] using h.map (fun f => f.getAr 0))
  have h2 := h1; simp only [Dist.map_pure] at h2; exact h2

theorem pushes (xs : List Expr)
    (hx : ∀ e ∈ xs, ∀ (f : Frame) (l : List ℤ), evalE (f.setAr 0 l) e = evalE f e) (hne : xs ≠ []) :
    ∀ f : Frame, ∃ f', DetE procs (FP.seqs (xs.map (.push 0))) f f' ∧
      f'.getAr 0 = f.getAr 0 ++ xs.map (evalE f) := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    intro f
    by_cases hr : rest = []
    · subst hr
      exact ⟨_, push 0 e f, by simp⟩
    · obtain ⟨f', hf', hg⟩ := ih (fun e' he' => hx e' (by simp [he'])) hr
        (f.setAr 0 (f.getAr 0 ++ [evalE f e]))
      refine ⟨f', ?_, ?_⟩
      · exact seqs_cons (by simpa using hr) (push 0 e f) hf'
      · rw [hg]
        have hmap : rest.map (evalE (f.setAr 0 (f.getAr 0 ++ [evalE f e]))) = rest.map (evalE f) :=
          List.map_congr_left fun e' he' => hx e' (by simp [he']) _ _
        simp [hmap]

/-- `setOut`, for expressions not reading array `0`. -/
theorem setOut (xs : List Expr)
    (hx : ∀ e ∈ xs, ∀ (f : Frame) (l : List ℤ), evalE (f.setAr 0 l) e = evalE f e) (f : Frame) :
    ∃ f', DetE procs (FP.setOut xs) f f' ∧ f'.getAr 0 = xs.map (evalE f) := by
  by_cases h : xs = []
  · subst h
    exact ⟨_, (clear 0 f).seq (seqs_nil _ : DetE procs (FP.seqs []) _ _), by simp⟩
  · obtain ⟨f', hf', hg⟩ := pushes xs hx h (f.setAr 0 [])
    refine ⟨f', (clear 0 f).seq hf', ?_⟩
    rw [hg]
    have hmap : xs.map (evalE (f.setAr 0 [])) = xs.map (evalE f) :=
      List.map_congr_left fun e' he' => hx e' he' _ _
    simp [hmap]

end DetE

end IntegerFactorization.Model
