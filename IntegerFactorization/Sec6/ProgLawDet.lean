import IntegerFactorization.Sec6.DescentLawWhile
import IntegerFactorization.Sec6.DescentLawUnifDist
import IntegerFactorization.Model.Hoare

/-!
# Deterministic loops and `primeTest` (program-semantics work, Sec. 6)
-/

namespace IntegerFactorization.Model

open scoped ENNReal

theorem lawEx_primeTest (procs : List Stmt) (x : ℕ) (e : Expr) (fr : Frame) :
    LawEx procs (.primeTest x e) fr (fun o => o.fr)
      (Dist.pure (fr.setSc x (if (evalE fr e).toNat.Prime ∧ 0 ≤ evalE fr e then 1 else 0))) :=
  ⟨_, _, lawSpec_det (procs := procs) (s := .primeTest x e) (fr := fr) (fun o => o.fr)
    (o₀ := ⟨fr.setSc x (if (evalE fr e).toNat.Prime ∧ 0 ≤ evalE fr e then 1 else 0), 0,
      fr.size + 1 + costE fr e + (bitlen (evalE fr e) + 1) ^ 11,
      max (fr.size + (bitlen (evalE fr e) + 1) ^ 7)
        (fr.setSc x (if (evalE fr e).toNat.Prime ∧ 0 ≤ evalE fr e then 1 else 0)).size⟩)
    (f := 1) (fun ω => by simp [exec])⟩

/-- **A deterministic `while` loop that runs `n` times**, with the `j`-th loop-head frame
`repr j`: the body realizes the point mass at `repr (j+1)` on `repr j`, `j < n`, the guard holds
there and fails at `repr n`. -/
theorem lawEx_while_nat {procs : List Stmt} {c : Expr} {body : Stmt} (repr : ℕ → Frame) (n : ℕ)
    (hbody : ∀ j < n, LawEx procs body (repr j) (fun o => o.fr) (Dist.pure (repr (j + 1))))
    (hg : ∀ j < n, evalE (repr j) c ≠ 0) (hstop : evalE (repr n) c = 0) :
    LawEx procs (.while c body) (repr 0) (fun o => o.fr) (Dist.pure (repr n)) := by
  have key := lawEx_while_fin (procs := procs) (c := c) (body := body) (σ := ℕ) repr
    (fun j => Dist.pure (j + 1)) (fun k j => j ≤ n ∧ k = n - j) ?_ ?_ ?_ ?_ n 0
    ⟨Nat.zero_le _, by simp⟩
  · have hit : ∀ k (j : ℕ), n - j = k → j ≤ n →
        Dist.iter (fun j => Dist.pure (j + 1)) (fun j => evalE (repr j) c ≠ 0) k j =
          Dist.pure n := by
      intro k
      induction k with
      | zero =>
        intro j hj hjn
        have : j = n := by omega
        subst this
        rw [Dist.iter_zero]
      | succ k ih =>
        intro j hj hjn
        have hjl : j < n := by omega
        rw [Dist.iter_succ_of_cont (step := fun j => Dist.pure (j + 1)) (a := j)
          (cont := fun j => evalE (repr j) c ≠ 0) (hg j hjl),
          IntegerFactorization.Dist.pure_bind_eq]
        exact ih (j + 1) (by omega) (by omega)
    rw [hit n 0 (by simp) (Nat.zero_le _)] at key
    simpa using key
  · exact (Set.finite_Iic n).subset fun j ⟨k, hj, _⟩ => hj
  · rintro a ⟨hj, h0⟩
    have : a = n := by omega
    subst this
    exact hstop
  · rintro a ⟨k, hj, hk⟩ -
    have hjn : a < n := by omega
    simpa using hbody a hjn
  · rintro k a ⟨hj, hk⟩ -
    refine Dist.all_pure ⟨by omega, by omega⟩

/-- `clear a; t` with the frame after the `clear` spelled out. -/
theorem lawEx_clear_seq {β : Type} {procs : List Stmt} {a : ℕ} {t : Stmt}
    {fr fr' : Frame} {projt : Outcome → β} {d : Dist β} (hproj : FrameProj projt)
    (h : fr.setAr a [] = fr') (ht : LawEx procs t fr' projt d) :
    LawEx procs (.seq (.clear a) t) fr projt d :=
  lawEx_seq_dl hproj (by rw [← h]; exact lawEx_clear procs a fr) ht

/-- `push a e; t` with the frame after the `push` spelled out. -/
theorem lawEx_push_seq {β : Type} {procs : List Stmt} {a : ℕ} {e : Expr} {t : Stmt}
    {fr fr' : Frame} {projt : Outcome → β} {d : Dist β} (hproj : FrameProj projt)
    (h : fr.setAr a (fr.getAr a ++ [evalE fr e]) = fr') (ht : LawEx procs t fr' projt d) :
    LawEx procs (.seq (.push a e) t) fr projt d :=
  lawEx_seq_dl hproj (by rw [← h]; exact lawEx_push procs a e fr) ht

/-- **A deterministic `for` loop** `forS v (C 0) hi body` running `n` times, with the loop-head
frames `repr j` (counter `j`), and `mid j` the frame after the `j`-th body. -/
theorem lawEx_forS_nat {procs : List Stmt} (v : ℕ) (hi : Expr) (body : Stmt) (f0 : Frame)
    (repr mid : ℕ → Frame) (n : ℕ) (h0 : f0.setSc v 0 = repr 0)
    (hmid : ∀ j < n, LawEx procs body (repr j) (fun o => o.fr) (Dist.pure (mid j)))
    (hinc : ∀ j < n, (mid j).getSc v = (j : ℤ) ∧ (mid j).setSc v ((j : ℤ) + 1) = repr (j + 1))
    (hg : ∀ j < n, evalE (repr j) (.lt (.var v) hi) ≠ 0)
    (hstop : evalE (repr n) (.lt (.var v) hi) = 0) :
    LawEx procs (forS v (.const 0) hi body) f0 (fun o => o.fr) (Dist.pure (repr n)) := by
  unfold forS
  refine lawEx_assign_seq frameProj_fr (by simpa [evalE] using h0) ?_
  have := lawEx_while_nat (procs := procs) (c := .lt (.var v) hi)
    (body := .seq body (.assign v (.add (.var v) (.const 1)))) repr n ?_ hg hstop
  · simpa [h0.symm, evalE] using this
  · intro j hj
    refine lawEx_seq_dl frameProj_fr (hmid j hj) ?_
    have := lawEx_assign procs v (.add (.var v) (.const 1)) (mid j)
    obtain ⟨h1, h2⟩ := hinc j hj
    simp only [evalE, h1] at this
    rw [h2] at this
    exact this

/-- **`while` loop given by a frame transformer `G`**: `n` rounds. -/
theorem lawEx_while_iter {procs : List Stmt} {c : Expr} {body : Stmt} (G : Frame → Frame)
    (a₀ : Frame) (n : ℕ)
    (hbody : ∀ j < n, LawEx procs body (G^[j] a₀) (fun o => o.fr) (Dist.pure (G (G^[j] a₀))))
    (hg : ∀ j < n, evalE (G^[j] a₀) c ≠ 0) (hstop : evalE (G^[n] a₀) c = 0) :
    LawEx procs (.while c body) a₀ (fun o => o.fr) (Dist.pure (G^[n] a₀)) :=
  lawEx_while_nat (fun j => G^[j] a₀) n
    (fun j hj => by rw [Function.iterate_succ_apply']; exact hbody j hj) hg hstop

/-- **`for` loop given by a body transformer `B`** (the body does not touch the counter `v`, and
`hi` evaluates to `n` throughout): `n` rounds, the `j`-th loop-head frame is
`(F^[j]) (f₀.setSc v 0)`, with `F f = (B f).setSc v ((B f).getSc v + 1)`. -/
theorem lawEx_forS_iter {procs : List Stmt} (v : ℕ) (hi : Expr) (body : Stmt) (f₀ : Frame)
    (B : Frame → Frame) (n : ℕ)
    (hBv : ∀ f, (B f).getSc v = f.getSc v)
    (hhi : ∀ j ≤ n, evalE ((fun f => (B f).setSc v ((B f).getSc v + 1))^[j] (f₀.setSc v 0)) hi
      = (n : ℤ))
    (hbody : ∀ j < n, LawEx procs body
      ((fun f => (B f).setSc v ((B f).getSc v + 1))^[j] (f₀.setSc v 0)) (fun o => o.fr)
      (Dist.pure (B ((fun f => (B f).setSc v ((B f).getSc v + 1))^[j] (f₀.setSc v 0))))) :
    LawEx procs (forS v (.const 0) hi body) f₀ (fun o => o.fr)
      (Dist.pure ((fun f => (B f).setSc v ((B f).getSc v + 1))^[n] (f₀.setSc v 0))) := by
  generalize hF : (fun f => (B f).setSc v ((B f).getSc v + 1)) = F at hhi hbody ⊢
  have hFap : ∀ f, F f = (B f).setSc v ((B f).getSc v + 1) := fun f => by rw [← hF]
  have hv : ∀ j : ℕ, (F^[j] (f₀.setSc v 0)).getSc v = (j : ℤ) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', hFap]
      simp only [Frame.getSc_setSc, if_true, hBv, ih]
      push_cast; ring
  refine lawEx_forS_nat v hi body f₀ (fun j => F^[j] (f₀.setSc v 0))
    (fun j => B (F^[j] (f₀.setSc v 0))) n rfl hbody ?_ ?_ ?_
  · intro j hj
    refine ⟨by rw [hBv, hv], ?_⟩
    rw [Function.iterate_succ_apply', hFap, hBv, hv]
  · intro j hj
    simp only [evalE, hv, hhi j hj.le]
    simp [hj]
  · simp only [evalE, hv, hhi n le_rfl]
    simp

end IntegerFactorization.Model
