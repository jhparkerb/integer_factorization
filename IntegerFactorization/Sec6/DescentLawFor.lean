import IntegerFactorization.Sec6.DescentLawWhile
import IntegerFactorization.Sec6.DescentLawUnifDist

/-!
# The coin loop of `unif` (program-semantics work, Sec. 6)

The loop `for i < nb: coin 7; x := 2 x + coin` of the procedure `unif` (`FP.unifS`) realizes
`bitsLaw nb`, on the frames `ufr` of `unif` (nine scalar registers, no arrays).
-/

namespace IntegerFactorization.Model

open scoped ENNReal
open IntegerFactorization

/-- The frames of `unif`: scalars `K, cap, nb, t, x, att, got, coin, i`. -/
def ufr (K cap : ℤ) (nb : ℕ) (x att got c i : ℤ) : Frame :=
  ⟨[K, cap, (nb : ℤ), 0, x, att, got, c, i], []⟩

/-- State of the coin loop: `(i, x, c)`. -/
abbrev FS := ℕ × ℕ × ℕ

def forRepr (K cap : ℤ) (nb : ℕ) (att got : ℤ) (a : FS) : Frame :=
  ufr K cap nb a.2.1 att got a.2.2 a.1

noncomputable def forStep (a : FS) : Dist FS :=
  (Dist.bernoulli (1 / 2)).map fun b =>
    (a.1 + 1, 2 * a.2.1 + if b then 1 else 0, if b then 1 else 0)

/-- One iteration of the coin loop. -/
theorem lawEx_forBody (procs : List Stmt) (K cap : ℤ) (nb : ℕ) (att got : ℤ) (a : FS) :
    LawEx procs (.seq (.seq (.coin 7) (.assign 4 (.add (.mul (.const 2) (.var 4)) (.var 7))))
      (.assign 8 (.add (.var 8) (.const 1)))) (forRepr K cap nb att got a) (fun o => o.fr)
      ((forStep a).map (forRepr K cap nb att got)) := by
  set fr := forRepr K cap nb att got a with hfr
  have h1 := lawEx_coin procs 7 fr
  have h2 := lawEx_seq_dr (h := fun b : Bool => (fr.setSc 7 (if b then 1 else 0)).setSc 4
      (evalE (fr.setSc 7 (if b then 1 else 0)) (.add (.mul (.const 2) (.var 4)) (.var 7)))) h1
      (fun b => lawEx_assign procs 4 _ _)
  have h3 := lawEx_seq_dr (h := fun b : Bool => ((fr.setSc 7 (if b then 1 else 0)).setSc 4
      (evalE (fr.setSc 7 (if b then 1 else 0)) (.add (.mul (.const 2) (.var 4)) (.var 7)))).setSc 8
      (evalE ((fr.setSc 7 (if b then 1 else 0)).setSc 4
      (evalE (fr.setSc 7 (if b then 1 else 0)) (.add (.mul (.const 2) (.var 4)) (.var 7))))
        (.add (.var 8) (.const 1)))) h2 (fun b => lawEx_assign procs 8 _ _)
  rw [forStep, Dist.map_map]
  convert h3 using 2
  funext b
  cases b <;> simp [hfr, forRepr, ufr, evalE, Frame.setSc, setPad, Frame.getSc]

theorem forGuard_ne (K cap : ℤ) (nb : ℕ) (att got : ℤ) (a : FS) :
    evalE (forRepr K cap nb att got a) (.lt (.var 8) (.var 2)) ≠ 0 ↔ a.1 < nb := by
  simp [evalE, forRepr, ufr, Frame.getSc]

/-- The coin loop, as a `while`, from a state with `nb - i = k` iterations left. -/
theorem lawEx_forLoop (procs : List Stmt) (K cap : ℤ) (nb : ℕ) (att got : ℤ) :
    ∀ (k : ℕ) (a : FS), (a.1 + k = nb ∧ a.2.1 < 2 ^ a.1 ∧ a.2.2 ≤ 1) →
      LawEx procs (.while (.lt (.var 8) (.var 2)) (.seq (.seq (.coin 7)
        (.assign 4 (.add (.mul (.const 2) (.var 4)) (.var 7))))
        (.assign 8 (.add (.var 8) (.const 1))))) (forRepr K cap nb att got a) (fun o => o.fr)
        ((Dist.iter forStep
          (fun a => evalE (forRepr K cap nb att got a) (.lt (.var 8) (.var 2)) ≠ 0)
          k a).map (forRepr K cap nb att got)) := by
  refine lawEx_while_fin (forRepr K cap nb att got) forStep
    (fun k a => a.1 + k = nb ∧ a.2.1 < 2 ^ a.1 ∧ a.2.2 ≤ 1) ?_ ?_ ?_ ?_
  · refine ((Set.finite_Iic nb).prod ((Set.finite_Iio (2 ^ nb)).prod (Set.finite_Iic 1))).subset ?_
    rintro a ⟨k, h1, h2, h3⟩
    refine ⟨by simp only [Set.mem_Iic]; omega, ?_, h3⟩
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
  · intro a h
    have : a.1 = nb := by omega
    simp [evalE, forRepr, ufr, Frame.getSc, this]
  · intro a _ _
    exact lawEx_forBody procs K cap nb att got a
  · intro k a h hc z hz
    have hc' := (forGuard_ne K cap nb att got a).1 hc
    simp only [forStep, Dist.map, Dist.bernoulli, List.map_cons, List.map_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hz
    have hp := pow_succ 2 a.1
    obtain ⟨h1, h2, h3⟩ := h
    rcases hz with rfl | rfl <;> simp [hp] <;> omega

theorem iter_forStep (K cap : ℤ) (nb : ℕ) (att got : ℤ) :
    ∀ (k : ℕ) (a : FS), a.1 + k = nb →
      Dist.iter forStep (fun a => evalE (forRepr K cap nb att got a) (.lt (.var 8) (.var 2)) ≠ 0)
        k a = (bitsAcc a.2.1 k).map (fun y => (nb, y, if k = 0 then a.2.2 else y % 2)) := by
  intro k
  induction k with
  | zero =>
    rintro ⟨j, x, c⟩ h
    simp only [Nat.add_zero] at h
    simp [Dist.iter, bitsAcc, h]
  | succ k ih =>
    rintro ⟨j, x, c⟩ h
    have hc : evalE (forRepr K cap nb att got (j, x, c)) (.lt (.var 8) (.var 2)) ≠ 0 :=
      (forGuard_ne K cap nb att got _).2 (by simp only at h ⊢; omega)
    rw [Dist.iter_succ_of_cont (step := forStep) (a := (j, x, c))
      (cont := fun a => evalE (forRepr K cap nb att got a) (.lt (.var 8) (.var 2)) ≠ 0) hc,
      forStep, Dist.bind_map_eq, bitsAcc, Dist.map_bind]
    have : ∀ b : Bool, Dist.iter forStep
        (fun a => evalE (forRepr K cap nb att got a) (.lt (.var 8) (.var 2)) ≠ 0) k
        ((j, x, c).1 + 1, 2 * (j, x, c).2.1 + if b then 1 else 0, if b then 1 else 0) =
        (bitsAcc (2 * x + if b then 1 else 0) k).map
          (fun y => (nb, y, if k + 1 = 0 then c else y % 2)) := by
      intro b
      rw [ih _ (by simp only at h ⊢; omega)]
      cases k with
      | zero => cases b <;> simp [bitsAcc]
      | succ k => simp
    simp only [this]

/-- The coin loop `forS 8 0 nb`, started (after its initial assignment) from `ufr` with `x = 0`:
the law of `x` is `bitsLaw nb`, and the coin register ends as the last bit. -/
theorem lawEx_forS (procs : List Stmt) (K cap : ℤ) (nb : ℕ) (att got : ℤ) (c0 : ℕ) (hc : c0 ≤ 1)
    (fr : Frame) (hfr : fr.setSc 8 0 = ufr K cap nb 0 att got c0 0) :
    LawEx procs (forS 8 (.const 0) (.var 2)
      (.seq (.coin 7) (.assign 4 (.add (.mul (.const 2) (.var 4)) (.var 7))))) fr
      (fun o => o.fr)
      ((bitsLaw nb).map fun y : ℕ => ufr K cap nb y att got ((if nb = 0 then c0 else y % 2 : ℕ) : ℤ)
        nb) := by
  unfold forS
  refine lawEx_assign_seq frameProj_fr (fr' := forRepr K cap nb att got (0, 0, c0))
    (by simpa [evalE, forRepr] using hfr) ?_
  have key := lawEx_forLoop procs K cap nb att got nb (0, 0, c0) ⟨by simp, by simp, hc⟩
  rw [iter_forStep K cap nb att got nb (0, 0, c0) (by simp), Dist.map_map] at key
  exact key

end IntegerFactorization.Model
