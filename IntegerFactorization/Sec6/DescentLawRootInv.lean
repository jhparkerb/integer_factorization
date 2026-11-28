import IntegerFactorization.Sec6.DescentLawRootBase
import IntegerFactorization.Sec6.DescentLawNode

/-!
# Invariant lemmas of the root trial loop (Sec. 6)

`RC.LoopInv` is preserved by the scratch-register updates of the root trial; the views
`rlsView`, `rtview` (Sec6/DescentLawRootBase.lean). Root analogues of the lemmas of
Sec6/DescentLawTrial.lean (`LoopInv.of_pres`, `setRes2`, `setRes3`, `setK`, `lsView_succ`).
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

/-! ### Invariant lemmas -/

/-- The registers pinned by `LoopInv` and not written by the trial body. -/
def keyScR : List ℕ := RC.loadScs ++ [FP.RN.T, FP.RN.E, FP.RN.k, FP.RN.res]

/-- A frame agreeing with a `res = 0` frame of `LoopInv` outside the scratch registers is a
`LoopInv` frame with `res = 0` and the same counter, provided `0 ≤ g`. -/
theorem RC.LoopInv.of_pres {r : RC} {cp : Caps} {f f' : Frame} {ss as : List ℕ}
    (h : r.LoopInv cp f) (hres : f.getSc FP.RN.res = 0) (hp : Pres ss as f f')
    (hss : ∀ y ∈ keyScR, y ∉ ss) (has : ∀ a ∈ RC.loadArs, a ∉ as)
    (hg : 0 ≤ f'.getSc FP.RN.g) :
    r.LoopInv cp f' ∧ f'.getSc FP.RN.res = 0 ∧ f'.getSc FP.RN.k = f.getSc FP.RN.k := by
  have key : ∀ y ∈ keyScR, f'.getSc y = f.getSc y := fun y hy => hp.1 y (hss y hy)
  have kT := key FP.RN.T (by simp [keyScR])
  have kE := key FP.RN.E (by simp [keyScR])
  have kk' := key FP.RN.k (by simp [keyScR])
  have kres := key FP.RN.res (by simp [keyScR])
  obtain ⟨hl, hT, hEr, hk0, hg0, -, -, -⟩ := h
  have hl' : r.Load f' :=
    RC.Load.of_pres hl hp (fun x hx => hss x (List.mem_append_left _ hx)) has
  refine ⟨⟨hl', ?_, ?_, ?_, hg, Or.inl ?_, fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · rw [kT]; exact hT
  · rw [kE]; exact hEr
  · rw [kk']; exact hk0
  · rw [kres]; exact hres
  · rw [kres, hres] at h; exact absurd h (by decide)
  · rw [kres, hres] at h; exact absurd h (by decide)
  · rw [kres]; exact hres
  · rw [kk']

theorem RC.Load.setSc {r : RC} {f : Frame} {x : ℕ} (v : ℤ) (hx : x ∉ RC.loadScs)
    (h : r.Load f) : r.Load (f.setSc x v) :=
  RC.Load.of_pres h (Pres.setSc x v f)
    (fun y hy hyx => hx (by rw [List.mem_singleton] at hyx; subst hyx; exact hy))
    (fun a _ => by simp)

/-- `res := 2` (the trial fails) preserves `LoopInv`. -/
theorem RC.LoopInv.setRes2 {r : RC} {cp : Caps} {f : Frame} (h : r.LoopInv cp f) :
    r.LoopInv cp (f.setSc FP.RN.res 2) := by
  obtain ⟨hl, hT, hEr, hk0, hg0, -, -, -⟩ := h
  have hne : ∀ x, x ≠ FP.RN.res → (f.setSc FP.RN.res 2).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  refine ⟨RC.Load.setSc _ (by decide) hl, ?_, ?_, ?_, ?_, Or.inr (Or.inr (Or.inl ?_)),
    fun h => ?_, fun h => ?_⟩
  · rw [hne _ (by decide)]; exact hT
  · rw [hne _ (by decide)]; exact hEr
  · rw [hne _ (by decide)]; exact hk0
  · rw [hne _ (by decide)]; exact hg0
  · simp [Frame.getSc_setSc]
  · simp [Frame.getSc_setSc] at h
  · simp [Frame.getSc_setSc] at h

/-- `res := 1` (accept) preserves `LoopInv`, given the `Acc` facts. -/
theorem RC.LoopInv.setRes1 {r : RC} {cp : Caps} {f : Frame} (h : r.LoopInv cp f)
    (hacc : r.Acc ((f.getSc FP.RN.a, f.getSc FP.RN.b), f.getSc FP.RN.nrat) f) :
    r.LoopInv cp (f.setSc FP.RN.res 1) := by
  obtain ⟨hl, hT, hEr, hk0, hg0, -, -, -⟩ := h
  have hne : ∀ x, x ≠ FP.RN.res → (f.setSc FP.RN.res 1).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hacc
  have hl' : r.Load (f.setSc FP.RN.res 1) := RC.Load.setSc _ (by decide) hl
  refine ⟨hl', ?_, ?_, ?_, ?_, Or.inr (Or.inl ?_), fun _ => ?_, fun h => ?_⟩
  · rw [hne _ (by decide)]; exact hT
  · rw [hne _ (by decide)]; exact hEr
  · rw [hne _ (by decide)]; exact hk0
  · rw [hne _ (by decide)]; exact hg0
  · simp [Frame.getSc_setSc]
  · refine ⟨hl', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Frame.getSc_setSc] using a1
    · simpa [Frame.getSc_setSc] using a2
    · simpa [Frame.getSc_setSc] using a3
    · simpa [Frame.getSc_setSc] using a4
    · simpa [Frame.getSc_setSc] using a5
    · simpa using a6
    · simpa using a7
    · simpa using a8
    · simpa using a9
  · simp [Frame.getSc_setSc] at h

/-- `res := 3` with `1 < g < N` (the trial splits) preserves `LoopInv`. -/
theorem RC.LoopInv.setRes3 {r : RC} {cp : Caps} {f : Frame} (h : r.LoopInv cp f)
    (hg : 1 < f.getSc FP.RN.g ∧ f.getSc FP.RN.g < r.C.P.N) :
    r.LoopInv cp (f.setSc FP.RN.res 3) := by
  obtain ⟨hl, hT, hEr, hk0, hg0, -, -, -⟩ := h
  have hne : ∀ x, x ≠ FP.RN.res → (f.setSc FP.RN.res 3).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  refine ⟨RC.Load.setSc _ (by decide) hl, ?_, ?_, ?_, ?_, Or.inr (Or.inr (Or.inr ?_)),
    fun h => ?_, fun _ => ?_⟩
  · rw [hne _ (by decide)]; exact hT
  · rw [hne _ (by decide)]; exact hEr
  · rw [hne _ (by decide)]; exact hk0
  · rw [hne _ (by decide)]; exact hg0
  · simp [Frame.getSc_setSc]
  · simp [Frame.getSc_setSc] at h
  · rw [hne _ (by decide)]; exact hg

/-- `k := v` (`v ≥ 0`) preserves `LoopInv`. -/
theorem RC.LoopInv.setK {r : RC} {cp : Caps} {f : Frame} (h : r.LoopInv cp f) (v : ℤ)
    (hv : 0 ≤ v) : r.LoopInv cp (f.setSc FP.RN.k v) := by
  obtain ⟨hl, hT, hEr, hk0, hg0, hr0, hacc, hspl⟩ := h
  have hne : ∀ x, x ≠ FP.RN.k → (f.setSc FP.RN.k v).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  have hl' : r.Load (f.setSc FP.RN.k v) := RC.Load.setSc _ (by decide) hl
  refine ⟨hl', ?_, ?_, by simpa using hv, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [hne _ (by decide)]; exact hT
  · rw [hne _ (by decide)]; exact hEr
  · rw [hne _ (by decide)]; exact hg0
  · simpa [Frame.getSc_setSc] using hr0
  · have h' : f.getSc FP.RN.res = 1 := by simpa [Frame.getSc_setSc] using h
    have hA := hacc h'
    obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hA
    refine ⟨hl', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Frame.getSc_setSc] using a1
    · simpa [Frame.getSc_setSc] using a2
    · simpa [Frame.getSc_setSc] using a3
    · simpa [Frame.getSc_setSc] using a4
    · simpa [Frame.getSc_setSc] using a5
    · simpa [Frame.getSc_setSc] using a6
    · simpa [Frame.getSc_setSc] using a7
    · simpa [Frame.getSc_setSc] using a8
    · simpa using a9
  · have h' : f.getSc FP.RN.res = 3 := by simpa [Frame.getSc_setSc] using h
    simpa [Frame.getSc_setSc] using hspl h'

theorem rlsView_succ (r : RC) (cp : Caps) (f : Frame) (hf : r.LoopInv cp f) :
    rlsView (f.setSc FP.RN.k (f.getSc FP.RN.k + 1)) =
      lsOfStepG (f.getSc FP.RN.k).toNat (rtview f) := by
  have hk0 : 0 ≤ f.getSc FP.RN.k := hf.2.2.2.1
  have e : ((f.getSc FP.RN.k + 1).toNat) = (f.getSc FP.RN.k).toNat + 1 := by omega
  have hne : ∀ x, x ≠ FP.RN.k → (f.setSc FP.RN.k (f.getSc FP.RN.k + 1)).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  unfold rlsView rtview
  rw [hne FP.RN.res (by decide), hne FP.RN.a (by decide), hne FP.RN.b (by decide),
    hne FP.RN.g (by decide), hne FP.RN.nrat (by decide)]
  simp only [Frame.getSc_setSc, ite_true, e]
  split_ifs <;> simp [lsOfStepG]

theorem rlsView_of_res0 (f : Frame) (h : f.getSc FP.RN.res = 0) :
    rlsView f = ((f.getSc FP.RN.k).toNat, none) := by
  simp [rlsView, h]

theorem rlsView_snd_none (f : Frame) : (rlsView f).2 = none ↔ f.getSc FP.RN.res = 0 := by
  unfold rlsView
  split_ifs <;> simp_all


/-- The invariant of the root trial body: `LoopInv` and the counter fixed at `k0`. -/
def TJr (r : RC) (cp : Caps) (k0 : ℤ) (f : Frame) : Prop :=
  r.LoopInv cp f ∧ f.getSc FP.RN.k = k0

/-- Start of a root trial after the draw: `res = 0` and `(a, b) = w`. -/
def TBr (r : RC) (cp : Caps) (k0 : ℤ) (w : ℤ × ℤ) (f : Frame) : Prop :=
  TJr r cp k0 f ∧ f.getSc FP.RN.res = 0 ∧ f.getSc FP.RN.a = w.1 ∧ f.getSc FP.RN.b = w.2


end IntegerFactorization
