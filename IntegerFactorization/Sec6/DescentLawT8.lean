import IntegerFactorization.Sec6.DescentLawT3H

/-!
# Tier `pT8` of the trial body: `wt` twice and the coin (program-semantics work, Sec. 6)
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section T8

variable {pp : ParamProgs}

/-- `res := 1` (accept) preserves `LoopInv`, given the `Acc` facts. -/
theorem LoopInv.setRes1 {n : NC} {cp : Caps} {f : Frame} (h : n.LoopInv cp f)
    (hres : f.getSc FP.RN.res = 0)
    (hacc : n.Acc (f.getSc FP.RN.a, f.getSc FP.RN.b) f) :
    n.LoopInv cp (f.setSc FP.RN.res 1) := by
  obtain ⟨hl, hT, hEr, hj, hkk, hk0, hg0, -, -, -, hr⟩ := h
  have hne : ∀ x, x ≠ FP.RN.res → (f.setSc FP.RN.res 1).getSc x = f.getSc x :=
    fun x hx => by simp [Frame.getSc_setSc, hx]
  obtain ⟨-, a1, a2, a3, a4, a5, a6, a7, a8⟩ := hacc
  have hl' : n.Load (f.setSc FP.RN.res 1) := NC.Load_setSc _ (by decide) hl
  refine ⟨hl', ?_, ?_, ?_, ?_, ?_, ?_, Or.inr (Or.inl ?_), fun _ => ?_, fun h => ?_, ?_⟩
  · rw [hne _ (by decide)]; exact hT
  · rw [hne _ (by decide)]; exact hEr
  · rw [hne _ (by decide)]; exact hj
  · rw [hne _ (by decide)]; exact hkk
  · rw [hne _ (by decide)]; exact hk0
  · rw [hne _ (by decide)]; exact hg0
  · simp [Frame.getSc_setSc]
  · refine ⟨hl', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Frame.getSc_setSc] using a1
    · simpa [Frame.getSc_setSc] using a2
    · simpa [Frame.getSc_setSc] using a3
    · simpa [Frame.getSc_setSc] using a4
    · simpa [Frame.getSc_setSc] using a5
    · simpa [Frame.getSc_setSc] using a6
    · simpa using a7
    · simpa using a8
  · simp [Frame.getSc_setSc] at h
  · rw [hne _ (by decide)]; exact hr

theorem facWord_length_eq (L : List ℕ) (e : ℕ → ℕ) :
    (L.flatMap fun p : ℕ => [(p : ℤ), (e p : ℤ)]).length = 2 * L.length := by
  induction L with
  | nil => simp
  | cons p L ih => simp [List.flatMap_cons, ih]; ring

theorem facWord_length_even (L : List ℕ) (e : ℕ → ℕ) :
    Even (L.flatMap fun p : ℕ => [(p : ℤ), (e p : ℤ)]).length :=
  ⟨L.length, by rw [facWord_length_eq]; ring⟩

theorem facWord_getD_even (L : List ℕ) (e : ℕ → ℕ) (i : ℕ) (hi : i < L.length) :
    (L.flatMap fun p : ℕ => [(p : ℤ), (e p : ℤ)]).getD (2 * i) 0 = ((L[i] : ℕ) : ℤ) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons p L ih =>
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using hi)
      have h2 : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
      rw [h2]
      simpa [List.flatMap_cons] using this

theorem decode_flatMap (L : List ℕ) (e : ℕ → ℕ) :
    decodeFactored (L.flatMap fun p : ℕ => [(p : ℤ), (e p : ℤ)]) =
      (L.map fun p => p ^ e p).prod := by
  induction L with
  | nil => simp [decodeFactored]
  | cons p L ih => simp [List.flatMap_cons, decodeFactored, ih]

/-- A factorization word of `m ≥ 1` has the shape required by the `wt` leaf. -/
theorem facWord_wtShape (m : ℕ) (hm : 1 ≤ m) :
    Even (FP.facWord m).length ∧
      (∀ i, 2 * i < (FP.facWord m).length → ((FP.facWord m).getD (2 * i) 0).toNat.Prime) ∧
      decodeFactored (FP.facWord m) = m := by
  unfold FP.facWord
  refine ⟨facWord_length_even _ _, fun i hi => ?_, ?_⟩
  · have h2 : i < (m.primeFactors.sort (· ≤ ·)).length := by
      rw [facWord_length_eq] at hi
      omega
    rw [facWord_getD_even _ _ i h2]
    simp only [Int.toNat_natCast]
    exact Nat.prime_of_mem_primeFactors ((Finset.mem_sort _).1 (List.getElem_mem h2))
  · rw [decode_flatMap]
    have hnd := Finset.sort_nodup m.primeFactors (· ≤ ·)
    have := List.prod_toFinset (fun p : ℕ => p ^ m.factorization p) hnd
    rw [Finset.sort_toFinset] at this
    rw [← this]
    exact (Nat.prod_primeFactors_pow_factorization (n := m) (by omega)).symm

theorem tuned_ten_le (P : Params) (X : ℚ) (k : ℕ) (h : 2 ^ 100 ≤ (P.tuned X k).2) :
    10 ≤ (P.tuned X k).1 := by
  obtain ⟨⟨-, -, -, -, -, h10, -⟩, hu⟩ := tuned_fst_of_pos (P := P) (X := X) (k := k)
    (lt_of_lt_of_le (by positivity) h)
  rw [hu]
  omega

/-- **Tier 8** (`pT8`): `wt` twice, the coin `bern`; `res := 1` on a success, `2` on a timeout. -/
theorem stage_T8 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) {k0 : ℤ} {f : Frame}
    (hf : TB n (Caps.prog pp n.C.P.N) k0 w f)
    (hC : 1 ≤ n.X.fs n.ι w / n.q) (hC2 : 1 ≤ n.X.fs n.ι.other w)
    (hfC : f.getAr FP.RN.facC = FP.facWord (n.X.fs n.ι w / n.q).toNat)
    (hfC2 : f.getAr FP.RN.facC2 = FP.facWord (n.X.fs n.ι.other w).toNat)
    (hy1 : f.getSc FP.RN.y1 = ((n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.2 : ℤ))
    (hu1 : f.getSc FP.RN.u1 = ((n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.1 : ℤ))
    (hy2 : f.getSc FP.RN.y2 = ((n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.2 : ℤ))
    (hu2 : f.getSc FP.RN.u2 = ((n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.1 : ℤ))
    (hb1 : 2 ^ 100 ≤ (n.X.tunedNode (n.C.P.bucket n.q) n.q w).1.2)
    (hb2 : 2 ^ 100 ≤ (n.X.tunedNode (n.C.P.bucket n.q) n.q w).2.2) :
    Stage (PR pp) (FP.pT8 (LIx pp)) f (TJ n (Caps.prog pp n.C.P.N) k0) tview
      (DescCtx.nt6 n.X (Caps.prog pp n.C.P.N) n.ι (n.C.P.bucket n.q) n.q n.rq n.H w) := by
  sorry

end T8

end IntegerFactorization
