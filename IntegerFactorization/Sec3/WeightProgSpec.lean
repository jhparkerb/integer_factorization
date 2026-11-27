import IntegerFactorization.Sec3.WeightProgCtx

/-!
# The evaluator program for `w̃_{y₁,u₀}(n)` and its component specifications

Registers: `0 y₁`, `1 u₀`, `2 i` (outer counter), `3 j` (inner counter), `4 pᵢ`, `5 E`
(exponent of `pᵢ` in `n`), `6 first`, `7 c`, `8 F`, `9 m`, `10 t`, `11 g`, `12 inP`, `13 K`.
-/

namespace IntegerFactorization.WP

open Finset WS Model
open scoped Nat

abbrev V (x : ℕ) : Expr := .var x
abbrev C (z : ℤ) : Expr := .const z

/-- `e⁺ = max e 0`. -/
def posE (e : Expr) : Expr := .mul (.lt (C 0) e) e
/-- `fac[2 v]`. -/
def pE (v : ℕ) : Expr := .get 0 (.mul (C 2) (V v))
/-- `fac[2 v + 1]`. -/
def eE (v : ℕ) : Expr := .get 0 (.add (.mul (C 2) (V v)) (C 1))

/-- Body of the inner loop: accumulate the exponent of `pᵢ` and detect an earlier occurrence. -/
def innerBody : Stmt :=
  .ite (.eq (pE 3) (V 4))
    (.seq (.assign 5 (.add (V 5) (posE (eE 3)))) (.ite (.lt (V 3) (V 2)) (.assign 6 (C 0)) .skip))
    .skip

/-- The inner loop. -/
def innerS : Stmt := forS 3 (C 0) (V 13) innerBody

section Pred

variable (cx : Ctx)

/-- The static registers. -/
def Stat (ρ : ℕ → ℤ) (A : List ℤ) : Prop :=
  A = cx.fac ∧ ρ 0 = cx.y ∧ ρ 1 = cx.u ∧ ρ 13 = cx.K

/-- The invariant of the register `m`. -/
def Minv (m : ℤ) (S : Finset ℕ) : Prop :=
  1 ≤ m ∧ (m = (MS cx.y cx.n S : ℤ) ∨ ((cx.y : ℤ) < m ∧ (cx.y : ℤ) < (MS cx.y cx.n S : ℤ)))

/-- The accumulators after the primes of `S`. -/
def Acc (ρ : ℕ → ℤ) (S : Finset ℕ) : Prop :=
  ρ 7 = (cS cx.y cx.n S : ℤ) ∧ ρ 8 = (FS cx.y cx.u cx.n S : ℤ) ∧ Minv cx (ρ 9) S

/-- Partial sum of the exponents of `pᵢ` over the first `s` pairs. -/
def sumN (t s : ℕ) : ℕ := ∑ j ∈ range s, if pl cx.fac j = pl cx.fac t then el cx.fac j else 0

/-- `1` unless an earlier pair (`j < t`) among the first `s` has the prime `pₜ`. -/
def flagTo (t s : ℕ) : ℤ := if ∃ j < s, j < t ∧ pl cx.fac j = pl cx.fac t then 0 else 1

/-- Invariant of the inner loop after `s` pairs. -/
def PhiIn (t : ℕ) (S : Finset ℕ) (s : ℕ) (ρ : ℕ → ℤ) (A : List ℤ) : Prop :=
  Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S ∧ ρ 4 = pz cx.fac t ∧ ρ 5 = (sumN cx t s : ℤ) ∧
    ρ 6 = flagTo cx t s

end Pred

/-! ### Evaluation of the expressions -/

section Eval

variable {ρ : ℕ → ℤ} {A : List ℤ}

theorem ev_var {x : ℕ} (hx : x < NR) : evalE (enc ρ A) (V x) = ρ x := by
  simp [evalE, getSc_enc, hx]

theorem ev_const (z : ℤ) : evalE (enc ρ A) (C z) = z := rfl

theorem ev_posE (e : Expr) : evalE (enc ρ A) (posE e) = ((evalE (enc ρ A) e).toNat : ℤ) := by
  simp only [posE, evalE]
  by_cases h : 0 < evalE (enc ρ A) e
  · simp [h, Int.toNat_of_nonneg h.le]
  · push Not at h
    simp [Int.toNat_of_nonpos h, not_lt.2 h]

theorem ev_pE {fac : List ℤ} {v j : ℕ} (hv : v < NR) (hρ : ρ v = j) :
    evalE (enc ρ fac) (pE v) = pz fac j := by
  have hg : (enc ρ fac).getSc v = ρ v := by rw [getSc_enc, ite_eq_left hv]
  simp only [pE, evalE, V, hg, hρ, getAr_enc, ite_true]
  have : (2 * (j : ℤ)).toNat = 2 * j := by omega
  simp [this, pz]

theorem ev_eE {fac : List ℤ} {v j : ℕ} (hv : v < NR) (hρ : ρ v = j) :
    evalE (enc ρ fac) (eE v) = ez fac j := by
  have hg : (enc ρ fac).getSc v = ρ v := by rw [getSc_enc, ite_eq_left hv]
  simp only [eE, evalE, V, hg, hρ, getAr_enc, ite_true]
  have : (2 * (j : ℤ) + 1).toNat = 2 * j + 1 := by omega
  simp [this, ez]

end Eval

/-! ### The inner loop -/

section Inner

variable (cx : Ctx) {procs : List Stmt}

theorem sumN_succ (t s : ℕ) :
    sumN cx t (s + 1) = sumN cx t s + if pl cx.fac s = pl cx.fac t then el cx.fac s else 0 := by
  unfold sumN; rw [sum_range_succ]

theorem sumN_le (t s : ℕ) (hs : s ≤ cx.K) : sumN cx t s ≤ ∑ j ∈ range cx.K, el cx.fac j := by
  unfold sumN
  calc ∑ j ∈ range s, (if pl cx.fac j = pl cx.fac t then el cx.fac j else 0)
      ≤ ∑ j ∈ range s, el cx.fac j := Finset.sum_le_sum fun j _ => by split_ifs <;> simp
    _ ≤ ∑ j ∈ range cx.K, el cx.fac j :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hs)

theorem sumN_Z (t s : ℕ) (hs : s ≤ cx.K) : (sumN cx t s : ℤ) ≤ cx.Z :=
  le_trans (by exact_mod_cast sumN_le cx t s hs) cx.sumel_Z

theorem pz_eq_iff {s t : ℕ} (hs : s < cx.K) (ht : t < cx.K) :
    pz cx.fac s = pz cx.fac t ↔ pl cx.fac s = pl cx.fac t := by
  rw [← cx.pl_cast hs, ← cx.pl_cast ht]; exact_mod_cast Iff.rfl

theorem flagTo_succ (t s : ℕ) :
    flagTo cx t (s + 1) = if pl cx.fac s = pl cx.fac t ∧ s < t then 0 else flagTo cx t s := by
  unfold flagTo
  by_cases h : pl cx.fac s = pl cx.fac t ∧ s < t
  · rw [ite_eq_left h, ite_eq_left]; exact ⟨s, Nat.lt_succ_self _, h.2, h.1⟩
  · rw [ite_eq_right h]
    by_cases h2 : ∃ j < s, j < t ∧ pl cx.fac j = pl cx.fac t
    · rw [ite_eq_left h2, ite_eq_left]; obtain ⟨j, hj, h⟩ := h2; exact ⟨j, by omega, h⟩
    · rw [ite_eq_right h2, ite_eq_right]
      rintro ⟨j, hj, hj2, hj3⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact h2 ⟨j, hj, hj2, hj3⟩
      · exact h ⟨hj3, hj2⟩

/-- The middle assertion of the then-branch (after `5 := 5 + e⁺`). -/
def PmIn (t : ℕ) (S : Finset ℕ) (s : ℕ) (ρ : ℕ → ℤ) (A : List ℤ) : Prop :=
  ρ 3 = s ∧ Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S ∧ ρ 4 = pz cx.fac t ∧
    ρ 5 = (sumN cx t (s + 1) : ℤ) ∧ ρ 6 = flagTo cx t s ∧ pl cx.fac s = pl cx.fac t

/-- The target assertion of the inner body. -/
def PsiIn (t : ℕ) (S : Finset ℕ) (s : ℕ) (ρ : ℕ → ℤ) (A : List ℤ) : Prop :=
  ρ 3 = s ∧ PhiIn cx t S (s + 1) ρ A

theorem inner_cond (t s : ℕ) (ht : t < cx.K) (hs : s < cx.K) (S : Finset ℕ) (ρ : ℕ → ℤ)
    (A : List ℤ) (h : ρ 3 = s ∧ PhiIn cx t S s ρ A) :
    evalE (enc ρ A) (.eq (pE 3) (V 4)) = if pl cx.fac s = pl cx.fac t then 1 else 0 := by
  obtain ⟨h3, ⟨hA, h0, h1, h13⟩, h2, hAcc, h4, h5, h6⟩ := h
  subst hA
  rw [show evalE (enc ρ cx.fac) (.eq (pE 3) (V 4)) =
    if evalE (enc ρ cx.fac) (pE 3) = evalE (enc ρ cx.fac) (V 4) then 1 else 0 from rfl]
  rw [ev_pE (by decide : 3 < NR) h3, ev_var (by decide : 4 < NR), h4]
  by_cases h : pl cx.fac s = pl cx.fac t
  · rw [ite_eq_left ((pz_eq_iff cx hs ht).2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h ((pz_eq_iff cx hs ht).1 h')), ite_eq_right h]

theorem inner_assign5 (t s : ℕ) (ht : t < cx.K) (hs : s < cx.K) (S : Finset ℕ) :
    Spec procs (.assign 5 (.add (V 5) (posE (eE 3))))
      (Pf cx.Z cx.La fun ρ A => (ρ 3 = s ∧ PhiIn cx t S s ρ A) ∧
        evalE (enc ρ A) (.eq (pE 3) (V 4)) ≠ 0) (Pf cx.Z cx.La (PmIn cx t S s))
      (Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  refine specAs cx.Z_ge cx.La_le (by decide) (by simp [Small, LG.Small, posE, eE])
    (by simp [Expr.nodes, posE, eE]) ?_
  rintro ρ A hb ⟨hΦ, hne⟩
  have hc := inner_cond cx t s ht hs S ρ A hΦ
  obtain ⟨h3, ⟨hA, h0, h1, h13⟩, h2, hAcc, h4, h5, h6⟩ := hΦ
  have hpl : pl cx.fac s = pl cx.fac t := by
    by_contra h; rw [hc, ite_eq_right h] at hne; exact hne rfl
  subst hA
  have hev : evalE (enc ρ cx.fac) (.add (V 5) (posE (eE 3))) = (sumN cx t (s + 1) : ℤ) := by
    rw [show evalE (enc ρ cx.fac) (.add (V 5) (posE (eE 3))) =
      evalE (enc ρ cx.fac) (V 5) + evalE (enc ρ cx.fac) (posE (eE 3)) from rfl,
      ev_var (by decide : 5 < NR), ev_posE, ev_eE (by decide : 3 < NR) h3, h5, sumN_succ,
      ite_eq_left hpl]
    simp [el]
  rw [hev]
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]; exact sumN_Z cx t (s + 1) (by omega)
  · unfold PmIn Stat Acc
    simp only [Function.update_apply]
    simp [h3, h0, h1, h13, h2, h4, h6, hpl, hAcc.1, hAcc.2.1, hAcc.2.2]

theorem inner_setflag (t s : ℕ) (S : Finset ℕ) :
    Spec procs (.ite (.lt (V 3) (V 2)) (.assign 6 (C 0)) .skip) (Pf cx.Z cx.La (PmIn cx t S s))
      (Pf cx.Z cx.La (PsiIn cx t S s)) (2 * Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  have hZ := cx.Z_ge
  have hL := cx.La_le
  have hc4 := Fb_le_Cs cx.Z cx.La
  have hΨ : ∀ (ρ : ℕ → ℤ) (A : List ℤ), (ρ 3 = s ∧ Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S ∧
      ρ 4 = pz cx.fac t ∧
      ρ 5 = (sumN cx t (s + 1) : ℤ)) → ρ 6 = flagTo cx t (s + 1) → PsiIn cx t S s ρ A := by
    rintro ρ A ⟨h3, hst, h2, hAcc, h4, h5⟩ h6'
    exact ⟨h3, hst, h2, hAcc, h4, h5, h6'⟩
  have hlt : ∀ (ρ : ℕ → ℤ) (A : List ℤ), PmIn cx t S s ρ A →
      evalE (enc ρ A) (.lt (V 3) (V 2)) = if s < t then 1 else 0 := by
    rintro ρ A ⟨h3, hst, h2, -⟩
    rw [show evalE (enc ρ A) (.lt (V 3) (V 2)) =
      if evalE (enc ρ A) (V 3) < evalE (enc ρ A) (V 2) then 1 else 0 from rfl,
      ev_var (by decide : 3 < NR), ev_var (by decide : 2 < NR), h3, h2]
    by_cases h : s < t
    · rw [ite_eq_left (by exact_mod_cast h), ite_eq_left h]
    · rw [ite_eq_right (by exact_mod_cast h), ite_eq_right h]
  have := specIt (procs := procs) (Z := cx.Z) (La := cx.La) (Φ := PmIn cx t S s)
    (Ψ := PsiIn cx t S s) (c := .lt (V 3) (V 2)) (s := .assign 6 (C 0)) (t := .skip)
    (Tb := Cs cx.Z cx.La) hZ hL (by simp [Small, LG.Small]) (by simp [Expr.nodes]) ?_ ?_
  · exact this.mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl
  · refine specAs hZ hL (by decide) (by simp [Small, LG.Small]) (by simp [Expr.nodes]) ?_
    rintro ρ A hb ⟨hPm, hne⟩
    have hlt' := hlt ρ A hPm
    obtain ⟨h3, hst, h2, hAcc, h4, h5, h6, hpl⟩ := hPm
    have hst' : s < t := by
      by_contra h; rw [hlt', ite_eq_right h] at hne; exact hne rfl
    have hev : evalE (enc ρ A) (C 0) = 0 := rfl
    rw [hev]
    refine ⟨by rw [abs_zero]; positivity, hΨ _ _ ?_ ?_⟩
    · unfold Stat Acc
      simp only [Function.update_apply]
      unfold Stat at hst
      unfold Acc at hAcc
      simp [h3, h2, h4, h5, hpl, hst.1, hst.2.1, hst.2.2.1, hst.2.2.2, hAcc.1, hAcc.2.1,
        hAcc.2.2]
    · simp [flagTo_succ, hpl, hst']
  · have hsk := spec_skip (procs := procs) (P := Pf cx.Z cx.La fun ρ A => PmIn cx t S s ρ A ∧
      evalE (enc ρ A) (.lt (V 3) (V 2)) = 0) (S := Fb cx.Z cx.La) (by
        rintro fr ⟨ρ, A, rfl, hb, -⟩; exact size_enc_le hb)
    refine hsk.mono (fun _ h => h) ?_ (by omega) le_rfl
    rintro fr ⟨ρ, A, rfl, hb, hPm, hz⟩
    refine ⟨ρ, A, rfl, hb, hΨ ρ A
      (by obtain ⟨a, b, c, d, e, f, -⟩ := hPm; exact ⟨a, b, c, d, e, f⟩) ?_⟩
    have hlt' := hlt ρ A hPm
    have hst' : ¬ s < t := by
      by_contra h; rw [hlt', ite_eq_left h] at hz; exact one_ne_zero hz
    rw [flagTo_succ]
    have hpl := hPm.2.2.2.2.2.2.2
    simp only [hst', and_false, ite_eq_right, not_false_eq_true]
    exact hPm.2.2.2.2.2.2.1

theorem innerBody_spec (t s : ℕ) (ht : t < cx.K) (hs : s < cx.K) (S : Finset ℕ) :
    Spec procs innerBody (Pf cx.Z cx.La fun ρ A => ρ 3 = s ∧ PhiIn cx t S s ρ A)
      (Pf cx.Z cx.La fun ρ A => ρ 3 = s ∧ PhiIn cx t S (s + 1) ρ A)
      (4 * Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  have hc4 := Fb_le_Cs cx.Z cx.La
  have hthen := specSq (inner_assign5 (procs := procs) cx t s ht hs S)
    (inner_setflag (procs := procs) cx t s S)
  have := specIt (procs := procs) (Z := cx.Z) (La := cx.La)
    (Φ := fun ρ A => ρ 3 = s ∧ PhiIn cx t S s ρ A) (Ψ := PsiIn cx t S s)
    (c := .eq (pE 3) (V 4)) (s := .seq (.assign 5 (.add (V 5) (posE (eE 3))))
      (.ite (.lt (V 3) (V 2)) (.assign 6 (C 0)) .skip)) (t := .skip) (Tb := 3 * Cs cx.Z cx.La)
    cx.Z_ge cx.La_le (by simp [Small, LG.Small, pE]) (by simp [Expr.nodes, pE])
    (hthen.mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl) ?_
  · unfold innerBody
    exact this.mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl
  · have hsk := spec_skip (procs := procs) (P := Pf cx.Z cx.La fun ρ A =>
      (ρ 3 = s ∧ PhiIn cx t S s ρ A) ∧ evalE (enc ρ A) (.eq (pE 3) (V 4)) = 0)
      (S := Fb cx.Z cx.La) (by rintro fr ⟨ρ, A, rfl, hb, -⟩; exact size_enc_le hb)
    refine hsk.mono (fun _ h => h) ?_ (by omega) le_rfl
    rintro fr ⟨ρ, A, rfl, hb, hΦ, hz⟩
    refine ⟨ρ, A, rfl, hb, ?_⟩
    have hc := inner_cond cx t s ht hs S ρ A hΦ
    have hpl : pl cx.fac s ≠ pl cx.fac t := by
      intro h; rw [hc, ite_eq_left h] at hz; exact one_ne_zero hz
    obtain ⟨h3, hst, h2, hAcc, h4, h5, h6⟩ := hΦ
    refine ⟨h3, hst, h2, hAcc, h4, ?_, ?_⟩
    · rw [h5, sumN_succ, ite_eq_right hpl]; simp
    · rw [h6, flagTo_succ, ite_eq_right (fun h => hpl h.1)]

theorem sumN_K (t : ℕ) (ht : t < cx.K) :
    sumN cx t cx.K = cx.n.factorization (pl cx.fac t) := by
  unfold sumN Ctx.n
  rw [fact_eq cx.hev cx.hP]
  rfl

theorem flagTo_K (t : ℕ) (ht : t < cx.K) :
    flagTo cx t cx.K = if pl cx.fac t ∈ (range t).image (pl cx.fac) then 0 else 1 := by
  unfold flagTo
  by_cases h : pl cx.fac t ∈ (range t).image (pl cx.fac)
  · obtain ⟨j, hj, hjt⟩ := Finset.mem_image.1 h
    rw [ite_eq_left h, ite_eq_left]
    exact ⟨j, by have := mem_range.1 hj; omega, mem_range.1 hj, hjt⟩
  · rw [ite_eq_right h, ite_eq_right]
    rintro ⟨j, -, hj, hjt⟩
    exact h (Finset.mem_image.2 ⟨j, mem_range.2 hj, hjt⟩)

theorem PhiIn_upd (t : ℕ) (S : Finset ℕ) (s : ℕ) (ρ : ℕ → ℤ) (A : List ℤ) (z : ℤ)
    (h : PhiIn cx t S s ρ A) : PhiIn cx t S s (Function.update ρ 3 z) A := by
  obtain ⟨⟨hA, h0, h1, h13⟩, h2, hAcc, h4, h5, h6⟩ := h
  unfold PhiIn Stat Acc
  simp only [Function.update_apply]
  unfold Acc at hAcc
  simp [hA, h0, h1, h13, h2, h4, h5, h6, hAcc.1, hAcc.2.1, hAcc.2.2]

theorem K_succ_Z : cx.K + 1 ≤ cx.Z := by
  have h1 : cx.K < 2 ^ cx.B := lt_of_le_of_lt cx.K_le cx.B_lt
  have h2 : 2 ^ cx.B ≤ cx.Z := by
    unfold Ctx.Z; exact Nat.pow_le_pow_right (by norm_num) (by have := cx.N0_le; omega)
  omega

/-- The inner loop computes the exponent of `pₜ` and whether `pₜ` occurs earlier. -/
theorem inner_spec (t : ℕ) (ht : t < cx.K) (S : Finset ℕ) :
    Spec procs innerS (Pf cx.Z cx.La (PhiIn cx t S 0))
      (Pf cx.Z cx.La fun ρ A => ρ 3 = cx.K ∧ PhiIn cx t S cx.K ρ A)
      (Cs cx.Z cx.La + (cx.K * (Cs cx.Z cx.La + (4 * Cs cx.Z cx.La + Cs cx.Z cx.La)) +
        Cs cx.Z cx.La)) (Fb cx.Z cx.La) := by
  have := specFor (procs := procs) (Z := cx.Z) (La := cx.La) (v := 3) (hi := V 13)
    (body := innerBody) 0 cx.K (Nat.zero_le _) (by norm_num) cx.Z_ge cx.La_le (by decide)
    (K_succ_Z cx) (PhiIn cx t S) ?_ (by simp [Small, LG.Small]) (by simp [Expr.nodes]) ?_
    (Tb := 4 * Cs cx.Z cx.La) ?_
  · simpa [innerS] using this
  · intro s ρ A z h; exact PhiIn_upd cx t S s ρ A z h
  · intro s ρ A hb h
    rw [ev_var (by decide : 13 < NR), h.1.2.2.2]
  · intro s _ hs; exact innerBody_spec cx t s ht hs S

end Inner


/-! ### The factorial loop -/

/-- `g := 1; for s := 1 to E: g := g * s; F := F * g`. -/
def facS : Stmt :=
  .seq (.assign 11 (C 1)) (.seq (forS 10 (C 1) (.add (V 5) (C 1)) (.assign 11 (.mul (V 11) (V 10))))
    (.assign 8 (.mul (V 8) (V 11))))

section Fac

variable (cx : Ctx) {procs : List Stmt}

theorem u4_Z : 4 * cx.u + 2 ≤ cx.Z := by
  have h1 : cx.u < 2 ^ cx.B := cx.hu
  have h2 : 2 ^ (cx.B + 2) ≤ cx.Z := by
    unfold Ctx.Z; exact Nat.pow_le_pow_right (by norm_num) (by have := cx.N0_le; omega)
  have h3 : 2 ^ (cx.B + 2) = 4 * 2 ^ cx.B := by rw [pow_add]; ring
  omega

theorem fac_loop (E : ℕ) (hE : E ≤ 4 * cx.u) (R : (ℕ → ℤ) → List ℤ → Prop) (F : ℕ)
    (hR : ∀ ρ A x z, (x = 8 ∨ x = 10 ∨ x = 11) → R ρ A → R (Function.update ρ x z) A) :
    Spec procs (forS 10 (C 1) (.add (V 5) (C 1)) (.assign 11 (.mul (V 11) (V 10))))
      (Pf cx.Z cx.La fun ρ A => R ρ A ∧ ρ 5 = E ∧ ρ 8 = F ∧ ρ 11 = 1)
      (Pf cx.Z cx.La fun ρ A => ρ 10 = ((E + 1 : ℕ) : ℤ) ∧
        R ρ A ∧ ρ 5 = E ∧ ρ 8 = F ∧ ρ 11 = ((E ! : ℕ) : ℤ))
      (Cs cx.Z cx.La + (E * (Cs cx.Z cx.La + (Cs cx.Z cx.La + Cs cx.Z cx.La)) +
        Cs cx.Z cx.La)) (Fb cx.Z cx.La) := by
  have hZ := cx.Z_ge
  have hL := cx.La_le
  have := specFor (procs := procs) (Z := cx.Z) (La := cx.La) (v := 10)
    (hi := .add (V 5) (C 1)) (body := .assign 11 (.mul (V 11) (V 10))) 1 (E + 1) (by omega)
    (by norm_num) hZ hL (by decide) (by have := u4_Z cx; omega)
    (fun s ρ A => R ρ A ∧ ρ 5 = E ∧ ρ 8 = F ∧ ρ 11 = (((s - 1)! : ℕ) : ℤ)) ?_
    (by simp [Small, LG.Small]) (by simp [Expr.nodes]) ?_ (Tb := Cs cx.Z cx.La) ?_
  · refine this.mono ?_ ?_ le_rfl le_rfl
    · rintro fr ⟨ρ, A, rfl, hb, h1, h2, h3, h4⟩
      exact ⟨ρ, A, rfl, hb, h1, h2, h3, by simpa using h4⟩
    · rintro fr ⟨ρ, A, rfl, hb, h1, h2, h3, h4, h5⟩
      exact ⟨ρ, A, rfl, hb, by simpa using h1, h2, h3, h4, by simpa using h5⟩
  · rintro s ρ A z ⟨h1, h2, h3, h4⟩
    refine ⟨hR ρ A 10 z (by simp) h1, ?_, ?_, ?_⟩ <;> simpa [Function.update_apply] using ‹_›
  · rintro s ρ A hb ⟨h1, h2, h3, h4⟩
    rw [show evalE (enc ρ A) (.add (V 5) (C 1)) = evalE (enc ρ A) (V 5) + 1 from rfl,
      ev_var (by decide : 5 < NR), h2]; push_cast; rfl
  · intro s hs1 hsE
    refine specAs hZ hL (by decide) (by simp [Small, LG.Small]) (by simp [Expr.nodes]) ?_
    rintro ρ A hb ⟨h10, h1, h2, h3, h4⟩
    have hev : evalE (enc ρ A) (.mul (V 11) (V 10)) = ((s ! : ℕ) : ℤ) := by
      rw [show evalE (enc ρ A) (.mul (V 11) (V 10)) =
        evalE (enc ρ A) (V 11) * evalE (enc ρ A) (V 10) from rfl,
        ev_var (by decide : 11 < NR), ev_var (by decide : 10 < NR), h4, h10]
      obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
      simp [Nat.factorial_succ]; ring
    rw [hev]
    have hsE' : s ≤ E := by omega
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (by positivity)]
      exact (by exact_mod_cast Nat.factorial_le hsE' : ((s ! : ℕ) : ℤ) ≤ ((E ! : ℕ) : ℤ)).trans
        (cx.fact_Z E hE)
    · refine ⟨by simpa [Function.update_apply] using h10, hR ρ A 11 _ (by simp) h1, ?_, ?_, ?_⟩
      · simpa [Function.update_apply] using h2
      · simpa [Function.update_apply] using h3
      · simp

/-- Time of the factorial block. -/
def Tfac (cx : Ctx) : ℕ := 4 * Cs cx.Z cx.La + 12 * cx.u * Cs cx.Z cx.La

theorem fac_spec (E : ℕ) (hE : E ≤ 4 * cx.u) (R : (ℕ → ℤ) → List ℤ → Prop) (F : ℕ)
    (hF : ((F * E ! : ℕ) : ℤ) ≤ cx.Z)
    (hR : ∀ ρ A x z, (x = 8 ∨ x = 10 ∨ x = 11) → R ρ A → R (Function.update ρ x z) A) :
    Spec procs facS (Pf cx.Z cx.La fun ρ A => R ρ A ∧ ρ 5 = E ∧ ρ 8 = F)
      (Pf cx.Z cx.La fun ρ A => R ρ A ∧ ρ 5 = E ∧ ρ 8 = ((F * E ! : ℕ) : ℤ)) (Tfac cx)
      (Fb cx.Z cx.La) := by
  have hZ := cx.Z_ge
  have hL := cx.La_le
  have h1 := specAs (procs := procs) (Z := cx.Z) (La := cx.La) (x := 11) (e := C 1)
    (Φ := fun ρ A => R ρ A ∧ ρ 5 = E ∧ ρ 8 = F)
    (Ψ := fun ρ A => R ρ A ∧ ρ 5 = E ∧ ρ 8 = F ∧ ρ 11 = 1) hZ hL (by decide)
    (by simp [Small, LG.Small]) (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨h1, h2, h3⟩
      have : evalE (enc ρ A) (C 1) = 1 := rfl
      rw [this]
      exact ⟨by rw [abs_one]; exact_mod_cast (by omega : 1 ≤ cx.Z),
        hR ρ A 11 _ (by simp) h1, by simpa [Function.update_apply] using h2,
        by simpa [Function.update_apply] using h3, by simp⟩)
  have h2 := fac_loop (procs := procs) cx E hE R F hR
  have h3 := specAs (procs := procs) (Z := cx.Z) (La := cx.La) (x := 8) (e := .mul (V 8) (V 11))
    (Φ := fun ρ A => ρ 10 = ((E + 1 : ℕ) : ℤ) ∧
        R ρ A ∧ ρ 5 = E ∧ ρ 8 = F ∧ ρ 11 = ((E ! : ℕ) : ℤ))
    (Ψ := fun ρ A => R ρ A ∧ ρ 5 = E ∧ ρ 8 = ((F * E ! : ℕ) : ℤ)) hZ hL (by decide)
    (by simp [Small, LG.Small]) (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨h10, h1, h2, h3, h4⟩
      have : evalE (enc ρ A) (.mul (V 8) (V 11)) = ((F * E ! : ℕ) : ℤ) := by
        rw [show evalE (enc ρ A) (.mul (V 8) (V 11)) =
          evalE (enc ρ A) (V 8) * evalE (enc ρ A) (V 11) from rfl,
          ev_var (by decide : 8 < NR), ev_var (by decide : 11 < NR), h3, h4]
        push_cast; rfl
      rw [this]
      refine ⟨by rw [abs_of_nonneg (by positivity)]; exact hF, hR ρ A 8 _ (by simp) h1,
        by simpa [Function.update_apply] using h2, by simp⟩)
  have := specSq h1 (specSq h2 h3)
  refine (this.mono (fun _ h => h) (fun _ h => h) ?_ le_rfl)
  unfold Tfac
  have : E * (Cs cx.Z cx.La + (Cs cx.Z cx.La + Cs cx.Z cx.La)) ≤
      4 * cx.u * (3 * Cs cx.Z cx.La) := Nat.mul_le_mul hE (by omega)
  nlinarith

end Fac

/-! ### The power loop -/

/-- Loop condition `t < E ∧ m ≤ y`. -/
def powCond : Expr := .mul (.lt (V 10) (V 5)) (.lt (V 9) (.add (V 0) (C 1)))

/-- Loop body `m := m * p; t := t + 1`. -/
def powBody : Stmt := .seq (.assign 9 (.mul (V 9) (V 4))) (.assign 10 (.add (V 10) (C 1)))

/-- `t := 0; while t < E ∧ m ≤ y do m := m * p; t := t + 1`. -/
def powS : Stmt := .seq (.assign 10 (C 0)) (.while powCond powBody)

/-- Result of the power loop: `m = m₀ p^E`, or both exceed `y`. -/
def PowPost (y p E : ℕ) (m0 m : ℤ) : Prop :=
  1 ≤ m ∧ (m0 ≤ y → (m = m0 * (p : ℤ) ^ E ∨ ((y : ℤ) < m ∧ m ≤ m0 * (p : ℤ) ^ E))) ∧
    ((y : ℤ) < m0 → m = m0)

section Pow

variable (cx : Ctx) {procs : List Stmt}

/-- Loop invariant: `t` iterations done, at most `k` more. -/
def PowInv (R : (ℕ → ℤ) → List ℤ → Prop) (p E : ℕ) (m0 : ℤ) (k : ℕ) (ρ : ℕ → ℤ)
    (A : List ℤ) : Prop :=
  R ρ A ∧ ρ 0 = cx.y ∧ ρ 4 = p ∧ ρ 5 = E ∧ 1 ≤ m0 ∧ ∃ t : ℕ, ρ 10 = t ∧ t ≤ E ∧ cx.B ≤ t + k ∧
    ((m0 ≤ cx.y ∧ ρ 9 = m0 * (p : ℤ) ^ t) ∨ ((cx.y : ℤ) < m0 ∧ ρ 9 = m0 ∧ t = 0))

theorem pow_cond_val (ρ : ℕ → ℤ) (A : List ℤ) :
    evalE (enc ρ A) powCond =
      (if ρ 10 < ρ 5 then 1 else 0) * (if ρ 9 < ρ 0 + 1 then 1 else 0) := by
  have h : ∀ x, x < NR → (enc ρ A).getSc x = ρ x := fun x hx => by
    rw [getSc_enc, ite_eq_left hx]
  simp only [powCond, evalE, V, C, h 10 (by decide), h 5 (by decide), h 9 (by decide),
    h 0 (by decide)]

theorem pow_t_lt {m0 : ℤ} {p t : ℕ} (hm : 1 ≤ m0) (hp : 2 ≤ p) (hy : (cx.y : ℤ) < 2 ^ cx.B)
    (h : m0 * (p : ℤ) ^ t ≤ cx.y) : t < cx.B := by
  have h1 : (2 : ℤ) ^ t ≤ (p : ℤ) ^ t := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) t
  have h2 : (2 : ℤ) ^ t ≤ m0 * (p : ℤ) ^ t := by nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) t]
  have : (2 : ℤ) ^ t < 2 ^ cx.B := by linarith
  exact (pow_lt_pow_iff_right₀ (by norm_num)).1 this

/-- After `m := m * p` inside the loop body. -/
def PowMid (R : (ℕ → ℤ) → List ℤ → Prop) (p E : ℕ) (m0 : ℤ) (k : ℕ) (ρ : ℕ → ℤ)
    (A : List ℤ) : Prop :=
  R ρ A ∧ ρ 0 = cx.y ∧ ρ 4 = p ∧ ρ 5 = E ∧ 1 ≤ m0 ∧ ∃ t : ℕ, ρ 10 = t ∧ t < E ∧
    cx.B ≤ t + 1 + k ∧ t + 1 ≤ cx.B ∧ m0 ≤ cx.y ∧ ρ 9 = m0 * (p : ℤ) ^ (t + 1)

theorem pow_cond_ne {ρ : ℕ → ℤ} {A : List ℤ} (h : evalE (enc ρ A) powCond ≠ 0) :
    ρ 10 < ρ 5 ∧ ρ 9 < ρ 0 + 1 := by
  rw [pow_cond_val] at h
  by_contra hc
  apply h
  rw [not_and_or] at hc
  rcases hc with hc | hc
  · rw [ite_eq_right hc, zero_mul]
  · rw [ite_eq_right hc, mul_zero]

theorem pow_assign9 (R : (ℕ → ℤ) → List ℤ → Prop) (p E k : ℕ) (m0 : ℤ) (hp : 2 ≤ p)
    (hpB : p < 2 ^ cx.B)
    (hR : ∀ ρ A x z, (x = 9 ∨ x = 10) → R ρ A → R (Function.update ρ x z) A) :
    Spec procs (.assign 9 (.mul (V 9) (V 4)))
      (Pf cx.Z cx.La fun ρ A => PowInv cx R p E m0 (k + 1) ρ A ∧ evalE (enc ρ A) powCond ≠ 0)
      (Pf cx.Z cx.La (PowMid cx R p E m0 k)) (Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  refine specAs cx.Z_ge cx.La_le (by decide) (by simp [Small, LG.Small])
    (by simp [Expr.nodes]) ?_
  rintro ρ A hb ⟨⟨hR', h0, h4, h5, hm, t, h10, htE, hk, hcase⟩, hne⟩
  obtain ⟨hlt, hle⟩ := pow_cond_ne hne
  rw [h10, h5] at hlt
  rw [h0] at hle
  have hcaseA : cx.y ≥ m0 ∧ ρ 9 = m0 * (p : ℤ) ^ t := by
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨by exact_mod_cast h1, h2⟩
    · rw [h2] at hle; omega
  obtain ⟨hm0, h9⟩ := hcaseA
  have hy2 : ρ 9 ≤ cx.y := by omega
  have htB : t < cx.B := by
    apply pow_t_lt cx hm (m0 := m0) hp (by exact_mod_cast cx.hy) (by rw [← h9]; exact hy2)
  have hev : evalE (enc ρ A) (.mul (V 9) (V 4)) = m0 * (p : ℤ) ^ (t + 1) := by
    rw [show evalE (enc ρ A) (.mul (V 9) (V 4)) =
      evalE (enc ρ A) (V 9) * evalE (enc ρ A) (V 4) from rfl,
      ev_var (by decide : 9 < NR), ev_var (by decide : 4 < NR), h9, h4, pow_succ]
    ring
  rw [hev]
  have hpos : 0 < m0 * (p : ℤ) ^ (t + 1) := by
    have : (0 : ℤ) < p := by exact_mod_cast (by omega : 0 < p)
    positivity
  refine ⟨?_, ?_⟩
  · rw [abs_of_pos hpos]
    have h1 : m0 * (p : ℤ) ^ (t + 1) ≤ ((cx.y * p : ℕ) : ℤ) := by
      rw [pow_succ, ← mul_assoc, ← h9]; push_cast
      exact mul_le_mul_of_nonneg_right hy2 (by positivity)
    refine h1.trans (cx.le_Z (w := 2 * cx.B) ?_ (by have := cx.N0_le; omega))
    rw [two_mul, pow_add]
    exact (Nat.mul_lt_mul'' cx.hy hpB).le
  · refine ⟨hR ρ A 9 _ (by simp) hR', by simpa [Function.update_apply] using h0,
      by simpa [Function.update_apply] using h4, by simpa [Function.update_apply] using h5, hm,
      t, by simpa [Function.update_apply] using h10, by exact_mod_cast hlt, by omega, by omega,
      hm0, by simp⟩

theorem pow_assign10 (R : (ℕ → ℤ) → List ℤ → Prop) (p E k : ℕ) (m0 : ℤ)
    (hR : ∀ ρ A x z, (x = 9 ∨ x = 10) → R ρ A → R (Function.update ρ x z) A) :
    Spec procs (.assign 10 (.add (V 10) (C 1))) (Pf cx.Z cx.La (PowMid cx R p E m0 k))
      (Pf cx.Z cx.La (PowInv cx R p E m0 k)) (Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  refine specAs cx.Z_ge cx.La_le (by decide) (by simp [Small, LG.Small])
    (by simp [Expr.nodes]) ?_
  rintro ρ A hb ⟨hR', h0, h4, h5, hm, t, h10, htE, hk, htB, hm0, h9⟩
  have hev : evalE (enc ρ A) (.add (V 10) (C 1)) = ((t + 1 : ℕ) : ℤ) := by
    rw [show evalE (enc ρ A) (.add (V 10) (C 1)) = evalE (enc ρ A) (V 10) + 1 from rfl,
      ev_var (by decide : 10 < NR), h10]
    push_cast; rfl
  rw [hev]
  refine ⟨?_, ?_⟩
  · rw [abs_of_nonneg (by positivity)]
    exact cx.le_Z (w := cx.B) (le_trans htB cx.B_lt.le) (by have := cx.N0_le; omega)
  · refine ⟨hR ρ A 10 _ (by simp) hR', by simpa [Function.update_apply] using h0,
      by simpa [Function.update_apply] using h4, by simpa [Function.update_apply] using h5, hm,
      t + 1, by simp, by omega, by omega, Or.inl ⟨hm0, ?_⟩⟩
    simpa [Function.update_apply] using h9

theorem pow_body (R : (ℕ → ℤ) → List ℤ → Prop) (p E k : ℕ) (m0 : ℤ) (hp : 2 ≤ p)
    (hpB : p < 2 ^ cx.B)
    (hR : ∀ ρ A x z, (x = 9 ∨ x = 10) → R ρ A → R (Function.update ρ x z) A) :
    Spec procs powBody
      (Pf cx.Z cx.La fun ρ A => PowInv cx R p E m0 (k + 1) ρ A ∧ evalE (enc ρ A) powCond ≠ 0)
      (Pf cx.Z cx.La (PowInv cx R p E m0 k)) (2 * Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  have := specSq (pow_assign9 (procs := procs) cx R p E k m0 hp hpB hR)
    (pow_assign10 (procs := procs) cx R p E k m0 hR)
  exact this.mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl

theorem pow_ge {m0 : ℤ} {p t : ℕ} (hm : 1 ≤ m0) (hp : 2 ≤ p) :
    (2 : ℤ) ^ t ≤ m0 * (p : ℤ) ^ t := by
  have h1 : (2 : ℤ) ^ t ≤ (p : ℤ) ^ t := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) t
  nlinarith [pow_pos (by norm_num : (0 : ℤ) < 2) t]

theorem pow_loop (R : (ℕ → ℤ) → List ℤ → Prop) (p E : ℕ) (m0 : ℤ) (hp : 2 ≤ p) (hpB : p < 2 ^ cx.B)
    (hR : ∀ ρ A x z, (x = 9 ∨ x = 10) → R ρ A → R (Function.update ρ x z) A) (k : ℕ) :
    Spec procs (.while powCond powBody) (Pf cx.Z cx.La (PowInv cx R p E m0 k))
      (Pf cx.Z cx.La fun ρ A => R ρ A ∧ ρ 0 = cx.y ∧ ρ 4 = p ∧ ρ 5 = E ∧
        PowPost cx.y p E m0 (ρ 9)) (k * (Cs cx.Z cx.La + 2 * Cs cx.Z cx.La) + Cs cx.Z cx.La)
      (Fb cx.Z cx.La) := by
  refine specWh (procs := procs) cx.Z_ge cx.La_le (by simp [powCond, Small, LG.Small])
    (by simp [powCond, Expr.nodes]) (PowInv cx R p E m0) _ ?_ ?_ ?_ k
  · rintro ρ A hb ⟨hR', h0, h4, h5, hm, t, h10, htE, hk, hcase⟩
    rw [pow_cond_val]
    have hB : (cx.y : ℤ) < 2 ^ cx.B := by exact_mod_cast cx.hy
    have hgt : (cx.y : ℤ) < ρ 9 := by
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · have := pow_ge (t := t) hm hp
        have h2t : (2 : ℤ) ^ cx.B ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [h2]; linarith
      · rw [h2]; exact h1
    have hn : ¬ (ρ 9 < ρ 0 + 1) := by rw [h0]; omega
    rw [ite_eq_right hn, mul_zero]
  · rintro k ρ A hb ⟨hR', h0, h4, h5, hm, t, h10, htE, hk, hcase⟩ hc
    rw [pow_cond_val] at hc
    refine ⟨hR', h0, h4, h5, ?_⟩
    have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · have hpos : 1 ≤ m0 * (p : ℤ) ^ t := by
        have := one_le_pow₀ hp1 (n := t); nlinarith
      refine ⟨by rw [h2]; exact hpos, fun _ => ?_, fun h => absurd h (by omega)⟩
      by_cases hEt : t = E
      · left; rw [h2, hEt]
      · right
        have hlt : t < E := by omega
        have hgt : (cx.y : ℤ) < ρ 9 := by
          by_contra hle
          rw [h10, h5, h0] at hc
          have : (t : ℤ) < E := by exact_mod_cast hlt
          rw [ite_eq_left this, ite_eq_left (show ρ 9 < (cx.y : ℤ) + 1 by omega)] at hc
          simp at hc
        refine ⟨hgt, ?_⟩
        rw [h2]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hp1 htE) (by omega)
    · refine ⟨by rw [h2]; exact hm, fun h => absurd h (by omega), fun _ => h2⟩
  · intro k
    have := pow_body (procs := procs) cx R p E k m0 hp hpB hR
    exact this

/-- Time of the power block. -/
def Tpow (cx : Ctx) : ℕ := 2 * Cs cx.Z cx.La + cx.B * (3 * Cs cx.Z cx.La)

theorem pow_spec (R : (ℕ → ℤ) → List ℤ → Prop) (p E : ℕ) (m0 : ℤ) (hm : 1 ≤ m0) (hp : 2 ≤ p)
    (hpB : p < 2 ^ cx.B)
    (hR : ∀ ρ A x z, (x = 9 ∨ x = 10) → R ρ A → R (Function.update ρ x z) A) :
    Spec procs powS
      (Pf cx.Z cx.La fun ρ A => R ρ A ∧ ρ 0 = cx.y ∧ ρ 4 = p ∧ ρ 5 = E ∧ ρ 9 = m0)
      (Pf cx.Z cx.La fun ρ A => R ρ A ∧ ρ 0 = cx.y ∧ ρ 4 = p ∧ ρ 5 = E ∧
        PowPost cx.y p E m0 (ρ 9)) (Tpow cx) (Fb cx.Z cx.La) := by
  have h1 := specAs (procs := procs) (Z := cx.Z) (La := cx.La) (x := 10) (e := C 0)
    (Φ := fun ρ A => R ρ A ∧ ρ 0 = cx.y ∧ ρ 4 = p ∧ ρ 5 = E ∧ ρ 9 = m0)
    (Ψ := PowInv cx R p E m0 cx.B) cx.Z_ge cx.La_le (by decide) (by simp [Small, LG.Small])
    (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨h1, h2, h3, h4, h5⟩
      have : evalE (enc ρ A) (C 0) = 0 := rfl
      rw [this]
      refine ⟨by rw [abs_zero]; positivity, hR ρ A 10 _ (by simp) h1,
        by simpa [Function.update_apply] using h2, by simpa [Function.update_apply] using h3,
        by simpa [Function.update_apply] using h4, hm, 0, by simp, Nat.zero_le _, by omega, ?_⟩
      by_cases h : m0 ≤ cx.y
      · left; exact ⟨h, by simpa [Function.update_apply] using h5⟩
      · right
        exact ⟨by omega, by simpa [Function.update_apply] using h5, rfl⟩)
  have h2 := pow_loop (procs := procs) cx R p E m0 hp hpB hR cx.B
  have := specSq h1 h2
  refine this.mono (fun _ h => h) (fun _ h => h) ?_ le_rfl
  unfold Tpow
  have e : cx.B * (Cs cx.Z cx.La + 2 * Cs cx.Z cx.La) = cx.B * (3 * Cs cx.Z cx.La) := by ring
  omega

end Pow

/-! ### Processing one new prime -/

theorem MS_pos (y n : ℕ) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) : 0 < MS y n S :=
  Finset.prod_pos fun q hq => pow_pos (hS q (Finset.mem_filter.1 hq).1).pos _

theorem minv_step (cx : Ctx) {S : Finset ℕ} {p E : ℕ} {m0 m : ℤ} (hS : ∀ q ∈ S, q.Prime)
    (hp : 2 ≤ p) (hnp : ¬ inP cx.y p) (hpS : p ∉ S) (hE : E = cx.n.factorization p)
    (h0 : Minv cx m0 S)
    (h1 : PowPost cx.y p E m0 m) : Minv cx m (insert p S) := by
  obtain ⟨hm0, hcase⟩ := h0
  obtain ⟨hm1, hA, hB⟩ := h1
  have hM : 0 < (MS cx.y cx.n S : ℤ) := by exact_mod_cast MS_pos cx.y cx.n S hS
  rw [Minv, MS_insert hpS, ite_eq_left hnp]
  push_cast
  have hpE : (1 : ℤ) ≤ (p : ℤ) ^ E := by
    have : (1 : ℤ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
    exact one_le_pow₀ this
  rw [← hE]
  refine ⟨hm1, ?_⟩
  by_cases hle : m0 ≤ cx.y
  · have hm0M : m0 = MS cx.y cx.n S := by
      rcases hcase with h | ⟨h, -⟩
      · exact h
      · omega
    rcases hA hle with h | ⟨h, h'⟩
    · left; rw [h, hm0M]
    · right; rw [hm0M] at h'; exact ⟨h, by linarith⟩
  · have hlt : (cx.y : ℤ) < m0 := by omega
    have := hB hlt
    right
    refine ⟨by omega, ?_⟩
    rcases hcase with h | ⟨-, h⟩
    · rw [← h]; nlinarith
    · nlinarith

/-- The processing step of a new prime `pₜ` in `P(y)`. -/
def procP : Stmt :=
  .seq (.assign 7 (.add (V 7) (V 5)))
    (.ite (.lt (V 5) (.add (.mul (C 4) (V 1)) (C 1))) facS .skip)

section Proc

variable (cx : Ctx) {procs : List Stmt}

/-- Static and accumulator facts for the step from `S` to `S'`. -/
def RP (t : ℕ) (S' : Finset ℕ) (ρ : ℕ → ℤ) (A : List ℤ) : Prop :=
  Stat cx ρ A ∧ ρ 2 = t ∧ ρ 7 = (cS cx.y cx.n S' : ℤ) ∧ Minv cx (ρ 9) S'

theorem RP_inv (t : ℕ) (S' : Finset ℕ) :
    ∀ (ρ : ℕ → ℤ) (A : List ℤ) (x : ℕ) (z : ℤ), (x = 8 ∨ x = 10 ∨ x = 11) → RP cx t S' ρ A →
      RP cx t S' (Function.update ρ x z) A := by
  rintro ρ A x z hx ⟨⟨hA, h0, h1, h13⟩, h2, h7, h9⟩
  have h8 : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 13 ∧ x ≠ 2 ∧ x ≠ 7 ∧ x ≠ 9 := by omega
  unfold RP Stat Minv
  simp only [Function.update_apply, ite_eq_right (Ne.symm h8.1), ite_eq_right (Ne.symm h8.2.1),
    ite_eq_right (Ne.symm h8.2.2.1), ite_eq_right (Ne.symm h8.2.2.2.1),
    ite_eq_right (Ne.symm h8.2.2.2.2.1), ite_eq_right (Ne.symm h8.2.2.2.2.2)]
  exact ⟨⟨hA, h0, h1, h13⟩, h2, h7, h9⟩

/-- Evaluation of the test `E ≤ 4u`. -/
theorem ev_lim (ρ : ℕ → ℤ) (A : List ℤ) :
    evalE (enc ρ A) (.lt (V 5) (.add (.mul (C 4) (V 1)) (C 1))) =
      if ρ 5 < 4 * ρ 1 + 1 then 1 else 0 := by
  have h : ∀ x, x < NR → (enc ρ A).getSc x = ρ x := fun x hx => by
    rw [getSc_enc, ite_eq_left hx]
  simp only [evalE, V, C, h 5 (by decide), h 1 (by decide)]

theorem Minv_insert_in {S : Finset ℕ} {q : ℕ} {m : ℤ} (cx : Ctx) (hq : q ∉ S) (hin : inP cx.y q)
    (h : Minv cx m S) : Minv cx m (insert q S) := by
  unfold Minv at h ⊢
  rw [MS_insert hq, ite_eq_right (not_not.2 hin), mul_one]
  exact h

theorem step_c (t : ℕ) (S S' : Finset ℕ) (hS' : S' = insert (pl cx.fac t) S)
    (hnot : pl cx.fac t ∉ S) (hin : inP cx.y (pl cx.fac t))
    (hbd : (cS cx.y cx.n S' : ℤ) ≤ cx.Z) :
    Spec procs (.assign 7 (.add (V 7) (V 5)))
      (Pf cx.Z cx.La fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S ∧
        ρ 5 = (cx.n.factorization (pl cx.fac t) : ℤ) ∧ ρ 4 = pz cx.fac t)
      (Pf cx.Z cx.La fun ρ A => RP cx t S' ρ A ∧ ρ 8 = (FS cx.y cx.u cx.n S : ℤ) ∧
        ρ 5 = (cx.n.factorization (pl cx.fac t) : ℤ)) (Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  refine specAs cx.Z_ge cx.La_le (by decide) (by simp [Small, LG.Small])
    (by simp [Expr.nodes]) ?_
  rintro ρ A hb ⟨hst, h2, ⟨h7, h8, h9⟩, h5, h4⟩
  have hev : evalE (enc ρ A) (.add (V 7) (V 5)) = (cS cx.y cx.n S' : ℤ) := by
    rw [show evalE (enc ρ A) (.add (V 7) (V 5)) =
      evalE (enc ρ A) (V 7) + evalE (enc ρ A) (V 5) from rfl,
      ev_var (by decide : 7 < NR), ev_var (by decide : 5 < NR), h7, h5, hS', cS_insert hnot,
      ite_eq_left hin]
    push_cast; rfl
  rw [hev]
  refine ⟨by rw [abs_of_nonneg (by positivity)]; exact hbd, ?_⟩
  obtain ⟨hA, h0, h1, h13⟩ := hst
  refine ⟨⟨⟨hA, by simp [h0], by simp [h1], by simp [h13]⟩, by simp [h2], by simp, ?_⟩,
    by simp [h8], by simp [h5]⟩
  simpa [hS'] using Minv_insert_in cx hnot hin h9

theorem step_fac (t : ℕ) (S S' : Finset ℕ) (hS' : S' = insert (pl cx.fac t) S)
    (hnot : pl cx.fac t ∉ S) (hin : inP cx.y (pl cx.fac t))
    (hbd : (FS cx.y cx.u cx.n S' : ℤ) ≤ cx.Z) :
    Spec procs (.ite (.lt (V 5) (.add (.mul (C 4) (V 1)) (C 1))) facS .skip)
      (Pf cx.Z cx.La fun ρ A => RP cx t S' ρ A ∧ ρ 8 = (FS cx.y cx.u cx.n S : ℤ) ∧
        ρ 5 = (cx.n.factorization (pl cx.fac t) : ℤ))
      (Pf cx.Z cx.La fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S')
      (Cs cx.Z cx.La + Tfac cx) (Fb cx.Z cx.La) := by
  have hc4 := Fb_le_Cs cx.Z cx.La
  have hT : Cs cx.Z cx.La ≤ Tfac cx := by unfold Tfac; omega
  have hlim : ∀ (ρ : ℕ → ℤ) (A : List ℤ), Stat cx ρ A → ρ 5 = (cx.n.factorization
      (pl cx.fac t) : ℤ) → evalE (enc ρ A) (.lt (V 5) (.add (.mul (C 4) (V 1)) (C 1))) =
      if cx.n.factorization (pl cx.fac t) ≤ 4 * cx.u then 1 else 0 := by
    rintro ρ A ⟨hA, h0, h1, h13⟩ h5
    rw [ev_lim, h5, h1]
    by_cases h : cx.n.factorization (pl cx.fac t) ≤ 4 * cx.u
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]
  have := specIt (procs := procs) (Z := cx.Z) (La := cx.La)
    (Φ := fun ρ A => RP cx t S' ρ A ∧ ρ 8 = (FS cx.y cx.u cx.n S : ℤ) ∧
        ρ 5 = (cx.n.factorization (pl cx.fac t) : ℤ))
    (Ψ := fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S')
    (c := .lt (V 5) (.add (.mul (C 4) (V 1)) (C 1))) (s := facS) (t := .skip)
    (Tb := Tfac cx) cx.Z_ge cx.La_le (by simp [Small, LG.Small]) (by simp [Expr.nodes]) ?_ ?_
  · exact this
  · -- then-branch
    refine @Spec.pure_pre procs _ _ _ _ _ (cx.n.factorization (pl cx.fac t) ≤ 4 * cx.u) ?_
      fun hE => ?_
    · rintro fr ⟨ρ, A, rfl, hb, ⟨hR', h8, h5⟩, hne⟩
      have := hlim ρ A hR'.1 h5
      by_contra h; rw [this, ite_eq_right h] at hne; exact hne rfl
    · have hFS : FS cx.y cx.u cx.n S' =
          FS cx.y cx.u cx.n S * Nat.factorial (cx.n.factorization (pl cx.fac t)) := by
        rw [hS', FS_insert hnot, ite_eq_left ⟨hin, hE⟩]
      refine (fac_spec (procs := procs) cx (cx.n.factorization (pl cx.fac t)) hE (RP cx t S')
        (FS cx.y cx.u cx.n S) (by rw [← hFS]; exact hbd) (RP_inv cx t S')).mono ?_ ?_ le_rfl
        le_rfl
      · rintro fr ⟨ρ, A, rfl, hb, ⟨hR', h8, h5⟩, hne⟩; exact ⟨ρ, A, rfl, hb, hR', h5, h8⟩
      · rintro fr ⟨ρ, A, rfl, hb, hR', h5, h8⟩
        refine ⟨ρ, A, rfl, hb, hR'.1, hR'.2.1, ⟨hR'.2.2.1, ?_, hR'.2.2.2⟩⟩
        rw [h8, hFS]
  · -- else-branch
    have hsk := spec_skip (procs := procs) (P := Pf cx.Z cx.La fun ρ A =>
      (RP cx t S' ρ A ∧ ρ 8 = (FS cx.y cx.u cx.n S : ℤ) ∧
        ρ 5 = (cx.n.factorization (pl cx.fac t) : ℤ)) ∧
      evalE (enc ρ A) (.lt (V 5) (.add (.mul (C 4) (V 1)) (C 1))) = 0)
      (S := Fb cx.Z cx.La) (by rintro fr ⟨ρ, A, rfl, hb, -⟩; exact size_enc_le hb)
    refine hsk.mono (fun _ h => h) ?_ (by omega) le_rfl
    rintro fr ⟨ρ, A, rfl, hb, ⟨hR', h8, h5⟩, hz⟩
    have := hlim ρ A hR'.1 h5
    have hE : ¬ cx.n.factorization (pl cx.fac t) ≤ 4 * cx.u := by
      intro h; rw [this, ite_eq_left h] at hz; exact one_ne_zero hz
    refine ⟨ρ, A, rfl, hb, hR'.1, hR'.2.1, ⟨hR'.2.2.1, ?_, hR'.2.2.2⟩⟩
    rw [h8, hS', FS_insert hnot, ite_eq_right (fun h => hE h.2), mul_one]

theorem procP_spec (t : ℕ) (S S' : Finset ℕ) (hS' : S' = insert (pl cx.fac t) S)
    (hnot : pl cx.fac t ∉ S) (hin : inP cx.y (pl cx.fac t))
    (hbdc : (cS cx.y cx.n S' : ℤ) ≤ cx.Z) (hbdF : (FS cx.y cx.u cx.n S' : ℤ) ≤ cx.Z) :
    Spec procs procP
      (Pf cx.Z cx.La fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S ∧
        ρ 5 = (cx.n.factorization (pl cx.fac t) : ℤ) ∧ ρ 4 = pz cx.fac t)
      (Pf cx.Z cx.La fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S')
      (Cs cx.Z cx.La + (Cs cx.Z cx.La + Tfac cx)) (Fb cx.Z cx.La) :=
  specSq (step_c cx t S S' hS' hnot hin hbdc) (step_fac cx t S S' hS' hnot hin hbdF)

/-- The processing of a prime outside `P(y)`. -/
def RO (t : ℕ) (S : Finset ℕ) (ρ : ℕ → ℤ) (A : List ℤ) : Prop :=
  Stat cx ρ A ∧ ρ 2 = t ∧ ρ 7 = (cS cx.y cx.n S : ℤ) ∧ ρ 8 = (FS cx.y cx.u cx.n S : ℤ)

theorem RO_inv (t : ℕ) (S : Finset ℕ) :
    ∀ (ρ : ℕ → ℤ) (A : List ℤ) (x : ℕ) (z : ℤ), (x = 9 ∨ x = 10) → RO cx t S ρ A →
      RO cx t S (Function.update ρ x z) A := by
  rintro ρ A x z hx ⟨⟨hA, h0, h1, h13⟩, h2, h7, h8⟩
  have h8' : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 13 ∧ x ≠ 2 ∧ x ≠ 7 ∧ x ≠ 8 := by omega
  unfold RO Stat
  simp only [Function.update_apply, ite_eq_right (Ne.symm h8'.1), ite_eq_right (Ne.symm h8'.2.1),
    ite_eq_right (Ne.symm h8'.2.2.1), ite_eq_right (Ne.symm h8'.2.2.2.1),
    ite_eq_right (Ne.symm h8'.2.2.2.2.1), ite_eq_right (Ne.symm h8'.2.2.2.2.2)]
  exact ⟨⟨hA, h0, h1, h13⟩, h2, h7, h8⟩

theorem procO_spec (t : ℕ) (ht : t < cx.K) (S S' : Finset ℕ) (hS' : S' = insert (pl cx.fac t) S)
    (hnot : pl cx.fac t ∉ S) (hSp : ∀ q ∈ S, q.Prime) (hin : ¬ inP cx.y (pl cx.fac t)) :
    Spec procs powS
      (Pf cx.Z cx.La fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S ∧
        ρ 5 = (cx.n.factorization (pl cx.fac t) : ℤ) ∧ ρ 4 = pz cx.fac t)
      (Pf cx.Z cx.La fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S') (Tpow cx)
      (Fb cx.Z cx.La) := by
  have hp2 : 2 ≤ pl cx.fac t := (cx.hP t ht).two_le
  have hpB := cx.pl_lt ht
  have hcast := cx.pl_cast ht
  have key : ∀ a : ℤ, Spec procs powS (Pf cx.Z cx.La fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧
      Acc cx ρ S ∧ ρ 5 = (cx.n.factorization (pl cx.fac t) : ℤ) ∧ ρ 4 = pz cx.fac t ∧
      ρ 9 = a) (Pf cx.Z cx.La fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S') (Tpow cx)
      (Fb cx.Z cx.La) := by
    intro a
    refine @Spec.pure_pre procs _ _ _ _ _ (Minv cx a S) (by
      rintro fr ⟨ρ, A, rfl, hb, hst, h2, hAcc, h5, h4, h9⟩
      rw [← h9]; exact hAcc.2.2) fun hM => ?_
    refine (pow_spec (procs := procs) cx (RO cx t S) (pl cx.fac t)
      (cx.n.factorization (pl cx.fac t)) a hM.1 hp2 hpB (RO_inv cx t S)).mono ?_ ?_ le_rfl le_rfl
    · rintro fr ⟨ρ, A, rfl, hb, hst, h2, hAcc, h5, h4, h9⟩
      exact ⟨ρ, A, rfl, hb, ⟨hst, h2, hAcc.1, hAcc.2.1⟩, hst.2.1, by rw [h4, hcast], h5, h9⟩
    · rintro fr ⟨ρ, A, rfl, hb, hRO, h0, h4, h5, hpost⟩
      refine ⟨ρ, A, rfl, hb, hRO.1, hRO.2.1, ?_, ?_, ?_⟩
      · rw [hRO.2.2.1, hS', cS_insert hnot, ite_eq_right hin, add_zero]
      · rw [hRO.2.2.2, hS', FS_insert hnot, ite_eq_right (fun h => hin h.1), mul_one]
      · rw [hS']
        exact minv_step cx hSp hp2 hin hnot rfl hM hpost
  refine (Spec.of_forall key).mono ?_ (fun _ h => h) le_rfl le_rfl
  rintro fr ⟨ρ, A, rfl, hb, h⟩
  exact ⟨ρ 9, ρ, A, rfl, hb, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, rfl⟩

/-- Processing of one new prime. -/
def processS : Stmt :=
  .seq (.assign 12 (.mul (.lt (V 0) (.mul (C 2) (V 4))) (.lt (V 4) (.add (V 0) (C 1)))))
    (.ite (V 12) procP powS)

/-- Time of `processS`. -/
def Tproc (cx : Ctx) : ℕ := 2 * Cs cx.Z cx.La + (2 * Cs cx.Z cx.La + Tfac cx + Tpow cx)

theorem ev_inP (ρ : ℕ → ℤ) (A : List ℤ) :
    evalE (enc ρ A) (.mul (.lt (V 0) (.mul (C 2) (V 4))) (.lt (V 4) (.add (V 0) (C 1)))) =
      (if ρ 0 < 2 * ρ 4 then 1 else 0) * (if ρ 4 < ρ 0 + 1 then 1 else 0) := by
  have h : ∀ x, x < NR → (enc ρ A).getSc x = ρ x := fun x hx => by
    rw [getSc_enc, ite_eq_left hx]
  simp only [evalE, V, C, h 0 (by decide), h 4 (by decide)]

theorem process_spec (t : ℕ) (ht : t < cx.K) (S S' : Finset ℕ)
    (hS' : S' = insert (pl cx.fac t) S) (hnot : pl cx.fac t ∉ S) (hSp : ∀ q ∈ S, q.Prime)
    (hbdc : (cS cx.y cx.n S' : ℤ) ≤ cx.Z) (hbdF : (FS cx.y cx.u cx.n S' : ℤ) ≤ cx.Z) :
    Spec procs processS
      (Pf cx.Z cx.La fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S ∧
        ρ 5 = (cx.n.factorization (pl cx.fac t) : ℤ) ∧ ρ 4 = pz cx.fac t)
      (Pf cx.Z cx.La fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S') (Tproc cx)
      (Fb cx.Z cx.La) := by
  have hc4 := Fb_le_Cs cx.Z cx.La
  have hcast := cx.pl_cast ht
  let Φ : (ℕ → ℤ) → List ℤ → Prop := fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S ∧
    ρ 5 = (cx.n.factorization (pl cx.fac t) : ℤ) ∧ ρ 4 = pz cx.fac t
  have h1 := specAs (procs := procs) (Z := cx.Z) (La := cx.La) (x := 12)
    (e := .mul (.lt (V 0) (.mul (C 2) (V 4))) (.lt (V 4) (.add (V 0) (C 1)))) (Φ := Φ)
    (Ψ := fun ρ A => Φ ρ A ∧ ρ 12 = if inP cx.y (pl cx.fac t) then 1 else 0) cx.Z_ge cx.La_le
    (by decide) (by simp [Small, LG.Small]) (by simp [Expr.nodes]) (by
      rintro ρ A hb hΦ
      obtain ⟨⟨hA, h0, h1, h13⟩, h2, hAcc, h5, h4⟩ := hΦ
      have hev : evalE (enc ρ A) (.mul (.lt (V 0) (.mul (C 2) (V 4)))
          (.lt (V 4) (.add (V 0) (C 1)))) = if inP cx.y (pl cx.fac t) then 1 else 0 := by
        rw [ev_inP, h0, h4, ← hcast]
        by_cases h : inP cx.y (pl cx.fac t)
        · rw [ite_eq_left h, ite_eq_left (by obtain ⟨a, b⟩ := h; omega),
            ite_eq_left (by obtain ⟨a, b⟩ := h; omega)]; rfl
        · rw [ite_eq_right h]
          by_cases ha : (cx.y : ℤ) < 2 * (pl cx.fac t : ℤ)
          · have hb' : ¬ ((pl cx.fac t : ℤ) < cx.y + 1) := fun hh => h ⟨by omega, by omega⟩
            rw [ite_eq_right hb', mul_zero]
          · rw [ite_eq_right ha, zero_mul]
      rw [hev]
      refine ⟨?_, ?_⟩
      · split_ifs
        · rw [abs_one]; exact_mod_cast (by have := cx.Z_ge; omega : 1 ≤ cx.Z)
        · rw [abs_zero]; positivity
      · refine ⟨⟨⟨hA, by simp [h0], by simp [h1], by simp [h13]⟩, by simp [h2], ?_,
          by simp [h5], by simp [h4]⟩, by simp⟩
        obtain ⟨h7, h8, h9⟩ := hAcc
        exact ⟨by simp [h7], by simp [h8], by simpa using h9⟩)
  have hv12 : ∀ (ρ : ℕ → ℤ) (A : List ℤ), evalE (enc ρ A) (V 12) = ρ 12 := fun ρ A => by
    rw [show evalE (enc ρ A) (V 12) = (enc ρ A).getSc 12 from rfl, getSc_enc,
      ite_eq_left (by decide : 12 < NR)]
  have h2 := specIt (procs := procs) (Z := cx.Z) (La := cx.La)
    (Φ := fun ρ A => Φ ρ A ∧ ρ 12 = if inP cx.y (pl cx.fac t) then 1 else 0)
    (Ψ := fun ρ A => Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S') (c := V 12) (s := procP) (t := powS)
    (Tb := 2 * Cs cx.Z cx.La + Tfac cx + Tpow cx) cx.Z_ge cx.La_le (by simp [Small, LG.Small])
    (by simp [Expr.nodes]) ?_ ?_
  · have := specSq h1 h2
    refine this.mono (fun _ h => h) (fun _ h => h) ?_ le_rfl
    unfold Tproc; omega
  · refine @Spec.pure_pre procs _ _ _ _ _ (inP cx.y (pl cx.fac t)) ?_ fun hin => ?_
    · rintro fr ⟨ρ, A, rfl, hb, ⟨hΦ, h12⟩, hne⟩
      by_contra h
      rw [hv12, h12, ite_eq_right h] at hne; exact hne rfl
    · refine (procP_spec (procs := procs) cx t S S' hS' hnot hin hbdc hbdF).mono ?_
        (fun _ h => h) (by unfold Tfac; omega) le_rfl
      rintro fr ⟨ρ, A, rfl, hb, ⟨hΦ, h12⟩, hne⟩
      exact ⟨ρ, A, rfl, hb, hΦ⟩
  · refine @Spec.pure_pre procs _ _ _ _ _ (¬ inP cx.y (pl cx.fac t)) ?_ fun hin => ?_
    · rintro fr ⟨ρ, A, rfl, hb, ⟨hΦ, h12⟩, hz⟩
      intro h
      rw [hv12, h12, ite_eq_left h] at hz; exact one_ne_zero hz
    · refine (procO_spec (procs := procs) cx t ht S S' hS' hnot hSp hin).mono ?_
        (fun _ h => h) (by omega) le_rfl
      rintro fr ⟨ρ, A, rfl, hb, ⟨hΦ, h12⟩, hz⟩
      exact ⟨ρ, A, rfl, hb, hΦ⟩


end Proc

/-! ### The outer body -/

/-- `i`-th iteration: read `pᵢ`, scan all pairs, process if new. -/
def preS : Stmt :=
  .seq (.assign 4 (pE 2)) (.seq (.assign 5 (C 0)) (.assign 6 (C 1)))

/-- The test `first ∧ E > 0`. -/
def condP : Expr := .mul (V 6) (.lt (C 0) (V 5))

/-- The body of the outer loop. -/
def bodyS : Stmt := .seq preS (.seq innerS (.ite condP processS .skip))

section Body

variable (cx : Ctx) {procs : List Stmt}

/-- Static facts, counter and accumulators. -/
def Base (t : ℕ) (S : Finset ℕ) (ρ : ℕ → ℤ) (A : List ℤ) : Prop :=
  Stat cx ρ A ∧ ρ 2 = t ∧ Acc cx ρ S

theorem Base_upd (t : ℕ) (S : Finset ℕ) (ρ : ℕ → ℤ) (A : List ℤ) (x : ℕ) (z : ℤ)
    (hx : x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 10 ∨ x = 11 ∨ x = 12) (h : Base cx t S ρ A) :
    Base cx t S (Function.update ρ x z) A := by
  obtain ⟨⟨hA, h0, h1, h13⟩, h2, h7, h8, h9⟩ := h
  have h8' : x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 13 ∧ x ≠ 2 ∧ x ≠ 7 ∧ x ≠ 8 ∧ x ≠ 9 := by omega
  unfold Base Stat Acc
  simp only [Function.update_apply, ite_eq_right (Ne.symm h8'.1), ite_eq_right (Ne.symm h8'.2.1),
    ite_eq_right (Ne.symm h8'.2.2.1), ite_eq_right (Ne.symm h8'.2.2.2.1),
    ite_eq_right (Ne.symm h8'.2.2.2.2.1), ite_eq_right (Ne.symm h8'.2.2.2.2.2.1),
    ite_eq_right (Ne.symm h8'.2.2.2.2.2.2)]
  exact ⟨⟨hA, h0, h1, h13⟩, h2, h7, h8, h9⟩

theorem pre_spec (t : ℕ) (ht : t < cx.K) (S : Finset ℕ) :
    Spec procs preS (Pf cx.Z cx.La (Base cx t S)) (Pf cx.Z cx.La (PhiIn cx t S 0))
      (3 * Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  have hZ := cx.Z_ge
  have hL := cx.La_le
  have h1 := specAs (procs := procs) (Z := cx.Z) (La := cx.La) (x := 4) (e := pE 2)
    (Φ := Base cx t S) (Ψ := fun ρ A => Base cx t S ρ A ∧ ρ 4 = pz cx.fac t) hZ hL (by decide)
    (by simp [Small, LG.Small, pE]) (by simp [Expr.nodes, pE]) (by
      rintro ρ A hb hΦ
      have hev : evalE (enc ρ A) (pE 2) = pz cx.fac t := by
        have := hΦ.1.1; rw [this]
        exact ev_pE (by decide : 2 < NR) hΦ.2.1
      rw [hev]
      refine ⟨?_, Base_upd cx t S ρ A 4 _ (by simp) hΦ, by simp⟩
      rw [abs_of_nonneg (by have := cx.pz_ge ht; omega), ← cx.pl_cast ht]
      exact cx.lt_Z (cx.pl_lt ht) (by have := cx.N0_le; omega))
  have h2 := specAs (procs := procs) (Z := cx.Z) (La := cx.La) (x := 5) (e := C 0)
    (Φ := fun ρ A => Base cx t S ρ A ∧ ρ 4 = pz cx.fac t)
    (Ψ := fun ρ A => (Base cx t S ρ A ∧ ρ 4 = pz cx.fac t) ∧ ρ 5 = 0) hZ hL (by decide)
    (by simp [Small, LG.Small]) (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨hΦ, h4⟩
      have hev : evalE (enc ρ A) (C 0) = 0 := rfl
      rw [hev]
      refine ⟨by rw [abs_zero]; positivity, ⟨Base_upd cx t S ρ A 5 _ (by simp) hΦ, ?_⟩, by simp⟩
      simpa [Function.update_apply] using h4)
  have h3 := specAs (procs := procs) (Z := cx.Z) (La := cx.La) (x := 6) (e := C 1)
    (Φ := fun ρ A => (Base cx t S ρ A ∧ ρ 4 = pz cx.fac t) ∧ ρ 5 = 0)
    (Ψ := PhiIn cx t S 0) hZ hL (by decide)
    (by simp [Small, LG.Small]) (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨⟨hΦ, h4⟩, h5⟩
      have hev : evalE (enc ρ A) (C 1) = 1 := rfl
      rw [hev]
      refine ⟨by rw [abs_one]; exact_mod_cast (by omega : 1 ≤ cx.Z), ?_⟩
      have hb' := Base_upd cx t S ρ A 6 1 (by simp) hΦ
      obtain ⟨hst, h2, hAcc⟩ := hb'
      refine ⟨hst, h2, hAcc, by simpa [Function.update_apply] using h4, ?_, ?_⟩
      · simpa [Function.update_apply, sumN] using h5
      · simp [flagTo])
  have := specSq h1 (specSq h2 h3)
  refine this.mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl

/-- Time of the inner loop. -/
def Tin (cx : Ctx) : ℕ :=
  Cs cx.Z cx.La + (cx.K * (Cs cx.Z cx.La + (4 * Cs cx.Z cx.La + Cs cx.Z cx.La)) +
    Cs cx.Z cx.La)

/-- Time of the outer body. -/
def Tbody (cx : Ctx) : ℕ := 3 * Cs cx.Z cx.La + (Tin cx + (Cs cx.Z cx.La + Tproc cx))

/-- State after the inner loop. -/
def Mid (t : ℕ) (S : Finset ℕ) (ρ : ℕ → ℤ) (A : List ℤ) : Prop :=
  Base cx t S ρ A ∧ ρ 4 = pz cx.fac t ∧ ρ 5 = (cx.n.factorization (pl cx.fac t) : ℤ) ∧
    ρ 6 = if pl cx.fac t ∈ (range t).image (pl cx.fac) then 0 else 1

theorem ev_condP (ρ : ℕ → ℤ) (A : List ℤ) :
    evalE (enc ρ A) condP = ρ 6 * (if 0 < ρ 5 then 1 else 0) := by
  have h : ∀ x, x < NR → (enc ρ A).getSc x = ρ x := fun x hx => by
    rw [getSc_enc, ite_eq_left hx]
  simp only [condP, evalE, V, C, h 5 (by decide), h 6 (by decide)]

theorem pl_mem_pf_iff (t : ℕ) (ht : t < cx.K) :
    pl cx.fac t ∈ cx.n.primeFactors ↔ 0 < cx.n.factorization (pl cx.fac t) := by
  unfold Ctx.n
  rw [mem_pf_iff cx.hev cx.hP]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_image.2 ⟨t, mem_range.2 ht, rfl⟩, h⟩⟩

theorem body_spec (t : ℕ) (ht : t < cx.K) :
    Spec procs bodyS (Pf cx.Z cx.La (Base cx t (Sset (pl cx.fac) cx.n t)))
      (Pf cx.Z cx.La (Base cx t (Sset (pl cx.fac) cx.n (t + 1)))) (Tbody cx)
      (Fb cx.Z cx.La) := by
  have hc4 := Fb_le_Cs cx.Z cx.La
  set S := Sset (pl cx.fac) cx.n t with hS
  have hin : Spec procs innerS (Pf cx.Z cx.La (PhiIn cx t S 0))
      (Pf cx.Z cx.La (Mid cx t S)) (Tin cx) (Fb cx.Z cx.La) := by
    refine (inner_spec (procs := procs) cx t ht S).mono (fun _ h => h) ?_ le_rfl le_rfl
    rintro fr ⟨ρ, A, rfl, hb, h3, hst, h2, hAcc, h4, h5, h6⟩
    refine ⟨ρ, A, rfl, hb, ⟨hst, h2, hAcc⟩, h4, ?_, ?_⟩
    · rw [h5, sumN_K cx t ht]
    · rw [h6, flagTo_K cx t ht]
  have hpf := pl_mem_pf_iff cx t ht
  have hite : Spec procs (.ite condP processS .skip) (Pf cx.Z cx.La (Mid cx t S))
      (Pf cx.Z cx.La (Base cx t (Sset (pl cx.fac) cx.n (t + 1))))
      (Cs cx.Z cx.La + Tproc cx) (Fb cx.Z cx.La) := by
    have hT : Cs cx.Z cx.La ≤ Tproc cx := by unfold Tproc; omega
    refine specIt (procs := procs) (Z := cx.Z) (La := cx.La) (Φ := Mid cx t S)
      (Ψ := Base cx t (Sset (pl cx.fac) cx.n (t + 1))) (c := condP) (s := processS) (t := .skip)
      (Tb := Tproc cx) cx.Z_ge cx.La_le (by simp [condP, Small, LG.Small])
      (by simp [condP, Expr.nodes]) ?_ ?_
    · refine @Spec.pure_pre procs _ _ _ _ _ (pl cx.fac t ∉ (range t).image (pl cx.fac) ∧
        0 < cx.n.factorization (pl cx.fac t)) ?_ fun hφ => ?_
      · rintro fr ⟨ρ, A, rfl, hb, ⟨hB, h4, h5, h6⟩, hne⟩
        rw [ev_condP] at hne
        by_cases hm : pl cx.fac t ∈ (range t).image (pl cx.fac)
        · rw [h6, ite_eq_left hm, zero_mul] at hne; exact absurd rfl hne
        · refine ⟨hm, ?_⟩
          by_contra hp
          rw [h5] at hne
          have : ¬ (0 : ℤ) < (cx.n.factorization (pl cx.fac t) : ℤ) := by exact_mod_cast hp
          rw [ite_eq_right this, mul_zero] at hne; exact absurd rfl hne
      · obtain ⟨hnew, hpos⟩ := hφ
        obtain ⟨hS', hnot⟩ := Sset_succ_new (n := cx.n) (pl := pl cx.fac) (i := t) hnew
          ((hpf).2 hpos)
        have hSp : ∀ q ∈ S, q.Prime := fun q hq =>
          Nat.prime_of_mem_primeFactors (Sset_subset _ _ _ hq)
        refine (process_spec (procs := procs) cx t ht S _ hS' hnot hSp
          (cx.cS_Z (t + 1)) (cx.FS_Z (t + 1) (by omega))).mono ?_ (fun _ h => h) le_rfl le_rfl
        rintro fr ⟨ρ, A, rfl, hb, ⟨hB, h4, h5, h6⟩, hne⟩
        exact ⟨ρ, A, rfl, hb, hB.1, hB.2.1, hB.2.2, h5, h4⟩
    · refine @Spec.pure_pre procs _ _ _ _ _ (pl cx.fac t ∈ (range t).image (pl cx.fac) ∨
        ¬ 0 < cx.n.factorization (pl cx.fac t)) ?_ fun hφ => ?_
      · rintro fr ⟨ρ, A, rfl, hb, ⟨hB, h4, h5, h6⟩, hz⟩
        rw [ev_condP] at hz
        by_cases hm : pl cx.fac t ∈ (range t).image (pl cx.fac)
        · exact Or.inl hm
        · right
          intro hp
          rw [h6, ite_eq_right hm, h5] at hz
          have : (0 : ℤ) < (cx.n.factorization (pl cx.fac t) : ℤ) := by exact_mod_cast hp
          rw [ite_eq_left this] at hz
          simp at hz
      · have hold : Sset (pl cx.fac) cx.n (t + 1) = S := by
          refine Sset_succ_old ?_
          rcases hφ with h | h
          · exact Or.inl h
          · right; rw [hpf]; exact h
        have hsk := spec_skip (procs := procs) (P := Pf cx.Z cx.La (Mid cx t S))
          (S := Fb cx.Z cx.La) (by rintro fr ⟨ρ, A, rfl, hb, -⟩; exact size_enc_le hb)
        refine hsk.mono ?_ ?_ (by omega) le_rfl
        · rintro fr ⟨ρ, A, rfl, hb, hM, hz⟩; exact ⟨ρ, A, rfl, hb, hM⟩
        · rintro fr ⟨ρ, A, rfl, hb, hM⟩
          refine ⟨ρ, A, rfl, hb, ?_⟩
          rw [hold]; exact hM.1
  have := specSq (pre_spec (procs := procs) cx t ht S) (specSq hin hite)
  refine this.mono (fun _ h => h) (fun _ h => h) ?_ le_rfl
  unfold Tbody; omega

/-- The outer loop over the pairs. -/
def outerS : Stmt := forS 2 (C 0) (V 13) bodyS

/-- Invariant of the outer loop. -/
def PhiOut (t : ℕ) (ρ : ℕ → ℤ) (A : List ℤ) : Prop :=
  Stat cx ρ A ∧ Acc cx ρ (Sset (pl cx.fac) cx.n t)

theorem PhiOut_upd (t : ℕ) (ρ : ℕ → ℤ) (A : List ℤ) (z : ℤ) (h : PhiOut cx t ρ A) :
    PhiOut cx t (Function.update ρ 2 z) A := by
  obtain ⟨⟨hA, h0, h1, h13⟩, h7, h8, h9⟩ := h
  unfold PhiOut Stat Acc
  simp only [Function.update_apply]
  simp [hA, h0, h1, h13, h7, h8, h9]

theorem outer_spec :
    Spec procs outerS (Pf cx.Z cx.La (PhiOut cx 0))
      (Pf cx.Z cx.La fun ρ A => ρ 2 = cx.K ∧ PhiOut cx cx.K ρ A)
      (Cs cx.Z cx.La + (cx.K * (Cs cx.Z cx.La + (Tbody cx + Cs cx.Z cx.La)) +
        Cs cx.Z cx.La)) (Fb cx.Z cx.La) := by
  have := specFor (procs := procs) (Z := cx.Z) (La := cx.La) (v := 2) (hi := V 13)
    (body := bodyS) 0 cx.K (Nat.zero_le _) (by norm_num) cx.Z_ge cx.La_le (by decide)
    (K_succ_Z cx) (PhiOut cx) ?_ (by simp [Small, LG.Small]) (by simp [Expr.nodes]) ?_
    (Tb := Tbody cx) ?_
  · simpa [outerS] using this
  · intro s ρ A z h; exact PhiOut_upd cx s ρ A z h
  · intro s ρ A hb h
    rw [ev_var (by decide : 13 < NR), h.1.2.2.2]
  · intro t _ ht
    refine (body_spec (procs := procs) cx t ht).mono ?_ ?_ le_rfl le_rfl
    · rintro fr ⟨ρ, A, rfl, hb, h2, hst, hAcc⟩
      exact ⟨ρ, A, rfl, hb, hst, h2, hAcc⟩
    · rintro fr ⟨ρ, A, rfl, hb, hst, h2, hAcc⟩
      exact ⟨ρ, A, rfl, hb, h2, hst, hAcc⟩

end Body

/-! ### Initialisation -/

/-- Initialisation: `K := |fac| / 2; F := 1; m := 1`. -/
def initS : Stmt :=
  .seq (.assign 13 (C 0)) (.seq (.assign 13 (.div (.len 0) (C 2)))
    (.seq (.assign 8 (C 1)) (.assign 9 (C 1))))

section Init

variable (cx : Ctx) {procs : List Stmt}

/-- The registers after the first assignment. -/
def ρ0 (cx : Ctx) : ℕ → ℤ := fun x => if x = 0 then (cx.y : ℤ) else if x = 1 then (cx.u : ℤ) else 0

theorem enc_ρ0 :
    (⟨[(cx.y : ℤ), (cx.u : ℤ)], [cx.fac]⟩ : Frame).setSc 13 0 = enc (ρ0 cx) cx.fac := by
  simp [Frame.setSc, setPad, enc, NR, ρ0, List.range_succ]

theorem Bd_ρ0 : Bd cx.Z cx.La (ρ0 cx) cx.fac := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold ρ0
    split_ifs
    · rw [abs_of_nonneg (by positivity)]; exact cx.y_Z
    · rw [abs_of_nonneg (by positivity)]; exact cx.u_Z
    · rw [abs_zero]; positivity
  · intro v hv
    have := cx.hfac v hv
    rw [← Ctx.two_pow_cast] at this
    have h2 : |v| ≤ ((2 ^ cx.B : ℕ) : ℤ) := this.le
    exact h2.trans (cx.le_Z (le_refl _) (by have := cx.N0_le; omega))
  · unfold Ctx.La; have := cx.hlen; omega

theorem init0_spec :
    Spec procs (.assign 13 (C 0)) (fun fr => fr = ⟨[(cx.y : ℤ), (cx.u : ℤ)], [cx.fac]⟩)
      (Pf cx.Z cx.La fun ρ A => A = cx.fac ∧ ρ 0 = cx.y ∧ ρ 1 = cx.u ∧ ρ 2 = 0 ∧ ρ 7 = 0 ∧
        ρ 13 = 0) (Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  apply spec_assign
  rintro fr rfl
  have hev : evalE (⟨[(cx.y : ℤ), (cx.u : ℤ)], [cx.fac]⟩ : Frame) (C 0) = 0 := rfl
  rw [hev, enc_ρ0]
  have hb := Bd_ρ0 cx
  have h3 := size_enc_le hb
  have hsz : (⟨[(cx.y : ℤ), (cx.u : ℤ)], [cx.fac]⟩ : Frame).size ≤ Fb cx.Z cx.La := by
    have h1 := Frame.listSize_le [(cx.y : ℤ), (cx.u : ℤ)] (Nat.size cx.Z) (by
      intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact bitlen_le_size (by rw [abs_of_nonneg (by positivity)]; exact cx.y_Z)
      · exact bitlen_le_size (by rw [abs_of_nonneg (by positivity)]; exact cx.u_Z))
    have h2 := Frame.listSize_le cx.fac (Nat.size cx.Z) (fun z hz =>
      bitlen_le_size (hb.2.1 z hz))
    have h4 := hb.2.2
    unfold Frame.size Fb
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
      List.length_nil] at h1 ⊢
    unfold NR
    nlinarith
  have hc : costE (⟨[(cx.y : ℤ), (cx.u : ℤ)], [cx.fac]⟩ : Frame) (C 0) = 1 := rfl
  have h5 := Fb_le_Cs cx.Z cx.La
  have h6 : 1 ≤ (wordW cx.Z + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  refine ⟨⟨ρ0 cx, cx.fac, rfl, hb, rfl, by simp [ρ0], by simp [ρ0], by simp [ρ0], by simp [ρ0],
    by simp [ρ0]⟩, ?_, hsz, h3⟩
  rw [hc]; omega
theorem Sset_zero : Sset (pl cx.fac) cx.n 0 = ∅ := by simp [Sset]

theorem init_spec :
    Spec procs initS (fun fr => fr = ⟨[(cx.y : ℤ), (cx.u : ℤ)], [cx.fac]⟩)
      (Pf cx.Z cx.La (PhiOut cx 0)) (4 * Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  have hZ := cx.Z_ge
  have hL := cx.La_le
  have h2 := specAs (procs := procs) (Z := cx.Z) (La := cx.La) (x := 13)
    (e := .div (.len 0) (C 2))
    (Φ := fun ρ A => A = cx.fac ∧ ρ 0 = cx.y ∧ ρ 1 = cx.u ∧ ρ 2 = 0 ∧ ρ 7 = 0 ∧ ρ 13 = 0)
    (Ψ := fun ρ A => A = cx.fac ∧ ρ 0 = cx.y ∧ ρ 1 = cx.u ∧ ρ 2 = 0 ∧ ρ 7 = 0 ∧
      ρ 13 = cx.K) hZ hL (by decide) (by simp [Small, LG.Small]) (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨hA, h0, h1, h2, h7, h13⟩
      have hev : evalE (enc ρ A) (.div (.len 0) (C 2)) = (cx.K : ℤ) := by
        subst hA
        rw [show evalE (enc ρ cx.fac) (.div (.len 0) (C 2)) =
          (((enc ρ cx.fac).getAr 0).length : ℤ) / 2 from rfl, getAr_enc, ite_eq_left rfl]
        unfold Ctx.K; omega
      rw [hev]
      refine ⟨by rw [abs_of_nonneg (by positivity)]; exact cx.K_Z, hA, ?_, ?_, ?_, ?_, by simp⟩
      · simpa [Function.update_apply] using h0
      · simpa [Function.update_apply] using h1
      · simpa [Function.update_apply] using h2
      · simpa [Function.update_apply] using h7)
  have h3 := specAs (procs := procs) (Z := cx.Z) (La := cx.La) (x := 8) (e := C 1)
    (Φ := fun ρ A => A = cx.fac ∧ ρ 0 = cx.y ∧ ρ 1 = cx.u ∧ ρ 2 = 0 ∧ ρ 7 = 0 ∧
      ρ 13 = cx.K)
    (Ψ := fun ρ A => (A = cx.fac ∧ ρ 0 = cx.y ∧ ρ 1 = cx.u ∧ ρ 2 = 0 ∧ ρ 7 = 0 ∧
      ρ 13 = cx.K) ∧ ρ 8 = 1) hZ hL (by decide) (by simp [Small, LG.Small])
    (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨hA, h0, h1, h2, h7, h13⟩
      have hev : evalE (enc ρ A) (C 1) = 1 := rfl
      rw [hev]
      refine ⟨by rw [abs_one]; exact_mod_cast (by omega : 1 ≤ cx.Z), ⟨hA, ?_, ?_, ?_, ?_, ?_⟩,
        by simp⟩ <;> simpa [Function.update_apply] using ‹_›)
  have h4 := specAs (procs := procs) (Z := cx.Z) (La := cx.La) (x := 9) (e := C 1)
    (Φ := fun ρ A => (A = cx.fac ∧ ρ 0 = cx.y ∧ ρ 1 = cx.u ∧ ρ 2 = 0 ∧ ρ 7 = 0 ∧
      ρ 13 = cx.K) ∧ ρ 8 = 1)
    (Ψ := PhiOut cx 0) hZ hL (by decide) (by simp [Small, LG.Small])
    (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨⟨hA, h0, h1, h2, h7, h13⟩, h8⟩
      have hev : evalE (enc ρ A) (C 1) = 1 := rfl
      rw [hev]
      refine ⟨by rw [abs_one]; exact_mod_cast (by omega : 1 ≤ cx.Z), ?_⟩
      unfold PhiOut Stat Acc Minv
      rw [Sset_zero]
      simp [Function.update_apply, hA, h0, h1, h13, h7, h8, cS, FS, MS])
  have := specSq (init0_spec (procs := procs) cx) (specSq h2 (specSq h3 h4))
  refine this.mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl

end Init

/-! ### The output -/

section Out

variable (cx : Ctx) {procs : List Stmt}

/-- Case `m = 1`, `c = 4u₀`. -/
def OutA (ρ : ℕ → ℤ) : Prop := ρ 9 = 1 ∧ ρ 7 = 4 * (cx.u : ℤ)

/-- Case `m ∈ I(y₁)`, `c + 1 = 4u₀`. -/
def OutB (ρ : ℕ → ℤ) : Prop :=
  (cx.y : ℤ) < 2 * ρ 9 ∧ ρ 9 < (cx.y : ℤ) + 1 ∧ ρ 7 + 1 = 4 * (cx.u : ℤ)

theorem FS_pos (S : Finset ℕ) : 0 < FS cx.y cx.u cx.n S :=
  Finset.prod_pos fun q _ => Nat.factorial_pos _

theorem outA_iff {ρ : ℕ → ℤ} (h : Acc cx ρ cx.n.primeFactors) :
    OutA cx ρ ↔
      (offPart cx.y cx.n = 1 ∧ ∑ p ∈ pPart cx.y cx.n, cx.n.factorization p = 4 * cx.u) := by
  obtain ⟨h7, h8, hm1, hm2⟩ := h
  rw [MS_final] at hm2
  unfold OutA
  rw [h7, cS_final]
  have hy := cx.hy1
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by exact_mod_cast h2⟩
    rcases hm2 with h | ⟨h, h'⟩
    · rw [h1] at h; exact_mod_cast h.symm
    · omega
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by exact_mod_cast h2⟩
    rcases hm2 with h | ⟨h, h'⟩
    · rw [h, h1]; rfl
    · omega

theorem outB_iff {ρ : ℕ → ℤ} (h : Acc cx ρ cx.n.primeFactors) :
    OutB cx ρ ↔ (cx.y < 2 * offPart cx.y cx.n ∧ offPart cx.y cx.n ≤ cx.y ∧
      ∑ p ∈ pPart cx.y cx.n, cx.n.factorization p + 1 = 4 * cx.u) := by
  obtain ⟨h7, h8, hm1, hm2⟩ := h
  rw [MS_final] at hm2
  unfold OutB
  rw [h7, cS_final]
  have hy := cx.hy1
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, by exact_mod_cast h3⟩
    · rcases hm2 with h | ⟨h, h'⟩
      · omega
      · omega
    · rcases hm2 with h | ⟨h, h'⟩
      · omega
      · omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, by exact_mod_cast h3⟩
    · rcases hm2 with h | ⟨h, h'⟩
      · omega
      · omega
    · rcases hm2 with h | ⟨h, h'⟩
      · omega
      · omega

theorem wt_outA {ρ : ℕ → ℤ} (h : Acc cx ρ cx.n.primeFactors) (hA : OutA cx ρ) :
    wtFormula cx.y cx.u cx.n = ((FS cx.y cx.u cx.n cx.n.primeFactors : ℕ) : ℚ)⁻¹ := by
  obtain ⟨hm, hc⟩ := (outA_iff cx h).1 hA
  rw [FS_final (y := cx.y) (u := cx.u) (n := cx.n) (by omega)]
  unfold wtFormula
  simp only
  rw [ite_eq_left ⟨hm, hc⟩, ite_eq_right (fun h => by omega), add_zero, one_div]

theorem wt_outB {ρ : ℕ → ℤ} (h : Acc cx ρ cx.n.primeFactors) (hB : OutB cx ρ) :
    wtFormula cx.y cx.u cx.n =
      ((4 * cx.u * FS cx.y cx.u cx.n cx.n.primeFactors : ℕ) : ℚ)⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := (outB_iff cx h).1 hB
  have hF := FS_final (y := cx.y) (u := cx.u) (n := cx.n) (by omega)
  unfold wtFormula
  simp only
  rw [ite_eq_right (fun h => by omega), ite_eq_left ⟨h1, h2, h3⟩, zero_add]
  push_cast
  rw [hF, one_div]

theorem wt_out0 {ρ : ℕ → ℤ} (h : Acc cx ρ cx.n.primeFactors) (hA : ¬ OutA cx ρ)
    (hB : ¬ OutB cx ρ) : wtFormula cx.y cx.u cx.n = 0 := by
  rw [outA_iff cx h] at hA
  rw [outB_iff cx h] at hB
  unfold wtFormula
  simp only
  rw [ite_eq_right hA, ite_eq_right hB, add_zero]

theorem Sset_K : Sset (pl cx.fac) cx.n cx.K = cx.n.primeFactors := Sset_full cx.hev cx.hP

/-- The two output conditions. -/
def condA : Expr := .mul (.eq (V 9) (C 1)) (.eq (V 7) (.mul (C 4) (V 1)))

def condB : Expr :=
  .mul (.mul (.lt (V 0) (.mul (C 2) (V 9))) (.lt (V 9) (.add (V 0) (C 1))))
    (.eq (.add (V 7) (C 1)) (.mul (C 4) (V 1)))

/-- Output `[num, den]` of `wtFormula`. -/
def outS : Stmt :=
  .seq (.clear 0) (.ite condA (.seq (.push 0 (C 1)) (.push 0 (V 8)))
    (.ite condB (.seq (.push 0 (C 1)) (.push 0 (.mul (.mul (C 4) (V 1)) (V 8))))
      (.seq (.push 0 (C 0)) (.push 0 (C 1)))))

theorem ev_condA (ρ : ℕ → ℤ) (A : List ℤ) :
    evalE (enc ρ A) condA = (if ρ 9 = 1 then 1 else 0) * (if ρ 7 = 4 * ρ 1 then 1 else 0) := by
  have h : ∀ x, x < NR → (enc ρ A).getSc x = ρ x := fun x hx => by
    rw [getSc_enc, ite_eq_left hx]
  simp only [condA, evalE, V, C, h 9 (by decide), h 7 (by decide), h 1 (by decide)]

theorem ev_condB (ρ : ℕ → ℤ) (A : List ℤ) :
    evalE (enc ρ A) condB = ((if ρ 0 < 2 * ρ 9 then 1 else 0) *
      (if ρ 9 < ρ 0 + 1 then 1 else 0)) * (if ρ 7 + 1 = 4 * ρ 1 then 1 else 0) := by
  have h : ∀ x, x < NR → (enc ρ A).getSc x = ρ x := fun x hx => by
    rw [getSc_enc, ite_eq_left hx]
  simp only [condB, evalE, V, C, h 9 (by decide), h 7 (by decide), h 1 (by decide),
    h 0 (by decide)]

theorem condA_ne (ρ : ℕ → ℤ) (A : List ℤ) (h1 : ρ 1 = cx.u) :
    evalE (enc ρ A) condA ≠ 0 ↔ OutA cx ρ := by
  rw [ev_condA, h1]
  unfold OutA
  by_cases a : ρ 9 = 1 <;> by_cases b : ρ 7 = 4 * (cx.u : ℤ) <;> simp [a, b]

theorem condB_ne (ρ : ℕ → ℤ) (A : List ℤ) (h0 : ρ 0 = cx.y) (h1 : ρ 1 = cx.u) :
    evalE (enc ρ A) condB ≠ 0 ↔ OutB cx ρ := by
  rw [ev_condB, h1, h0]
  unfold OutB
  by_cases a : (cx.y : ℤ) < 2 * ρ 9 <;> by_cases b : ρ 9 < (cx.y : ℤ) + 1 <;>
    by_cases c : ρ 7 + 1 = 4 * (cx.u : ℤ) <;> simp [a, b, c]

/-- The output `[num, den]`. -/
def Tgt (ρ : ℕ → ℤ) (A : List ℤ) : Prop :=
  A = [(wtFormula cx.y cx.u cx.n).num, ((wtFormula cx.y cx.u cx.n).den : ℤ)]

/-- State after clearing the output. -/
def Fo (ρ : ℕ → ℤ) (A : List ℤ) : Prop :=
  A = [] ∧ ρ 0 = cx.y ∧ ρ 1 = cx.u ∧ Acc cx ρ cx.n.primeFactors

theorem tgtA {ρ : ℕ → ℤ} (h : Acc cx ρ cx.n.primeFactors) (hA : OutA cx ρ) :
    [(1 : ℤ), ((FS cx.y cx.u cx.n cx.n.primeFactors : ℕ) : ℤ)] =
      [(wtFormula cx.y cx.u cx.n).num, ((wtFormula cx.y cx.u cx.n).den : ℤ)] := by
  rw [wt_outA cx h hA, Rat.inv_natCast_num_of_pos (FS_pos cx _),
    Rat.inv_natCast_den_of_pos (FS_pos cx _)]

theorem tgtB {ρ : ℕ → ℤ} (h : Acc cx ρ cx.n.primeFactors) (hB : OutB cx ρ) :
    [(1 : ℤ), ((4 * cx.u * FS cx.y cx.u cx.n cx.n.primeFactors : ℕ) : ℤ)] =
      [(wtFormula cx.y cx.u cx.n).num, ((wtFormula cx.y cx.u cx.n).den : ℤ)] := by
  have hp : 0 < 4 * cx.u * FS cx.y cx.u cx.n cx.n.primeFactors :=
    Nat.mul_pos (by have := cx.hu1; omega) (FS_pos cx _)
  rw [wt_outB cx h hB, Rat.inv_natCast_num_of_pos hp, Rat.inv_natCast_den_of_pos hp]

theorem tgt0 {ρ : ℕ → ℤ} (h : Acc cx ρ cx.n.primeFactors) (hA : ¬ OutA cx ρ)
    (hB : ¬ OutB cx ρ) :
    [(0 : ℤ), (1 : ℤ)] =
      [(wtFormula cx.y cx.u cx.n).num, ((wtFormula cx.y cx.u cx.n).den : ℤ)] := by
  rw [wt_out0 cx h hA hB]; simp

theorem FS_pf_Z : ((FS cx.y cx.u cx.n cx.n.primeFactors : ℕ) : ℤ) ≤ cx.Z := by
  have := cx.FS_Z cx.K le_rfl
  rwa [Sset_K] at this

theorem den_pf_Z : ((4 * cx.u * FS cx.y cx.u cx.n cx.n.primeFactors : ℕ) : ℤ) ≤ cx.Z := by
  have := cx.den_Z
  rwa [Sset_K] at this

theorem outA_branch :
    Spec procs (.seq (.push 0 (C 1)) (.push 0 (V 8)))
      (Pf cx.Z cx.La fun ρ A => A = [] ∧ ρ 1 = cx.u ∧ Acc cx ρ cx.n.primeFactors ∧ OutA cx ρ)
      (Pf cx.Z cx.La (Tgt cx)) (2 * Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  have hZ := cx.Z_ge
  have hL := cx.La_le
  have h1 := specPu (procs := procs) (Z := cx.Z) (La := cx.La) (e := C 1)
    (Φ := fun ρ A => A = [] ∧ ρ 1 = cx.u ∧ Acc cx ρ cx.n.primeFactors ∧ OutA cx ρ)
    (Ψ := fun ρ A => A = [1] ∧ ρ 1 = cx.u ∧ Acc cx ρ cx.n.primeFactors ∧ OutA cx ρ) hZ hL
    (by simp [Small, LG.Small]) (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨hA, h1, hAcc, hO⟩
      have hev : evalE (enc ρ A) (C 1) = 1 := rfl
      rw [hev]
      refine ⟨by rw [abs_one]; exact_mod_cast (by omega : 1 ≤ cx.Z), ?_, ?_⟩
      · rw [hA]; unfold Ctx.La; simp
      · rw [hA]; exact ⟨rfl, h1, hAcc, hO⟩)
  have h2 := specPu (procs := procs) (Z := cx.Z) (La := cx.La) (e := V 8)
    (Φ := fun ρ A => A = [1] ∧ ρ 1 = cx.u ∧ Acc cx ρ cx.n.primeFactors ∧ OutA cx ρ)
    (Ψ := Tgt cx) hZ hL (by simp [Small, LG.Small]) (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨hA, h1, hAcc, hO⟩
      have hev : evalE (enc ρ A) (V 8) = (FS cx.y cx.u cx.n cx.n.primeFactors : ℤ) := by
        rw [ev_var (by decide : 8 < NR), hAcc.2.1]
      rw [hev]
      refine ⟨by rw [abs_of_nonneg (by positivity)]; exact FS_pf_Z cx, ?_, ?_⟩
      · rw [hA]; unfold Ctx.La; simp
      · rw [hA]; exact tgtA cx hAcc hO)
  exact (specSq h1 h2).mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl

theorem outB_branch :
    Spec procs (.seq (.push 0 (C 1)) (.push 0 (.mul (.mul (C 4) (V 1)) (V 8))))
      (Pf cx.Z cx.La fun ρ A => A = [] ∧ ρ 1 = cx.u ∧ Acc cx ρ cx.n.primeFactors ∧ OutB cx ρ)
      (Pf cx.Z cx.La (Tgt cx)) (2 * Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  have hZ := cx.Z_ge
  have hL := cx.La_le
  have h1 := specPu (procs := procs) (Z := cx.Z) (La := cx.La) (e := C 1)
    (Φ := fun ρ A => A = [] ∧ ρ 1 = cx.u ∧ Acc cx ρ cx.n.primeFactors ∧ OutB cx ρ)
    (Ψ := fun ρ A => A = [1] ∧ ρ 1 = cx.u ∧ Acc cx ρ cx.n.primeFactors ∧ OutB cx ρ) hZ hL
    (by simp [Small, LG.Small]) (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨hA, h1, hAcc, hO⟩
      have hev : evalE (enc ρ A) (C 1) = 1 := rfl
      rw [hev]
      refine ⟨by rw [abs_one]; exact_mod_cast (by omega : 1 ≤ cx.Z), ?_, ?_⟩
      · rw [hA]; unfold Ctx.La; simp
      · rw [hA]; exact ⟨rfl, h1, hAcc, hO⟩)
  have h2 := specPu (procs := procs) (Z := cx.Z) (La := cx.La)
    (e := .mul (.mul (C 4) (V 1)) (V 8))
    (Φ := fun ρ A => A = [1] ∧ ρ 1 = cx.u ∧ Acc cx ρ cx.n.primeFactors ∧ OutB cx ρ)
    (Ψ := Tgt cx) hZ hL (by simp [Small, LG.Small]) (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨hA, h1, hAcc, hO⟩
      have hev : evalE (enc ρ A) (.mul (.mul (C 4) (V 1)) (V 8)) =
          ((4 * cx.u * FS cx.y cx.u cx.n cx.n.primeFactors : ℕ) : ℤ) := by
        rw [show evalE (enc ρ A) (.mul (.mul (C 4) (V 1)) (V 8)) =
          evalE (enc ρ A) (C 4) * evalE (enc ρ A) (V 1) * evalE (enc ρ A) (V 8) from rfl,
          ev_var (by decide : 1 < NR), ev_var (by decide : 8 < NR), hAcc.2.1, h1]
        push_cast; rfl
      rw [hev]
      refine ⟨by rw [abs_of_nonneg (by positivity)]; exact den_pf_Z cx, ?_, ?_⟩
      · rw [hA]; unfold Ctx.La; simp
      · rw [hA]; exact tgtB cx hAcc hO)
  exact (specSq h1 h2).mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl

theorem out0_branch :
    Spec procs (.seq (.push 0 (C 0)) (.push 0 (C 1)))
      (Pf cx.Z cx.La fun ρ A => A = [] ∧ Acc cx ρ cx.n.primeFactors ∧ ¬ OutA cx ρ ∧ ¬ OutB cx ρ)
      (Pf cx.Z cx.La (Tgt cx)) (2 * Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  have hZ := cx.Z_ge
  have hL := cx.La_le
  have h1 := specPu (procs := procs) (Z := cx.Z) (La := cx.La) (e := C 0)
    (Φ := fun ρ A => A = [] ∧ Acc cx ρ cx.n.primeFactors ∧ ¬ OutA cx ρ ∧ ¬ OutB cx ρ)
    (Ψ := fun ρ A => A = [0] ∧ Acc cx ρ cx.n.primeFactors ∧ ¬ OutA cx ρ ∧ ¬ OutB cx ρ) hZ hL
    (by simp [Small, LG.Small]) (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨hA, hAcc, hO⟩
      have hev : evalE (enc ρ A) (C 0) = 0 := rfl
      rw [hev]
      refine ⟨by rw [abs_zero]; positivity, ?_, ?_⟩
      · rw [hA]; unfold Ctx.La; simp
      · rw [hA]; exact ⟨rfl, hAcc, hO⟩)
  have h2 := specPu (procs := procs) (Z := cx.Z) (La := cx.La) (e := C 1)
    (Φ := fun ρ A => A = [0] ∧ Acc cx ρ cx.n.primeFactors ∧ ¬ OutA cx ρ ∧ ¬ OutB cx ρ)
    (Ψ := Tgt cx) hZ hL (by simp [Small, LG.Small]) (by simp [Expr.nodes]) (by
      rintro ρ A hb ⟨hA, hAcc, hOA, hOB⟩
      have hev : evalE (enc ρ A) (C 1) = 1 := rfl
      rw [hev]
      refine ⟨by rw [abs_one]; exact_mod_cast (by omega : 1 ≤ cx.Z), ?_, ?_⟩
      · rw [hA]; unfold Ctx.La; simp
      · rw [hA]; exact tgt0 cx hAcc hOA hOB)
  exact (specSq h1 h2).mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl

theorem out_spec :
    Spec procs outS (Pf cx.Z cx.La fun ρ A => ρ 2 = cx.K ∧ PhiOut cx cx.K ρ A)
      (Pf cx.Z cx.La (Tgt cx)) (5 * Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
  have hZ := cx.Z_ge
  have hL := cx.La_le
  have hc4 := Fb_le_Cs cx.Z cx.La
  have hcl := specCl (procs := procs) (Z := cx.Z) (La := cx.La)
    (Φ := fun ρ A => ρ 2 = cx.K ∧ PhiOut cx cx.K ρ A)
    (Ψ := fun ρ A => A = [] ∧ ρ 0 = cx.y ∧ ρ 1 = cx.u ∧ Acc cx ρ cx.n.primeFactors) hZ (by
      rintro ρ A hb ⟨h2, ⟨hA, h0, h1, h13⟩, hAcc⟩
      rw [Sset_K] at hAcc
      exact ⟨rfl, h0, h1, hAcc⟩)
  have hC : Spec procs (.ite condB (.seq (.push 0 (C 1)) (.push 0 (.mul (.mul (C 4) (V 1)) (V 8))))
      (.seq (.push 0 (C 0)) (.push 0 (C 1))))
      (Pf cx.Z cx.La fun ρ A => (A = [] ∧ ρ 0 = cx.y ∧ ρ 1 = cx.u ∧
        Acc cx ρ cx.n.primeFactors) ∧ evalE (enc ρ A) condA = 0)
      (Pf cx.Z cx.La (Tgt cx)) (3 * Cs cx.Z cx.La) (Fb cx.Z cx.La) := by
    have := specIt (procs := procs) (Z := cx.Z) (La := cx.La)
      (Φ := fun ρ A => (A = [] ∧ ρ 0 = cx.y ∧ ρ 1 = cx.u ∧ Acc cx ρ cx.n.primeFactors) ∧
        evalE (enc ρ A) condA = 0) (Ψ := Tgt cx) (c := condB)
      (s := .seq (.push 0 (C 1)) (.push 0 (.mul (.mul (C 4) (V 1)) (V 8))))
      (t := .seq (.push 0 (C 0)) (.push 0 (C 1))) (Tb := 2 * Cs cx.Z cx.La) hZ hL
      (by simp [condB, Small, LG.Small]) (by simp [condB, Expr.nodes]) ?_ ?_
    · exact this.mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl
    · refine (outB_branch (procs := procs) cx).mono ?_ (fun _ h => h) le_rfl le_rfl
      rintro fr ⟨ρ, A, rfl, hb, ⟨⟨hA, h0, h1, hAcc⟩, hz⟩, hne⟩
      exact ⟨ρ, A, rfl, hb, hA, h1, hAcc, (condB_ne cx ρ A h0 h1).1 hne⟩
    · refine (out0_branch (procs := procs) cx).mono ?_ (fun _ h => h) le_rfl le_rfl
      rintro fr ⟨ρ, A, rfl, hb, ⟨⟨hA, h0, h1, hAcc⟩, hz⟩, hB⟩
      refine ⟨ρ, A, rfl, hb, hA, hAcc, ?_, ?_⟩
      · intro hO; exact (by simpa [(condA_ne cx ρ A h1).2 hO] using hz : False)
      · intro hO; exact (condB_ne cx ρ A h0 h1).2 hO hB
  have hI := specIt (procs := procs) (Z := cx.Z) (La := cx.La)
    (Φ := fun ρ A => A = [] ∧ ρ 0 = cx.y ∧ ρ 1 = cx.u ∧ Acc cx ρ cx.n.primeFactors)
    (Ψ := Tgt cx) (c := condA) (s := .seq (.push 0 (C 1)) (.push 0 (V 8)))
    (t := .ite condB (.seq (.push 0 (C 1)) (.push 0 (.mul (.mul (C 4) (V 1)) (V 8))))
      (.seq (.push 0 (C 0)) (.push 0 (C 1)))) (Tb := 3 * Cs cx.Z cx.La) hZ hL
    (by simp [condA, Small, LG.Small]) (by simp [condA, Expr.nodes]) ?_ ?_
  · have := specSq hcl hI
    exact this.mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl
  · refine (outA_branch (procs := procs) cx).mono ?_ (fun _ h => h) (by omega) le_rfl
    rintro fr ⟨ρ, A, rfl, hb, ⟨hA, h0, h1, hAcc⟩, hne⟩
    exact ⟨ρ, A, rfl, hb, hA, h1, hAcc, (condA_ne cx ρ A h1).1 hne⟩
  · refine hC.mono ?_ (fun _ h => h) le_rfl le_rfl
    rintro fr ⟨ρ, A, rfl, hb, h, hz⟩
    exact ⟨ρ, A, rfl, hb, h, hz⟩

end Out

/-! ### The whole program -/

/-- The evaluator. -/
def mainS : Stmt := .seq initS (.seq outerS outS)

/-- The evaluator program. -/
def evProg : Prog := ⟨[mainS], 0⟩

/-- Total time bound. -/
def Ttot (cx : Ctx) : ℕ :=
  4 * Cs cx.Z cx.La + ((Cs cx.Z cx.La + (cx.K * (Cs cx.Z cx.La + (Tbody cx + Cs cx.Z cx.La)) +
    Cs cx.Z cx.La)) + 5 * Cs cx.Z cx.La)

theorem main_spec (cx : Ctx) :
    Spec evProg.procs (evProg.procs.getD evProg.main .skip)
      (fun fr => fr = ⟨[(cx.y : ℤ), (cx.u : ℤ)], [cx.fac]⟩) (Pf cx.Z cx.La (Tgt cx))
      (Ttot cx) (Fb cx.Z cx.La) := by
  have := specSq (init_spec (procs := evProg.procs) cx)
    (specSq (outer_spec (procs := evProg.procs) cx) (out_spec (procs := evProg.procs) cx))
  exact this.mono (fun _ h => h) (fun _ h => h) (by unfold Ttot; omega) le_rfl

end IntegerFactorization.WP
