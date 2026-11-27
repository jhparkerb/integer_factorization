import IntegerFactorization.Lattice.LLLProg

/-!
# The integral LLL algorithm as a program (T0.4b, part 8): the whole procedure

* `ZL n m B0`: a bound on every integer stored by the procedure, derived from the run invariant
  `Inv` of `LLLBound.lean`.
* `lllS_spec`: started in the frame `⟨[n, m], [encB c0]⟩` (what `call` creates), the procedure
  halts with an LLL-reduced basis of the same lattice in array `0`, within explicit time and space
  bounds.
-/

namespace IntegerFactorization.LLL

open Model InnerProductSpace

local notation "gs" => gramSchmidt ℝ

/-- Natural-number version of `Xb`. -/
def XbN (n B0 : ℕ) : ℕ := B0 * (1 + n * (2 ^ n * (n * B0 ^ (n + 1) + 1)) ^ 2)

theorem XbN_cast (n B0 : ℕ) : (XbN n B0 : ℝ) = Xb n B0 := by
  simp [XbN, Xb, M0]

/-- Bound on all stored integers. -/
def ZL (n m B0 : ℕ) : ℕ := 2 * B0 ^ n * (XbN n B0 + 1) * (m + 1) + n * m + n * n + 4

theorem ZL_ok (n m B0 : ℕ) (hB : 1 ≤ B0) : ZOk n m (ZL n m B0) ∧ m ≤ ZL n m B0 := by
  have : 1 ≤ B0 ^ n := Nat.one_le_pow _ _ hB
  unfold ZL
  refine ⟨⟨by omega, by omega, by omega⟩, ?_⟩
  have : m + 1 ≤ 2 * B0 ^ n * (XbN n B0 + 1) * (m + 1) := by
    have : 1 ≤ 2 * B0 ^ n * (XbN n B0 + 1) := by nlinarith
    nlinarith
  omega

section Bounds

variable {n m B0 : ℕ} {c : ℕ → Fin m → ℤ}

theorem entry_sq_le (hB : 1 ≤ B0) (hI : Inv n B0 c) {j : ℕ} (hj : j < n) (s : Fin m) :
    ((c j s : ℝ)) ^ 2 ≤ Xb n B0 :=
  (abs_coord_le (c j) s).trans (hI.row_le hB hj)

theorem abs_le_of_sq_le_nat {x : ℤ} {X : ℕ} (h : ((x : ℝ)) ^ 2 ≤ X) : |x| ≤ X := by
  by_contra hc
  push_neg at hc
  have h1 : (X : ℝ) < |(x : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hc
  have h2 : (X : ℝ) ^ 2 < |(x : ℝ)| ^ 2 := by
    exact pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
  rw [sq_abs] at h2
  have : (X : ℝ) ≤ X ^ 2 := by
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ X := by exact_mod_cast h0
      nlinarith
  linarith

theorem entry_le (hB : 1 ≤ B0) (hI : Inv n B0 c) {j : ℕ} (hj : j < n) (s : Fin m) :
    |c j s| ≤ XbN n B0 :=
  abs_le_of_sq_le_nat (by rw [XbN_cast]; exact entry_sq_le hB hI hj s)

theorem psum_le (hB : 1 ≤ B0) (hI : Inv n B0 c) {j i : ℕ} (hj : j < n) (hi : i < n) (s : ℕ) :
    |psum (c j) (c i) s| ≤ XbN n B0 := by
  have : (|psum (c j) (c i) s| : ℝ) ≤ Xb n B0 := by
    rw [← Int.cast_abs]
    unfold psum
    push_cast
    calc |∑ t : Fin m, (if (t : ℕ) < s then (c j t : ℝ) * (c i t : ℝ) else 0)|
        ≤ ∑ t : Fin m, |(if (t : ℕ) < s then (c j t : ℝ) * (c i t : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin m, (((c j t : ℝ)) ^ 2 + ((c i t : ℝ)) ^ 2) / 2 := by
          apply Finset.sum_le_sum
          intro t _
          split_ifs
          · rw [abs_mul]
            nlinarith [sq_nonneg (|(c j t : ℝ)| - |(c i t : ℝ)|), sq_abs (c j t : ℝ),
              sq_abs (c i t : ℝ)]
          · simp; positivity
      _ = (‖bR c j‖ ^ 2 + ‖bR c i‖ ^ 2) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, EuclideanSpace.norm_sq_eq,
            EuclideanSpace.norm_sq_eq]
          simp [bR, toE]
      _ ≤ (Xb n B0 + Xb n B0) / 2 := by
          gcongr
          · exact hI.row_le hB hj
          · exact hI.row_le hB hi
      _ = Xb n B0 := by ring
  rw [← XbN_cast] at this
  exact_mod_cast this

theorem dz_le (hB : 1 ≤ B0) (hI : Inv n B0 c) {l : ℕ} (hl : l ≤ n) :
    |dz c l| ≤ B0 ^ n := by
  have h0 := hI.pos l hl
  rw [abs_of_pos h0]
  have := dz_le_pow hI.gsb hl
  have h2 : (B0 : ℝ) ^ l ≤ (B0 : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hB) hl
  have : (dz c l : ℝ) ≤ ((B0 ^ n : ℕ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem Uz_le (hB : 1 ≤ B0) (hI : Inv n B0 c) {j i l : ℕ} (hj : j < n) (hi : i < n)
    (hl : l ≤ n) : |Uz c l (c j) (c i)| ≤ B0 ^ n * XbN n B0 := by
  have h1' := abs_U_le (bR c) l (bR c j) (bR c i)
  have h1 : |(Uz c l (c j) (c i) : ℝ)| ≤ (dz c l : ℝ) * (‖bR c j‖ * ‖bR c i‖) := by
    rw [(Uz_eq c l).2, dz_eq]; exact h1'
  have hd : (dz c l : ℝ) ≤ (B0 : ℝ) ^ n := by
    have := dz_le_pow hI.gsb hl
    have h2 : (B0 : ℝ) ^ l ≤ (B0 : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hB) hl
    linarith
  have hd0 : (0 : ℝ) ≤ dz c l := by exact_mod_cast (hI.pos l hl).le
  have hn : ‖bR c j‖ * ‖bR c i‖ ≤ Xb n B0 := by
    nlinarith [hI.row_le hB hj, hI.row_le hB hi, sq_nonneg (‖bR c j‖ - ‖bR c i‖)]
  have : (|Uz c l (c j) (c i)| : ℝ) ≤ ((B0 ^ n * XbN n B0 : ℕ) : ℝ) := by
    push_cast
    rw [XbN_cast]
    calc _ ≤ (dz c l : ℝ) * (‖bR c j‖ * ‖bR c i‖) := h1
      _ ≤ (B0 : ℝ) ^ n * Xb n B0 :=
          mul_le_mul hd hn (by positivity) (by positivity)
  exact_mod_cast this

theorem ZL_ge (hB : 1 ≤ B0) : B0 ^ n * (XbN n B0 + 1) ≤ ZL n m B0 := by
  unfold ZL
  have h1 : B0 ^ n * (XbN n B0 + 1) ≤ 2 * B0 ^ n * (XbN n B0 + 1) := by
    have : 2 * B0 ^ n * (XbN n B0 + 1) = 2 * (B0 ^ n * (XbN n B0 + 1)) := by ring
    omega
  have h2 : 2 * B0 ^ n * (XbN n B0 + 1) ≤ 2 * B0 ^ n * (XbN n B0 + 1) * (m + 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem ZL_ge' (hB : 1 ≤ B0) : XbN n B0 ≤ ZL n m B0 ∧ B0 ^ n * XbN n B0 + B0 ^ n ≤ ZL n m B0 := by
  have h := ZL_ge (n := n) (m := m) hB
  have : 1 ≤ B0 ^ n := Nat.one_le_pow _ _ hB
  constructor
  · have : XbN n B0 + 1 ≤ B0 ^ n * (XbN n B0 + 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have : B0 ^ n * (XbN n B0 + 1) = B0 ^ n * XbN n B0 + B0 ^ n := by ring
    omega

theorem GSB_of_Inv (hB : 1 ≤ B0) (hI : Inv n B0 c) : GSB n m (ZL n m B0) c where
  ps := by
    intro j hj i hij s _
    have := psum_le hB hI hj (by omega : i < n) s
    have : (XbN n B0 : ℤ) ≤ ZL n m B0 := by exact_mod_cast (ZL_ge' (n := n) (m := m) hB).1
    omega
  U := by
    intro j hj i hij l hl
    have := Uz_le hB hI hj (by omega : i < n) (by omega : l ≤ n)
    have : ((B0 ^ n * XbN n B0 : ℕ) : ℤ) ≤ ZL n m B0 := by
      exact_mod_cast (by have := (ZL_ge' (n := n) (m := m) hB).2; omega)
    push_cast at this; omega
  d := by
    intro l hl
    have := dz_le hB hI hl
    have : ((B0 ^ n : ℕ) : ℤ) ≤ ZL n m B0 := by
      exact_mod_cast (by have := (ZL_ge' (n := n) (m := m) hB).2; omega)
    push_cast at this; omega

theorem RedB_of_Inv (hB : 1 ≤ B0) (hI : Inv n B0 c) : RedB n m (ZL n m B0) c := by
  intro fj fi hfs
  obtain ⟨hfj, hfi, -⟩ := findSize_some hfs
  have hd := hI.pos (fi + 1) (by omega)
  have hl := Uz_le hB hI hfj (by omega : fi < n) (by omega : fi ≤ n)
  have hdl := dz_le hB hI (by omega : fi + 1 ≤ n)
  refine ⟨?_, ?_⟩
  · have h1 := roundQ_abs_le (lam c fj fi) (dz c (fi + 1)) hd
    have h2 : |roundQ (lam c fj fi) (dz c (fi + 1))| ≤ |roundQ (lam c fj fi) (dz c (fi + 1)) *
        dz c (fi + 1)| := by
      rw [abs_mul]; exact le_mul_of_one_le_right (abs_nonneg _) (by rw [abs_of_pos hd]; omega)
    have h3 : |lam c fj fi| ≤ B0 ^ n * XbN n B0 := hl
    have : ((B0 ^ n * XbN n B0 + B0 ^ n : ℕ) : ℤ) ≤ ZL n m B0 := by
      exact_mod_cast (ZL_ge' (n := n) (m := m) hB).2
    rw [abs_of_pos hd] at hdl
    push_cast at this h3 hdl
    omega
  · intro s
    have hs : stepO n c = some (reduce c fj fi (roundQ (lam c fj fi) (dz c (fi + 1)))) := by
      simp [stepO, hfs]
    have hI' := Inv_step hB hI hs
    have := entry_le hB hI' hfj s
    simp only [reduce, Function.update_self] at this
    have : (XbN n B0 : ℤ) ≤ ZL n m B0 := by exact_mod_cast (ZL_ge' (n := n) (m := m) hB).1
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at *
    omega

end Bounds

/-! ### The main loop -/

theorem Stops.pred {n k : ℕ} {m : ℕ} {c c' : ℕ → Fin m → ℤ} (h : Stops n k c)
    (hs : stepO n c = some c') : 1 ≤ k ∧ Stops n (k - 1) c' := by
  cases k with
  | zero => unfold Stops at h; simp [iter, hs] at h
  | succ k =>
    refine ⟨by omega, ?_⟩
    unfold Stops at h ⊢
    rwa [iter_of_some hs] at h

theorem pot_le {n m B0 : ℕ} (hB : 1 ≤ B0) {c : ℕ → Fin m → ℤ} (hI : Inv n B0 c) :
    (pot n c).toNat ≤ B0 ^ (n * n) := by
  have h : pot n c ≤ ∏ _l ∈ Finset.range n, ((B0 ^ n : ℕ) : ℤ) := by
    unfold pot
    apply Finset.prod_le_prod₀
    · intro l hl; exact (hI.pos l (by rw [Finset.mem_range] at hl; omega)).le
    · intro l hl
      have := dz_le hB hI (l := l) (by rw [Finset.mem_range] at hl; omega)
      rw [abs_of_pos (hI.pos l (by rw [Finset.mem_range] at hl; omega))] at this
      exact_mod_cast this
  rw [Finset.prod_const, Finset.card_range] at h
  have : pot n c ≤ ((B0 ^ (n * n) : ℕ) : ℤ) := by
    rw [show B0 ^ (n * n) = (B0 ^ n) ^ n by rw [← pow_mul]]; push_cast at h ⊢; exact h
  omega

theorem stepBound_mono (n : ℕ) {P Q : ℕ} (h : P ≤ Q) : stepBound n P ≤ stepBound n Q := by
  unfold stepBound
  have := Nat.size_le_size h
  gcongr

/-- Number of iterations of the main loop. -/
def Kit (n B0 : ℕ) : ℕ := stepBound n (B0 ^ (n * n)) + 1

/-- Time of the LLL procedure. -/
def Tlll (n m B0 : ℕ) : ℕ :=
  Cs n m (ZL n m B0) + (Cs n m (ZL n m B0) + (Cs n m (ZL n m B0) +
    (Kit n B0 * (Cs n m (ZL n m B0) + Tbody n m (ZL n m B0)) + Cs n m (ZL n m B0))))

theorem mem_setPad {α : Type} {l : List α} {i : ℕ} {a d z : α} (h : z ∈ setPad l i a d) :
    z ∈ l ∨ z = a ∨ z = d := by
  unfold setPad at h
  split_ifs at h
  · rcases List.mem_or_eq_of_mem_set h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at h
    rcases h with (h | ⟨-, h⟩) | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- **T0.4b, program.** Started in the frame `⟨[n, m], [encB c0]⟩` (with `n ≥ 1` linearly
independent rows of squared length `≤ B0`), the LLL procedure halts without reading coins, within
time `Tlll n m B0` and space `Fb n m (ZL n m B0)`, with an LLL-reduced basis of the same lattice in
array `0`, all of whose rows have squared length `≤ Xb n B0`. -/
theorem lllS_spec {procs : List Stmt} {n m B0 : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B0)
    (c0 : ℕ → Fin m → ℤ) (hP : Pos n c0) (hrow : ∀ j < n, ‖bR c0 j‖ ^ 2 ≤ B0) :
    Spec procs P.lllS (fun fr => fr = ⟨[(n : ℤ), (m : ℤ)], [encB n m c0]⟩)
      (fun fr => Base n m (ZL n m B0) fr ∧ ∃ c, fr.getAr 0 = encB n m c ∧ Pos n c ∧
        latt n c = latt n c0 ∧ LLLReduced (fun i : Fin n => bR c i) ∧
        ∀ j < n, ‖bR c j‖ ^ 2 ≤ Xb n B0)
      (Tlll n m B0) (Fb n m (ZL n m B0)) := by
  unfold P.lllS Tlll
  obtain ⟨hZ, hmZ⟩ := ZL_ok n m B0 hB
  have hZge := ZL_ge' (n := n) (m := m) hB
  have hGSB : ∀ c, Inv n B0 c → GSB n m (ZL n m B0) c := fun c hI => GSB_of_Inv hB hI
  have hRB : ∀ c, Inv n B0 c → RedB n m (ZL n m B0) c := fun c hI => RedB_of_Inv hB hI
  generalize ZL n m B0 = Z at hZ hmZ hZge hGSB hRB ⊢
  have hI0 := Inv_init hB hP hrow
  have hentries : ∀ v ∈ encB n m c0, |v| ≤ Z := by
    intro v hv
    simp only [encB, List.mem_map, List.mem_range] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    split_ifs with hpm
    · have := entry_le hB hI0 (j := p / m) (Nat.div_lt_iff_lt_mul (by omega) |>.2 hp) ⟨_, hpm⟩
      have : (XbN n B0 : ℤ) ≤ Z := by exact_mod_cast hZge.1
      omega
    · simp
  have hnZ : (n : ℤ) ≤ Z := by exact_mod_cast hZ.n_le
  have hmZ' : (m : ℤ) ≤ Z := by exact_mod_cast hmZ
  set fr0 : Frame := ⟨[(n : ℤ), (m : ℤ)], [encB n m c0]⟩
  set fr1 := fr0.setSc 16 0
  set fr2 := fr1.setAr 1 []
  have hbits : ∀ fr : Frame, (∀ z ∈ fr.sc, |z| ≤ Z) → (∀ l ∈ fr.ar, ∀ z ∈ l, |z| ≤ Z) →
      fr.sc.length ≤ 17 → fr.ar = [encB n m c0] ∨ fr.ar = [encB n m c0, []] →
      fr.size ≤ Fb n m Z := by
    intro fr h1 h2 h3 h4
    have hb : Frame.Bits (Nat.size Z) fr :=
      ⟨fun z hz => bitlen_le_size (h1 z hz), fun l hl z hz => bitlen_le_size (h2 l hl z hz)⟩
    have := Frame.size_le_of_bits hb
    unfold Fb
    refine this.trans (Nat.mul_le_mul_right _ ?_)
    rcases h4 with h4 | h4 <;> rw [h4] <;> simp [encB_length] <;> nlinarith
  have hsc1 : fr1.sc = setPad [(n : ℤ), (m : ℤ)] 16 0 0 := rfl
  have hA2 : fr2.getAr 0 = encB n m c0 := by
    simp only [fr2, Frame.getAr_setAr, if_neg (by norm_num : (0 : ℕ) ≠ 1)]; rfl
  have hB2 : Base n m Z fr2 := by
    refine ⟨by simp [fr2, fr1, fr0, Frame.setAr, Frame.setSc, length_setPad],
      by simp [fr2, fr1, fr0, Frame.setAr, Frame.setSc, length_setPad],
      by simp only [fr2, fr1, Frame.getSc_setAr, Frame.getSc_setSc]; rfl,
      by simp only [fr2, fr1, Frame.getSc_setAr, Frame.getSc_setSc]; rfl, ?_,
      by rw [hA2, encB_length], by rw [hA2]; exact hentries, by simp [fr2], by simp [fr2]⟩
    intro x
    simp only [fr2, Frame.getSc_setAr, fr1, Frame.getSc_setSc]
    split_ifs
    · simp
    · simp only [fr0, Frame.getSc]
      rcases x with _ | _ | x <;> simp <;> first | exact_mod_cast hnZ | exact_mod_cast hmZ' | skip
  have hs0 : fr0.size ≤ Fb n m Z := hbits fr0 (by
    intro z hz; simp [fr0] at hz; rcases hz with rfl | rfl
    · rw [abs_of_nonneg (by positivity)]; exact hnZ
    · rw [abs_of_nonneg (by positivity)]; exact hmZ') (by
    intro l hl z hz; simp [fr0] at hl; subst hl; exact hentries z hz) (by simp [fr0])
    (Or.inl rfl)
  have hs1 : fr1.size ≤ Fb n m Z := hbits fr1 (by
    intro z hz
    rw [hsc1] at hz
    rcases mem_setPad hz with hz | rfl | rfl
    · simp at hz; rcases hz with rfl | rfl
      · rw [abs_of_nonneg (by positivity)]; exact hnZ
      · rw [abs_of_nonneg (by positivity)]; exact hmZ'
    · simp
    · simp) (by
    intro l hl z hz; simp [fr1, fr0] at hl; subst hl; exact hentries z hz)
    (by rw [hsc1, length_setPad]; simp) (Or.inl rfl)
  have hCs := Fb_le_Cs (n := n) (m := m) (Z := Z)
  apply specSeq (R := fun fr => fr = fr1)
  · apply spec_assign
    intro fr hfr; rw [hfr]
    have hc := costE_le_of_leafB fr0 hZ.one_le (.const 0) (by simp [Expr.LeafB])
        (by simp [Expr.nodes])
    refine ⟨rfl, ?_, hs0, hs1⟩
    have : costE fr0 (.const 0) ≤ 64 * ((wordW Z + 1) ^ 2 + Fb n m Z) := hc.trans (by gcongr)
    simp only [P.C] at *
    omega
  apply specSeq (R := fun fr => fr = fr2)
  · apply spec_clear
    intro fr hfr; rw [hfr]
    exact ⟨rfl, by omega, hs1⟩
  -- the main loop
  set K := Kit n B0
  let I : ℕ → Frame → Prop := fun k fr => Base n m Z fr ∧ ∃ c, fr.getAr 0 = encB n m c ∧
    Inv n B0 c ∧ latt n c = latt n c0 ∧
    ((fr.getSc 2 = 1 ∧ stepO n c = none) ∨ (fr.getSc 2 = 0 ∧ 1 ≤ k ∧ Stops n (k - 1) c))
  apply specSeq (R := I K)
  · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
      (by simp [Expr.nodes])
    intro fr hfr; rw [hfr]
    have hv : |evalE fr2 (P.C 0)| ≤ Z := by simp [evalE]
    refine ⟨hB2, hv, hB2.setSc (by norm_num) (by norm_num) (by norm_num) hv, c0, by simpa using hA2,
      hI0, rfl, Or.inr ⟨by simp [evalE], by simp [K, Kit], ?_⟩⟩
    have := lll_halts hI0.pos
    exact this.mono
        (by simp only [K, Kit, Nat.add_sub_cancel]; exact stepBound_mono n (pot_le hB hI0))
  have hw := spec_while (procs := procs) (c := .eq (P.V 2) (P.C 0)) (body := P.bodyS) I
    (fun fr => Base n m Z fr ∧ ∃ c, fr.getAr 0 = encB n m c ∧ Pos n c ∧ latt n c = latt n c0 ∧
        LLLReduced (fun i : Fin n => bR c i) ∧ ∀ j < n, ‖bR c j‖ ^ 2 ≤ Xb n B0)
    (Tb := Tbody n m Z) (Tc := Cs n m Z) (S := Fb n m Z)
    (by
      rintro fr ⟨-, c, -, -, -, h⟩
      rcases h with ⟨h2, -⟩ | ⟨-, h, -⟩
      · simp [evalE, h2]
      · omega)
    (by
      rintro k fr ⟨hBf, c, hA, hI, hL, h⟩ hc
      rcases h with ⟨-, hs⟩ | ⟨h2, -⟩
      · exact ⟨hBf, c, hA, hI.pos, hL, reduced_of_none hI.pos hs, fun j hj => hI.row_le hB hj⟩
      · simp [evalE, h2] at hc)
    (by
      intro k
      apply Spec.of_eq
      rintro fr0' ⟨⟨hB0', c, hA, hI, hL, h⟩, hc⟩
      have hstop : Stops n k c := by
        rcases h with ⟨h2, -⟩ | ⟨-, -, h⟩
        · simp [evalE, h2] at hc
        · simpa using h
      have h2 : fr0'.getSc 2 = 0 := by
        rcases h with ⟨h2, -⟩ | ⟨h2, -⟩
        · simp [evalE, h2] at hc
        · exact h2
      refine (bodyS_spec hZ hmZ hn c (hGSB c hI) (hRB c hI) fr0' hB0' hA).mono (fun _ h => h) ?_
        le_rfl le_rfl
      rintro fr ⟨hB', h⟩
      refine ⟨hB', ?_⟩
      rcases h with ⟨hs, hA', h2'⟩ | ⟨c', hs, hA', h2'⟩
      · exact ⟨c, hA', hI, hL, Or.inl ⟨h2', hs⟩⟩
      · obtain ⟨hk, hstop'⟩ := hstop.pred hs
        exact ⟨c', hA', Inv_step hB hI hs, by rw [latt_step hs, hL],
          Or.inr ⟨by rw [h2', h2], hk, hstop'⟩⟩)
    (by
      rintro k fr ⟨hB', -⟩
      have := hB'.cost hZ (.eq (P.V 2) (P.C 0)) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
      have := hB'.size_le
      exact ⟨by omega, this⟩)
  exact (hw K).mono (fun _ h => h) (fun _ h => h) le_rfl le_rfl

/-! ### Calling the procedure -/

theorem sum_map_set_listSize (L : List (List ℤ)) {a : ℕ} (h : a < L.length) (v : List ℤ) :
    ((L.set a v).map Frame.listSize).sum + Frame.listSize L[a] =
      (L.map Frame.listSize).sum + Frame.listSize v := by
  induction L generalizing a with
  | nil => simp at h
  | cons x L ih =>
    cases a with
    | zero => simp; omega
    | succ a =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih (a := a) (by simpa using h)
      omega

theorem Frame.size_setAr_le (fr : Frame) {a : ℕ} (ha : a < fr.ar.length) (l : List ℤ) :
    (fr.setAr a l).size ≤ fr.size + Frame.listSize l := by
  unfold Frame.size Frame.setAr
  simp only [setPad_of_lt ha]
  have := sum_map_set_listSize fr.ar ha l
  omega

theorem initFrame_size {n m B0 : ℕ} (hB : 1 ≤ B0) (c0 : ℕ → Fin m → ℤ) (hP : Pos n c0)
    (hrow : ∀ j < n, ‖bR c0 j‖ ^ 2 ≤ B0) :
    (⟨[(n : ℤ), (m : ℤ)], [encB n m c0]⟩ : Frame).size ≤ Fb n m (ZL n m B0) := by
  obtain ⟨hZ, hmZ⟩ := ZL_ok n m B0 hB
  have hZge := ZL_ge' (n := n) (m := m) hB
  have hI0 := Inv_init hB hP hrow
  have hentries : ∀ v ∈ encB n m c0, |v| ≤ ZL n m B0 := by
    intro v hv
    simp only [encB, List.mem_map, List.mem_range] at hv
    obtain ⟨p, hp, rfl⟩ := hv
    split_ifs with hpm
    · have := entry_le hB hI0 (j := p / m) (Nat.div_lt_iff_lt_mul (by omega) |>.2 hp) ⟨_, hpm⟩
      have : (XbN n B0 : ℤ) ≤ ZL n m B0 := by exact_mod_cast hZge.1
      omega
    · simp
  have hb : Frame.Bits (Nat.size (ZL n m B0)) (⟨[(n : ℤ), (m : ℤ)], [encB n m c0]⟩ : Frame) := by
    refine ⟨fun z hz => bitlen_le_size ?_, fun l hl z hz => bitlen_le_size ?_⟩
    · simp at hz
      rcases hz with rfl | rfl
      · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hZ.n_le
      · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hmZ
    · simp at hl; subst hl; exact hentries z hz
  have := Frame.size_le_of_bits hb
  refine this.trans (Nat.mul_le_mul_right _ ?_)
  simp [encB_length]; nlinarith

/-- **T0.4b, as a subroutine.** If procedure `p` is the LLL procedure, then
`call p [xn, xm] [xB] [] [xB]` replaces array `xB` (holding `n ≥ 1` independent rows of squared
length `≤ B0`) by an LLL-reduced basis of the same lattice, leaving everything else unchanged. -/
theorem lllCall_spec {procs : List Stmt} {p xn xm xB : ℕ} (hp : procs.getD p .skip = P.lllS)
    {n m B0 : ℕ} (hn : 1 ≤ n) (hB : 1 ≤ B0) (c0 : ℕ → Fin m → ℤ) (hP : Pos n c0)
    (hrow : ∀ j < n, ‖bR c0 j‖ ^ 2 ≤ B0) {Pre : Frame → Prop} {F : ℕ}
    (hpre : ∀ fr, Pre fr → fr.getSc xn = n ∧ fr.getSc xm = m ∧ fr.getAr xB = encB n m c0 ∧
      xB < fr.ar.length ∧ fr.size ≤ F) :
    Spec procs (.call p [xn, xm] [xB] [] [xB]) Pre
      (fun fr' => ∃ fr, Pre fr ∧ ∃ c, fr' = fr.setAr xB (encB n m c) ∧ Pos n c ∧
        latt n c = latt n c0 ∧ LLLReduced (fun i : Fin n => bR c i) ∧
        ∀ j < n, ‖bR c j‖ ^ 2 ≤ Xb n B0)
      (F + 1 + 2 * Fb n m (ZL n m B0) + Tlll n m B0) (F + Fb n m (ZL n m B0)) := by
  apply spec_call (Tc := Tlll n m B0) (Sc := Fb n m (ZL n m B0))
    (Qc := fun _ o => Base n m (ZL n m B0) o ∧ ∃ c, o.getAr 0 = encB n m c ∧ Pos n c ∧
        latt n c = latt n c0 ∧ LLLReduced (fun i : Fin n => bR c i) ∧
        ∀ j < n, ‖bR c j‖ ^ 2 ≤ Xb n B0)
  · intro fr hfr
    obtain ⟨h1, h2, h3, -, -⟩ := hpre fr hfr
    rw [hp]
    refine (lllS_spec hn hB c0 hP hrow).mono (fun c hc => ?_) (fun _ h => h) le_rfl le_rfl
    rw [hc]; simp [calleeFrame, h1, h2, h3]
  · intro fr o hfr ⟨hBo, c, hA, hPc, hL, hR, hX⟩
    obtain ⟨h1, h2, h3, hxB, hF⟩ := hpre fr hfr
    have hret : retFrame fr o [] [xB] = fr.setAr xB (encB n m c) := by
      simp [retFrame, hA]
    have hcal : calleeFrame fr [xn, xm] [xB] = ⟨[(n : ℤ), (m : ℤ)], [encB n m c0]⟩ := by
      simp [calleeFrame, h1, h2, h3]
    have hsz := hBo.size_le
    have hl : Frame.listSize (encB n m c) ≤ Fb n m (ZL n m B0) := by
      rw [← hA]; exact (Frame.listSize_getAr_le o 0).trans hsz
    have hcs : (calleeFrame fr [xn, xm] [xB]).size ≤ Fb n m (ZL n m B0) := by
      rw [hcal]; exact initFrame_size hB c0 hP hrow
    refine ⟨⟨fr, hfr, c, hret, hPc, hL, hR, hX⟩, by omega, by omega, ?_⟩
    rw [hret]
    exact (Frame.size_setAr_le fr hxB _).trans (by omega)

end IntegerFactorization.LLL
