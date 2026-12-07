module

public import IntegerFactorization.Sec3.Lemma364.Setup

@[expose] public section

/-!
# Lemma 3.6(4), part 2: slope-separation counting, numerical inputs, union bounds.
-/

namespace IntegerFactorization

open Real

/-! ### Slope-separation counting (first half of (3.2), strips and wedges) -/

/-- Separated reals in an interval: at most `1 + len/δ` of them. -/
theorem sep_card_le {α : Type*} (S : Finset α) (t : α → ℝ) (lo len δ : ℝ) (hlen : 0 ≤ len)
    (hδ : 0 < δ) (hmem : ∀ x ∈ S, lo ≤ t x ∧ t x ≤ lo + len)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |t x - t y|) :
    (S.card : ℝ) ≤ 1 + len / δ := by
  classical
  have hmaps : ∀ x ∈ S, ⌊(t x - lo) / δ⌋₊ ∈ Finset.range (⌊len / δ⌋₊ + 1) := by
    intro x hx
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    have := (hmem x hx).2
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  have hinj : Set.InjOn (fun x => ⌊(t x - lo) / δ⌋₊) (S : Set α) := by
    intro x hx y hy hxy
    by_contra hne
    have hxy' : ⌊(t x - lo) / δ⌋₊ = ⌊(t y - lo) / δ⌋₊ := hxy
    have hs := hsep x hx y hy hne
    have hx0 : 0 ≤ (t x - lo) / δ := div_nonneg (by linarith [(hmem x hx).1]) hδ.le
    have hy0 : 0 ≤ (t y - lo) / δ := div_nonneg (by linarith [(hmem y hy).1]) hδ.le
    have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((t x - lo) / δ)
    have h3 := Nat.floor_le hy0
    have h4 := Nat.lt_floor_add_one ((t y - lo) / δ)
    rw [hxy'] at h1 h2
    have h5 : |(t x - lo) / δ - (t y - lo) / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have h6 : (t x - lo) / δ - (t y - lo) / δ = (t x - t y) / δ := by ring
    rw [h6, abs_div, abs_of_pos hδ, div_lt_one hδ] at h5
    linarith
  have hc := Finset.card_le_card_of_injOn (fun x => ⌊(t x - lo) / δ⌋₊)
    (fun x hx => hmaps x hx) hinj
  rw [Finset.card_range] at hc
  have hfl : (⌊len / δ⌋₊ : ℝ) ≤ len / δ := Nat.floor_le (div_nonneg hlen hδ.le)
  have : (S.card : ℝ) ≤ ⌊len / δ⌋₊ + 1 := by exact_mod_cast hc
  linarith

namespace Params

variable {P : Params}

theorem Bq_bounds {q : ℕ} {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    3 * (P.Efun q : ℤ) ≤ 4 * w.1 ∧ w.1 ≤ (P.Efun q : ℤ) ∧ (P.Efun q : ℤ) ≤ 8 * w.2 ∧
      4 * w.2 ≤ (P.Efun q : ℤ) := by
  simp only [Bq, Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hw
  obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := hw
  have qa1 : 3 * (P.Efun q : ℚ) ≤ 4 * (w.1 : ℚ) := by linarith
  have qb1 : (P.Efun q : ℚ) ≤ 8 * (w.2 : ℚ) := by linarith
  have qb2 : 4 * (w.2 : ℚ) ≤ (P.Efun q : ℚ) := by linarith
  exact ⟨by exact_mod_cast qa1, ha2, by exact_mod_cast qb1, by exact_mod_cast qb2⟩

theorem Bq_bounds_real {q : ℕ} {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    3 * (P.Efun q : ℝ) ≤ 4 * (w.1 : ℝ) ∧ (w.1 : ℝ) ≤ (P.Efun q : ℝ) ∧
      (P.Efun q : ℝ) ≤ 8 * (w.2 : ℝ) ∧ 4 * (w.2 : ℝ) ≤ (P.Efun q : ℝ) := by
  obtain ⟨h1, h2, h3, h4⟩ := Bq_bounds hw
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3, by exact_mod_cast h4⟩

theorem mem_latBoxPrim {q rq : ℕ} {w : ℤ × ℤ} (h : w ∈ P.latBoxPrim q rq) :
    w ∈ P.Bq q ∧ InLam q rq w ∧ Int.gcd w.1 w.2 = 1 := by
  simp only [latBoxPrim, latBox, Finset.mem_filter] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem Efun_pos_of_mem {q rq : ℕ} {w : ℤ × ℤ} (hw : w ∈ P.latBoxPrim q rq) : 0 < P.Efun q := by
  obtain ⟨hB, -, hg⟩ := mem_latBoxPrim hw
  obtain ⟨h1, h2, h3, h4⟩ := Bq_bounds hB
  obtain ⟨n1, n2⟩ := Bq_nonneg hB
  by_contra h0
  have hE : P.Efun q = 0 := Nat.eq_zero_of_not_pos h0
  have e1 : w.1 = 0 := by omega
  have e2 : w.2 = 0 := by omega
  rw [e1, e2] at hg
  simp at hg

/-- `q ∣ b'a − ba'` for two points of `Λ_{q,r_q}`. -/
theorem q_dvd_cross {q rq : ℕ} {w w' : ℤ × ℤ} (hw : w ∈ P.latBoxPrim q rq)
    (hw' : w' ∈ P.latBoxPrim q rq) : (q : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1 := by
  obtain ⟨-, ⟨k, hk⟩, -⟩ := mem_latBoxPrim hw
  obtain ⟨-, ⟨k', hk'⟩, -⟩ := mem_latBoxPrim hw'
  exact ⟨w'.2 * k - w.2 * k', by linear_combination w'.2 * hk - w.2 * hk'⟩

/-- Distinct primitive points of the box are not proportional. -/
theorem cross_ne_zero {q rq : ℕ} {w w' : ℤ × ℤ} (hw : w ∈ P.latBoxPrim q rq)
    (hw' : w' ∈ P.latBoxPrim q rq) (hne : w ≠ w') : w'.2 * w.1 - w.2 * w'.1 ≠ 0 := by
  intro h
  obtain ⟨hB, -, hp⟩ := mem_latBoxPrim hw
  obtain ⟨hB', -, hp'⟩ := mem_latBoxPrim hw'
  exact hne (eq_of_cross_eq_zero (Bq_nonneg hB).1 (Bq_nonneg hB).2 (Bq_nonneg hB').1
    (Bq_nonneg hB').2 hp hp' h)

theorem cross_real_ge {q rq : ℕ} {w w' : ℤ × ℤ} (hw : w ∈ P.latBoxPrim q rq)
    (hw' : w' ∈ P.latBoxPrim q rq) (hne : w ≠ w') (D : ℕ)
    (hd : (D : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1) :
    (D : ℝ) ≤ |(w'.2 : ℝ) * w.1 - w.2 * w'.1| := by
  have hc := cross_ne_zero hw hw' hne
  have hle : (D : ℤ) ≤ |w'.2 * w.1 - w.2 * w'.1| :=
    Int.le_of_dvd (abs_pos.2 hc) ((dvd_abs _ _).2 hd)
  have : ((D : ℤ) : ℝ) ≤ ((|w'.2 * w.1 - w.2 * w'.1| : ℤ) : ℝ) := by exact_mod_cast hle
  simpa [Int.cast_abs] using this

/-- (3.2), first half, in the form used here: a set of primitive points of `Λ_{q,r_q} ∩ B_q`
whose pairwise determinants are divisible by `D` has at most `1 + 5E_q²/(24 D)` elements. -/
theorem box_count_dvd {q rq : ℕ} (S : Finset (ℤ × ℤ)) (hS : S ⊆ P.latBoxPrim q rq) (D : ℕ)
    (hD : 0 < D) (hdv : ∀ w ∈ S, ∀ w' ∈ S, (D : ℤ) ∣ w'.2 * w.1 - w.2 * w'.1) :
    (S.card : ℝ) ≤ 1 + 5 / 24 * (P.Efun q : ℝ) ^ 2 / D := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ 5 / 24 * (P.Efun q : ℝ) ^ 2 / D := by positivity
    linarith
  have hE : (0 : ℝ) < (P.Efun q : ℝ) := by exact_mod_cast Efun_pos_of_mem (hS hw0)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hbd : ∀ w ∈ S, 3 * (P.Efun q : ℝ) ≤ 4 * (w.1 : ℝ) ∧ (w.1 : ℝ) ≤ (P.Efun q : ℝ) ∧
      (P.Efun q : ℝ) ≤ 8 * (w.2 : ℝ) ∧ 4 * (w.2 : ℝ) ≤ (P.Efun q : ℝ) :=
    fun w hw => Bq_bounds_real (mem_latBoxPrim (hS hw)).1
  have hpos : ∀ w ∈ S, (0 : ℝ) < w.1 := fun w hw => by linarith [(hbd w hw).1]
  have hE2 : (0 : ℝ) < (P.Efun q : ℝ) ^ 2 := pow_pos hE 2
  refine le_trans (sep_card_le S (fun w => (w.2 : ℝ) / w.1) (1 / 8) (5 / 24)
    ((D : ℝ) / (P.Efun q : ℝ) ^ 2) (by norm_num) (div_pos hD' hE2) ?_ ?_)
    (le_of_eq (by rw [div_div_eq_mul_div]))
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hbd w hw
    have ha := hpos w hw
    constructor
    · show 1 / 8 ≤ (w.2 : ℝ) / w.1
      rw [le_div_iff₀ ha]; linarith
    · show (w.2 : ℝ) / w.1 ≤ 1 / 8 + 5 / 24
      rw [div_le_iff₀ ha]; linarith
  · intro w hw w' hw' hne
    show (D : ℝ) / (P.Efun q : ℝ) ^ 2 ≤ |(w.2 : ℝ) / w.1 - (w'.2 : ℝ) / w'.1|
    obtain ⟨h1, h2, h3, h4⟩ := hbd w hw
    obtain ⟨h1', h2', h3', h4'⟩ := hbd w' hw'
    have ha := hpos w hw
    have ha' := hpos w' hw'
    have hc := cross_real_ge (hS hw) (hS hw') hne D (hdv w hw w' hw')
    have e : (w.2 : ℝ) / w.1 - (w'.2 : ℝ) / w'.1 =
        -((w'.2 : ℝ) * w.1 - w.2 * w'.1) / (w.1 * w'.1) := by
      rw [div_sub_div _ _ ha.ne' ha'.ne']; ring
    rw [e, abs_div, abs_neg, abs_of_pos (mul_pos ha ha'), le_div_iff₀ (mul_pos ha ha')]
    have hmm : (w.1 : ℝ) * w'.1 ≤ (P.Efun q : ℝ) ^ 2 := by
      calc (w.1 : ℝ) * w'.1 ≤ (P.Efun q : ℝ) * (P.Efun q : ℝ) := mul_le_mul h2 h2' ha'.le hE.le
        _ = (P.Efun q : ℝ) ^ 2 := (sq _).symm
    calc (D : ℝ) / (P.Efun q : ℝ) ^ 2 * (w.1 * w'.1)
        ≤ (D : ℝ) / (P.Efun q : ℝ) ^ 2 * (P.Efun q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hmm (div_pos hD' hE2).le
      _ = D := div_mul_cancel₀ _ hE2.ne'
      _ ≤ _ := hc

/-- Points of `Λ_{q,r_q} ∩ B_q` in a strip `|a − c b| < δ₀`: at most `1 + δ₀E_q/q`. -/
theorem strip_count {q rq : ℕ} (hq : 0 < q) (S : Finset (ℤ × ℤ)) (hS : S ⊆ P.latBoxPrim q rq)
    (c δ0 : ℝ) (hδ0 : 0 ≤ δ0) (hstrip : ∀ w ∈ S, |(w.1 : ℝ) - c * w.2| < δ0) :
    (S.card : ℝ) ≤ 1 + δ0 * (P.Efun q : ℝ) / q := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ δ0 * (P.Efun q : ℝ) / q :=
      div_nonneg (mul_nonneg hδ0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    linarith
  have hE : (0 : ℝ) < (P.Efun q : ℝ) := by exact_mod_cast Efun_pos_of_mem (hS hw0)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hbd : ∀ w ∈ S, 3 * (P.Efun q : ℝ) ≤ 4 * (w.1 : ℝ) ∧ (w.1 : ℝ) ≤ (P.Efun q : ℝ) ∧
      (P.Efun q : ℝ) ≤ 8 * (w.2 : ℝ) ∧ 4 * (w.2 : ℝ) ≤ (P.Efun q : ℝ) :=
    fun w hw => Bq_bounds_real (mem_latBoxPrim (hS hw)).1
  have hpos : ∀ w ∈ S, (0 : ℝ) < w.2 := fun w hw => by linarith [(hbd w hw).2.2.1]
  have hE2 : (0 : ℝ) < (P.Efun q : ℝ) ^ 2 := pow_pos hE 2
  refine le_trans (sep_card_le S (fun w => (w.1 : ℝ) / w.2) (c - 8 * δ0 / (P.Efun q : ℝ))
    (16 * δ0 / (P.Efun q : ℝ)) (16 * q / (P.Efun q : ℝ) ^ 2)
    (div_nonneg (mul_nonneg (by norm_num) hδ0) hE.le) (div_pos (mul_pos (by norm_num) hq') hE2)
    ?_ ?_) (le_of_eq ?_)
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hbd w hw
    have hb := hpos w hw
    have hs := abs_lt.1 (hstrip w hw)
    have hk : δ0 ≤ 8 * δ0 * (w.2 : ℝ) / (P.Efun q : ℝ) := by
      rw [le_div_iff₀ hE]
      nlinarith [mul_nonneg hδ0 (sub_nonneg.2 h3)]
    have e1 : (c - 8 * δ0 / (P.Efun q : ℝ)) * (w.2 : ℝ) =
        c * w.2 - 8 * δ0 * (w.2 : ℝ) / (P.Efun q : ℝ) := by ring
    have e2 : (c - 8 * δ0 / (P.Efun q : ℝ) + 16 * δ0 / (P.Efun q : ℝ)) * (w.2 : ℝ) =
        c * w.2 + 8 * δ0 * (w.2 : ℝ) / (P.Efun q : ℝ) := by ring
    constructor
    · show c - 8 * δ0 / (P.Efun q : ℝ) ≤ (w.1 : ℝ) / w.2
      rw [le_div_iff₀ hb, e1]; linarith
    · show (w.1 : ℝ) / w.2 ≤ c - 8 * δ0 / (P.Efun q : ℝ) + 16 * δ0 / (P.Efun q : ℝ)
      rw [div_le_iff₀ hb, e2]; linarith
  · intro w hw w' hw' hne
    show 16 * (q : ℝ) / (P.Efun q : ℝ) ^ 2 ≤ |(w.1 : ℝ) / w.2 - (w'.1 : ℝ) / w'.2|
    obtain ⟨h1, h2, h3, h4⟩ := hbd w hw
    obtain ⟨h1', h2', h3', h4'⟩ := hbd w' hw'
    have hb := hpos w hw
    have hb' := hpos w' hw'
    have hc := cross_real_ge (hS hw) (hS hw') hne q (q_dvd_cross (hS hw) (hS hw'))
    have e : (w.1 : ℝ) / w.2 - (w'.1 : ℝ) / w'.2 =
        ((w'.2 : ℝ) * w.1 - w.2 * w'.1) / (w.2 * w'.2) := by
      rw [div_sub_div _ _ hb.ne' hb'.ne']; ring
    rw [e, abs_div, abs_of_pos (mul_pos hb hb'), le_div_iff₀ (mul_pos hb hb')]
    have hmm : 16 * ((w.2 : ℝ) * w'.2) ≤ (P.Efun q : ℝ) ^ 2 := by
      have := mul_le_mul h4 h4' (by linarith) hE.le
      nlinarith
    calc 16 * (q : ℝ) / (P.Efun q : ℝ) ^ 2 * (w.2 * w'.2)
        = (q : ℝ) / (P.Efun q : ℝ) ^ 2 * (16 * ((w.2 : ℝ) * w'.2)) := by ring
      _ ≤ (q : ℝ) / (P.Efun q : ℝ) ^ 2 * (P.Efun q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hmm (div_pos hq' hE2).le
      _ = q := div_mul_cancel₀ _ hE2.ne'
      _ ≤ _ := hc
  · have h1 : (P.Efun q : ℝ) ≠ 0 := hE.ne'
    have h2 : (q : ℝ) ≠ 0 := hq'.ne'
    first | (field_simp; done) | (field_simp; ring)

/-- Points `w₁` of the box with `|b₂a₁ − a₂b₁| < η` for a fixed `w₂`: at most `1 + 32η/(9q)`. -/
theorem wedge_count {q rq : ℕ} (hq : 0 < q) (S : Finset (ℤ × ℤ)) (hS : S ⊆ P.latBoxPrim q rq)
    {w2 : ℤ × ℤ} (hw2 : w2 ∈ P.latBoxPrim q rq) (η : ℝ) (hη : 0 ≤ η)
    (hsm : ∀ w ∈ S, |(w2.2 : ℝ) * w.1 - w.2 * w2.1| < η) :
    (S.card : ℝ) ≤ 1 + 32 * η / (9 * q) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨w0, hw0⟩
  · simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ 32 * η / (9 * (q : ℝ)) := by positivity
    linarith
  have hE : (0 : ℝ) < (P.Efun q : ℝ) := by exact_mod_cast Efun_pos_of_mem (hS hw0)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hbd : ∀ w ∈ insert w2 S, 3 * (P.Efun q : ℝ) ≤ 4 * (w.1 : ℝ) ∧
      (w.1 : ℝ) ≤ (P.Efun q : ℝ) ∧
      (P.Efun q : ℝ) ≤ 8 * (w.2 : ℝ) ∧ 4 * (w.2 : ℝ) ≤ (P.Efun q : ℝ) := by
    intro w hw
    rcases Finset.mem_insert.1 hw with h | hw
    · rw [h]; exact Bq_bounds_real (mem_latBoxPrim hw2).1
    · exact Bq_bounds_real (mem_latBoxPrim (hS hw)).1
  have hE2 : (0 : ℝ) < (P.Efun q : ℝ) ^ 2 := pow_pos hE 2
  have hpos : ∀ w ∈ insert w2 S, (0 : ℝ) < w.1 := fun w hw => by linarith [(hbd w hw).1]
  have hw2m : w2 ∈ insert w2 S := Finset.mem_insert_self _ _
  have ha2 := hpos w2 hw2m
  refine le_trans (sep_card_le S (fun w => (w.2 : ℝ) / w.1)
    ((w2.2 : ℝ) / w2.1 - 16 * η / (9 * (P.Efun q : ℝ) ^ 2))
    (32 * η / (9 * (P.Efun q : ℝ) ^ 2)) ((q : ℝ) / (P.Efun q : ℝ) ^ 2)
    (div_nonneg (mul_nonneg (by norm_num) hη) (by positivity)) (div_pos hq' hE2) ?_ ?_)
    (le_of_eq ?_)
  · intro w hw
    obtain ⟨h1, h2, h3, h4⟩ := hbd w (Finset.mem_insert_of_mem hw)
    obtain ⟨g1, g2, g3, g4⟩ := hbd w2 hw2m
    have ha := hpos w (Finset.mem_insert_of_mem hw)
    have hs := hsm w hw
    have e : (w.2 : ℝ) / w.1 - (w2.2 : ℝ) / w2.1 =
        -((w2.2 : ℝ) * w.1 - w.2 * w2.1) / (w.1 * w2.1) := by
      rw [div_sub_div _ _ ha.ne' ha2.ne']; ring
    have hprod : 9 * (P.Efun q : ℝ) ^ 2 ≤ 16 * ((w.1 : ℝ) * w2.1) := by
      have := mul_le_mul h1 g1 (by linarith) (by linarith)
      nlinarith
    have hη' : η ≤ 16 * η / (9 * (P.Efun q : ℝ) ^ 2) * ((w.1 : ℝ) * w2.1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hprod hη]
    have hbound : |(w.2 : ℝ) / w.1 - (w2.2 : ℝ) / w2.1| ≤ 16 * η / (9 * (P.Efun q : ℝ) ^ 2) := by
      rw [e, abs_div, abs_neg, abs_of_pos (mul_pos ha ha2), div_le_iff₀ (mul_pos ha ha2)]
      linarith
    have hb := abs_le.1 hbound
    constructor
    · show (w2.2 : ℝ) / w2.1 - 16 * η / (9 * (P.Efun q : ℝ) ^ 2) ≤ (w.2 : ℝ) / w.1
      linarith
    · show (w.2 : ℝ) / w.1 ≤ (w2.2 : ℝ) / w2.1 - 16 * η / (9 * (P.Efun q : ℝ) ^ 2) +
        32 * η / (9 * (P.Efun q : ℝ) ^ 2)
      have : (w2.2 : ℝ) / w2.1 - 16 * η / (9 * (P.Efun q : ℝ) ^ 2) +
          32 * η / (9 * (P.Efun q : ℝ) ^ 2) =
          (w2.2 : ℝ) / w2.1 + 16 * η / (9 * (P.Efun q : ℝ) ^ 2) := by ring
      rw [this]; linarith
  · intro w hw w' hw' hne
    show (q : ℝ) / (P.Efun q : ℝ) ^ 2 ≤ |(w.2 : ℝ) / w.1 - (w'.2 : ℝ) / w'.1|
    obtain ⟨h1, h2, h3, h4⟩ := hbd w (Finset.mem_insert_of_mem hw)
    obtain ⟨h1', h2', h3', h4'⟩ := hbd w' (Finset.mem_insert_of_mem hw')
    have ha := hpos w (Finset.mem_insert_of_mem hw)
    have ha' := hpos w' (Finset.mem_insert_of_mem hw')
    have hc := cross_real_ge (hS hw) (hS hw') hne q (q_dvd_cross (hS hw) (hS hw'))
    have e : (w.2 : ℝ) / w.1 - (w'.2 : ℝ) / w'.1 =
        -((w'.2 : ℝ) * w.1 - w.2 * w'.1) / (w.1 * w'.1) := by
      rw [div_sub_div _ _ ha.ne' ha'.ne']; ring
    rw [e, abs_div, abs_neg, abs_of_pos (mul_pos ha ha'), le_div_iff₀ (mul_pos ha ha')]
    have hmm : (w.1 : ℝ) * w'.1 ≤ (P.Efun q : ℝ) ^ 2 := by
      calc (w.1 : ℝ) * w'.1 ≤ (P.Efun q : ℝ) * (P.Efun q : ℝ) := mul_le_mul h2 h2' ha'.le hE.le
        _ = (P.Efun q : ℝ) ^ 2 := (sq _).symm
    calc (q : ℝ) / (P.Efun q : ℝ) ^ 2 * (w.1 * w'.1)
        ≤ (q : ℝ) / (P.Efun q : ℝ) ^ 2 * (P.Efun q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hmm (div_pos hq' hE2).le
      _ = q := div_mul_cancel₀ _ hE2.ne'
      _ ≤ _ := hc
  · have h1 : (P.Efun q : ℝ) ≠ 0 := hE.ne'
    have h2 : (q : ℝ) ≠ 0 := hq'.ne'
    first | (field_simp; done) | (field_simp; ring)

end Params
/-! ### Numerical inputs for the point-deletion steps -/

/-- `8000 x ≤ e^{x²/2}` for `x ≥ 105`. -/
theorem eight_thousand_le_exp {x : ℝ} (hx : 105 ≤ x) : 8000 * x ≤ exp ((1 / 2) * x ^ 2) := by
  have h := Real.pow_div_factorial_le_exp ((1 / 2) * x ^ 2) (by positivity) 2
  have h3 : (105 : ℝ) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by norm_num) hx 3
  have hx0 : 0 ≤ x := by linarith
  have e : ((1 / 2) * x ^ 2) ^ 2 / (Nat.factorial 2 : ℝ) = x * x ^ 3 / 8 := by
    rw [Nat.factorial_two]; push_cast; ring
  rw [e] at h
  have : 8000 * x ≤ x * x ^ 3 / 8 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [mul_le_mul_of_nonneg_left h3 hx0]
  linarith

/-- `M_wed ≥ e^{44.5 (ln ln N)²}/4`. -/
theorem Params.Mwed_ge {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2) / 4 ≤ P.Mwed := by
  have hw := (Params.expWin_bounds hP.Mwed_win).1
  have hx := hL.loglog
  have herr := abs_le.1 hP.L2h_err
  have hε : (2 : ℝ)⁻¹ ^ 25 ≤ 1 / 10 ^ 7 := by norm_num
  have hy1 : log (log (P.N : ℝ)) - 1 / 10 ^ 7 ≤ (P.L2h : ℝ) := by linarith [herr.1]
  have h0 : 0 ≤ log (log (P.N : ℝ)) - 1 / 10 ^ 7 := by linarith
  have hy2 : (log (log (P.N : ℝ)) - 1 / 10 ^ 7) ^ 2 ≤ (P.L2h : ℝ) ^ 2 :=
    pow_le_pow_left₀ h0 hy1 2
  have hy3 : (99 / 100) * log (log (P.N : ℝ)) ^ 2 ≤ (P.L2h : ℝ) ^ 2 := by nlinarith
  have h45 : (89 / 2) * log (log (P.N : ℝ)) ^ 2 ≤ 45 * (P.L2h : ℝ) ^ 2 := by nlinarith
  have he : exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2) ≤ exp (45 * (P.L2h : ℝ) ^ 2) :=
    exp_le_exp.2 h45
  have hx2 : (105 : ℝ) ^ 2 ≤ log (log (P.N : ℝ)) ^ 2 := pow_le_pow_left₀ (by norm_num) hx 2
  have h1 : (4 : ℝ) ≤ exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2) := by
    nlinarith [add_one_le_exp ((89 / 2) * log (log (P.N : ℝ)) ^ 2)]
  linarith

/-- `|Λ_{q,r_q} ∩ B_q|_{prim} ≥ E_q²/(110 q)` for non-skewed `(q, r_q)` (from L3.6(2)). -/
theorem Params.latBoxPrim_card_ge_E : EvParams fun P => ∀ q rq : ℕ, q.Prime → P.B < q →
    q ≤ P.Q0 → rq < q → P.NonSkewed q rq →
    (P.Efun q : ℝ) ^ 2 / (110 * q) ≤ (P.latBoxPrim q rq).card := by
  obtain ⟨C, N₁, h1⟩ := lemma_3_6_2.1
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => C * L13 P.N (-1 / 2) ≤ 1 / 2) (by
    filter_upwards [eventually_polylog_L13_le C 0 (ε := 1 / 2) (η := 1 / 2) (by norm_num)
      (by norm_num)] with N hC P hPN _
    subst hPN
    have e : (-1 / 2 : ℝ) = -(1 / 2) := by norm_num
    rw [e]; simpa using hC)
  refine ⟨max N₁ N₂, fun P hP hN q rq hqp hBq hqQ hrq hns => ?_⟩
  have hC := h2 P hP (le_trans (le_max_right _ _) hN)
  obtain ⟨-, -, h, -⟩ := h1 P hP (le_trans (le_max_left _ _) hN) q rq hqp hBq hqQ hrq hns
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqp.pos
  have hE0 : (0 : ℝ) ≤ (P.Efun q : ℝ) := Nat.cast_nonneg _
  have hpi : π ^ 2 < 10 := by nlinarith [pi_lt_d2, pi_pos]
  have hpi0 : π ≠ 0 := pi_ne_zero
  rcases hE0.eq_or_lt with hE | hE
  · rw [← hE]
    calc (0 : ℝ) ^ 2 / (110 * q) = 0 := by simp
      _ ≤ _ := Nat.cast_nonneg _
  · set Y := 6 / π ^ 2 * (P.Efun q : ℝ) ^ 2 / (32 * q) with hYdef
    have hY : 0 < Y := by positivity
    have h' := (abs_le.1 h).1
    have h'' : 1 / 2 ≤ ((P.latBoxPrim q rq).card : ℝ) / Y := by linarith
    rw [le_div_iff₀ hY] at h''
    have hu : 0 ≤ (P.Efun q : ℝ) ^ 2 / q := by positivity
    have hY2 : 3 / 160 * ((P.Efun q : ℝ) ^ 2 / q) ≤ Y := by
      have e : Y = 6 / π ^ 2 / 32 * ((P.Efun q : ℝ) ^ 2 / q) := by
        simp only [hYdef]; field_simp
      rw [e]
      have h6 : 6 / 10 ≤ 6 / π ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpi.le
      have : 3 / 160 ≤ 6 / π ^ 2 / 32 := by linarith
      exact mul_le_mul_of_nonneg_right this hu
    have e2 : (P.Efun q : ℝ) ^ 2 / (110 * q) = 1 / 110 * ((P.Efun q : ℝ) ^ 2 / q) := by
      field_simp
    rw [e2]
    linarith

/-- Pure real core of the `(i)` count. -/
theorem stepI_real {r E2 q M u A : ℝ} (hq : 0 < q) (hM : 0 < M) (hu : 0 < u) (hr : 0 ≤ r)
    (hE2 : E2 ≤ 110 * A * q) (hA : 2 * r * u ≤ A) (hMu : 2000 * r * u ≤ M) :
    r * (1 + 9 * E2 / (q * M)) ≤ u⁻¹ * A := by
  have hru : 0 ≤ r * u := mul_nonneg hr hu.le
  have hA0 : 0 ≤ A := by linarith
  rw [← div_eq_inv_mul, le_div_iff₀ hu]
  have hM0 : M ≠ 0 := hM.ne'
  have h1 : 9 * E2 / (q * M) ≤ 990 * A / M := by
    rw [div_le_iff₀ (mul_pos hq hM)]
    have : 990 * A / M * (q * M) = 990 * A * q := by field_simp
    rw [this]; nlinarith
  have h2 : r * u / M ≤ 1 / 2000 := by
    rw [div_le_iff₀ hM]; linarith
  have h3 : r * u * (990 * A / M) ≤ 1 / 2000 * (990 * A) := by
    calc r * u * (990 * A / M) = (r * u / M) * (990 * A) := by ring
      _ ≤ 1 / 2000 * (990 * A) := mul_le_mul_of_nonneg_right h2 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left h1 hru]

theorem Params.stepI_num : EvParams fun P => LargeN P.N ∧
    2 * log (log (P.N : ℝ)) * exp (44 * log (log (P.N : ℝ)) ^ 2) ≤ L13 P.N 3.99 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN, eventually_exp_loglog_sq_le_L13 45 (δ := 3.99)
    (by norm_num)] with N hL h P hPN hP
  subst hPN
  refine ⟨hL, ?_⟩
  have hx := hL.loglog
  have h1 : 2 * log (log (P.N : ℝ)) ≤ exp (log (log (P.N : ℝ)) ^ 2) := by
    nlinarith [add_one_le_exp (log (log (P.N : ℝ)) ^ 2), sq_nonneg (log (log (P.N : ℝ)) - 1)]
  calc 2 * log (log (P.N : ℝ)) * exp (44 * log (log (P.N : ℝ)) ^ 2)
      ≤ exp (log (log (P.N : ℝ)) ^ 2) * exp (44 * log (log (P.N : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (45 * log (log (P.N : ℝ)) ^ 2) := by rw [← exp_add]; congr 1; ring
    _ ≤ L13 P.N 3.99 := h

namespace Params

variable {P : Params}

open Classical in
/-- Condition (i) fails at `t` for at most `1 + 9E_q²/(q M_wed)` points of `A₀`. -/
theorem condI_fail_card {D : AncestorData} (t : Fin D.r) (hq : 0 < D.q) (hM : 72 ≤ P.Mwed)
    (_ha1 : 1 ≤ (D.astar t).1) (hb1 : 1 ≤ (D.astar t).2) :
    ((((P.latBoxPrim D.q D.rq).filter fun w => ¬ P.CondI D t w).card : ℕ) : ℝ) ≤
      1 + 9 * (P.Efun D.q : ℝ) ^ 2 / (D.q * P.Mwed) := by
  have hq' : (0 : ℝ) < D.q := by exact_mod_cast hq
  have h72 : (72 : ℝ) ≤ P.Mwed := by exact_mod_cast hM
  have hMp : (0 : ℝ) < P.Mwed := by linarith
  by_cases hcase : 9 * (D.astar t).2 ≤ (D.astar t).1
  · have hF : (P.latBoxPrim D.q D.rq).filter (fun w => ¬ P.CondI D t w) = ∅ := by
      apply Finset.filter_false_of_mem
      intro w hw hnot
      obtain ⟨hB, -, -⟩ := mem_latBoxPrim hw
      obtain ⟨h1, h2, h3, h4⟩ := Bq_bounds hB
      obtain ⟨n1, n2⟩ := Bq_nonneg hB
      apply hnot
      unfold Params.CondI AncestorData.Δ
      rw [Int.natCast_natAbs]
      have hy : (D.astar t).1 * w.2 - (D.astar t).2 * w.1 ≤
          |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| := by
        have := neg_le_abs ((D.astar t).2 * w.1 - (D.astar t).1 * w.2); linarith
      have hMw : (72 : ℤ) ≤ P.Mwed := by exact_mod_cast hM
      have ha0 : 0 ≤ (D.astar t).1 := by linarith
      have P1 := mul_nonneg ha0 (sub_nonneg.2 h3)
      have P2 := mul_nonneg n1 (sub_nonneg.2 hcase)
      have P3 := mul_nonneg ha0 (sub_nonneg.2 h2)
      have hkey : (D.astar t).1 * (P.Efun D.q : ℤ) ≤
          72 * ((D.astar t).1 * w.2 - (D.astar t).2 * w.1) := by nlinarith
      calc (D.astar t).1 * (P.Efun D.q : ℤ)
          ≤ 72 * |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| := by linarith
        _ ≤ (P.Mwed : ℤ) * |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| :=
          mul_le_mul_of_nonneg_right hMw (abs_nonneg _)
    rw [hF, Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ 9 * (P.Efun D.q : ℝ) ^ 2 / (D.q * P.Mwed) := by positivity
    linarith
  · have hlt : (D.astar t).1 < 9 * (D.astar t).2 := not_le.1 hcase
    have hb' : (0 : ℝ) < ((D.astar t).2 : ℝ) := by
      have : (0 : ℤ) < (D.astar t).2 := by omega
      exact_mod_cast this
    have hb0 : ((D.astar t).2 : ℝ) ≠ 0 := hb'.ne'
    refine le_trans (strip_count hq _ (Finset.filter_subset _ _)
      (((D.astar t).1 : ℝ) / (D.astar t).2) (9 * (P.Efun D.q : ℝ) / P.Mwed) (by positivity)
      ?_) (le_of_eq (by ring))
    intro w hw
    obtain ⟨hwA, hnot⟩ := Finset.mem_filter.1 hw
    have hnot' : (P.Mwed : ℤ) * |(D.astar t).2 * w.1 - (D.astar t).1 * w.2| <
        (D.astar t).1 * (P.Efun D.q : ℤ) := by
      unfold Params.CondI AncestorData.Δ at hnot
      rw [Int.natCast_natAbs] at hnot
      exact not_le.1 hnot
    have hr : (P.Mwed : ℝ) * |((D.astar t).2 : ℝ) * w.1 - ((D.astar t).1 : ℝ) * w.2| <
        ((D.astar t).1 : ℝ) * (P.Efun D.q : ℝ) := by
      exact_mod_cast hnot'
    have e : (w.1 : ℝ) - ((D.astar t).1 : ℝ) / (D.astar t).2 * w.2 =
        (((D.astar t).2 : ℝ) * w.1 - ((D.astar t).1 : ℝ) * w.2) / (D.astar t).2 := by
      field_simp
    rw [e, abs_div, abs_of_pos hb', div_lt_iff₀ hb', div_mul_eq_mul_div, lt_div_iff₀ hMp]
    have hlt' : ((D.astar t).1 : ℝ) < 9 * ((D.astar t).2 : ℝ) := by exact_mod_cast hlt
    have hE0 : (0 : ℝ) ≤ P.Efun D.q := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_right hlt'.le hE0]

end Params

/-! ### Union bounds over `t < r` -/

/-- Core union bound: if `{w ∈ A | q w}` is covered by the `p f`-fibres over `I`, each of size
`≤ c`, then it has at most `|I| · c` elements. -/
theorem card_filter_le_of_cover {α β : Type*} [DecidableEq α] (A : Finset α) (I : Finset β)
    (q : α → Prop) (p : β → α → Prop) [DecidablePred q] [∀ f, DecidablePred (p f)] (c : ℝ)
    (hcov : ∀ w ∈ A, q w → ∃ f ∈ I, p f w)
    (h : ∀ f ∈ I, (((A.filter (p f)).card : ℕ) : ℝ) ≤ c) :
    (((A.filter q).card : ℕ) : ℝ) ≤ I.card * c := by
  have hsub : A.filter q ⊆ I.biUnion (fun f => A.filter (p f)) := by
    intro w hw
    obtain ⟨hwA, hq⟩ := Finset.mem_filter.1 hw
    obtain ⟨f, hf, hp⟩ := hcov w hwA hq
    exact Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_filter.2 ⟨hwA, hp⟩⟩
  have h1 := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h1' : (((A.filter q).card : ℕ) : ℝ) ≤ ∑ f ∈ I, (((A.filter (p f)).card : ℕ) : ℝ) := by
    exact_mod_cast h1
  calc _ ≤ _ := h1'
    _ ≤ ∑ f ∈ I, c := Finset.sum_le_sum h
    _ = I.card * c := by simp

/-- Union bound: `#{w ∈ A : ∃ t, p t w} ≤ r · c` if each `t` deletes at most `c`. -/
theorem card_filter_exists_le {α : Type*} [DecidableEq α] (A : Finset α) (r : ℕ)
    (p : Fin r → α → Prop) [∀ t, DecidablePred (p t)] [DecidablePred fun w => ∃ t, p t w]
    (c : ℝ) (h : ∀ t, (((A.filter (p t)).card : ℕ) : ℝ) ≤ c) :
    (((A.filter fun w => ∃ t, p t w).card : ℕ) : ℝ) ≤ r * c := by
  simpa using card_filter_le_of_cover A Finset.univ _ p c
    (fun w _ hw => by obtain ⟨t, ht⟩ := hw; exact ⟨t, Finset.mem_univ _, ht⟩) fun t _ => h t

/-- Guarded union bound: `#{w ∈ A : g w ∧ ∃ t, p t w} ≤ r · c`. -/
theorem card_filter_guard_exists_le {α : Type*} [DecidableEq α] (A : Finset α) (r : ℕ)
    (g : α → Prop) (p : Fin r → α → Prop) [DecidablePred g] [∀ t, DecidablePred (p t)]
    [DecidablePred fun w => g w ∧ ∃ t, p t w] [∀ t, DecidablePred fun w => g w ∧ p t w]
    (c : ℝ) (h : ∀ t, (((A.filter fun w => g w ∧ p t w).card : ℕ) : ℝ) ≤ c) :
    (((A.filter fun w => g w ∧ ∃ t, p t w).card : ℕ) : ℝ) ≤ r * c := by
  simpa using card_filter_le_of_cover A Finset.univ _ (fun t w => g w ∧ p t w) c
    (fun w _ hw => by obtain ⟨hg, t, ht⟩ := hw; exact ⟨t, Finset.mem_univ _, hg, ht⟩)
    fun t _ => h t


end IntegerFactorization
