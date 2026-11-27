import IntegerFactorization.Sec6.Lemma46Tree

/-!
# Lemma 4.6(2), one telescoping level at a node (PDF p. 40) — `tree_node_cancel`

`lemma_4_6_2_tree_node_cancel` is proved from Lemma 4.4(1) (first moments, `μ_node > 0`) and four
steps:
* `cancel_acc`: on a locally good node, `Pr[accept a] ≤ X_a / Z̃_clean ≤ 2X_a/μ_node`;
* `cancel_count`: at most `log₂ N` candidate children;
* `cancel_kid`: child slices are the parent's slices cut by `f(a) = y`, and if `X_a > 0`, a child
  whose slices meet `B̃_core` satisfies the hypotheses of Lemma 4.4(1);
* `cancel_clean`: `A_clean` is a clean set (Lemma 3.6(4));
plus `cancel_numeric` (`2(1 + e^{−26(ln ln N)²}) ≤ 3`).

Proved here: the tower property for `E2` (`PolyCtx.E2_tower`, conditioning on the values
`(f_{c̃}(a), f_{c̃'}(a))`), invariance of the children and of niceness under equal values, the
identification of the history slices with the slices of Lemma 4.4(1), and the assembly.
-/

namespace IntegerFactorization

open Real

/-! ### Tower property -/

theorem sum_eq_sum_fiber_avg {α β : Type*} [DecidableEq β] (S : Finset α) (W h : α → ℝ)
    (hW : ∀ x ∈ S, 0 ≤ W x) (κ : α → β) :
    ∑ x ∈ S, W x * h x = ∑ x ∈ S, W x *
      ((∑ y ∈ S.filter (fun y => κ y = κ x), W y * h y) /
        ∑ y ∈ S.filter (fun y => κ y = κ x), W y) := by
  have hmaps : ∀ x ∈ S, κ x ∈ S.image κ := fun x hx => Finset.mem_image_of_mem κ hx
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun x => W x * h x),
    ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∑ x ∈ S.filter (fun x => κ x = b), W x *
      ((∑ y ∈ S.filter (fun y => κ y = κ x), W y * h y) /
        ∑ y ∈ S.filter (fun y => κ y = κ x), W y) =
      (∑ y ∈ S.filter (fun y => κ y = b), W y) *
      ((∑ y ∈ S.filter (fun y => κ y = b), W y * h y) /
        ∑ y ∈ S.filter (fun y => κ y = b), W y) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2]
  rw [e]
  by_cases h0 : ∑ y ∈ S.filter (fun y => κ y = b), W y = 0
  · have hz : ∀ y ∈ S.filter (fun y => κ y = b), W y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y hy => hW y (Finset.mem_filter.1 hy).1).1 h0
    rw [h0, zero_mul]
    exact Finset.sum_eq_zero fun y hy => by rw [hz y hy, zero_mul]
  · field_simp

theorem sum_tower_le {α β : Type*} [DecidableEq β] (S : Finset α) (W a Ψ : α → ℝ) (κ : α → β)
    (M : ℝ) (hW : ∀ x ∈ S, 0 ≤ W x) (ha : ∀ x ∈ S, 0 ≤ a x)
    (hconst : ∀ x ∈ S, ∀ y ∈ S, κ y = κ x → a y = a x)
    (hM : ∀ x ∈ S, ∑ y ∈ S.filter (fun y => κ y = κ x), W y * Ψ y ≤
      M * ∑ y ∈ S.filter (fun y => κ y = κ x), W y) :
    ∑ x ∈ S, W x * (a x * Ψ x) ≤ M * ∑ x ∈ S, W x * a x := by
  rw [sum_eq_sum_fiber_avg S W (fun x => a x * Ψ x) hW κ, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  have hin : ∑ y ∈ S.filter (fun y => κ y = κ x), W y * (a y * Ψ y) =
      a x * ∑ y ∈ S.filter (fun y => κ y = κ x), W y * Ψ y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    obtain ⟨hyS, hyk⟩ := Finset.mem_filter.1 hy
    rw [hconst x hx y hyS hyk]; ring
  rw [hin]
  set Z := ∑ y ∈ S.filter (fun y => κ y = κ x), W y with hZ
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun y hy => hW y (Finset.mem_filter.1 hy).1
  rcases hZ0.lt_or_eq with hpos | h0
  · have := hM x hx
    rw [← hZ] at this
    have h1 : (∑ y ∈ S.filter (fun y => κ y = κ x), W y * Ψ y) / Z ≤ M := by
      rw [div_le_iff₀ hpos]; linarith
    have h2 : 0 ≤ W x * a x := mul_nonneg (hW x hx) (ha x hx)
    calc W x * (a x * (∑ y ∈ S.filter (fun y => κ y = κ x), W y * Ψ y) / Z)
        = (W x * a x) * ((∑ y ∈ S.filter (fun y => κ y = κ x), W y * Ψ y) / Z) := by ring
      _ ≤ (W x * a x) * M := mul_le_mul_of_nonneg_left h1 h2
      _ = M * (W x * a x) := by ring
  · have hWx : W x = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => hW y (Finset.mem_filter.1 hy).1).1
        h0.symm
      exact this x (Finset.mem_filter.2 ⟨hx, rfl⟩)
    rw [hWx]; simp

namespace PolyCtx

variable (C : PolyCtx)

theorem E2_swap (U U' : Finset C.Vec) (Φ : C.Vec → C.Vec → ℝ) :
    C.E2 U U' (fun c c' => Φ c' c) = C.E2 U' U Φ := by
  unfold E2
  have h1 : ∑ c ∈ U, ∑ c' ∈ U', C.GLap c * C.GLap c' * Φ c' c =
      ∑ c ∈ U', ∑ c' ∈ U, C.GLap c * C.GLap c' * Φ c c' := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by ring
  rw [h1, mul_comm (C.Z0 U) (C.Z0 U')]

theorem E2_list_sum {γ : Type} (l : List γ) (U U' : Finset C.Vec)
    (F : γ → C.Vec → C.Vec → ℝ) :
    C.E2 U U' (fun c c' => (l.map fun k => F k c c').sum) =
        (l.map fun k => C.E2 U U' (F k)).sum := by
  induction l with
  | nil => simpa using C.E2_zero_fun U U'
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [C.E2_add, ih]

/-- The tower property of `E2`: if `a` depends only on `(g c, g c')` and `Ψ` has conditional
mean `≤ M` on every fiber, then `E[aΨ] ≤ M E[a]`. -/
theorem E2_tower {β : Type} [DecidableEq β] (U U' : Finset C.Vec) (g : C.Vec → β)
    (a Ψ : C.Vec → C.Vec → ℝ) (M : ℝ) (ha : ∀ c ∈ U, ∀ c' ∈ U', 0 ≤ a c c')
    (hconst : ∀ c ∈ U, ∀ c' ∈ U', ∀ d ∈ U, ∀ d' ∈ U', g d = g c → g d' = g c' →
      a d d' = a c c')
    (hM : ∀ c ∈ U, ∀ c' ∈ U',
      C.E2 (U.filter fun d => g d = g c) (U'.filter fun d => g d = g c') Ψ ≤ M) :
    C.E2 U U' (fun c c' => a c c' * Ψ c c') ≤ M * C.E2 U U' a := by
  classical
  unfold E2
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (mul_nonneg (C.Z0_nonneg U) (C.Z0_nonneg U'))
  have hW : ∀ p ∈ U ×ˢ U', 0 ≤ C.GLap p.1 * C.GLap p.2 :=
    fun p _ => mul_nonneg (C.GLap_nonneg _) (C.GLap_nonneg _)
  have key := sum_tower_le (U ×ˢ U') (fun p => C.GLap p.1 * C.GLap p.2) (fun p => a p.1 p.2)
    (fun p => Ψ p.1 p.2) (fun p => (g p.1, g p.2)) M hW
    (fun p hp => ha p.1 (Finset.mem_product.1 hp).1 p.2 (Finset.mem_product.1 hp).2)
    (fun p hp q hq hk => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hk
      exact hconst p.1 (Finset.mem_product.1 hp).1 p.2 (Finset.mem_product.1 hp).2
        q.1 (Finset.mem_product.1 hq).1 q.2 (Finset.mem_product.1 hq).2 h1 h2)
    (fun p hp => by
      have hfib : (U ×ˢ U').filter (fun q => (g q.1, g q.2) = (g p.1, g p.2)) =
          (U.filter fun d => g d = g p.1) ×ˢ (U'.filter fun d => g d = g p.2) := by
        rw [← Finset.filter_product]
        congr 1; funext q; simp only [Prod.mk.injEq, eq_iff_iff]
      rw [hfib, Finset.sum_product, Finset.sum_product]
      have hE := hM p.1 (Finset.mem_product.1 hp).1 p.2 (Finset.mem_product.1 hp).2
      unfold E2 at hE
      set F := U.filter fun d => g d = g p.1
      set F' := U'.filter fun d => g d = g p.2
      have hZZ : ∑ x ∈ F, ∑ y ∈ F', C.GLap x * C.GLap y = C.Z0 F * C.Z0 F' := by
        unfold Z0; rw [Finset.sum_mul_sum]
      rw [hZZ]
      rcases (mul_nonneg (C.Z0_nonneg F) (C.Z0_nonneg F')).lt_or_eq with hpos | h0
      · rw [div_le_iff₀ hpos] at hE; exact hE
      · rw [← h0, mul_zero]
        rcases mul_eq_zero.1 h0.symm with hz | hz
        · have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => C.GLap_nonneg c).1 hz
          exact le_of_eq (Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y _ => by
            rw [hz' x hx]; ring)
        · have hz' := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => C.GLap_nonneg c).1 hz
          exact le_of_eq (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y hy => by
            rw [hz' y hy]; ring))
  simp only [Finset.sum_product] at key
  calc _ = ∑ x ∈ U, ∑ y ∈ U', C.GLap x * C.GLap y * (a x y * Ψ x y) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := key

end PolyCtx

/-! ### Invariance under equal values at `a` -/

namespace DescCtx

theorem fs_mk (C : PolyCtx) (c c' : C.Vec) (w : ℤ × ℤ) :
    (DescCtx.mk C c c').fs .one w = C.f c w.1 w.2 ∧ (DescCtx.mk C c c').fs .two w =
        C.f c' w.1 w.2 :=
  ⟨rfl, rfl⟩

theorem kids_congr {X X' : DescCtx} (hC : X.C = X'.C) (v : TNode) (w : ℤ × ℤ)
    (h : ∀ s, X.fs s w = X'.fs s w) : X.kids v w = X'.kids v w := by
  obtain ⟨C, c₁, c₂⟩ := X
  obtain ⟨C', d₁, d₂⟩ := X'
  cases hC
  unfold kids Cside
  simp only [h]

theorem nice_congr {X X' : DescCtx} (hC : X.C = X'.C) (v : TNode) (w : ℤ × ℤ)
    (h : ∀ s, X.fs s w = X'.fs s w) : X.Nice v w ↔ X'.Nice v w := by
  obtain ⟨C, c₁, c₂⟩ := X
  obtain ⟨C', d₁, d₂⟩ := X'
  cases hC
  have h1 : C.f ((DescCtx.mk C c₁ c₂).vec v.ι) w.1 w.2 =
      C.f ((DescCtx.mk C d₁ d₂).vec v.ι) w.1 w.2 := h v.ι
  have h2 : C.f ((DescCtx.mk C c₁ c₂).vec v.ι.other) w.1 w.2 =
      C.f ((DescCtx.mk C d₁ d₂).vec v.ι.other) w.1 w.2 := h v.ι.other
  unfold Nice PolyCtx.Esk
  rw [h1, h2]
  rfl

end DescCtx

namespace PolyCtx

variable (C : PolyCtx)

theorem Xa_congr (D : NodeData) (w : ℤ × ℤ) {cS cO dS dO : C.Vec}
    (h1 : C.f dS w.1 w.2 = C.f cS w.1 w.2) (h2 : C.f dO w.1 w.2 = C.f cO w.1 w.2) :
    C.Xa D w dS dO = C.Xa D w cS cO := by
  unfold Xa; rw [h1, h2]

theorem Side.other_ne (ι : Side) : ι.other ≠ ι := by cases ι <;> decide

/-- The history slices are the slices of Lemma 4.4(1). -/
theorem slice_eq (v : TNode) (p jj : Fin v.H.length → ℕ) (hD : C.NodeHyp (v.toND C.P p jj)) :
    C.slice v v.ι = C.sliceS (v.toND C.P p jj) ∩ C.LNBt ∧
      C.slice v v.ι.other = C.sliceO (v.toND C.P p jj) ∩ C.LNBt := by
  classical
  have hpos : ∀ t : Fin v.H.length, 1 ≤ (DescCtx.hy v.ι v.H[t]).toNat ∧
      1 ≤ (DescCtx.hy v.ι.other v.H[t]).toNat := fun t => by
    obtain ⟨-, -, -, -, -, -, -, ht, -⟩ := hD
    obtain ⟨-, -, -, -, -, h1, -, h3, -⟩ := ht t
    exact ⟨h1, h3⟩
  have hall : ∀ (s : Side), (∀ t : Fin v.H.length, 1 ≤ (DescCtx.hy s v.H[t]).toNat) →
      ∀ c : C.Vec, (∀ e ∈ v.H, C.f c e.1.1 e.1.2 = DescCtx.hy s e) ↔
        ∀ t : Fin v.H.length, C.f c (v.H[t]).1.1 (v.H[t]).1.2 =
            ((DescCtx.hy s v.H[t]).toNat : ℤ) := by
    intro s hs c
    constructor
    · intro h t
      rw [Int.toNat_of_nonneg (by have := hs t; omega)]
      exact h _ (List.getElem_mem _)
    · intro h e he
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      have := h ⟨i, hi⟩
      have hs' := hs ⟨i, hi⟩
      simp only [Fin.getElem_fin] at this hs'
      rw [this, Int.toNat_of_nonneg (by omega)]
  constructor
  · ext c
    rw [Finset.mem_inter]
    constructor
    · intro h
      obtain ⟨hc, h1, h2⟩ := Finset.mem_filter.1 h
      exact ⟨Finset.mem_filter.2 ⟨C.LNBt_subset hc,
        (hall v.ι (fun t => (hpos t).1) c).1 h1, h2 rfl⟩, hc⟩
    · rintro ⟨h, hc⟩
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 h
      exact Finset.mem_filter.2 ⟨hc, (hall v.ι (fun t => (hpos t).1) c).2 h1, fun _ => h2⟩
  · ext c
    rw [Finset.mem_inter]
    constructor
    · intro h
      obtain ⟨hc, h1, -⟩ := Finset.mem_filter.1 h
      exact ⟨Finset.mem_filter.2 ⟨C.LNBt_subset hc,
        (hall v.ι.other (fun t => (hpos t).2) c).1 h1⟩, hc⟩
    · rintro ⟨h, hc⟩
      have h1 := (Finset.mem_filter.1 h).2
      exact Finset.mem_filter.2 ⟨hc, (hall v.ι.other (fun t => (hpos t).2) c).2 h1,
        fun h => absurd h (Side.other_ne v.ι)⟩

end PolyCtx

/-! ### Size of the candidate children (used by `cancel_count`) -/

namespace DescCtx

/-- `|childPrimes(n, lo, hi, c)| · ln lo ≤ ln |n|`. -/
theorem childPrimes_length_mul_log_le (n : ℤ) (lo hi : ℕ) (c : ℤ) (hlo : 1 ≤ lo) :
    ((childPrimes n lo hi c).length : ℝ) * log lo ≤ log |(n : ℝ)| := by
  classical
  unfold childPrimes
  rw [Finset.length_sort]
  set S := (Finset.Ioc lo hi).filter fun p : ℕ =>
    p.Prime ∧ (p : ℤ) ∣ n ∧ ¬ (p : ℤ) ∣ c ∧ Odd (n.natAbs.factorization p)
  rcases eq_or_ne n 0 with rfl | hn
  · have : S = ∅ := by
      ext p; simp [S]
    simp [this]
  have hdvd : ∏ p ∈ S, p ∣ n.natAbs := by
    refine Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.1 hp).2.1.prime) ?_
    intro p hp
    exact Int.natCast_dvd.1 (Finset.mem_filter.1 hp).2.2.1
  have hle : lo ^ S.card ≤ ∏ p ∈ S, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' fun p hp =>
      (Finset.mem_Ioc.1 (Finset.mem_filter.1 hp).1).1.le
  have h2 : lo ^ S.card ≤ n.natAbs := hle.trans (Nat.le_of_dvd (Int.natAbs_pos.2 hn) hdvd)
  have h3 : ((lo : ℝ)) ^ S.card ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast h2
  have hlo' : (0 : ℝ) < lo := by exact_mod_cast hlo
  have := log_le_log (by positivity) h3
  rwa [log_pow] at this

end DescCtx

namespace PolyCtx
variable (C : PolyCtx)

theorem f_abs_le (c : C.Vec) (a b : ℤ) (K E : ℝ) (hK : ∀ i, |(C.coeff c i : ℝ)| ≤ K)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (haE : (a : ℝ) ≤ E) (hbE : (b : ℝ) ≤ E) :
    |(C.f c a b : ℝ)| ≤ (C.d + 1) * K * E ^ C.d := by
  unfold f
  push_cast
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK 0)
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  calc |∑ i : Fin (C.d + 1), (C.coeff c i : ℝ) * (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - i)|
      ≤ ∑ i : Fin (C.d + 1), |(C.coeff c i : ℝ) * (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (C.d + 1), K * E ^ C.d := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg ha', abs_of_nonneg hb']
        have hi : (i : ℕ) + (C.d - i) = C.d := by have := i.2; omega
        have : (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - i) ≤ E ^ C.d := by
          calc (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - i) ≤ E ^ (i : ℕ) * E ^ (C.d - i) := ?_
            _ = E ^ C.d := by rw [← pow_add, hi]
          exact mul_le_mul (pow_le_pow_left₀ ha' haE _) (pow_le_pow_left₀ hb' hbE _)
            (by positivity) (pow_nonneg (ha'.trans haE) _)
        calc |(C.coeff c i : ℝ)| * (a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - i)
            = |(C.coeff c i : ℝ)| * ((a : ℝ) ^ (i : ℕ) * (b : ℝ) ^ (C.d - i)) := by ring
          _ ≤ K * E ^ C.d := mul_le_mul (hK i) this (by positivity) hK0
    _ = (C.d + 1) * K * E ^ C.d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end PolyCtx
theorem Params.M_add_le_N {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    (P.M : ℝ) + 6 * P.W + 3 ≤ P.N := by
  have hW : P.W ≤ P.M := Nat.div_le_self _ _
  have hW' : (P.W : ℝ) ≤ P.M := by exact_mod_cast hW
  have hMp := (Params.expWin_bounds hP.Mpre_win).2
  have hM : (P.M : ℝ) = 3 * P.Mpre := by unfold Params.M; push_cast; ring
  have hΛ := abs_le.1 hP.Λ23h_near
  have h1 := hL.one_lt_log
  have hU := hL.U
  have hlog := hL.logN
  have h23 : Lambda23 (P.N : ℝ) ≤ log P.N / 10 ^ 6 := by
    rw [Lambda23_eq_div h1]
    exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hU
  set x := 8 * (P.Λ23h : ℝ)
  have hx : x + 13 ≤ log (P.N : ℝ) := by
    have : x ≤ 8 * (log P.N / 10 ^ 6) + 8 := by simp only [x]; linarith
    linarith
  have hUl := Ups_le_log (le_trans (by linarith [Real.exp_one_lt_d9]) hlog)
  have h23' : 1 ≤ Lambda23 (P.N : ℝ) := by
    rw [Lambda23_eq_div h1, le_div_iff₀ (by linarith)]; linarith
  have hex : 1 ≤ exp x := one_le_exp (by simp only [x]; linarith)
  have he13 : (66 : ℝ) ≤ exp 13 := by
    have := add_one_le_exp (13 : ℝ)
    have h2 : exp 13 = exp 6.5 * exp 6.5 := by rw [← exp_add]; norm_num
    have h4 : exp 6.5 = exp 3.25 * exp 3.25 := by rw [← exp_add]; norm_num
    have h5 : (4.25 : ℝ) ≤ exp 3.25 := by linarith [add_one_le_exp (3.25 : ℝ)]
    have h3 : (18 : ℝ) ≤ exp 6.5 := by rw [h4]; nlinarith
    nlinarith
  have hN : exp (x + 13) ≤ P.N := by
    calc exp (x + 13) ≤ exp (log P.N) := exp_le_exp.2 hx
      _ = P.N := exp_log (by linarith [hL.N_pos])
  rw [exp_add] at hN
  nlinarith

/-! ### From `NodeHyp` to the hypotheses of Lemma 3.6(4) -/

namespace PolyCtx
variable (C : PolyCtx)

/-- Buckets along a node's history increase by `≥ 2` per step. -/
theorem NodeHyp.jj_chain {D : NodeData} (hD : C.NodeHyp D) :
    ∀ t₁ t₂ : Fin D.r, t₁ < t₂ → D.jj t₁ + 2 ≤ D.jj t₂ := by
  have hstep := hD.2.2.2.2.2.2.2.2.1
  have key : ∀ k : ℕ, ∀ t₁ t₂ : Fin D.r, (t₂ : ℕ) = t₁ + k + 1 → D.jj t₁ + 2 ≤ D.jj t₂ := by
    intro k
    induction k with
    | zero => intro t₁ t₂ h; exact hstep t₁ t₂ (by omega)
    | succ k ih =>
      intro t₁ t₂ h
      have hlt : (t₁ : ℕ) + k + 1 < D.r := by have := t₂.2; omega
      have h1 := ih t₁ ⟨t₁ + k + 1, hlt⟩ rfl
      have h2 := hstep ⟨t₁ + k + 1, hlt⟩ t₂ (by simp; omega)
      omega
  intro t₁ t₂ h
  exact key (t₂ - t₁ - 1) t₁ t₂ (by have : (t₁ : ℕ) < t₂ := h; omega)

theorem NodeHyp.jj_lt_j {D : NodeData} (hD : C.NodeHyp D) : ∀ t : Fin D.r, D.jj t + 2 ≤ D.j := by
  have hlast := hD.2.2.2.2.2.2.2.2.2.1
  intro t
  have hr : 0 < D.r := by have := t.2; omega
  set l : Fin D.r := ⟨D.r - 1, by omega⟩
  have hl := hlast l (by simp [l]; omega)
  rcases eq_or_lt_of_le (show (t : ℕ) ≤ l by simp [l]; omega) with h | h
  · rw [show t = l from Fin.ext h]; exact hl
  · have := NodeHyp.jj_chain C hD t l h; omega

/-- A node satisfying the hypotheses of Lemma 4.4(1) satisfies those of Lemma 3.6(4). -/
theorem NodeHyp.ancestorHyp {D : NodeData} (hP : C.P.Spec) (hL : LargeN C.P.N) (hC : C.Hyp)
    (hD : C.NodeHyp D) : C.P.AncestorHyp C.g₀ C.g₁ D.anc := by
  have hch := NodeHyp.jj_chain C hD
  have hjj := NodeHyp.jj_lt_j C hD
  obtain ⟨hj, hqp, hqb, hqexc, hrq, hns, hr, hall, -, -, -⟩ := hD
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  -- `8 E_q < E_{p_t}` and `8 E_{p_{t'}} < E_{p_t}` for `t < t'`
  have hEq : ∀ t, 8 * C.P.Efun D.q < C.P.Efun (D.p t) := fun t =>
    Params.chain_step hP hL (hall t).1 hj (hjj t) (hall t).2.1 hqb
  have hEt : ∀ t t' : Fin D.r, t < t' → 8 * C.P.Efun (D.p t') < C.P.Efun (D.p t) := fun t t' h =>
    Params.chain_step hP hL (hall t).1 (hall t').1 (hch t t' h) (hall t).2.1 (hall t').2.1
  -- box facts
  have hbox : ∀ t, 3 * (C.P.Efun (D.p t) : ℤ) ≤ 4 * (D.astar t).1 ∧
      (D.astar t).1 ≤ C.P.Efun (D.p t) ∧ (C.P.Efun (D.p t) : ℤ) ≤ 8 * (D.astar t).2 ∧
      4 * (D.astar t).2 ≤ C.P.Efun (D.p t) := by
    intro t
    have hB := (hall t).2.2.1
    simp only [Params.Bq, Finset.mem_product, Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hB
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hB
    have q1 : 3 * (C.P.Efun (D.p t) : ℚ) ≤ 4 * ((D.astar t).1 : ℚ) := by linarith
    have q3 : (C.P.Efun (D.p t) : ℚ) ≤ 8 * ((D.astar t).2 : ℚ) := by linarith
    have q4 : 4 * ((D.astar t).2 : ℚ) ≤ (C.P.Efun (D.p t) : ℚ) := by linarith
    exact ⟨by exact_mod_cast q1, h2, by exact_mod_cast q3, by exact_mod_cast q4⟩
  have hEN : ∀ t, (C.P.Efun (D.p t) : ℤ) ≤ C.P.N := by
    intro t
    obtain ⟨hB', hQ'⟩ := Params.bucket_range hP hL (hall t).2.1
    have h1 := Params.E_le hP hL hB' hQ'
    have h2 : (1 : ℝ) ≤ L13 C.P.N 6.9 := one_le_exp (by nlinarith [hL.lam])
    have h3 : (D.p t : ℝ) / L13 C.P.N 6.9 ≤ D.p t := div_le_self (by positivity) h2
    have h4 : (D.p t : ℝ) ≤ C.P.N := by exact_mod_cast hQ'.trans Params.Q0_le_N
    have : (C.P.Efun (D.p t) : ℝ) ≤ C.P.N := by linarith
    exact_mod_cast this
  refine ⟨hC.1, hqp, hBq, hqQ, hqexc, hrq, hns, hr, ?_, ?_, ?_⟩
  · -- injectivity: the boxes of different steps are disjoint
    intro t t' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hEt t t' hlt
      obtain ⟨a1, -, -, -⟩ := hbox t
      obtain ⟨-, a2, -, -⟩ := hbox t'
      have e : (D.astar t).1 = (D.astar t').1 := by
        show (D.anc.astar t).1 = (D.anc.astar t').1; rw [h]
      have : (8 : ℤ) * C.P.Efun (D.p t') < C.P.Efun (D.p t) := by exact_mod_cast this
      have hE0 : (0 : ℤ) ≤ C.P.Efun (D.p t') := by positivity
      omega
    · have := hEt t' t hlt
      obtain ⟨a1, -, -, -⟩ := hbox t'
      obtain ⟨-, a2, -, -⟩ := hbox t
      have e : (D.astar t).1 = (D.astar t').1 := by
        show (D.anc.astar t).1 = (D.anc.astar t').1; rw [h]
      have : (8 : ℤ) * C.P.Efun (D.p t) < C.P.Efun (D.p t') := by exact_mod_cast this
      have hE0 : (0 : ℤ) ≤ C.P.Efun (D.p t) := by positivity
      omega
  · intro t
    obtain ⟨a1, a2, b1, b2⟩ := hbox t
    have h8 : (8 : ℤ) * C.P.Efun D.q < C.P.Efun (D.p t) := by exact_mod_cast hEq t
    have hq0 : (0 : ℤ) ≤ C.P.Efun D.q := by positivity
    have hN := hEN t
    change 1 ≤ (D.astar t).1 ∧ (D.astar t).1 ≤ (C.P.N : ℤ) ∧ 1 ≤ (D.astar t).2 ∧
      (D.astar t).2 ≤ (C.P.N : ℤ) ∧ Int.gcd (D.astar t).1 (D.astar t).2 = 1 ∧
      4 * (C.P.Efun D.q : ℤ) < (D.astar t).1
    refine ⟨by omega, by omega, by omega, by omega, (hall t).2.2.2.1, by omega⟩
  · intro t
    obtain ⟨-, -, -, -, -, h1, h2, h3, h4, -⟩ := hall t
    show 1 ≤ D.yS t * D.yO t ∧ D.yS t * D.yO t ≤ C.P.N ^ 2
    exact ⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)),
      by rw [sq]; exact Nat.mul_le_mul h2 h4⟩

end PolyCtx

/-! ### Acceptance probabilities of a trial loop -/

/-- `Pr[trialLoop accepts a] ≤ p_a / (1 − p_skip)`. -/
theorem trialLoop_prob_ok_le {α : Type} (T : ℕ) (tr : Dist (TrialStep α)) (htr : tr.Valid) (a : α)
    (hs : tr.prob (fun o => o = .skip) < 1) :
    (trialLoop T tr).prob (fun o => o = .ok a) ≤
      tr.prob (fun o => o = .accept a) / (1 - tr.prob (fun o => o = .skip)) := by
  classical
  set s := tr.prob (fun o => o = .skip)
  set p := tr.prob (fun o => o = .accept a)
  have hp0 : 0 ≤ p := Dist.prob_nonneg htr.1 _
  have hs0 : 0 ≤ s := Dist.prob_nonneg htr.1 _
  have h1s : 0 < 1 - s := by linarith
  induction T with
  | zero => simp [trialLoop, Dist.prob]; positivity
  | succ T ih =>
    have e : (trialLoop (T + 1) tr).prob (fun o => o = .ok a) =
        s * (trialLoop T tr).prob (fun o => o = .ok a) + p := by
      unfold Dist.prob
      simp only [trialLoop]
      rw [Dist.expect_bind]
      refine (Dist.expect_congr (ψ := fun o =>
          (trialLoop T tr).expect (fun o => if o = .ok a then (1 : ℝ) else 0) *
            (if o = TrialStep.skip then 1 else 0) + (if o = TrialStep.accept a then 1 else 0))
          fun o _ => ?_).trans ?_
      · cases o with
        | skip => simp
        | fail => simp
        | split g => simp
        | accept b =>
          by_cases hb : b = a
          · subst hb; simp
          · simp [hb]
      rw [Dist.expect_add, Dist.expect_const_mul, mul_comm]
      rfl
    rw [e]
    have := mul_le_mul_of_nonneg_left ih hs0
    calc s * (trialLoop T tr).prob (fun o => o = .ok a) + p ≤ s * (p / (1 - s)) + p := by linarith
      _ = p / (1 - s) := by field_simp; ring

end IntegerFactorization

/-! ### Acceptance probabilities at an algebraic node (used by `cancel_acc`) -/

namespace IntegerFactorization
open Real

namespace DescCtx
variable (X : DescCtx)

open Classical in
/-- One trial of `AlgNode` after the uniform draw `w`. -/
noncomputable def nodeF (ι : Side) (j q rq : ℕ) (H : List HEntry) (w : ℤ × ℤ) :
    Dist (TrialStep (ℤ × ℤ)) :=
  if Int.gcd w.1 w.2 ≠ 1 then Dist.pure .skip else
  if 1 < Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N ∧
      Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N < X.C.P.N then
    Dist.pure (.split (Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N)) else
  if Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N = X.C.P.N then Dist.pure .skip else
  if ¬ ((∀ t, 1 ≤ (ancData q rq H).Δ t w ∧ (ancData q rq H).Δ t w ≤ X.C.P.sqrtHalf) ∧
      w ∈ X.C.P.Aalg X.C.g₀ X.C.g₁ (ancData q rq H)) then Dist.pure .skip else
  if ¬ (q : ℤ) ∣ X.fs ι w then Dist.pure .skip else
  if ¬ (1 ≤ X.fs ι w / q ∧ X.fs ι w / q ≤ X.C.P.sqrtHalf ∧ 1 ≤ X.fs ι.other w ∧
      X.fs ι.other w ≤ X.C.P.sqrtHalf) then Dist.pure .skip else
  if (X.tunedNode j q w).1.2 < 2 ^ 100 ∨ (X.tunedNode j q w).2.2 < 2 ^ 100 then Dist.pure .skip else
  Dist.map (fun b => if b then .accept w else .skip)
    (coin ((wt (X.tunedNode j q w).1.2 (X.tunedNode j q w).1.1 (X.fs ι w / q) : ℝ) *
      (wt (X.tunedNode j q w).2.2 (X.tunedNode j q w).2.1 (X.fs ι.other w) : ℝ)))

theorem valid_nodeF (ι : Side) (j q rq : ℕ) (H : List HEntry) (w : ℤ × ℤ) :
    (X.nodeF ι j q rq H w).Valid := by
  classical
  unfold nodeF; repeat valid_step

open Classical in
theorem nodeTrial_eq (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    X.nodeTrial ι j q rq H = if ¬ (X.C.P.latBox q rq).Nonempty then Dist.pure .fail else
      Dist.bind (Dist.uniform (X.C.P.latBox q rq)) (X.nodeF ι j q rq H) := by
  rfl

end DescCtx
end IntegerFactorization

namespace IntegerFactorization
open Real

namespace DescCtx
variable (X : DescCtx)

theorem coin_map_prob (p : ℝ) (w : ℤ × ℤ) :
    (Dist.map (fun b => if b then TrialStep.accept w else .skip) (coin p)).prob
      (fun o => o = .accept w) = max 0 (min 1 p) := by
  by_cases hp : 0 < p
  · have h1 : max 0 (min 1 p) = min 1 p := max_eq_right (le_min zero_le_one hp.le)
    rw [h1]
    simp [Dist.prob, coin, hp, Dist.bernoulli, Dist.map, Dist.expect]
  · have h1 : max 0 (min 1 p) = 0 := max_eq_left ((min_le_right _ _).trans (not_lt.1 hp))
    rw [h1]
    simp [Dist.prob, coin, hp, Dist.pure, Dist.map, Dist.expect]

theorem prob_accept_pure {o : TrialStep (ℤ × ℤ)} (w : ℤ × ℤ) (h : ∀ b, o ≠ .accept b) :
    (Dist.pure o).prob (fun o' => o' = .accept w) = 0 := by
  simp [Dist.prob, h w]

/-- The acceptance probability of `w` after drawing `w` is at most `p_acc(w)`, and equals the
clamped `p_acc(w)` once all filters pass. -/
theorem nodeF_accept_le (ι : Side) (j q rq : ℕ) (H : List HEntry) (w : ℤ × ℤ) :
    (X.nodeF ι j q rq H w).prob (fun o => o = .accept w) ≤
      (wt (X.tunedNode j q w).1.2 (X.tunedNode j q w).1.1 (X.fs ι w / q) : ℝ) *
      (wt (X.tunedNode j q w).2.2 (X.tunedNode j q w).2.1 (X.fs ι.other w) : ℝ) := by
  classical
  have h0 : (0 : ℝ) ≤ (wt (X.tunedNode j q w).1.2 (X.tunedNode j q w).1.1 (X.fs ι w / q) : ℝ) *
      (wt (X.tunedNode j q w).2.2 (X.tunedNode j q w).2.1 (X.fs ι.other w) : ℝ) :=
    mul_nonneg (by exact_mod_cast wt_nonneg _ _ _) (by exact_mod_cast wt_nonneg _ _ _)
  unfold nodeF
  split_ifs
  all_goals first
    | (rw [prob_accept_pure w (fun b h => by cases h)]; exact h0)
    | (rw [coin_map_prob]; exact max_le h0 (min_le_right _ _))

end DescCtx
end IntegerFactorization

namespace IntegerFactorization
open Real

namespace DescCtx
variable (X : DescCtx)

theorem nodeF_only (ι : Side) (j q rq : ℕ) (H : List HEntry) (a : ℤ × ℤ) :
    (X.nodeF ι j q rq H a).All fun o => ∀ b, o = .accept b → b = a := by
  classical
  unfold nodeF
  split_ifs
  all_goals first
    | exact Dist.all_pure (by intro b hb; cases hb)
    | exact Dist.all_map fun t => by cases t <;> simp

theorem prob_zero_of_all {α : Type} {d : Dist α} {Q R : α → Prop} (h : d.All R)
    (hQR : ∀ o, R o → ¬ Q o) : d.prob Q = 0 := by
  classical
  unfold Dist.prob
  rw [Dist.expect_congr (ψ := fun _ => 0) fun o ⟨wt, ho⟩ => by
    rw [if_neg (hQR o (h _ ho))]]
  simp [Dist.expect]

theorem nodeTrial_prob_accept (ι : Side) (j q rq : ℕ) (H : List HEntry) {w : ℤ × ℤ}
    (hw : w ∈ X.C.P.latBox q rq) :
    (X.nodeTrial ι j q rq H).prob (fun o => o = .accept w) =
      (X.nodeF ι j q rq H w).prob (fun o => o = .accept w) / (X.C.P.latBox q rq).card := by
  classical
  rw [nodeTrial_eq, if_neg (not_not.2 ⟨w, hw⟩)]
  unfold Dist.prob
  rw [Dist.expect_bind, Dist.expect_uniform]
  congr 1
  rw [Finset.sum_eq_single w]
  · intro a _ haw
    have := prob_zero_of_all (X.nodeF_only ι j q rq H a) (Q := fun o => o = .accept w)
      (fun o h ho => haw (h w ho).symm)
    unfold Dist.prob at this; exact this
  · intro h; exact absurd hw h

theorem expect_finset_sum {α ι : Type} (d : Dist α) (S : Finset ι) (φ : ι → α → ℝ) :
    d.expect (fun o => ∑ a ∈ S, φ a o) = ∑ a ∈ S, d.expect (φ a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Dist.expect]
  | insert x S hx ih =>
    simp only [Finset.sum_insert hx]
    rw [Dist.expect_add, ih]

theorem prob_skip_add_accept_le {α : Type} (d : Dist (TrialStep α)) (hd : d.Valid)
    (S : Finset α) :
    d.prob (fun o => o = .skip) + ∑ a ∈ S, d.prob (fun o => o = .accept a) ≤ 1 := by
  classical
  have e : d.prob (fun o => o = .skip) + ∑ a ∈ S, d.prob (fun o => o = .accept a) =
      d.expect (fun o => (if o = .skip then 1 else 0) + ∑ a ∈ S, if o =
          .accept a then 1 else 0) := by
    unfold Dist.prob
    rw [Dist.expect_add, expect_finset_sum]
  rw [e]
  apply Dist.expect_le_mass hd
  intro o _
  cases o with
  | skip => simp
  | fail => simp
  | split g => simp
  | accept b =>
    simp only [reduceCtorEq, if_false, zero_add, TrialStep.accept.injEq]
    rw [Finset.sum_ite_eq]
    split_ifs <;> norm_num

end DescCtx
end IntegerFactorization

namespace IntegerFactorization
open Real

namespace DescCtx
variable (X : DescCtx)

theorem acc_arith {acc pw s sp xw B Z μ : ℝ} (hB : 0 < B) (hμ : 0 < μ) (hZ : μ / 2 ≤ Z)
    (hxw : 0 ≤ xw) (hpw : pw ≤ xw / B) (hsum : Z / B ≤ sp) (hsk : s + sp ≤ 1)
    (hacc : s < 1 → acc ≤ pw / (1 - s)) : acc ≤ 2 * xw / μ := by
  have hZpos : 0 < Z := lt_of_lt_of_le (half_pos hμ) hZ
  have hZB : 0 < Z / B := div_pos hZpos hB
  have h1s : Z / B ≤ 1 - s := by linarith
  have hs1 : s < 1 := by linarith
  have h1 := hacc hs1
  have h2 : pw / (1 - s) ≤ (xw / B) / (Z / B) :=
    div_le_div₀ (div_nonneg hxw hB.le) hpw hZB h1s
  have h3 : (xw / B) / (Z / B) = xw / Z := by field_simp
  have h4 : xw / Z ≤ xw / (μ / 2) := div_le_div_of_nonneg_left hxw (half_pos hμ) hZ
  have h5 : xw / (μ / 2) = 2 * xw / μ := by field_simp
  linarith

theorem acc_le_core (v : TNode) (w : ℤ × ℤ) (hw : w ∈ X.aclean v)
    (hsub : X.aclean v ⊆ X.C.P.latBox v.q v.rq) (hμ : 0 < X.C.μnode (X.nd v)) (hLG : X.LocGood v)
    (hX0 : ∀ a, 0 ≤ X.C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other))
    (hle : (X.nodeF v.ι (X.C.P.bucket v.q) v.q v.rq v.H w).prob (fun o => o = .accept w) ≤
      X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other))
    (hpass : ∀ a ∈ X.aclean v, X.C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other) ≤
      (X.nodeF v.ι (X.C.P.bucket v.q) v.q v.rq v.H a).prob (fun o => o = .accept a)) :
    X.acc v w ≤ 2 * X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) / X.C.μnode (X.nd v) := by
  classical
  have hTv := X.valid_nodeTrial v.ι (X.C.P.bucket v.q) v.q v.rq v.H
  have hwb : w ∈ X.C.P.latBox v.q v.rq := hsub hw
  have hB : (0 : ℝ) < (X.C.P.latBox v.q v.rq).card := by
    exact_mod_cast Finset.card_pos.2 ⟨w, hwb⟩
  have hsum : (∑ a ∈ X.aclean v, X.C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other)) /
      (X.C.P.latBox v.q v.rq).card ≤
      ∑ a ∈ X.aclean v, (X.nodeTrial v.ι (X.C.P.bucket v.q) v.q v.rq v.H).prob
        (fun o => o = .accept a) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [X.nodeTrial_prob_accept _ _ _ _ _ (hsub ha)]
    exact div_le_div_of_nonneg_right (hpass a ha) hB.le
  have hpw : (X.nodeTrial v.ι (X.C.P.bucket v.q) v.q v.rq v.H).prob (fun o => o = .accept w) ≤
      X.C.Xa (X.nd v) w (X.vec v.ι) (X.vec v.ι.other) / (X.C.P.latBox v.q v.rq).card := by
    rw [X.nodeTrial_prob_accept _ _ _ _ _ hwb]; exact div_le_div_of_nonneg_right hle hB.le
  refine acc_arith hB hμ hLG (hX0 w) hpw hsum (prob_skip_add_accept_le _ hTv _) fun hs1 => ?_
  unfold acc trialOut
  exact trialLoop_prob_ok_le (X.C.P.Ttry v.q 2) _ hTv w hs1

end DescCtx
end IntegerFactorization

namespace IntegerFactorization
open Real

namespace DescCtx
variable (X : DescCtx)

theorem nodeF_accept_eq (ι : Side) (j q rq : ℕ) (H : List HEntry) (w : ℤ × ℤ)
    (h1 : Int.gcd w.1 w.2 = 1) (h2 : Int.gcd (w.1 * X.C.g₁ - w.2 * X.C.g₀) X.C.P.N = 1)
    (hN : 1 < X.C.P.N)
    (h4 : (∀ t, 1 ≤ (ancData q rq H).Δ t w ∧ (ancData q rq H).Δ t w ≤ X.C.P.sqrtHalf) ∧
      w ∈ X.C.P.Aalg X.C.g₀ X.C.g₁ (ancData q rq H))
    (h5 : (q : ℤ) ∣ X.fs ι w)
    (h6 : 1 ≤ X.fs ι w / q ∧ X.fs ι w / q ≤ X.C.P.sqrtHalf ∧ 1 ≤ X.fs ι.other w ∧
      X.fs ι.other w ≤ X.C.P.sqrtHalf)
    (h7 : ¬ ((X.tunedNode j q w).1.2 < 2 ^ 100 ∨ (X.tunedNode j q w).2.2 < 2 ^ 100)) :
    (X.nodeF ι j q rq H w).prob (fun o => o = .accept w) =
      max 0 (min 1 ((wt (X.tunedNode j q w).1.2 (X.tunedNode j q w).1.1 (X.fs ι w / q) : ℝ) *
        (wt (X.tunedNode j q w).2.2 (X.tunedNode j q w).2.1 (X.fs ι.other w) : ℝ))) := by
  classical
  unfold nodeF
  rw [if_neg (not_not.2 h1), h2, if_neg (by omega), if_neg (by omega), if_neg (not_not.2 h4),
    if_neg (not_not.2 h5), if_neg (not_not.2 h6), if_neg h7]
  exact coin_map_prob _ _

end DescCtx
end IntegerFactorization

namespace IntegerFactorization
open Real

/-- `a ≡ r b (mod q)` and `q ∣ f(r, 1)` give `q ∣ f(a, b)`. -/
theorem PolyCtx.dvd_f_of_inLam (C : PolyCtx) (c : C.Vec) {q rq : ℕ} {w : ℤ × ℤ}
    (hw : Params.InLam q rq w) (hf : (q : ℤ) ∣ C.f c rq 1) : (q : ℤ) ∣ C.f c w.1 w.2 := by
  have hw' : ((w.1 : ℤ) : ZMod q) = (rq : ZMod q) * (w.2 : ZMod q) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (w.1 - (rq : ℤ) * w.2) q).2 hw
    push_cast at this; linear_combination this
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hf ⊢
  unfold PolyCtx.f at hf ⊢
  push_cast at hf ⊢
  have e : ∑ i : Fin (C.d + 1), ((C.coeff c i : ℤ) : ZMod q) * ((w.1 : ℤ) : ZMod q) ^ (i : ℕ) *
      ((w.2 : ℤ) : ZMod q) ^ (C.d - i) =
      ((w.2 : ℤ) : ZMod q) ^ C.d * ∑ i : Fin (C.d + 1), ((C.coeff c i : ℤ) : ZMod q) *
        ((rq : ℕ) : ZMod q) ^ (i : ℕ) * (1 : ZMod q) ^ (C.d - i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hw', mul_pow, one_pow, mul_one]
    have hi : (i : ℕ) + (C.d - i) = C.d := by have := i.2; omega
    calc ((C.coeff c i : ℤ) : ZMod q) *
        (((rq : ℕ) : ZMod q) ^ (i : ℕ) * ((w.2 : ℤ) : ZMod q) ^ (i : ℕ)) *
          ((w.2 : ℤ) : ZMod q) ^ (C.d - i)
        = ((C.coeff c i : ℤ) : ZMod q) * ((rq : ℕ) : ZMod q) ^ (i : ℕ) *
          (((w.2 : ℤ) : ZMod q) ^ (i : ℕ) * ((w.2 : ℤ) : ZMod q) ^ (C.d - i)) := by ring
      _ = _ := by rw [← pow_add, hi]; ring
  rw [e]
  have hf' : ∑ i : Fin (C.d + 1), ((C.coeff c i : ℤ) : ZMod q) * ((rq : ℕ) : ZMod q) ^ (i : ℕ) *
      (1 : ZMod q) ^ (C.d - i) = 0 := by simpa using hf
  rw [hf', mul_zero]

end IntegerFactorization

namespace IntegerFactorization
open Real

/-- On `Λ_{q,r_q}`, `f(a, b) ≡ b^d f(r_q, 1) (mod q)`. -/
theorem PolyCtx.f_zmod_eq (C : PolyCtx) (c : C.Vec) {q rq : ℕ} {w : ℤ × ℤ}
    (hw : Params.InLam q rq w) :
    ((C.f c w.1 w.2 : ℤ) : ZMod q) = ((w.2 : ℤ) : ZMod q) ^ C.d * ((C.f c rq 1 : ℤ) : ZMod q) := by
  have hw' : ((w.1 : ℤ) : ZMod q) = (rq : ZMod q) * (w.2 : ZMod q) := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (w.1 - (rq : ℤ) * w.2) q).2 hw
    push_cast at this; linear_combination this
  unfold PolyCtx.f
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hw', mul_pow, one_pow, mul_one]
  have hi : (i : ℕ) + (C.d - i) = C.d := by have := i.2; omega
  calc ((C.coeff c i : ℤ) : ZMod q) *
      (((rq : ℕ) : ZMod q) ^ (i : ℕ) * ((w.2 : ℤ) : ZMod q) ^ (i : ℕ)) *
        ((w.2 : ℤ) : ZMod q) ^ (C.d - i)
      = ((C.coeff c i : ℤ) : ZMod q) * ((rq : ℕ) : ZMod q) ^ (i : ℕ) *
        (((w.2 : ℤ) : ZMod q) ^ (i : ℕ) * ((w.2 : ℤ) : ZMod q) ^ (C.d - i)) := by ring
    _ = _ := by rw [← pow_add, hi]; ring

/-- `p ∣ f(a, b)`, `p ∤ b` give `p ∣ f(a b⁻¹ mod p, 1)`. -/
theorem PolyCtx.dvd_f_childRes (C : PolyCtx) (c : C.Vec) {p : ℕ} (hp : p.Prime) {w : ℤ × ℤ}
    (hb : ¬ (p : ℤ) ∣ w.2) (h : (p : ℤ) ∣ C.f c w.1 w.2) :
    (p : ℤ) ∣ C.f c (DescCtx.childRes p w) 1 := by
  have := Fact.mk hp
  have hb0 : ((w.2 : ℤ) : ZMod p) ≠ 0 := fun h0 => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
  have hLam : Params.InLam p (DescCtx.childRes p w) w := by
    show (p : ℤ) ∣ w.1 - (DescCtx.childRes p w : ℤ) * w.2
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    unfold DescCtx.childRes
    rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hb0, mul_one, sub_self]
  have e := C.f_zmod_eq c hLam
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  rw [e] at h
  rcases mul_eq_zero.1 h with h' | h'
  · exact absurd h' (pow_ne_zero _ hb0)
  · exact_mod_cast h'

/-- `q ∣ f(a, b)`, `q ∤ b`, `a ∈ Λ_{q,r_q}` give `q ∣ f(r_q, 1)`. -/
theorem PolyCtx.dvd_f_rq_of_inLam (C : PolyCtx) (c : C.Vec) {q rq : ℕ} (hq : q.Prime)
    {w : ℤ × ℤ} (hw : Params.InLam q rq w) (hb : ¬ (q : ℤ) ∣ w.2)
    (h : (q : ℤ) ∣ C.f c w.1 w.2) : (q : ℤ) ∣ C.f c rq 1 := by
  have := Fact.mk hq
  have hb0 : ((w.2 : ℤ) : ZMod q) ≠ 0 := fun h0 => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
  have e := C.f_zmod_eq c hw
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  rw [e] at h
  rcases mul_eq_zero.1 h with h' | h'
  · exact absurd h' (pow_ne_zero _ hb0)
  · exact_mod_cast h'

theorem DescCtx.ancData_eq_anc (X : DescCtx) (v : TNode)
    (h : ∀ t : Fin v.H.length, 0 ≤ (v.H[t]).2.1 ∧ 0 ≤ (v.H[t]).2.2) :
    ancData v.q v.rq v.H = (X.nd v).anc := by
  unfold ancData DescCtx.nd TNode.toND NodeData.anc
  congr 1
  funext t
  obtain ⟨h1, h2⟩ := h t
  rw [Int.toNat_mul h1 h2]
  cases v.ι <;> simp [DescCtx.hy, Side.other, mul_comm]

/-- `16 Q₀⁴ ≤ N`. -/
theorem Params.Q0_four_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) : 16 * P.Q0 ^ 4 ≤ P.N := by
  have h4 := Params.Q0_spec (P := P) hP.four_le_N
  have hr : 3 ≤ P.r0 := by
    have hΥ := abs_le.1 hP.Υh_near; have := hL.U
    have := (Params.r0_bounds (P := P) (by
      have : (0 : ℝ) ≤ P.Υh := by linarith
      exact_mod_cast this)).1
    have : (3 : ℝ) ≤ P.r0 := by linarith
    exact_mod_cast this
  obtain ⟨h160, -, -⟩ := Params.Q0_facts hP hL
  have hQ2 : 2 ≤ P.Q0 := by
    have : (2 : ℝ) ≤ P.Q0 := by linarith
    exact_mod_cast this
  have : P.Q0 ^ 6 ≤ P.Q0 ^ (2 * P.r0) := Nat.pow_le_pow_right (by omega) (by omega)
  have h6 : 4 * P.Q0 ^ 4 ≤ P.Q0 ^ 6 := by
    have : P.Q0 ^ 6 = P.Q0 ^ 2 * P.Q0 ^ 4 := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  omega

end IntegerFactorization

namespace IntegerFactorization
open Real

theorem Params.tuned_pow_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) {X : ℚ} {k : ℕ} {b : ℝ}
    (hb : b ≤ 0.96) (hT : P.TunedGood X k b) (hX0 : (0 : ℝ) < X)
    (hX : log (X : ℝ) ≤ log P.N / 4) :
    (P.tuned X k).2 ^ (4 * (P.tuned X k).1) ≤ P.sqrtHalf := by
  obtain ⟨hy100, hu10⟩ := hT.bounds hP hL
  obtain ⟨-, -, -, -, -, -, h4u, hz, -⟩ := hT
  set y := (P.tuned X k).2
  set u := (P.tuned X k).1
  have hy0 : (0 : ℝ) < y := by
    have : (0 : ℕ) < y := lt_of_lt_of_le (by positivity) hy100
    exact_mod_cast this
  have hκ := Params.κ0_bounds
  have hlogN := hL.logN
  have hU := hL.U
  have hUl : Ups (P.N : ℝ) ^ 3 ≤ log P.N :=
      Ups_cube_le (le_trans (by linarith [Real.exp_one_lt_d9]) hlogN)
  have hU100 : Ups (P.N : ℝ) ≤ log P.N / 100 := by
    have h1 : (100 : ℝ) ≤ Ups (P.N : ℝ) ^ 2 := by nlinarith
    have h2 : 100 * Ups (P.N : ℝ) ≤ Ups (P.N : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ Ups P.N by linarith)
      nlinarith
    linarith
  set Y : ℝ := (y : ℝ) ^ (4 * u)
  have hY1 : 1 ≤ Y := one_le_pow₀ (by exact_mod_cast (show 1 ≤ y by omega))
  have hlY : log Y ≤ 0.3 * log P.N - log 3 := by
    have e : log Y = 4 * u * log y := by simp only [Y]; rw [log_pow]; push_cast; ring
    have hz' := (abs_le.1 hz).2
    have hl3 : log (3 : ℝ) ≤ 2 := by
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    have hu0 : (0 : ℝ) ≤ u := by positivity
    have hb' : 4 * (u : ℝ) ≤ 0.96 * Ups P.N := by
      have : 0 ≤ Ups (P.N : ℝ) := by linarith
      nlinarith
    nlinarith
  have hY3 : 3 * Y ≤ exp (0.3 * log P.N) := by
    have := exp_le_exp.2 hlY
    rw [exp_log (by linarith), exp_sub, exp_log (by norm_num)] at this
    linarith [show exp (0.3 * log (P.N : ℝ)) / 3 * 3 = exp (0.3 * log P.N) by ring]
  have hsq : (2 * Y + 1) ^ 2 ≤ P.N := by
    have h1 : (2 * Y + 1) ^ 2 ≤ (3 * Y) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (3 * Y) ^ 2 ≤ exp (0.3 * log P.N) ^ 2 := pow_le_pow_left₀ (by linarith) hY3 2
    have h3 : exp (0.3 * log (P.N : ℝ)) ^ 2 ≤ P.N := by
      rw [← exp_nat_mul, ← exp_log hL.N_pos]
      apply exp_le_exp.2
      rw [log_exp]; push_cast; nlinarith
    linarith
  have hYn : ((y ^ (4 * u) : ℕ) : ℝ) = Y := by simp [Y]
  have hnat : (2 * y ^ (4 * u) + 1) * (2 * y ^ (4 * u) + 1) ≤ P.N := by
    have : ((2 * y ^ (4 * u) + 1 : ℕ) : ℝ) ^ 2 ≤ P.N := by
      push_cast; rw [← hYn] at hsq; simpa using hsq
    rw [← sq]; exact_mod_cast this
  have := Nat.le_sqrt.2 hnat
  unfold Params.sqrtHalf
  omega

end IntegerFactorization

namespace IntegerFactorization
open Real

theorem Params.alg_X_quarter {P : Params} (hP : P.Spec) (hL : LargeN P.N) {q : ℕ}
    (hBq : P.B < q) (hq2 : q ≤ P.Q0) {w : ℤ × ℤ} (hw : w ∈ P.Bq q) :
    log (((P.M : ℚ) * (w.1 : ℚ) ^ P.d : ℚ) : ℝ) ≤ log (P.N : ℝ) / 4 := by
  obtain ⟨ha0, -, hla1, hla2⟩ := Params.a_log hP hL hBq hq2 hw
  obtain ⟨hLM1, hLM2, hM1⟩ := Params.M_log hP hL
  obtain ⟨hm, e2, e1, hmU⟩ := Params.m_facts hP hL
  obtain ⟨hd1, hd2⟩ := Params.d_near hP hL
  obtain ⟨-, hq1', hq2'⟩ := Params.Q0_facts hP hL
  obtain ⟨hB1, hB2, hB0⟩ := Params.B_log hP hL
  have hU := hL.U
  have hl := hL.lam
  have hq0 : (0 : ℝ) < q := lt_trans hB0 (by exact_mod_cast hBq)
  have hlq : log (q : ℝ) ≤ log P.Q0 := log_le_log hq0 (by exact_mod_cast hq2)
  have hlqB : log (P.B : ℝ) ≤ log q := log_le_log hB0 (by exact_mod_cast hBq.le)
  have hlog : log (((P.M : ℚ) * (w.1 : ℚ) ^ P.d : ℚ) : ℝ) = log P.M + P.d * log (w.1 : ℝ) := by
    push_cast
    rw [log_mul (by linarith) (by positivity), log_pow]
  rw [hlog, e1, e2]
  have hla : log (w.1 : ℝ) ≤ (1 / 6 + 1 / 1000) * (Ups (P.N : ℝ) * Lambda13 P.N) +
      2 * Lambda13 P.N + 2 := by rw [← e2]; linarith
  have hdla : (P.d : ℝ) * log (w.1 : ℝ) ≤ (Ups (P.N : ℝ) / 2 + 2) *
      ((1 / 6 + 1 / 1000) * (Ups (P.N : ℝ) * Lambda13 P.N) + 2 * Lambda13 P.N + 2) := by
    have hlw : 0 ≤ log (w.1 : ℝ) := by linarith
    exact mul_le_mul hd2 hla hlw (by linarith)
  nlinarith

end IntegerFactorization

namespace IntegerFactorization
open Real

set_option maxHeartbeats 1000000 in
/-- A positive weight `X_a` at a node in bucket `j < J`: both weight arguments lie in `[1, ⌊½√N⌋]`
and are smooth (`C_S/q` is `y_{1,a}`-smooth, `C_O` is `y_{2,a}`-smooth; Lemma 3.5(1)). -/
theorem PolyCtx.Xa_pos_range {C : PolyCtx} (hP : C.P.Spec) (hL : LargeN C.P.N) {D : NodeData}
    (hj : D.j < C.P.J) (hqb : C.P.InBucket D.j D.q) {a : ℤ × ℤ} (haB : a ∈ C.P.Bq D.q)
    {cS cO : C.Vec} (hXa : 0 < C.Xa D a cS cO) :
    (2 ^ 100 ≤ (C.tuned1 D a).2 ∧ 10 ≤ (C.tuned1 D a).1 ∧ 1 ≤ C.f cS a.1 a.2 / D.q ∧
      C.f cS a.1 a.2 / D.q ≤ C.P.sqrtHalf ∧
      IsSmooth (C.tuned1 D a).2 (C.f cS a.1 a.2 / D.q).toNat) ∧
    (2 ^ 100 ≤ (C.tuned2 D a).2 ∧ 10 ≤ (C.tuned2 D a).1 ∧ 1 ≤ C.f cO a.1 a.2 ∧
      C.f cO a.1 a.2 ≤ C.P.sqrtHalf ∧ IsSmooth (C.tuned2 D a).2 (C.f cO a.1 a.2).toNat) := by
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  obtain ⟨hT1, hT2⟩ := Params.alg_case hP hL hj hqb haB
  obtain ⟨hy1, hu1⟩ := hT1.bounds hP hL
  obtain ⟨hy2, hu2⟩ := hT2.bounds hP hL
  obtain ⟨x2pos, -, -⟩ := Params.alg_X_range hP hL hBq hqQ haB
  have hX2q := Params.alg_X_quarter hP hL hBq hqQ haB
  have hq0 : (0 : ℝ) < D.q := by
    have : 0 < D.q := by have := hBq; omega
    exact_mod_cast this
  have hX1pos : (0 : ℝ) < (((C.P.M : ℚ) * (a.1 : ℚ) ^ C.P.d / D.q : ℚ) : ℝ) := by
    have : (0 : ℝ) < (((C.P.M : ℚ) * (a.1 : ℚ) ^ C.P.d : ℚ) : ℝ) := by exact_mod_cast x2pos
    push_cast at this ⊢; exact div_pos this hq0
  have hX1q : log ((((C.P.M : ℚ) * (a.1 : ℚ) ^ C.P.d / D.q : ℚ) : ℝ)) ≤ log C.P.N / 4 := by
    have hq1 : (1 : ℝ) ≤ D.q := by
      have : 1 ≤ D.q := by have := hBq; omega
      exact_mod_cast this
    have e : ((((C.P.M : ℚ) * (a.1 : ℚ) ^ C.P.d / D.q : ℚ) : ℝ)) =
        ((((C.P.M : ℚ) * (a.1 : ℚ) ^ C.P.d : ℚ) : ℝ)) / D.q := by push_cast; ring
    rw [e, log_div (by exact_mod_cast x2pos.ne') hq0.ne']
    have := log_nonneg hq1
    linarith
  have hp1 := Params.tuned_pow_le hP hL (by norm_num) hT1 hX1pos hX1q
  have hX2pos : (0 : ℝ) < (((C.P.M : ℚ) * (a.1 : ℚ) ^ C.P.d : ℚ) : ℝ) := by exact_mod_cast x2pos
  have hp2 := Params.tuned_pow_le hP hL (by norm_num) hT2 hX2pos hX2q
  set w1 := wt (C.tuned1 D a).2 (C.tuned1 D a).1 (C.f cS a.1 a.2 / D.q)
  set w2 := wt (C.tuned2 D a).2 (C.tuned2 D a).1 (C.f cO a.1 a.2)
  have hw1 : (0 : ℚ) ≤ w1 := wt_nonneg _ _ _
  have hw2 : (0 : ℚ) ≤ w2 := wt_nonneg _ _ _
  have hXe : C.Xa D a cS cO = (w1 : ℝ) * (w2 : ℝ) := rfl
  rw [hXe] at hXa
  have hw1' : (0 : ℝ) < w1 := by
    rcases (show (0 : ℝ) ≤ w1 by exact_mod_cast hw1).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hXa; exact absurd hXa (lt_irrefl 0)
  have hw2' : (0 : ℝ) < w2 := by
    rcases (show (0 : ℝ) ≤ w2 by exact_mod_cast hw2).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hXa; exact absurd hXa (lt_irrefl 0)
  -- the range of a positive weight
  have hrange : ∀ (y u : ℕ) (n : ℤ), 2 ^ 100 ≤ y → 10 ≤ u → (0 : ℝ) < (wt y u n : ℝ) →
      y ^ (4 * u) ≤ C.P.sqrtHalf → 1 ≤ n ∧ n ≤ C.P.sqrtHalf ∧ IsSmooth y n.toNat := by
    intro y u n hy hu hpos hyu
    have hpos' : 0 < wt y u n := by exact_mod_cast hpos
    have hn : 0 < n := by
      by_contra h; unfold wt at hpos'; rw [if_neg h] at hpos'; exact lt_irrefl _ hpos'
    have e : n = ((n.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn.le).symm
    rw [e] at hpos'
    have h35 := lemma_3_5_1 y u n.toNat hy hu hpos'
    refine ⟨by omega, ?_, h35.1⟩
    rw [e]; exact_mod_cast h35.2.2.1.trans hyu
  exact ⟨⟨hy1, hu1, hrange _ _ _ hy1 hu1 hw1' hp1⟩, ⟨hy2, hu2, hrange _ _ _ hy2 hu2 hw2' hp2⟩⟩

set_option maxHeartbeats 1000000 in
theorem DescCtx.pass_of_aclean {C : PolyCtx} (hP : C.P.Spec) (hL : LargeN C.P.N)
    {c c' : C.Vec} (v : TNode) {pp jj : Fin v.H.length → ℕ} (hNH : C.NodeHyp (v.toND C.P pp jj))
    (hc : c ∈ C.slice v .one) (hc' : c' ∈ C.slice v .two) {a : ℤ × ℤ}
    (ha : a ∈ (DescCtx.mk C c c').aclean v)
    (hXa : 0 < C.Xa ((DescCtx.mk C c c').nd v) a ((DescCtx.mk C c c').vec v.ι)
      ((DescCtx.mk C c c').vec v.ι.other)) :
    C.Xa ((DescCtx.mk C c c').nd v) a ((DescCtx.mk C c c').vec v.ι)
      ((DescCtx.mk C c c').vec v.ι.other) ≤
    ((DescCtx.mk C c c').nodeF v.ι (C.P.bucket v.q) v.q v.rq v.H a).prob
      (fun o => o = .accept a) := by
  classical
  set X := DescCtx.mk C c c' with hX
  obtain ⟨hj, hqp, hqb, -, -, -, -, hall, -, -, -⟩ := hNH
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  change C.P.B < v.q at hBq
  change v.q ≤ C.P.Q0 at hqQ
  -- entries of the history are positive
  have hpos : ∀ t : Fin v.H.length, 0 ≤ (v.H[t]).2.1 ∧ 0 ≤ (v.H[t]).2.2 := by
    intro t
    obtain ⟨-, -, -, -, -, h1, -, h3, -, -⟩ := hall t
    change 1 ≤ (DescCtx.hy v.ι v.H[t]).toNat at h1
    change 1 ≤ (DescCtx.hy v.ι.other v.H[t]).toNat at h3
    have key : ∀ x : ℤ, 1 ≤ x.toNat → 0 ≤ x := fun x h => by omega
    have k1 := key _ h1
    have k3 := key _ h3
    cases hι : v.ι
    · rw [hι] at k1 k3; exact ⟨k1, k3⟩
    · rw [hι] at k1 k3; exact ⟨k3, k1⟩
  have hanc := X.ancData_eq_anc v hpos
  -- `a ∈ A_alg`, `a ∈ Λ ∩ B_q` primitive
  have haA0 : a ∈ C.P.A0clean C.g₀ C.g₁ (X.nd v).anc := Params.AcleanSet_subset _ _ _ ha
  have haAlg : a ∈ C.P.Aalg C.g₀ C.g₁ (X.nd v).anc := (Finset.mem_filter.1 haA0).1
  have haLBP := (Finset.mem_filter.1 haAlg).1
  have hAcond := (Finset.mem_filter.1 haAlg).2
  have hgcd : Int.gcd a.1 a.2 = 1 := (Finset.mem_filter.1 haLBP).2
  have haLB := (Finset.mem_filter.1 haLBP).1
  have haB : a ∈ C.P.Bq v.q := (Finset.mem_filter.1 haLB).1
  have haL : Params.InLam v.q v.rq a := (Finset.mem_filter.1 haLB).2
  have h2 : Int.gcd (a.1 * C.g₁ - a.2 * C.g₀) C.P.N = 1 := hAcond.1
  have h4A : a ∈ C.P.Aalg C.g₀ C.g₁ (ancData v.q v.rq v.H) := by rw [hanc]; exact haAlg
  obtain ⟨ha0, -, -, -⟩ := Params.a_log hP hL hBq hqQ haB
  obtain ⟨ab1, ab2, ab3, ab4⟩ := Params.box_facts haB
  have hEq : (C.P.Efun v.q : ℝ) ≤ C.P.Q0 := by
    have h1 := Params.E_le hP hL hBq hqQ
    have h2 : (1 : ℝ) ≤ L13 C.P.N 6.9 := one_le_exp (by nlinarith [hL.lam])
    have h3 : (v.q : ℝ) / L13 C.P.N 6.9 ≤ v.q := div_le_self (by positivity) h2
    have h4 : (v.q : ℝ) ≤ C.P.Q0 := by exact_mod_cast hqQ
    linarith
  have hQ4 := Params.Q0_four_le hP hL
  have hsq : 2 * (C.P.Q0 * C.P.Q0) ≤ C.P.sqrtHalf := by
    have : (4 * (C.P.Q0 * C.P.Q0)) * (4 * (C.P.Q0 * C.P.Q0)) ≤ C.P.N := by nlinarith
    have := Nat.le_sqrt.2 this
    unfold Params.sqrtHalf; omega
  -- `Δ` bounds
  have hΔ : ∀ t, 1 ≤ (ancData v.q v.rq v.H).Δ t a ∧ (ancData v.q v.rq v.H).Δ t a ≤
      C.P.sqrtHalf := by
    intro t
    obtain ⟨hjj, hpb, hstar, -, -, -, -, -, -, -⟩ := hall t
    obtain ⟨hBp, hpQ⟩ := Params.bucket_range hP hL hpb
    obtain ⟨hs0, -, -, -⟩ := Params.a_log hP hL hBp hpQ hstar
    obtain ⟨sb1, sb2, sb3, sb4⟩ := Params.box_facts hstar
    have hEp : (C.P.Efun (v.toND C.P pp jj |>.p t) : ℝ) ≤ C.P.Q0 := by
      have h1 := Params.E_le hP hL hBp hpQ
      have h2 : (1 : ℝ) ≤ L13 C.P.N 6.9 := one_le_exp (by nlinarith [hL.lam])
      have h3 : ((v.toND C.P pp jj).p t : ℝ) / L13 C.P.N 6.9 ≤ (v.toND C.P pp jj).p t :=
        div_le_self (by positivity) h2
      have h4 : ((v.toND C.P pp jj).p t : ℝ) ≤ C.P.Q0 := by exact_mod_cast hpQ
      linarith
    have hcondI := (hAcond.2 t).1
    constructor
    · -- `1 ≤ Δ` from condition (i)
      by_contra h0
      have h00 : (X.nd v).anc.Δ t a = 0 := by
        have : (ancData v.q v.rq v.H).Δ t a = 0 := by omega
        exact this
      simp only [h00, Nat.cast_zero, mul_zero] at hcondI
      have hE1 : (1 : ℤ) ≤ C.P.Efun (X.nd v).anc.q := by
        have : (0 : ℝ) < C.P.Efun v.q := by linarith
        have : 0 < C.P.Efun v.q := by exact_mod_cast this
        exact_mod_cast this
      have hs1 : (1 : ℤ) ≤ ((X.nd v).anc.astar t).1 := by
        have : (0 : ℝ) < ((v.toND C.P pp jj).astar t).1 := hs0
        have : (0 : ℤ) < ((v.toND C.P pp jj).astar t).1 := by exact_mod_cast this
        exact this
      nlinarith
    · -- `Δ ≤ 2Q₀²`
      have hb : ((X.nd v).anc.Δ t a : ℝ) ≤ 2 * (C.P.Q0 * C.P.Q0) := by
        show ((((v.toND C.P pp jj).astar t).2 * a.1 - ((v.toND C.P pp jj).astar t).1 * a.2).natAbs :
            ℝ)
          ≤ 2 * (C.P.Q0 * C.P.Q0)
        rw [Nat.cast_natAbs, Int.cast_abs]
        push_cast
        have hQ0 : (0 : ℝ) ≤ C.P.Q0 := by positivity
        rw [abs_le]; constructor <;> nlinarith
      have : (X.nd v).anc.Δ t a ≤ 2 * (C.P.Q0 * C.P.Q0) := by exact_mod_cast hb
      exact this.trans hsq
  -- `q ∣ f_ι(a)`
  have h5 : (v.q : ℤ) ∣ X.fs v.ι a := by
    cases hι : v.ι
    · have := (Finset.mem_filter.1 hc).2.2 hι.symm
      exact C.dvd_f_of_inLam c haL this
    · have := (Finset.mem_filter.1 hc').2.2 hι.symm
      exact C.dvd_f_of_inLam c' haL this
  -- the two weights are positive, their arguments in range
  obtain ⟨⟨hy1, hu1, c1lo, c1hi, -⟩, ⟨hy2, hu2, c2lo, c2hi, -⟩⟩ :=
    PolyCtx.Xa_pos_range hP hL (D := X.nd v) hj hqb haB hXa
  set w1 := wt (C.tuned1 (X.nd v) a).2 (C.tuned1 (X.nd v) a).1 (C.f (X.vec v.ι) a.1 a.2 / v.q)
  set w2 := wt (C.tuned2 (X.nd v) a).2 (C.tuned2 (X.nd v) a).1 (C.f (X.vec v.ι.other) a.1 a.2)
  have hw2 : (0 : ℚ) ≤ w2 := wt_nonneg _ _ _
  have hXe : C.Xa (X.nd v) a (X.vec v.ι) (X.vec v.ι.other) = (w1 : ℝ) * (w2 : ℝ) := rfl
  rw [hXe] at hXa ⊢
  have hw2' : (0 : ℝ) ≤ w2 := by exact_mod_cast hw2
  have hN1 : 1 < C.P.N := by have := hP.four_le_N; omega
  have h7 : ¬ ((X.tunedNode (C.P.bucket v.q) v.q a).1.2 < 2 ^ 100 ∨
      (X.tunedNode (C.P.bucket v.q) v.q a).2.2 < 2 ^ 100) := by
    push Not; exact ⟨hy1, hy2⟩
  rw [X.nodeF_accept_eq v.ι (C.P.bucket v.q) v.q v.rq v.H a hgcd h2 hN1 ⟨hΔ, h4A⟩ h5
    ⟨c1lo, c1hi, c2lo, c2hi⟩ h7]
  have hy1' : 2 ^ 100 ≤ (C.tuned1 (X.nd v) a).2 := hy1
  have hu1' : 10 ≤ (C.tuned1 (X.nd v) a).1 := hu1
  have hy2' : 2 ^ 100 ≤ (C.tuned2 (X.nd v) a).2 := hy2
  have hu2' : 10 ≤ (C.tuned2 (X.nd v) a).1 := hu2
  have hle1 : (w1 : ℝ) * (w2 : ℝ) ≤ 1 := by
    have a1 : w1 ≤ 1 := wt_le_one hy1' hu1' _
    have a2 : w2 ≤ 1 := wt_le_one hy2' hu2' _
    have a1' : (w1 : ℝ) ≤ 1 := ((Rat.cast_le (K := ℝ)).2 a1).trans_eq Rat.cast_one
    have a2' : (w2 : ℝ) ≤ 1 := ((Rat.cast_le (K := ℝ)).2 a2).trans_eq Rat.cast_one
    exact mul_le_one₀ a1' hw2' a2'
  show (w1 : ℝ) * (w2 : ℝ) ≤ max 0 (min 1 ((w1 : ℝ) * (w2 : ℝ)))
  rw [min_eq_right hle1, max_eq_right hXa.le]

end IntegerFactorization


/-! ### The child of a node (used by `cancel_kid`) -/

namespace IntegerFactorization
open Real

theorem Side.other_other (ι : Side) : ι.other.other = ι := by cases ι <;> rfl

theorem Side.eq_or_eq_other (s ι : Side) : s = ι ∨ s = ι.other := by
  cases s <;> cases ι <;> simp [Side.other]

/-- An entry of `l ++ [e]` is an entry of `l` or `e`. -/
theorem getElem_snoc_cases {α : Type*} (l : List α) (e : α) (t : Fin (l ++ [e]).length) :
    (∃ h : (t : ℕ) < l.length, (l ++ [e])[t] = l[(t : ℕ)]) ∨
      ((t : ℕ) = l.length ∧ (l ++ [e])[t] = e) := by
  by_cases h : (t : ℕ) < l.length
  · exact Or.inl ⟨h, by rw [Fin.getElem_fin, List.getElem_append_left h]⟩
  · have ht := t.2
    simp only [List.length_append, List.length_singleton] at ht
    have h' : (t : ℕ) = l.length := by omega
    refine Or.inr ⟨h', ?_⟩
    rw [Fin.getElem_fin, List.getElem_append_right (by omega)]
    simp [h']

/-- `Q₀ ⌊½√N⌋ ≤ N`. -/
theorem Params.Q0_mul_sqrtHalf_le {P : Params} (hP : P.Spec) (hL : LargeN P.N) :
    P.Q0 * P.sqrtHalf ≤ P.N := by
  have hQ4 := Params.Q0_four_le hP hL
  have h0 := Nat.le_mul_self (P.Q0 * P.Q0)
  have e : P.Q0 ^ 4 = (P.Q0 * P.Q0) * (P.Q0 * P.Q0) := by ring
  have hQQ : P.Q0 * P.Q0 ≤ P.N := by omega
  have h1 : P.Q0 ≤ Nat.sqrt P.N := Nat.le_sqrt.2 hQQ
  unfold Params.sqrtHalf
  calc P.Q0 * (Nat.sqrt P.N / 2) ≤ Nat.sqrt P.N * Nat.sqrt P.N :=
        Nat.mul_le_mul h1 (Nat.div_le_self _ _)
    _ ≤ P.N := Nat.sqrt_le P.N

namespace PolyCtx
variable (C : PolyCtx)

/-- `2r ≤ j` at a node satisfying the hypotheses of Lemma 4.4(1). -/
theorem NodeHyp.two_mul_r_le {D : NodeData} (hD : C.NodeHyp D) : 2 * D.r ≤ D.j := by
  have hstep := hD.2.2.2.2.2.2.2.2.1
  have hlast := hD.2.2.2.2.2.2.2.2.2.1
  have key : ∀ k : ℕ, ∀ t : Fin D.r, (t : ℕ) = k → 2 * k ≤ D.jj t := by
    intro k
    induction k with
    | zero => intro t _; omega
    | succ k ih =>
      intro t ht
      have hk : k < D.r := by have := t.2; omega
      have h1 := ih ⟨k, hk⟩ rfl
      have h2 := hstep ⟨k, hk⟩ t (by show (t : ℕ) = k + 1; omega)
      omega
  rcases Nat.eq_zero_or_pos D.r with h0 | hpos
  · omega
  · have hl := hlast ⟨D.r - 1, by omega⟩ (by show D.r - 1 + 1 = D.r; omega)
    have := key (D.r - 1) ⟨D.r - 1, by omega⟩ rfl
    omega

/-- The hypotheses of Lemma 4.4(1) pass from a node to a child `(ι', p, a b⁻¹ mod p)` with history
`H ++ [(a, y₁, y₂)]` (ancestor primes and buckets extended by `q` and `j`), given the facts on
`p` and `a` that `¬E_sk(a)`, `a ∈ A_clean` and `X_a > 0` provide. -/
theorem NodeHyp.child {v : TNode} {pp jj : Fin v.H.length → ℕ}
    (hD : C.NodeHyp (v.toND C.P pp jj)) (ι' : Side) (p : ℕ) (w : ℤ × ℤ) (y₁ y₂ : ℤ)
    (hp : p.Prime) (hpj : C.P.bucket v.q + 2 ≤ C.P.bucket p)
    (hpJ : C.P.bucket p < C.P.J) (hpb : C.P.InBucket (C.P.bucket p) p) (hpQ : p ∉ C.P.Qexc)
    (hns : C.P.NonSkewed p (DescCtx.childRes p w)) (hw : w ∈ C.P.Bq v.q)
    (hg : Int.gcd w.1 w.2 = 1) (hgN : Int.gcd (w.1 * C.g₁ - w.2 * C.g₀) C.N = 1)
    (hy₁ : 1 ≤ y₁ ∧ y₁ ≤ C.N) (hy₂ : 1 ≤ y₂ ∧ y₂ ≤ C.N)
    (hO : ¬ p ∣ (DescCtx.hy ι'.other (w, y₁, y₂)).toNat)
    (hY : ¬ p ∣ PolyCtx.Yforb (v.toND C.P pp jj) w) :
    C.NodeHyp ((⟨ι', p, DescCtx.childRes p w, v.H ++ [(w, y₁, y₂)]⟩ : TNode).toND C.P
      (fun t => if h : (t : ℕ) < v.H.length then pp ⟨t, h⟩ else v.q)
      (fun t => if h : (t : ℕ) < v.H.length then jj ⟨t, h⟩ else C.P.bucket v.q)) := by
  have hr2 := NodeHyp.two_mul_r_le C hD
  obtain ⟨hj, -, hqb, -, -, -, -, hall, hstep, hlast, -⟩ := hD
  -- `p` divides none of the factors of `Y_forb`
  have hYR : ¬ p ∣ (v.toND C.P pp jj).anc.Ranc := fun h => hY (dvd_mul_of_dvd_left h _)
  have hYt : ∀ t, ¬ p ∣ (v.toND C.P pp jj).anc.Δ t w ∧ ¬ p ∣ (v.toND C.P pp jj).yS t ∧
      ¬ p ∣ (v.toND C.P pp jj).yO t := by
    intro t
    have hdv : (v.toND C.P pp jj).anc.Δ t w * (v.toND C.P pp jj).yS t *
        (v.toND C.P pp jj).yO t ∣ PolyCtx.Yforb (v.toND C.P pp jj) w :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ t)) _
    refine ⟨fun h => hY ?_, fun h => hY ?_, fun h => hY ?_⟩
    · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _).trans hdv
    · exact (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _).trans hdv
    · exact (dvd_mul_of_dvd_right h _).trans hdv
  have hside : ∀ (s : Side) (e : HEntry), DescCtx.hy s e = DescCtx.hy v.ι e ∨
      DescCtx.hy s e = DescCtx.hy v.ι.other e := by
    intro s e
    rcases Side.eq_or_eq_other s v.ι with h | h <;> rw [h] <;> simp
  have hl : (v.H ++ [(w, y₁, y₂)]).length = v.H.length + 1 := by simp
  refine ⟨hpJ, hp, hpb, hpQ, ?_, hns, ?_, ?_, ?_, ?_, ?_⟩
  · have := Fact.mk hp; exact ZMod.val_lt _
  · show (v.H ++ [(w, y₁, y₂)]).length ≤ (C.P.J + 1) / 2
    have : 2 * v.H.length ≤ C.P.bucket v.q := hr2
    rw [hl]; omega
  · intro t
    rcases getElem_snoc_cases v.H (w, y₁, y₂) t with ⟨h, he⟩ | ⟨h, he⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hall ⟨t, h⟩
      obtain ⟨-, hYS, hYO⟩ := hYt ⟨t, h⟩
      simp only [TNode.toND, Fin.getElem_fin] at h1 h2 h3 h4 h5 h6 h7 h8 h9 hYS hYO
      have hbd : ∀ s : Side, 1 ≤ (DescCtx.hy s v.H[(t : ℕ)]).toNat ∧
          (DescCtx.hy s v.H[(t : ℕ)]).toNat ≤ C.N ∧ ¬ p ∣ (DescCtx.hy s v.H[(t : ℕ)]).toNat := by
        intro s
        rcases hside s v.H[(t : ℕ)] with e | e <;> rw [e]
        · exact ⟨h6, h7, hYS⟩
        · exact ⟨h8, h9, hYO⟩
      simp only [TNode.toND, dif_pos h, he]
      exact ⟨h1, h2, h3, h4, h5, (hbd ι').1, (hbd ι').2.1, (hbd ι'.other).1, (hbd ι'.other).2.1,
        (hbd ι'.other).2.2⟩
    · have hn : ¬ (t : ℕ) < v.H.length := by omega
      simp only [TNode.toND, dif_neg hn, he] at hj hqb ⊢
      have hbd : ∀ s : Side, 1 ≤ (DescCtx.hy s (w, y₁, y₂)).toNat ∧
          (DescCtx.hy s (w, y₁, y₂)).toNat ≤ C.N := by
        intro s; cases s <;> simp only [DescCtx.hy] <;> omega
      exact ⟨by omega, hqb, hw, hg, hgN, (hbd ι').1, (hbd ι').2, (hbd ι'.other).1,
        (hbd ι'.other).2, hO⟩
  · intro t₁ t₂ h12
    have h12' : (t₂ : ℕ) = t₁ + 1 := h12
    have ht₂ := t₂.2
    simp only [TNode.toND, hl] at ht₂
    have ht₁ : (t₁ : ℕ) < v.H.length := by omega
    simp only [TNode.toND, dif_pos ht₁]
    by_cases h2 : (t₂ : ℕ) < v.H.length
    · rw [dif_pos h2]
      exact hstep ⟨t₁, ht₁⟩ ⟨t₂, h2⟩ h12'
    · rw [dif_neg h2]
      exact hlast ⟨t₁, ht₁⟩ (by show (t₁ : ℕ) + 1 = v.H.length; omega)
  · intro t ht
    have ht' : (t : ℕ) + 1 = v.H.length + 1 := by
      have : (t : ℕ) + 1 = (v.H ++ [(w, y₁, y₂)]).length := ht
      omega
    have hn : ¬ (t : ℕ) < v.H.length := by omega
    simp only [TNode.toND, dif_neg hn]
    exact hpj
  · intro hdvd
    unfold AncestorData.Ranc at hdvd
    obtain ⟨t₁, -, h1⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    obtain ⟨t₂, -, h2⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 h1
    split_ifs at h2 with hlt
    · have hlt' : (t₁ : ℕ) < t₂ := hlt
      have ht₂ := t₂.2
      simp only [NodeData.anc, TNode.toND, hl] at ht₂
      have ht₁ : (t₁ : ℕ) < v.H.length := by omega
      simp only [NodeData.anc, TNode.toND, Fin.getElem_fin] at h2
      rw [List.getElem_append_left ht₁] at h2
      by_cases h : (t₂ : ℕ) < v.H.length
      · rw [List.getElem_append_left h] at h2
        apply hYR
        unfold AncestorData.Ranc
        refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨t₁, ht₁⟩))
        refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨t₂, h⟩))
        split_ifs with hh
        · simpa only [NodeData.anc, TNode.toND, Fin.getElem_fin] using h2
        · exact (hh hlt').elim
      · rw [List.getElem_append_right (by omega)] at h2
        have e2 : (t₂ : ℕ) - v.H.length = 0 := by omega
        simp only [e2, List.getElem_cons_zero] at h2
        apply (hYt ⟨t₁, ht₁⟩).1
        simpa only [AncestorData.Δ, NodeData.anc, TNode.toND, Fin.getElem_fin] using h2
    · exact hp.one_lt.ne' (Nat.dvd_one.1 h2)

end PolyCtx
end IntegerFactorization

namespace IntegerFactorization

open Real

/-! ### Skeleton steps -/

/-- **Cancel step (acceptance probability)** (PDF p. 40): at a locally good node,
for `a ∈ A_clean`, `Pr[AlgNode accepts a] ≤ X_a / Z̃_alg ≤ X_a / Z̃_clean ≤ 2X_a/μ_node`. Each trial
draws `a` uniformly from `Λ_{q,r_q} ∩ B_q` and accepts with probability `X_a` exactly when `a`
passes the filters; on the slices every `a ∈ A_clean` passes them (`q ∣ f_ι(a)` from
`q ∣ f(r_q,1)`, the range guards for `N ≥ N₀`, `A_clean ⊆ A_alg`). -/
theorem lemma_4_6_2_cancel_acc (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      ∀ c ∈ C.slice v .one, ∀ c' ∈ C.slice v .two, (DescCtx.mk C c c').LocGood v →
      ∀ w ∈ (DescCtx.mk C c c').aclean v,
        (DescCtx.mk C c c').acc v w ≤
          2 * C.Xa ((DescCtx.mk C c c').nd v) w ((DescCtx.mk C c c').vec v.ι)
            ((DescCtx.mk C c c').vec v.ι.other) / C.μnode ((DescCtx.mk C c c').nd v) := by
  classical
  obtain ⟨N₁, h1⟩ := lemma_3_5_3_bounds hC.pnt
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ N₂, fun P hP hN C hCP _ _ v hv c hc c' hc' hLG w hw => ?_⟩
  have hL := h2 P hP (le_trans (le_max_right _ _) hN)
  have hb := h1 P hP (le_trans (le_max_left _ _) hN)
  subst hCP
  set X := DescCtx.mk C c c' with hX
  obtain ⟨⟨pp, jj, hNH⟩, -, -⟩ := hv
  have hNH' := hNH
  obtain ⟨hj, hqp, hqb, -, -, -, -, -, -, -, -⟩ := hNH'
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  change C.P.B < v.q at hBq
  change v.q ≤ C.P.Q0 at hqQ
  have hsubP : X.aclean v ⊆ C.P.latBoxPrim v.q v.rq := fun a ha =>
    (Finset.mem_filter.1 (Finset.mem_filter.1 (Params.AcleanSet_subset _ _ _ ha)).1).1
  have hsub : X.aclean v ⊆ C.P.latBox v.q v.rq := fun a ha =>
    (Finset.mem_filter.1 (hsubP ha)).1
  -- `μ_node > 0`
  have hμ : 0 < C.μnode (X.nd v) := by
    have hwP := hsubP hw
    have hwB : w ∈ C.P.Bq v.q := (Finset.mem_filter.1 (Finset.mem_filter.1 hwP).1).1
    obtain ⟨hT1, hT2⟩ := Params.alg_case hP hL hj hqb hwB
    obtain ⟨x2pos, -, -⟩ := Params.alg_X_range hP hL hBq hqQ hwB
    have hq0 : (0 : ℝ) < v.q := by
      have : 0 < v.q := by have := hBq; omega
      exact_mod_cast this
    have hlow : ∀ (Y : ℚ) (k : ℕ), C.P.TunedGood Y k 0.96 → 0 < Y →
        0 < nu (Y : ℝ) (C.P.tuned Y k).2 (C.P.tuned Y k).1 := by
      intro Y k hT hY
      have hadm := hT.admissible (by norm_num) (by linarith [hL.U])
      have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
      have hz : |4 * ((C.P.tuned Y k).1 : ℝ) * (log ((C.P.tuned Y k).2 : ℝ) - κ0) -
          log (Y : ℝ)| ≤ 2 := by
        have := hT.2.2.2.2.2.2.2.1; linarith
      obtain ⟨-, -, b3, b4⟩ := hb _ _ hadm _ hY' hz
      exact lt_of_lt_of_le (exp_pos _) (b3.trans b4)
    have hX1 : (0 : ℚ) < (C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d / v.q := by
      have : (0 : ℚ) < v.q := by exact_mod_cast hq0
      exact div_pos x2pos this
    have n1 := hlow _ _ hT1 hX1
    have n2 := hlow _ _ hT2 x2pos
    have hterm : 0 < C.ν1 (X.nd v) w * C.ν2 (X.nd v) w := by
      have e1 : C.ν1 (X.nd v) w = nu (((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d / v.q : ℚ) : ℝ)
          (C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d / v.q) (min (C.P.bucket v.q + 2) C.P.J)).2
          (C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d / v.q)
              (min (C.P.bucket v.q + 2) C.P.J)).1 := by
        unfold PolyCtx.ν1 PolyCtx.tuned1; push_cast; rfl
      have e2 : C.ν2 (X.nd v) w = nu (((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d : ℚ) : ℝ)
          (C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) (min (C.P.bucket v.q + 2) C.P.J)).2
          (C.P.tuned ((C.P.M : ℚ) * (w.1 : ℚ) ^ C.P.d) (min (C.P.bucket v.q + 2) C.P.J)).1 := by
        unfold PolyCtx.ν2 PolyCtx.tuned2; push_cast; rfl
      rw [e1, e2]; exact mul_pos n1 n2
    unfold PolyCtx.μnode
    refine lt_of_lt_of_le hterm ?_
    exact Finset.single_le_sum (f := fun a => C.ν1 (X.nd v) a * C.ν2 (X.nd v) a)
      (fun a _ => mul_nonneg (PolyCtx.nu_nonneg _ _ _) (PolyCtx.nu_nonneg _ _ _)) hwP
  refine X.acc_le_core v w hw hsub hμ hLG (fun a => C.Xa_nonneg _ _ _ _) ?_ ?_
  · exact (X.nodeF_accept_le v.ι (C.P.bucket v.q) v.q v.rq v.H w).trans (le_of_eq rfl)
  · intro a ha
    rcases (C.Xa_nonneg (X.nd v) a (X.vec v.ι) (X.vec v.ι.other)).lt_or_eq with hpos | h0
    · exact DescCtx.pass_of_aclean hP hL v hNH hc hc' ha hpos
    · rw [← h0]; exact Dist.prob_nonneg (X.valid_nodeF _ _ _ _ _ _).1 _

/-- **Cancel step (child count)** (PDF p. 40): the candidate children are primes
`> B` dividing `C_ι, C_{ι′} ∈ [1, N^{1/10}]`, so there are at most `2 log_B N^{1/10} ≤ log₂ N`. -/
theorem lemma_4_6_2_cancel_count : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      ∀ c ∈ C.slice v .one, ∀ c' ∈ C.slice v .two, ∀ w ∈ (DescCtx.mk C c c').aclean v,
        (((DescCtx.mk C c c').kids v w).length : ℝ) ≤ logb 2 P.N := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP C hCP hC _ v hv c hc c' hc' w hw
  subst hPN; subst hCP
  set P := C.P
  set X := DescCtx.mk C c c'
  obtain ⟨⟨pp, jj, hNH⟩, -, -⟩ := hv
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hNH.2.2.1
  change P.B < v.q at hBq
  change v.q ≤ P.Q0 at hqQ
  -- `w ∈ B_q`
  have hwB : w ∈ P.Bq v.q := by
    have h1 := (Finset.mem_filter.1 hw).1
    have h2 := (Finset.mem_filter.1 h1).1
    have h3 := (Finset.mem_filter.1 h2).1
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 h3).1).1
  obtain ⟨hw1, hw2⟩ := Params.Bq_nonneg hwB
  have hlogN := hL.logN
  have hN0 : (0 : ℝ) < P.N := hL.N_pos
  have hN1 : (1 : ℝ) ≤ P.N := by
    have := hL.N_pos
    have h4 : 4 ≤ P.N := hP.four_le_N
    exact_mod_cast (show 1 ≤ P.N by omega)
  -- `E_q ≤ N`
  have hEN : (P.Efun v.q : ℝ) ≤ P.N := by
    have h1 := Params.E_le hP hL hBq hqQ
    have h2 : (1 : ℝ) ≤ L13 P.N 6.9 := one_le_exp (by nlinarith [hL.lam])
    have h3 : (v.q : ℝ) / L13 P.N 6.9 ≤ v.q := div_le_self (by positivity) h2
    have h4 : (v.q : ℝ) ≤ P.N := by exact_mod_cast hqQ.trans Params.Q0_le_N
    linarith
  have hwE : (w.1 : ℝ) ≤ P.Efun v.q ∧ (w.2 : ℝ) ≤ P.Efun v.q := by
    simp only [Params.Bq, Finset.mem_product, Finset.mem_Icc] at hwB
    obtain ⟨⟨-, h1⟩, -, h2⟩ := hwB
    have h2' : w.2 ≤ (P.Efun v.q : ℤ) := by
      have : ((⌊(P.Efun v.q : ℚ) / 4⌋ : ℤ) : ℚ) ≤ (P.Efun v.q : ℚ) / 4 := Int.floor_le _
      have h5 : ((⌊(P.Efun v.q : ℚ) / 4⌋ : ℤ) : ℚ) ≤ ((P.Efun v.q : ℤ) : ℚ) := by
        push_cast; linarith [(show (0 : ℚ) ≤ P.Efun v.q by positivity)]
      exact h2.trans (by exact_mod_cast h5)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2'⟩
  -- coefficient bound
  have hK := Params.M_add_le_N hP hL
  have hcoef : ∀ (e : C.Vec), e ∈ C.Bt → ∀ i, |(C.coeff e i : ℝ)| ≤ P.N := by
    intro e he i
    have hei : |(e i : ℝ)| ≤ P.W := by
      have := Fintype.mem_piFinset.1 he i
      rw [Finset.mem_Icc] at this
      rw [abs_le]; constructor
      · have : (-(P.W : ℤ) : ℝ) ≤ e i := by exact_mod_cast this.1
        push_cast at this; linarith
      · exact_mod_cast this.2
    have hcb : |(C.cbar i : ℝ)| ≤ P.M + 3 * P.W + 3 := by
      unfold PolyCtx.cbar
      split_ifs
      · have h3 := hC.2.2.1 i
        have : (C.hbar i : ℝ) < 3 := by exact_mod_cast h3
        push_cast
        rw [abs_of_nonneg (by positivity)]
        have : (0 : ℝ) ≤ P.M + 3 * P.W := by positivity
        linarith
      · push_cast; rw [abs_of_nonneg (by positivity)]; linarith
    unfold PolyCtx.coeff
    push_cast
    calc |(C.cbar i : ℝ) + 3 * e i| ≤ |(C.cbar i : ℝ)| + |3 * (e i : ℝ)| := abs_add_le _ _
      _ ≤ P.M + 3 * P.W + 3 + 3 * P.W := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith
      _ ≤ P.N := by linarith
  -- `d + 1 ≤ N`
  have hΥ := abs_le.1 hP.Υh_near
  have hUl := Ups_le_log (le_trans (by linarith [Real.exp_one_lt_d9]) hlogN)
  have hΥ0 : (0 : ℚ) ≤ P.Υh := by
    have : (0 : ℝ) ≤ P.Υh := by linarith [hL.U]
    exact_mod_cast this
  have hd := (Params.d_bounds hΥ0).2
  have hlN : log (P.N : ℝ) ≤ P.N - 1 := log_le_sub_one_of_pos hN0
  have hdN : (C.d : ℝ) + 1 ≤ P.N := by
    have : (C.d : ℝ) = P.d := rfl
    linarith
  -- values
  have hfs : ∀ s : Side, |(X.fs s w : ℝ)| ≤ (P.N : ℝ) ^ (C.d + 2) := by
    intro s
    have hvec : X.vec s ∈ C.Bt := by
      cases s
      · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hc).1).1
      · exact (Finset.mem_filter.1 (Finset.mem_filter.1 hc').1).1
    have := C.f_abs_le (X.vec s) w.1 w.2 P.N (P.Efun v.q) (hcoef _ hvec) hw1 hw2 hwE.1 hwE.2
    calc |(X.fs s w : ℝ)| ≤ (C.d + 1) * P.N * (P.Efun v.q : ℝ) ^ C.d := this
      _ ≤ P.N * P.N * (P.N : ℝ) ^ C.d := by gcongr
      _ = (P.N : ℝ) ^ (C.d + 2) := by ring
  have hlog : ∀ x : ℝ, |x| ≤ (P.N : ℝ) ^ (C.d + 2) → log |x| ≤ (C.d + 2) * log P.N := by
    intro x hx
    rcases eq_or_ne x 0 with rfl | hx0
    · simp; positivity
    have := log_le_log (abs_pos.2 hx0) hx
    rw [log_pow] at this; push_cast at this; exact this
  have hCs : ∀ s : Side, log |((X.Cside v.ι v.q w s : ℤ) : ℝ)| ≤ (C.d + 2) * log P.N := by
    intro s
    refine hlog _ (le_trans ?_ (hfs s))
    unfold DescCtx.Cside
    split_ifs with hs
    · subst hs
      rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact_mod_cast Int.natAbs_ediv_le_natAbs _ _
    · exact le_rfl
  -- `B` and `d`
  have hB1 : 1 ≤ P.B := le_trans (by norm_num) (Params.B_ge hP hL)
  have hBlog := (Params.B_log hP hL).1
  have hUΛ : Ups (P.N : ℝ) ≤ Lambda13 P.N := by
    rw [← Ups_mul_loglog hL.one_lt_log]
    have : (1 : ℝ) ≤ log (log P.N) := by linarith [hL.loglog]
    nlinarith [hL.U]
  have hl2 : log (2 : ℝ) < 0.7 := by have := log_two_lt_d9; linarith
  have hl2' : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hdB : 2 * ((C.d : ℝ) + 2) * log 2 ≤ log P.B := by
    have : (C.d : ℝ) = P.d := rfl
    nlinarith [hL.lam]
  have hlogB : 0 < log (P.B : ℝ) := by nlinarith
  -- the children
  have hcp : ∀ s : Side, (((DescCtx.childPrimes (X.Cside v.ι v.q w s) P.B
      (P.ycap (P.bucket v.q)) 1).filter fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2).length : ℝ) * log P.B ≤
      (C.d + 2) * log P.N := by
    intro s
    have h1 := DescCtx.childPrimes_length_mul_log_le (X.Cside v.ι v.q w s) P.B
      (P.ycap (P.bucket v.q)) 1 hB1
    have h2 : (((DescCtx.childPrimes (X.Cside v.ι v.q w s) P.B
      (P.ycap (P.bucket v.q)) 1).filter fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2).length : ℝ) ≤
        (DescCtx.childPrimes (X.Cside v.ι v.q w s) P.B (P.ycap (P.bucket v.q)) 1).length := by
      exact_mod_cast List.length_filter_le _ _
    calc _ ≤ ((DescCtx.childPrimes (X.Cside v.ι v.q w s) P.B (P.ycap (P.bucket v.q)) 1).length
          : ℝ) * log P.B := mul_le_mul_of_nonneg_right h2 hlogB.le
      _ ≤ _ := h1.trans (hCs s)
  have hlogb : logb 2 (P.N : ℝ) = log P.N / log 2 := rfl
  rw [hlogb, le_div_iff₀ hl2']
  unfold DescCtx.kids
  split_ifs
  · simp only [List.length_append, List.length_map]
    push_cast
    have h1 := hcp v.ι
    have h2 := hcp v.ι.other
    set a := (((DescCtx.childPrimes (X.Cside v.ι v.q w v.ι) P.B
      (P.ycap (P.bucket v.q)) 1).filter fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2).length : ℝ)
    set b := (((DescCtx.childPrimes (X.Cside v.ι v.q w v.ι.other) P.B
      (P.ycap (P.bucket v.q)) 1).filter fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2).length : ℝ)
    have hab : (a + b) * log P.B ≤ 2 * ((C.d : ℝ) + 2) * log P.N := by nlinarith
    have hlN0 : 0 ≤ log (P.N : ℝ) := by linarith
    have hab0 : 0 ≤ a + b := by positivity
    -- `(a + b) log 2 · log B ≤ 2(d+2) log 2 · log N ≤ log B · log N`
    have : (a + b) * log 2 * log P.B ≤ log P.N * log P.B := by
      nlinarith [mul_le_mul_of_nonneg_right hdB hlN0]
    exact le_of_mul_le_mul_right this hlogB
  · simp; positivity


/-- **Cancel step (children)** (PDF p. 40): for a nice pick `a ∈ A_clean` and a
candidate child `k`, the child's slices are the parent's slices cut by `f(a) = y`
(`q ∣ f(r_q,1)` and `p ∣ f(r_p,1)` follow from `q ∤ b`, `p ∤ b`, `a ∈ Λ_{q,r_q}`), and if they
meet `B̃_core` and `X_a > 0`, the child satisfies the hypotheses of Lemma 4.4(1) ("every candidate
child is valid": `E_sk(a)` excludes the forbidden primes, skewed and exceptional primes up to
`y_{s,a}`; `X_a > 0` makes `C_s` `y_{s,a}`-smooth, so every child prime is `≤ y_{s,a}`; without it,
children in `(y_{s,a}, y(j)]` escape `E_sk`, since `y_{s,a} < y(j)`). -/
theorem lemma_4_6_2_cancel_kid : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      ∀ c ∈ C.slice v .one, ∀ c' ∈ C.slice v .two, ∀ w ∈ (DescCtx.mk C c c').aclean v,
      (DescCtx.mk C c c').Nice v w → ∀ k ∈ (DescCtx.mk C c c').kids v w,
        C.slice k .one = (C.slice v .one).filter (fun d => C.f d w.1 w.2 = C.f c w.1 w.2) ∧
        C.slice k .two = (C.slice v .two).filter (fun d => C.f d w.1 w.2 = C.f c' w.1 w.2) ∧
        (0 < C.Xa ((DescCtx.mk C c c').nd v) w ((DescCtx.mk C c c').vec v.ι)
            ((DescCtx.mk C c c').vec v.ι.other) →
          (C.slice k .one ∩ C.Bcore).Nonempty → (C.slice k .two ∩ C.Bcore).Nonempty →
          C.GoodNode k) := by
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP C hCP hC hG v hv c hc c' hc' w hw hN k hk
  subst hPN; subst hCP
  set X := DescCtx.mk C c c' with hX
  obtain ⟨⟨pp, jj, hNH⟩, -, -⟩ := hv
  have hj : C.P.bucket v.q < C.P.J := hNH.1
  have hqp : v.q.Prime := hNH.2.1
  have hqb : C.P.InBucket (C.P.bucket v.q) v.q := hNH.2.2.1
  obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hqb
  -- `a ∈ A_alg`: `a ∈ Λ_{q,r_q} ∩ B_q` primitive, `gcd(a g₁ − b g₀, N) = 1`
  have haA0 : w ∈ C.P.A0clean C.g₀ C.g₁ (X.nd v).anc := Params.AcleanSet_subset _ _ _ hw
  have haAlg : w ∈ C.P.Aalg C.g₀ C.g₁ (X.nd v).anc := (Finset.mem_filter.1 haA0).1
  have haLBP := (Finset.mem_filter.1 haAlg).1
  have hgcd : Int.gcd w.1 w.2 = 1 := (Finset.mem_filter.1 haLBP).2
  have haLB := (Finset.mem_filter.1 haLBP).1
  have haB : w ∈ C.P.Bq v.q := (Finset.mem_filter.1 haLB).1
  have haL : Params.InLam v.q v.rq w := (Finset.mem_filter.1 haLB).2
  have hgN : Int.gcd (w.1 * C.g₁ - w.2 * C.g₀) C.P.N = 1 := (Finset.mem_filter.1 haAlg).2.1
  -- `q ∤ b` (`0 < b ≤ E_q/4 < q`)
  have hqw : ¬ (v.q : ℤ) ∣ w.2 := by
    obtain ⟨ha0, -, -, -⟩ := Params.a_log hP hL hBq hqQ haB
    obtain ⟨-, ab2, ab3, ab4⟩ := Params.box_facts haB
    have h1 := Params.E_le hP hL hBq hqQ
    have h2 : (1 : ℝ) ≤ L13 C.P.N 6.9 := one_le_exp (by nlinarith [hL.lam])
    have hq0 : (0 : ℝ) < v.q := by
      have : 0 < v.q := by omega
      exact_mod_cast this
    have h3 : (v.q : ℝ) / L13 C.P.N 6.9 ≤ v.q := div_le_self hq0.le h2
    have hb0 : (0 : ℝ) < w.2 := by linarith
    have hbq : (w.2 : ℝ) < v.q := by linarith
    have hb0' : (0 : ℤ) < w.2 := by exact_mod_cast hb0
    have hbq' : w.2 < (v.q : ℤ) := by exact_mod_cast hbq
    intro hd
    have := Int.le_of_dvd hb0' hd
    omega
  -- `q ∣ f_ι(a)`
  have h5 : (v.q : ℤ) ∣ C.f (X.vec v.ι) w.1 w.2 := by
    cases hι : v.ι
    · have := (Finset.mem_filter.1 hc).2.2 hι.symm
      exact C.dvd_f_of_inLam c haL this
    · have := (Finset.mem_filter.1 hc').2.2 hι.symm
      exact C.dvd_f_of_inLam c' haL this
  -- the child
  by_cases hjJ : C.P.bucket v.q + 3 ≤ C.P.J
  swap
  · unfold DescCtx.kids at hk; rw [if_neg hjJ] at hk; simp at hk
  obtain ⟨ι', hι', p, hp, rfl⟩ : ∃ ι', (ι' = v.ι ∨ ι' = v.ι.other) ∧ ∃ p ∈
      (DescCtx.childPrimes (X.Cside v.ι v.q w ι') C.P.B (C.P.ycap (C.P.bucket v.q)) 1).filter
        (fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2),
      k = ⟨ι', p, DescCtx.childRes p w, v.H ++ [(w, X.fs .one w, X.fs .two w)]⟩ := by
    unfold DescCtx.kids at hk
    rw [if_pos hjJ] at hk
    rcases List.mem_append.1 hk with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; exact ⟨v.ι, Or.inl rfl, p, hp, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h; exact ⟨v.ι.other, Or.inr rfl, p, hp, rfl⟩
  obtain ⟨hpc, hpb⟩ := List.mem_filter.1 hp
  have hpb' : ¬ (p : ℤ) ∣ w.2 := of_decide_eq_true hpb
  obtain ⟨hI, hpp, hpd, -, -⟩ := DescCtx.mem_childPrimes.1 hpc
  obtain ⟨hBp, hpY⟩ := Finset.mem_Ioc.1 hI
  -- `p ∣ f_{ι'}(a)`
  have hpf : (p : ℤ) ∣ C.f (X.vec ι') w.1 w.2 := by
    unfold DescCtx.Cside at hpd
    split_ifs at hpd with hs
    · subst hs
      exact hpd.trans (Int.ediv_dvd_of_dvd h5)
    · exact hpd
  -- the slices
  have hhy : ∀ s : Side, DescCtx.hy s (w, X.fs .one w, X.fs .two w) = C.f (X.vec s) w.1 w.2 := by
    intro s; cases s <;> rfl
  have hsl : ∀ s : Side, X.vec s ∈ C.slice v s →
      C.slice ⟨ι', p, DescCtx.childRes p w, v.H ++ [(w, X.fs .one w, X.fs .two w)]⟩ s =
        (C.slice v s).filter (fun d => C.f d w.1 w.2 = C.f (X.vec s) w.1 w.2) := by
    intro s hcs
    ext d
    simp only [PolyCtx.slice, Finset.mem_filter, List.mem_append, List.mem_singleton]
    constructor
    · rintro ⟨hd, hH, -⟩
      have hlast := hH _ (Or.inr rfl)
      rw [hhy] at hlast
      refine ⟨⟨hd, fun e he => hH e (Or.inl he), fun hs => ?_⟩, hlast⟩
      have hcq := (Finset.mem_filter.1 hcs).2.2 hs
      have h1 : (v.q : ℤ) ∣ C.f d w.1 w.2 := by
        rw [hlast]; exact C.dvd_f_of_inLam _ haL hcq
      exact C.dvd_f_rq_of_inLam d hqp haL hqw h1
    · rintro ⟨⟨hd, hH, -⟩, hval⟩
      refine ⟨hd, fun e he => ?_, fun hs => ?_⟩
      · rcases he with he | rfl
        · exact hH e he
        · rw [hhy]; exact hval
      · subst hs
        exact C.dvd_f_childRes d hpp hpb' (by rw [hval]; exact hpf)
  refine ⟨hsl .one hc, hsl .two hc', fun hXpos hn1 hn2 => ?_⟩
  -- ranges and smoothness from `X_a > 0`
  obtain ⟨⟨-, -, r1lo, r1hi, r1sm⟩, ⟨-, -, r2lo, r2hi, r2sm⟩⟩ :=
    PolyCtx.Xa_pos_range hP hL (D := X.nd v) hj hqb haB hXpos
  have hfac : ∀ x : ℤ, 1 ≤ x → (p : ℤ) ∣ x → p ∈ x.toNat.primeFactors := by
    intro x hx hd
    rw [Nat.mem_primeFactors]
    refine ⟨hpp, ?_, by omega⟩
    have e : x = ((x.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
    rw [e] at hd; exact Int.natCast_dvd_natCast.1 hd
  -- `p ≤ y_{s,a}` on its side `s = ι'`, so `¬E_sk(a)` excludes the bad primes
  have hbad : (p ∈ C.P.Qexc ∨ (p : ℤ) ∣ w.2 ∨ p ∣ PolyCtx.Yforb (X.nd v) w ∨
      (¬ (p : ℤ) ∣ w.2 ∧ ¬ C.P.NonSkewed p ((w.1 : ZMod p) * (w.2 : ZMod p)⁻¹).val)) → False := by
    intro h
    apply hN.2
    rcases hι' with h' | h'
    · have hpd' : (p : ℤ) ∣ C.f (X.vec v.ι) w.1 w.2 / v.q := by
        unfold DescCtx.Cside at hpd; rw [if_pos h'] at hpd; exact hpd
      have hpy := r1sm p (hfac _ r1lo hpd')
      exact Or.inl ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hBp, hpy⟩, hpp, h⟩, hpd'⟩
    · have hpd' : (p : ℤ) ∣ C.f (X.vec v.ι.other) w.1 w.2 := by
        unfold DescCtx.Cside at hpd
        rw [if_neg (by rw [h']; exact PolyCtx.Side.other_ne v.ι), h'] at hpd; exact hpd
      have hpy := r2sm p (hfac _ r2lo hpd')
      exact Or.inr (Or.inl ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hBp, hpy⟩, hpp, h⟩, hpd'⟩)
  -- no cross-divisibility: `p ∤ f_{ι'′}(a)`
  have hcross : ¬ (p : ℤ) ∣ C.f (X.vec ι'.other) w.1 w.2 := by
    intro h2
    apply hN.2
    right; right
    rcases hι' with rfl | rfl
    · exact ⟨p, hpp, hBp, hpY, hpf, h2⟩
    · rw [Side.other_other] at h2; exact ⟨p, hpp, hBp, hpY, h2, hpf⟩
  -- buckets
  obtain ⟨j', hj', hj'J, hj'b⟩ := Params.bucket_of_le_ycap hP hL (j := C.P.bucket v.q) hBp hpY
  have hbk := Params.bucket_eq hP hL hj'J hj'b
  -- the values `1 ≤ f_s(a) ≤ N`
  have hSN : (C.P.sqrtHalf : ℤ) ≤ C.N := by
    have : C.P.sqrtHalf ≤ C.P.N := by
      unfold Params.sqrtHalf; exact (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
    exact_mod_cast this
  have hQS : (v.q : ℤ) * C.P.sqrtHalf ≤ C.N := by
    have : v.q * C.P.sqrtHalf ≤ C.P.N :=
      (Nat.mul_le_mul_right _ hqQ).trans (Params.Q0_mul_sqrtHalf_le hP hL)
    exact_mod_cast this
  have hval : ∀ s : Side, 1 ≤ C.f (X.vec s) w.1 w.2 ∧ C.f (X.vec s) w.1 w.2 ≤ C.N := by
    intro s
    rcases Side.eq_or_eq_other s v.ι with rfl | rfl
    · have e := Int.ediv_mul_cancel h5
      have hq1 : (1 : ℤ) ≤ v.q := by have : 1 ≤ v.q := hqp.one_lt.le; exact_mod_cast this
      rw [← e]
      constructor
      · calc (1 : ℤ) = 1 * 1 := by ring
          _ ≤ _ := mul_le_mul r1lo hq1 zero_le_one (by omega)
      · calc C.f (X.vec v.ι) w.1 w.2 / v.q * v.q ≤ (C.P.sqrtHalf : ℤ) * v.q :=
            mul_le_mul_of_nonneg_right r1hi (by omega)
          _ ≤ C.N := by rw [mul_comm]; exact hQS
    · exact ⟨r2lo, r2hi.trans hSN⟩
  have hO : ¬ p ∣ (DescCtx.hy ι'.other (w, X.fs .one w, X.fs .two w)).toNat := by
    rw [hhy]
    intro hd
    apply hcross
    have := (hval ι'.other).1
    rw [← Int.toNat_of_nonneg (by omega : 0 ≤ C.f (X.vec ι'.other) w.1 w.2)]
    exact Int.natCast_dvd_natCast.2 hd
  have hchild := PolyCtx.NodeHyp.child C hNH ι' p w (X.fs .one w) (X.fs .two w) hpp
    (by rw [hbk]; exact hj') (by rw [hbk]; exact hj'J) (by rw [hbk]; exact hj'b)
    (fun h => hbad (Or.inl h))
    (by by_contra hns; exact hbad (Or.inr (Or.inr (Or.inr ⟨hpb', hns⟩))))
    haB hgcd hgN (hval .one) (hval .two) hO (fun h => hbad (Or.inr (Or.inr (Or.inl h))))
  exact ⟨⟨_, _, hchild⟩, hn1, hn2⟩

/-- **Cancel step (clean set)** (Lemma 3.6(4)): at a node satisfying the hypotheses of
Lemma 4.4(1), `A_clean` is a clean set for its ancestor data. -/
theorem lemma_4_6_2_cancel_clean (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      P.CleanSet C.g₀ C.g₁ (v.toND P (fun _ => 0) (fun _ => 0)).anc
        (P.AcleanSet C.g₀ C.g₁ (v.toND P (fun _ => 0) (fun _ => 0)).anc) := by
  obtain ⟨N₁, h1⟩ := lemma_3_6_4_AcleanSet hC
  obtain ⟨N₂, h2⟩ := EvParams.of_eventually (Φ := fun P => LargeN P.N) (by
    filter_upwards [eventually_LargeN] with N hL P hPN _
    subst hPN; exact hL)
  refine ⟨max N₁ N₂, fun P hP hN C hCP hC' _ v hv => ?_⟩
  subst hCP
  have hL := h2 C.P hP (le_trans (le_max_right _ _) hN)
  obtain ⟨⟨pp, jj, hNH⟩, -, -⟩ := hv
  have hA := PolyCtx.NodeHyp.ancestorHyp C hP hL hC' hNH
  exact h1 C.P hP (le_trans (le_max_left _ _) hN) C.g₀ C.g₁ _ hA


/-- **Cancel step (numerics)**: `2(1 + e^{−26(ln ln N)²}) ≤ 3`. -/
theorem lemma_4_6_2_cancel_numeric : EvParams fun P => 2 * (1 + exp (-26 * P.llN ^ 2)) ≤ 3 := by
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_exp_loglog_le (a := 26) (η := 1 / 2) (by norm_num) (by norm_num)]
    with N h P hPN _
  subst hPN; unfold Params.llN; linarith

/-! ### Assembly -/

open Classical in
/-- **Tree step (one telescoping level at a node)** (PDF p. 40): as
`lemma_4_6_2_tree_root_cancel`, at a node satisfying the hypotheses of Lemma 4.4(1), using
`Pr[accept a] ≤ X_a/Z̃_alg ≤ 2X_a/μ_node` on locally good nodes, at most `log₂ N` children on
the two sides together (primes `> B` of two integers `≤ √N/2`), and Lemma 4.4(1) for the first
moments. The slices refine exactly: for an accepted `a` (primitive, `a ∈ Λ_{q,r_q}`, `q ∣ y_ι`)
and a child `k`, `slice v s ∩ {f(a) = y_s} = slice k s` (`q ∣ f(r_q,1)` and `p ∣ f(r_p,1)` follow
from `q ∤ b`, `p ∤ b`). -/
theorem lemma_4_6_2_tree_node_cancel (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      ∀ (φ : TNode → C.Vec → C.Vec → ℝ) (K : ℝ), 0 ≤ K → (∀ k c₁ c₂, 0 ≤ φ k c₁ c₂) →
      (∀ k, C.GoodNode k →
        C.E2 (C.slice k .one) (C.slice k .two) (fun c₁ c₂ => C.core c₁ c₂ * φ k c₁ c₂) ≤ K) →
      C.E2 (C.slice v .one) (C.slice v .two) (fun c₁ c₂ =>
          C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).nodeStep (fun k => φ k c₁ c₂) v) ≤
        3 * logb 2 P.N * K := by
  have H := ((lemma_4_6_2_cancel_acc hC).and lemma_4_6_2_cancel_count).and
    ((lemma_4_6_2_cancel_kid.and (lemma_4_6_2_cancel_clean hC)).and
      ((lemma_4_4_1 hC).and (lemma_4_6_2_cancel_numeric.and
        (show EvParams fun P => 3 ≤ P.N from ⟨3, fun _ _ h => h⟩))))
  refine H.mono fun P _ ⟨⟨hacc, hcnt⟩, ⟨hkid, hcl⟩, h441, hnum, hN3⟩ => ?_
  intro C hCP hHyp hg v hv φ K hK hφ hgood
  subst hCP
  obtain ⟨⟨p, jj, hD⟩, hS1, hS2⟩ := hv
  have hv : C.GoodNode v := ⟨⟨p, jj, hD⟩, hS1, hS2⟩
  set D := v.toND C.P p jj with hDdef
  set A := C.P.AcleanSet C.g₀ C.g₁ (v.toND C.P (fun _ => 0) (fun _ => 0)).anc with hA
  set U1 := C.slice v .one
  set U2 := C.slice v .two
  set Lg := logb 2 (C.P.N : ℝ) with hLg
  have hLg0 : 0 ≤ Lg := Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ C.P.N))
  -- Lemma 4.4(1) at this node
  have hsl := C.slice_eq v p jj hD
  have hSne : (C.sliceS D ∩ C.Bcore).Nonempty ∧ (C.sliceO D ∩ C.Bcore).Nonempty := by
    have hsl1 := hsl.1; have hsl2 := hsl.2
    have hm := Finset.inter_subset_inter_right (u := C.Bcore)
      (Finset.inter_subset_left : C.sliceS D ∩ C.LNBt ⊆ C.sliceS D)
    have hm' := Finset.inter_subset_inter_right (u := C.Bcore)
      (Finset.inter_subset_left : C.sliceO D ∩ C.LNBt ⊆ C.sliceO D)
    cases hι : v.ι with
    | one =>
      rw [hι] at hsl1 hsl2
      have h1 : (C.sliceS D ∩ C.LNBt ∩ C.Bcore).Nonempty := by rw [← hsl1]; exact hS1
      have h2 : (C.sliceO D ∩ C.LNBt ∩ C.Bcore).Nonempty := by rw [← hsl2]; exact hS2
      exact ⟨h1.mono hm, h2.mono hm'⟩
    | two =>
      rw [hι] at hsl1 hsl2
      have h1 : (C.sliceS D ∩ C.LNBt ∩ C.Bcore).Nonempty := by rw [← hsl1]; exact hS2
      have h2 : (C.sliceO D ∩ C.LNBt ∩ C.Bcore).Nonempty := by rw [← hsl2]; exact hS1
      exact ⟨h1.mono hm, h2.mono hm'⟩
  have hclean : C.P.CleanSet C.g₀ C.g₁ D.anc A := hcl C rfl hHyp hg v hv
  obtain ⟨hμ, hmom⟩ := h441 C rfl hHyp hg D hD hSne.1 hSne.2 A hclean
  obtain ⟨hfirst, -, -⟩ := hmom true
  simp only [ite_true] at hfirst
  set μ := C.μnode D with hμdef
  have hμpos : 0 < μ := lt_of_lt_of_le (exp_pos _) hμ
  -- the weight `X_a` in the order `(c₁, c₂)`
  let Xw : ℤ × ℤ → C.Vec → C.Vec → ℝ := fun w c c' =>
    C.Xa D w ((DescCtx.mk C c c').vec v.ι) ((DescCtx.mk C c c').vec v.ι.other)
  let Ψ : ℤ × ℤ → C.Vec → C.Vec → ℝ := fun w c c' =>
    if (DescCtx.mk C c c').Nice v w ∧ 0 < Xw w c c' then
      (((DescCtx.mk C c c').kids v w).map fun k => C.core c c' * φ k c c').sum else 0
  have hXw0 : ∀ w c c', 0 ≤ Xw w c c' := fun w c c' => C.Xa_nonneg D w _ _
  have hΨ0 : ∀ w c c', 0 ≤ Ψ w c c' := fun w c c' => by
    simp only [Ψ]; split_ifs
    · exact DescCtx.list_sum_map_nonneg (fun k => mul_nonneg (C.core_nonneg c c') (hφ k c c')) _
    · exact le_rfl
  -- first moments in the order `(c₁, c₂)`
  have hXmom : ∀ w ∈ A, C.E2 U1 U2 (Xw w) ≤ (1 + exp (-26 * C.P.llN ^ 2)) * C.νν D w := by
    intro w hw
    have hf := hfirst w hw
    have hνe : (1 + exp (-26 * C.P.llN ^ 2)) * C.ν1 D w * C.ν2 D w =
        (1 + exp (-26 * C.P.llN ^ 2)) * C.νν D w := by unfold PolyCtx.νν; ring
    rw [hνe] at hf
    have hsl1 := hsl.1; have hsl2 := hsl.2
    cases hι : v.ι with
    | one =>
      rw [hι] at hsl1 hsl2
      have hU1 : U1 = C.sliceS D ∩ C.LNBt := hsl1
      have hU2 : U2 = C.sliceO D ∩ C.LNBt := hsl2
      have hX : Xw w = C.Xa D w := by funext c c'; simp only [Xw, hι]; rfl
      rw [hU1, hU2, hX]; exact hf
    | two =>
      rw [hι] at hsl1 hsl2
      have hU2 : U2 = C.sliceS D ∩ C.LNBt := hsl1
      have hU1 : U1 = C.sliceO D ∩ C.LNBt := hsl2
      have hX : Xw w = fun c c' => C.Xa D w c' c := by funext c c'; simp only [Xw, hι]; rfl
      rw [hU1, hU2, hX, C.E2_swap]; exact hf
  -- Step 1: pointwise bound
  have hpt : ∀ c ∈ U1, ∀ c' ∈ U2,
      C.core c c' * (DescCtx.mk C c c').nodeStep (fun k => φ k c c') v ≤
        ∑ w ∈ A, 2 / μ * (Xw w c c' * Ψ w c c') := by
    intro c hc c' hc'
    set X := DescCtx.mk C c c' with hX
    have hR0 : 0 ≤ ∑ w ∈ A, 2 / μ * (Xw w c c' * Ψ w c c') := Finset.sum_nonneg fun w _ =>
      mul_nonneg (by positivity) (mul_nonneg (hXw0 w c c') (hΨ0 w c c'))
    unfold DescCtx.nodeStep
    by_cases hLG : X.LocGood v
    swap
    · rw [if_neg hLG, mul_zero]; exact hR0
    rw [if_pos hLG, Finset.mul_sum]
    calc _ ≤ ∑ w ∈ C.P.latBox v.q v.rq, (if w ∈ A then 2 / μ * (Xw w c c' * Ψ w c c') else 0) :=
          Finset.sum_le_sum fun w _ => by
            by_cases hN : X.Nice v w
            · have hwA : w ∈ A := hN.1
              rw [if_pos hN, if_pos hwA]
              have ha := hacc C rfl hHyp hg v hv c hc c' hc' hLG w hwA
              have hS0 := DescCtx.list_sum_map_nonneg (fun k => hφ k c c') (X.kids v w)
              have hcs := mul_nonneg (C.core_nonneg c c') hS0
              by_cases hXp : 0 < Xw w c c'
              · have hΨw : Ψ w c c' = C.core c c' * ((X.kids v w).map fun k => φ k c c').sum := by
                  simp only [Ψ, ← hX, if_pos (And.intro hN hXp), List.sum_map_mul_left]
                rw [hΨw]
                have ha' : X.acc v w ≤ 2 / μ * Xw w c c' := by
                  calc X.acc v w ≤ 2 * Xw w c c' / μ := ha
                    _ = 2 / μ * Xw w c c' := by ring
                calc C.core c c' * (X.acc v w * ((X.kids v w).map fun k => φ k c c').sum)
                    = X.acc v w * (C.core c c' * ((X.kids v w).map fun k => φ k c c').sum) := by
                      ring
                  _ ≤ 2 / μ * Xw w c c' * (C.core c c' *
                      ((X.kids v w).map fun k => φ k c c').sum) :=
                      mul_le_mul_of_nonneg_right ha' hcs
                  _ = _ := by ring
              · -- `X_a = 0`: `a` is never accepted
                have h0 : Xw w c c' = 0 := le_antisymm (not_lt.1 hXp) (hXw0 w c c')
                have hle : X.acc v w ≤ 0 := by
                  calc X.acc v w ≤ 2 * Xw w c c' / μ := ha
                    _ = 0 := by rw [h0, mul_zero, zero_div]
                have hacc0 : X.acc v w = 0 := le_antisymm hle (X.acc_nonneg v w)
                rw [hacc0, zero_mul, mul_zero]
                exact mul_nonneg (by positivity) (mul_nonneg (hXw0 w c c') (hΨ0 w c c'))
            · rw [if_neg hN, mul_zero, mul_zero]
              split_ifs
              · exact mul_nonneg (by positivity) (mul_nonneg (hXw0 w c c') (hΨ0 w c c'))
              · exact le_rfl
      _ = ∑ w ∈ C.P.latBox v.q v.rq ∩ A, 2 / μ * (Xw w c c' * Ψ w c c') := Finset.sum_ite_mem _ _ _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun w _ _ =>
          mul_nonneg (by positivity) (mul_nonneg (hXw0 w c c') (hΨ0 w c c'))
  -- Step 3: conditioning on `(f(a), f'(a))`
  have htower : ∀ w ∈ A, C.E2 U1 U2 (fun c c' => Xw w c c' * Ψ w c c') ≤
      (Lg * K) * C.E2 U1 U2 (Xw w) := by
    intro w hw
    refine C.E2_tower U1 U2 (fun d => C.f d w.1 w.2) (Xw w) (Ψ w) (Lg * K)
      (fun c _ c' _ => hXw0 w c c') ?_ ?_
    · intro c _ c' _ d _ d' _ h1 h2
      simp only [Xw]
      have hs : ∀ s, C.f ((DescCtx.mk C d d').vec s) w.1 w.2 =
          C.f ((DescCtx.mk C c c').vec s) w.1 w.2 := fun s => by cases s <;> assumption
      exact C.Xa_congr D w (hs _) (hs _)
    · intro c hc c' hc'
      set X := DescCtx.mk C c c' with hX
      set F1 := U1.filter fun d => C.f d w.1 w.2 = C.f c w.1 w.2
      set F2 := U2.filter fun d => C.f d w.1 w.2 = C.f c' w.1 w.2
      have hfs : ∀ d ∈ F1, ∀ d' ∈ F2, ∀ s, (DescCtx.mk C d d').fs s w = X.fs s w := by
        intro d hd d' hd' s
        cases s
        · exact (Finset.mem_filter.1 hd).2
        · exact (Finset.mem_filter.1 hd').2
      have hcond : ∀ d ∈ F1, ∀ d' ∈ F2,
          ((DescCtx.mk C d d').Nice v w ∧ 0 < Xw w d d') ↔ (X.Nice v w ∧ 0 < Xw w c c') := by
        intro d hd d' hd'
        have hn := DescCtx.nice_congr (X := DescCtx.mk C d d') (X' := X) rfl v w (hfs d hd d' hd')
        have hs : ∀ s, C.f ((DescCtx.mk C d d').vec s) w.1 w.2 =
            C.f ((DescCtx.mk C c c').vec s) w.1 w.2 := fun s => hfs d hd d' hd' s
        have hx : Xw w d d' = Xw w c c' := C.Xa_congr D w (hs _) (hs _)
        rw [hn, hx]
      by_cases hN : X.Nice v w ∧ 0 < Xw w c c'
      · have hle : C.E2 F1 F2 (Ψ w) ≤ C.E2 F1 F2 (fun d d' =>
            ((X.kids v w).map fun k => C.core d d' * φ k d d').sum) := by
          refine C.E2_mono fun d hd d' hd' => le_of_eq ?_
          have hk := DescCtx.kids_congr (X := DescCtx.mk C d d') (X' := X) rfl v w (hfs d hd d' hd')
          simp only [Ψ, hk, if_pos ((hcond d hd d' hd').2 hN)]
        refine hle.trans ?_
        rw [C.E2_list_sum]
        have hk : ∀ k ∈ X.kids v w,
            C.E2 F1 F2 (fun d d' => C.core d d' * φ k d d') ≤ K := by
          intro k hk
          obtain ⟨e1, e2, hgk⟩ := hkid C rfl hHyp hg v hv c hc c' hc' w hw hN.1 k hk
          by_cases hn1 : (C.slice k .one ∩ C.Bcore).Nonempty
          · by_cases hn2 : (C.slice k .two ∩ C.Bcore).Nonempty
            · have := hgood k (hgk hN.2 hn1 hn2)
              rw [e1, e2] at this; exact this
            · refine (C.E2_mono fun d _ d' hd' =>
                ?_).trans (le_of_eq (C.E2_zero_fun F1 F2)) |>.trans hK
              have : d' ∉ C.Bcore := fun hb => hn2 ⟨d', Finset.mem_inter.2 ⟨e2 ▸ hd', hb⟩⟩
              simp [PolyCtx.core, this]
          · refine (C.E2_mono fun d hd d' _ =>
              ?_).trans (le_of_eq (C.E2_zero_fun F1 F2)) |>.trans hK
            have : d ∉ C.Bcore := fun hb => hn1 ⟨d, Finset.mem_inter.2 ⟨e1 ▸ hd, hb⟩⟩
            simp [PolyCtx.core, this]
        have hlen := hcnt C rfl hHyp hg v hv c hc c' hc' w hw
        have hsum : ∀ l : List TNode, (∀ k ∈ l, C.E2 F1 F2 (fun d d' => C.core d d' * φ k d d') ≤
            K) →
            (l.map fun k => C.E2 F1 F2 (fun d d' => C.core d d' * φ k d d')).sum ≤
                l.length * K := by
          intro l hl
          induction l with
          | nil => simp
          | cons k l ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
            have := hl k List.mem_cons_self
            have := ih fun k' hk' => hl k' (List.mem_cons_of_mem _ hk')
            linarith
        calc _ ≤ ((X.kids v w).length : ℝ) * K := hsum _ hk
          _ ≤ Lg * K := mul_le_mul_of_nonneg_right hlen hK
      · refine (C.E2_mono fun d hd d' hd' => ?_).trans
          ((le_of_eq (C.E2_zero_fun F1 F2)).trans (mul_nonneg hLg0 hK))
        have hn : ¬ ((DescCtx.mk C d d').Nice v w ∧ 0 < Xw w d d') :=
          fun h => hN ((hcond d hd d' hd').1 h)
        simp only [Ψ, if_neg hn, le_refl]
  -- assembly
  have hνsum := C.sum_νν_le hclean
  have hνnn : ∀ w, 0 ≤ C.νν D w := fun w => C.νν_nonneg D w
  set e := exp (-26 * C.P.llN ^ 2)
  calc C.E2 U1 U2 (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).nodeStep (fun k => φ k c₁ c₂) v)
      ≤ C.E2 U1 U2 (fun c c' => ∑ w ∈ A, 2 / μ * (Xw w c c' * Ψ w c c')) := C.E2_mono hpt
    _ = ∑ w ∈ A, 2 / μ * C.E2 U1 U2 (fun c c' => Xw w c c' * Ψ w c c') := by
        rw [C.E2_sum]
        exact Finset.sum_congr rfl fun w _ => C.E2_const_mul _ _ _ _
    _ ≤ ∑ w ∈ A, 2 / μ * ((Lg * K) * ((1 + e) * C.νν D w)) :=
        Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left
          ((htower w hw).trans (mul_le_mul_of_nonneg_left (hXmom w hw) (mul_nonneg hLg0 hK)))
          (by positivity)
    _ = 2 * (1 + e) * (Lg * K) / μ * ∑ w ∈ A, C.νν D w := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by ring
    _ ≤ 2 * (1 + e) * (Lg * K) / μ * μ :=
        mul_le_mul_of_nonneg_left hνsum (by positivity)
    _ = 2 * (1 + e) * (Lg * K) := by field_simp
    _ ≤ 3 * (Lg * K) := mul_le_mul_of_nonneg_right hnum (mul_nonneg hLg0 hK)
    _ = 3 * logb 2 C.P.N * K := by ring

end IntegerFactorization
