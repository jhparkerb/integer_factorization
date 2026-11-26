import IntegerFactorization.Sec6.Lemma46Tree

/-!
# Lemma 4.6(2), one telescoping level at a node (`paper.txt:3319–3360`) — `tree_node_cancel`

`lemma_4_6_2_tree_node_cancel` is proved from Lemma 4.4(1) (first moments, `μ_node > 0`) and four
steps:
* `cancel_acc`: on a locally good node, `Pr[accept a] ≤ X_a / Z̃_clean ≤ 2X_a/μ_node`;
* `cancel_count`: at most `log₂ N` candidate children;
* `cancel_kid`: child slices are the parent's slices cut by `f(a) = y`, and a child whose slices
  meet `B̃_core` satisfies the hypotheses of Lemma 4.4(1);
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
    C.E2 U U' (fun c c' => (l.map fun k => F k c c').sum) = (l.map fun k => C.E2 U U' (F k)).sum := by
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
    (DescCtx.mk C c c').fs .one w = C.f c w.1 w.2 ∧ (DescCtx.mk C c c').fs .two w = C.f c' w.1 w.2 :=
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
        ∀ t : Fin v.H.length, C.f c (v.H[t]).1.1 (v.H[t]).1.2 = ((DescCtx.hy s v.H[t]).toNat : ℤ) := by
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

/-! ### Skeleton steps (Pass 1, D9) -/

/-- **Cancel step (acceptance probability)** (`paper.txt:3325–3330`): at a locally good node,
for `a ∈ A_clean`, `Pr[AlgNode accepts a] ≤ X_a / Z̃_alg ≤ X_a / Z̃_clean ≤ 2X_a/μ_node`. Each trial
draws `a` uniformly from `Λ_{q,r_q} ∩ B_q` and accepts with probability `X_a` exactly when `a`
passes the filters; on the slices every `a ∈ A_clean` passes them (`q ∣ f_ι(a)` from
`q ∣ f(r_q,1)`, the range guards for `N ≥ N₀`, `A_clean ⊆ A_alg`). -/
theorem lemma_4_6_2_cancel_acc : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      ∀ c ∈ C.slice v .one, ∀ c' ∈ C.slice v .two, (DescCtx.mk C c c').LocGood v →
      ∀ w ∈ (DescCtx.mk C c c').aclean v,
        (DescCtx.mk C c c').acc v w ≤
          2 * C.Xa ((DescCtx.mk C c c').nd v) w ((DescCtx.mk C c c').vec v.ι)
            ((DescCtx.mk C c c').vec v.ι.other) / C.μnode ((DescCtx.mk C c c').nd v) := by
  sorry

/-- **Cancel step (child count)** (`paper.txt:3348–3352`): the candidate children are primes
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


/-- **Cancel step (children)** (`paper.txt:3336–3352`): for a nice pick `a ∈ A_clean` and a
candidate child `k`, the child's slices are the parent's slices cut by `f(a) = y`
(`q ∣ f(r_q,1)` and `p ∣ f(r_p,1)` follow from `q ∤ b`, `p ∤ b`, `a ∈ Λ_{q,r_q}`), and if they
meet `B̃_core`, the child satisfies the hypotheses of Lemma 4.4(1) ("every candidate child is
valid": `E_sk(a)` excludes the forbidden primes, skewed and exceptional primes). -/
theorem lemma_4_6_2_cancel_kid : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      ∀ c ∈ C.slice v .one, ∀ c' ∈ C.slice v .two, ∀ w ∈ (DescCtx.mk C c c').aclean v,
      (DescCtx.mk C c c').Nice v w → ∀ k ∈ (DescCtx.mk C c c').kids v w,
        C.slice k .one = (C.slice v .one).filter (fun d => C.f d w.1 w.2 = C.f c w.1 w.2) ∧
        C.slice k .two = (C.slice v .two).filter (fun d => C.f d w.1 w.2 = C.f c' w.1 w.2) ∧
        ((C.slice k .one ∩ C.Bcore).Nonempty → (C.slice k .two ∩ C.Bcore).Nonempty →
          C.GoodNode k) := by
  sorry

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
/-- **Tree step (one telescoping level at a node)** (`paper.txt:3348–3360`): as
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
  have H := (lemma_4_6_2_cancel_acc.and lemma_4_6_2_cancel_count).and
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
    if (DescCtx.mk C c c').Nice v w then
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
              have hΨw : Ψ w c c' = C.core c c' * ((X.kids v w).map fun k => φ k c c').sum := by
                simp only [Ψ, ← hX, if_pos hN, List.sum_map_mul_left]
              rw [hΨw]
              have hcs := mul_nonneg (C.core_nonneg c c') hS0
              have ha' : X.acc v w ≤ 2 / μ * Xw w c c' := by
                calc X.acc v w ≤ 2 * Xw w c c' / μ := ha
                  _ = 2 / μ * Xw w c c' := by ring
              calc C.core c c' * (X.acc v w * ((X.kids v w).map fun k => φ k c c').sum)
                  = X.acc v w * (C.core c c' * ((X.kids v w).map fun k => φ k c c').sum) := by ring
                _ ≤ 2 / μ * Xw w c c' * (C.core c c' * ((X.kids v w).map fun k => φ k c c').sum) :=
                    mul_le_mul_of_nonneg_right ha' hcs
                _ = _ := by ring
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
      by_cases hN : X.Nice v w
      · have hle : C.E2 F1 F2 (Ψ w) ≤ C.E2 F1 F2 (fun d d' =>
            ((X.kids v w).map fun k => C.core d d' * φ k d d').sum) := by
          refine C.E2_mono fun d hd d' hd' => le_of_eq ?_
          have hk := DescCtx.kids_congr (X := DescCtx.mk C d d') (X' := X) rfl v w (hfs d hd d' hd')
          have hn := DescCtx.nice_congr (X := DescCtx.mk C d d') (X' := X) rfl v w (hfs d hd d' hd')
          simp only [Ψ, hk, if_pos (hn.2 hN)]
        refine hle.trans ?_
        rw [C.E2_list_sum]
        have hk : ∀ k ∈ X.kids v w,
            C.E2 F1 F2 (fun d d' => C.core d d' * φ k d d') ≤ K := by
          intro k hk
          obtain ⟨e1, e2, hgk⟩ := hkid C rfl hHyp hg v hv c hc c' hc' w hw hN k hk
          by_cases hn1 : (C.slice k .one ∩ C.Bcore).Nonempty
          · by_cases hn2 : (C.slice k .two ∩ C.Bcore).Nonempty
            · have := hgood k (hgk hn1 hn2)
              rw [e1, e2] at this; exact this
            · refine (C.E2_mono fun d _ d' hd' => ?_).trans (le_of_eq (C.E2_zero_fun F1 F2)) |>.trans hK
              have : d' ∉ C.Bcore := fun hb => hn2 ⟨d', Finset.mem_inter.2 ⟨e2 ▸ hd', hb⟩⟩
              simp [PolyCtx.core, this]
          · refine (C.E2_mono fun d hd d' _ => ?_).trans (le_of_eq (C.E2_zero_fun F1 F2)) |>.trans hK
            have : d ∉ C.Bcore := fun hb => hn1 ⟨d, Finset.mem_inter.2 ⟨e1 ▸ hd, hb⟩⟩
            simp [PolyCtx.core, this]
        have hlen := hcnt C rfl hHyp hg v hv c hc c' hc' w hw
        have hsum : ∀ l : List TNode, (∀ k ∈ l, C.E2 F1 F2 (fun d d' => C.core d d' * φ k d d') ≤ K) →
            (l.map fun k => C.E2 F1 F2 (fun d d' => C.core d d' * φ k d d')).sum ≤ l.length * K := by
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
        have hn := DescCtx.nice_congr (X := DescCtx.mk C d d') (X' := X) rfl v w (hfs d hd d' hd')
        simp only [Ψ, if_neg (fun h => hN (hn.1 h)), le_refl]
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

/-! ### Assembly of the path telescoping -/

/-- **L4.6(2) step (path telescoping)** (`paper.txt:3313–3364`): for `q₀ ∈ Q₀(g₀,g₁)`, on
`B̃²_core ∩ {q₀ ∤ c_{1,d}c_{2,d}}` (and `gcd(c_{1,d}c_{2,d},N) = 1`), `DescentTree(q₀) = FAIL`
forces a failure at some node `r ≤ r_max` of a valid chain (local goodness, timeout,
`a* ∉ A_clean`, `E_sk`, or cross-divisibility at the root), each of conditional probability
`≤ 2e^{−25(ln ln N)²}` by Lemma 4.4(1),(2), Lemma 3.6(4), Lemma 4.2(2),(4); telescoping backwards
with `≤ log₂N` candidate children and the smoothness-cancelling bound `< 3` gives
`∑_{r=0}^{r_max} (3 log₂N)^r · 2e^{−25(ln ln N)²}`, `r_max = ⌊(J−1)/2⌋ + 1`. -/
theorem lemma_4_6_2_step_tree (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      C.E2 C.LNBt C.LNBt (C.treeFail q₀) ≤
        ∑ r ∈ Finset.range ((P.J - 1) / 2 + 2),
          (3 * logb 2 P.N) ^ r * (2 * exp (-25 * P.llN ^ 2)) := by
  have H := (lemma_4_6_2_tree_local.and (lemma_4_6_2_tree_root_bad hC)).and
    (((lemma_4_6_2_tree_node_bad hC).and (lemma_4_6_2_tree_root_cancel hC)).and
      ((lemma_4_6_2_tree_node_cancel hC).and
        (show EvParams fun P => 3 ≤ P.N from ⟨3, fun _ _ h => h⟩)))
  refine H.mono fun P _ ⟨⟨hloc, hrb⟩, ⟨hnb, hrc⟩, hnc, hN⟩ => ?_
  intro C hCP hHyp hg q₀ hq₀
  subst hCP
  set K0 := 2 * exp (-25 * C.P.llN ^ 2) with hK0
  set L := 3 * logb 2 (C.P.N : ℝ) with hL
  have hK0n : 0 ≤ K0 := by positivity
  have hLn : 0 ≤ L := mul_nonneg (by norm_num)
    (Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ C.P.N)))
  -- depth induction below a good node
  have claim : ∀ r, ∀ v, C.GoodNode v →
      C.E2 (C.slice v .one) (C.slice v .two)
        (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).badSum r v) ≤ L ^ r * K0 := by
    intro r
    induction r with
    | zero =>
      intro v hv
      simpa [DescCtx.badSum] using hnb C rfl hHyp hg v hv
    | succ r ih =>
      intro v hv
      have := hnc C rfl hHyp hg v hv (fun k c₁ c₂ => (DescCtx.mk C c₁ c₂).badSum r k)
        (L ^ r * K0) (by positivity) (fun k c₁ c₂ => DescCtx.badSum_nonneg _ r k) ih
      simp only [DescCtx.badSum]
      calc _ ≤ L * (L ^ r * K0) := this
        _ = L ^ (r + 1) * K0 := by ring
  have hroot : ∀ r, C.E2 C.LNBt C.LNBt
      (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSum q₀ r) ≤ L ^ r * K0 := by
    intro r
    cases r with
    | zero => simpa [DescCtx.rootSum] using hrb C rfl hHyp hg q₀ hq₀
    | succ r =>
      have := hrc C rfl hHyp hg q₀ hq₀ (fun k c₁ c₂ => (DescCtx.mk C c₁ c₂).badSum r k)
        (L ^ r * K0) (by positivity) (fun k c₁ c₂ => DescCtx.badSum_nonneg _ r k) (claim r)
      simp only [DescCtx.rootSum]
      calc _ ≤ L * (L ^ r * K0) := this
        _ = L ^ (r + 1) * K0 := by ring
  calc C.E2 C.LNBt C.LNBt (C.treeFail q₀)
      ≤ C.E2 C.LNBt C.LNBt (fun c₁ c₂ => ∑ r ∈ Finset.range ((C.P.J - 1) / 2 + 2),
          C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSum q₀ r) := by
        refine C.E2_mono fun c₁ h₁ c₂ h₂ => ?_
        unfold PolyCtx.treeFail
        split_ifs with hc
        · obtain ⟨hb₁, hb₂, hq, hgcd⟩ := hc
          have hcore : C.core c₁ c₂ = 1 := by unfold PolyCtx.core; simp [hb₁, hb₂]
          simp only [hcore, one_mul]
          exact hloc C rfl hHyp hg q₀ hq₀ c₁ h₁ c₂ h₂ hq hgcd
        · exact Finset.sum_nonneg fun r _ =>
            mul_nonneg (C.core_nonneg c₁ c₂) (DescCtx.rootSum_nonneg _ q₀ r)
    _ = ∑ r ∈ Finset.range ((C.P.J - 1) / 2 + 2), C.E2 C.LNBt C.LNBt
          (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSum q₀ r) :=
        C.E2_sum _ _ _ (fun r c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootSum q₀ r)
    _ ≤ _ := Finset.sum_le_sum fun r _ => by
        have := hroot r
        simp only [hL, hK0] at this
        exact this

end IntegerFactorization
