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
  sorry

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
  sorry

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
