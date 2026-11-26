import IntegerFactorization.Sec6.Descent
import IntegerFactorization.Sec4.Lemma442
import IntegerFactorization.Sec3.Lemma364

/-!
# Lemma 4.6(2), path telescoping (`paper.txt:3313–3364`) — the step `lemma_4_6_2_step_tree`

The descent tree of Definition 4.5 is analysed through a *relaxed* tree (`paper.txt:3348–3352`):
the candidate children of a node are taken without the filter `p ∤ c_{s,d}`, so that they are a
deterministic function of `(a*_t, f₁(a*_t), f₂(a*_t))`.

For fixed `(c̃⁽¹⁾, c̃⁽²⁾)` (a `DescCtx`) and a node `v`:
* `nodeBad v` is the probability that the node goes *bad*: it is not locally good, its entry
  checks fail, its trial loop fails, or it accepts an `a*` that is not *nice* (`a* ∉ A_clean`,
  or `E_sk(a*)`); at the root, `E_sk^{(0)}(a*₀)`, `a*₀ ∉ R_{q₀}`, or cross-divisibility.
* `nodeStep ψ v = 1_{locally good} ∑_a Pr[accept a] 1_{a nice} ∑_{children k} ψ(k)`.
* `badSum r v` (depth `r` below `v`): `badSum 0 = nodeBad`, `badSum (r+1) = nodeStep (badSum r)`;
  `rootSum` is the same at the root.

Steps (Pass 1, D9; each sorried with its paper reference):
* `tree_local` (failure localization): `Pr[DescentTree(q₀) = FAIL] ≤ ∑_{r ≤ r_max} rootSum r`;
  a statement about the program (union bound over `seqList`, depth `≤ r_max`).
* `tree_node_bad`, `tree_root_bad` (Lemma 4.4(1),(2), Lemma 3.6(4), Lemma 4.2(2),(4)): on the
  history slices, `E[1_{B̃²_core} nodeBad] ≤ 2e^{−25(ln ln N)²}`.
* `tree_node_cancel`, `tree_root_cancel` (tower property, `Pr[accept a] ≤ 2X_a/μ` on locally good
  nodes, `≤ log₂ N` candidate children, smoothness-cancelling bound `< 3`): one level of the
  backward telescoping costs a factor `3 log₂ N`.

The assembly `lemma_4_6_2_step_tree` (induction on the depth) is proved.
-/

namespace IntegerFactorization

open Real Polynomial

/-- A node of the relaxed descent tree: side `ι`, special prime `q`, residue `r_q`, history
`H = ((a*_t, y*_{t,1}, y*_{t,2}))_t`. -/
structure TNode where
  ι : Side
  q : ℕ
  rq : ℕ
  H : List HEntry

/-- The `NodeData` of Lemma 4.4(1) for a node, with ancestor primes `p` and buckets `jj`. -/
noncomputable def TNode.toND (P : Params) (v : TNode) (p jj : Fin v.H.length → ℕ) : NodeData where
  j := P.bucket v.q
  q := v.q
  rq := v.rq
  r := v.H.length
  astar t := (v.H[t]).1
  yS t := (DescCtx.hy v.ι v.H[t]).toNat
  yO t := (DescCtx.hy v.ι.other v.H[t]).toNat
  p := p
  jj := jj

namespace PolyCtx

variable (C : PolyCtx)

open Classical in
/-- The history slice of side `s` at node `v`: `c̃ ∈ L̃_N ∩ B̃` with `f_{c̃}(a*_t) = y*_{t,s}` for
all `t`, and `f_{c̃}(r_q, 1) ≡ 0 (mod q)` on the special side `s = ι`. -/
noncomputable def slice (v : TNode) (s : Side) : Finset C.Vec :=
  C.LNBt.filter fun c => (∀ e ∈ v.H, C.f c e.1.1 e.1.2 = DescCtx.hy s e) ∧
    (s = v.ι → (v.q : ℤ) ∣ C.f c v.rq 1)

/-- A node satisfying the hypotheses of Lemma 4.4(1), with both slices meeting `B̃_core`. -/
def GoodNode (v : TNode) : Prop :=
  (∃ p jj : Fin v.H.length → ℕ, C.NodeHyp (v.toND C.P p jj)) ∧
    (C.slice v .one ∩ C.Bcore).Nonempty ∧ (C.slice v .two ∩ C.Bcore).Nonempty

open Classical in
/-- `1_{B̃²_core}(c̃⁽¹⁾, c̃⁽²⁾)`. -/
noncomputable def core (c₁ c₂ : C.Vec) : ℝ := if c₁ ∈ C.Bcore ∧ c₂ ∈ C.Bcore then 1 else 0

theorem core_nonneg (c₁ c₂ : C.Vec) : 0 ≤ C.core c₁ c₂ := by
  unfold core; split_ifs <;> norm_num

end PolyCtx

namespace DescCtx

variable (X : DescCtx)

/-! ### Algebraic nodes -/

/-- The `NodeData` of a node (ancestor primes and buckets are not used by `E_sk`, `A_clean`). -/
noncomputable def nd (v : TNode) : NodeData := v.toND X.C.P (fun _ => 0) (fun _ => 0)

/-- The trial loop of `AlgNode` at `v`. -/
noncomputable def trialOut (v : TNode) : Dist (DOut (ℤ × ℤ)) :=
  trialLoop (X.C.P.Ttry v.q 2) (X.nodeTrial v.ι (X.C.P.bucket v.q) v.q v.rq v.H)

/-- `Pr[AlgNode(v) accepts a]`. -/
noncomputable def acc (v : TNode) (w : ℤ × ℤ) : ℝ := (X.trialOut v).prob fun o => o = .ok w

/-- `A_clean` at `v` (Lemma 3.6(4)). -/
noncomputable def aclean (v : TNode) : Finset (ℤ × ℤ) :=
  X.C.P.AcleanSet X.C.g₀ X.C.g₁ (X.nd v).anc

/-- Local goodness: `Z̃_clean ≥ μ_node(q)/2`. -/
def LocGood (v : TNode) : Prop :=
  X.C.μnode (X.nd v) / 2 ≤ X.C.Zclean (X.nd v) (X.aclean v) (X.vec v.ι) (X.vec v.ι.other)

open Classical in
/-- The relaxed candidate children of `v` after accepting `a = (a, b)`: primes `p ∈ (B, y(j)]`
with `p ∤ b` and `v_p(C_s)` odd, without the filter `p ∤ c_{s,d}`. (`p ∤ b` holds for the
children of the program, since `p ∣ f_s(a, b)`, `gcd(a, b) = 1`, `p ∤ c_{s,d}`; it makes
`f_{c̃}(r_p, 1) ≡ 0 (mod p)` automatic on the slice.) -/
noncomputable def kids (v : TNode) (w : ℤ × ℤ) : List TNode :=
  if X.C.P.bucket v.q + 3 ≤ X.C.P.J then
    let H' := v.H ++ [(w, X.fs .one w, X.fs .two w)]
    let ps : Side → List ℕ := fun s =>
      (childPrimes (X.Cside v.ι v.q w s) X.C.P.B (X.C.P.ycap (X.C.P.bucket v.q)) 1).filter
        fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2
    ((ps v.ι).map fun p => (⟨v.ι, p, childRes p w, H'⟩ : TNode)) ++
      ((ps v.ι.other).map fun p => (⟨v.ι.other, p, childRes p w, H'⟩ : TNode))
  else []

/-- A nice pick: `a ∈ A_clean` without `E_sk(a)`. -/
def Nice (v : TNode) (w : ℤ × ℤ) : Prop :=
  w ∈ X.aclean v ∧ ¬ X.C.Esk (X.nd v) w (X.vec v.ι) (X.vec v.ι.other)

open Classical in
/-- Probability that node `v` goes bad. -/
noncomputable def nodeBad (v : TNode) : ℝ :=
  if X.LocGood v then
    ((if Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H then 1 else 0) +
      (X.trialOut v).prob (fun o => o = .fail)) +
      ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w * (if X.Nice v w then 0 else 1)
  else 1

open Classical in
/-- One level of the relaxed tree below `v`, weighted by `ψ` on the children. -/
noncomputable def nodeStep (ψ : TNode → ℝ) (v : TNode) : ℝ :=
  if X.LocGood v then
    ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w * (if X.Nice v w then ((X.kids v w).map ψ).sum else 0)
  else 0

/-- Weighted failure mass at depth `r` below `v`. -/
noncomputable def badSum : ℕ → TNode → ℝ
  | 0, v => X.nodeBad v
  | r + 1, v => X.nodeStep (badSum r) v

/-! ### The root -/

/-- The trial loop of the root step. -/
noncomputable def rootOut (q₀ : ℕ) : Dist (DOut ((ℤ × ℤ) × ℤ)) :=
  trialLoop (X.C.P.Ttry q₀ 2.75) (X.rootTrial q₀)

/-- `Pr[the root accepts a₀]`. -/
noncomputable def accRoot (q₀ : ℕ) (w : ℤ × ℤ) : ℝ :=
  (X.rootOut q₀).prob fun o => ∃ n, o = .ok (w, n)

/-- Local goodness at the root: `∑_{a₀ ∈ R_{q₀}} X_{a₀}^{(0)} ≥ μ_root(q₀)/2`. -/
def LocGoodRoot (q₀ : ℕ) : Prop := X.C.μroot q₀ / 2 ≤ X.C.Zroot q₀ X.c₁

open Classical in
/-- The relaxed candidate children of the root after accepting `a₀ = (a₀, b₀)` (`p ∤ b₀`, no
filter `p ∤ c_{1,d}`). -/
noncomputable def rootKids (w : ℤ × ℤ) : List TNode :=
  ((childPrimes (X.fs .one w) X.C.P.B (X.C.P.Y 2) 1).filter fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2).map
    fun p => ⟨.one, p, childRes p w, [(w, X.fs .one w, X.fs .two w)]⟩

/-- A nice root pick: `a₀ ∈ R_{q₀}`, no `E_sk^{(0)}(a₀)`, and no `p₁ ∈ (B, Y₂]`, `p₁ ∤ b₀`,
dividing `gcd(f₁(a₀), f₂(a₀))`. -/
def NiceRoot (q₀ : ℕ) (w : ℤ × ℤ) : Prop :=
  w ∈ X.C.P.Rq0 X.C.g₀ X.C.g₁ q₀ ∧ ¬ X.C.Esk0 w X.c₁ ∧
    ∀ p : ℕ, p.Prime → X.C.P.B < p → p ≤ X.C.P.Y 2 → ¬ (p : ℤ) ∣ w.2 →
      ¬ ((p : ℤ) ∣ X.fs .one w ∧ (p : ℤ) ∣ X.fs .two w)

open Classical in
/-- Probability that the root goes bad. -/
noncomputable def rootBad (q₀ : ℕ) : ℝ :=
  if X.LocGoodRoot q₀ then
    ((if X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) then 0 else 1) +
      (X.rootOut q₀).prob (fun o => o = .fail)) +
      ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
        X.accRoot q₀ w * (if X.NiceRoot q₀ w then 0 else 1)
  else 1

open Classical in
/-- One level of the relaxed tree below the root, weighted by `ψ` on the children. -/
noncomputable def rootStep (q₀ : ℕ) (ψ : TNode → ℝ) : ℝ :=
  if X.LocGoodRoot q₀ then
    ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
      X.accRoot q₀ w * (if X.NiceRoot q₀ w then ((X.rootKids w).map ψ).sum else 0)
  else 0

/-- Weighted failure mass at depth `r` below the root. -/
noncomputable def rootSum (q₀ : ℕ) : ℕ → ℝ
  | 0 => X.rootBad q₀
  | r + 1 => X.rootStep q₀ (X.badSum r)

/-! ### Nonnegativity -/

theorem acc_nonneg (v : TNode) (w : ℤ × ℤ) : 0 ≤ X.acc v w :=
  Dist.prob_nonneg (valid_trialLoop _ (X.valid_nodeTrial _ _ _ _ _)).1 _

theorem accRoot_nonneg (q₀ : ℕ) (w : ℤ × ℤ) : 0 ≤ X.accRoot q₀ w :=
  Dist.prob_nonneg (valid_trialLoop _ (X.valid_rootTrial _)).1 _

theorem list_sum_map_nonneg {ψ : TNode → ℝ} (hψ : ∀ k, 0 ≤ ψ k) (l : List TNode) :
    0 ≤ (l.map ψ).sum :=
  List.sum_nonneg fun x hx => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    exact hψ k

theorem nodeBad_nonneg (v : TNode) : 0 ≤ X.nodeBad v := by
  classical
  unfold nodeBad
  by_cases hg : X.LocGood v
  · rw [if_pos hg]
    have h1 : 0 ≤ (X.trialOut v).prob (fun o => o = .fail) :=
      Dist.prob_nonneg (valid_trialLoop _ (X.valid_nodeTrial _ _ _ _ _)).1 _
    have h2 : 0 ≤ ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w * (if X.Nice v w then 0 else 1) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (X.acc_nonneg v w) (by split_ifs <;> norm_num)
    have h3 : (0 : ℝ) ≤ if Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H
        then 1 else 0 := by split_ifs <;> norm_num
    linarith
  · rw [if_neg hg]; norm_num

theorem nodeStep_nonneg {ψ : TNode → ℝ} (hψ : ∀ k, 0 ≤ ψ k) (v : TNode) :
    0 ≤ X.nodeStep ψ v := by
  classical
  unfold nodeStep
  split_ifs
  · exact Finset.sum_nonneg fun w _ => mul_nonneg (X.acc_nonneg v w)
      (by split_ifs; exacts [list_sum_map_nonneg hψ _, le_rfl])
  · exact le_rfl

theorem badSum_nonneg : ∀ r v, 0 ≤ X.badSum r v
  | 0, v => X.nodeBad_nonneg v
  | r + 1, v => X.nodeStep_nonneg (badSum_nonneg r) v

theorem rootBad_nonneg (q₀ : ℕ) : 0 ≤ X.rootBad q₀ := by
  classical
  unfold rootBad
  by_cases hg : X.LocGoodRoot q₀
  · rw [if_pos hg]
    have h1 : 0 ≤ (X.rootOut q₀).prob (fun o => o = .fail) :=
      Dist.prob_nonneg (valid_trialLoop _ (X.valid_rootTrial _)).1 _
    have h2 : 0 ≤ ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
        X.accRoot q₀ w * (if X.NiceRoot q₀ w then 0 else 1) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (X.accRoot_nonneg q₀ w) (by split_ifs <;> norm_num)
    have h3 : (0 : ℝ) ≤ if X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) then 0 else 1 := by
      split_ifs <;> norm_num
    linarith
  · rw [if_neg hg]; norm_num

theorem rootStep_nonneg (q₀ : ℕ) {ψ : TNode → ℝ} (hψ : ∀ k, 0 ≤ ψ k) : 0 ≤ X.rootStep q₀ ψ := by
  classical
  unfold rootStep
  split_ifs
  · exact Finset.sum_nonneg fun w _ => mul_nonneg (X.accRoot_nonneg q₀ w)
      (by split_ifs; exacts [list_sum_map_nonneg hψ _, le_rfl])
  · exact le_rfl

theorem rootSum_nonneg (q₀ : ℕ) : ∀ r, 0 ≤ X.rootSum q₀ r
  | 0 => X.rootBad_nonneg q₀
  | r + 1 => X.rootStep_nonneg q₀ (X.badSum_nonneg r)

end DescCtx

namespace PolyCtx

variable (C : PolyCtx)

open Classical in
/-- The failure term of the path telescoping for a root prime `q₀` (`paper.txt:3355–3364`):
`1_{B̃²_core} 1_{q₀ ∤ c_{1,d}c_{2,d}} 1_{gcd(c_{1,d}c_{2,d},N)=1} Pr[DescentTree(q₀) = FAIL]`. -/
noncomputable def treeFail (q₀ : ℕ) (c₁ c₂ : C.Vec) : ℝ :=
  if c₁ ∈ C.Bcore ∧ c₂ ∈ C.Bcore ∧ ¬ (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂ ∧
      Int.gcd (C.cd c₁ * C.cd c₂) C.N = 1 then
    1 - ((DescCtx.mk C c₁ c₂).descentTree q₀).prob DescCtx.NotFail
  else 0

theorem treeFail_nonneg (q₀ : ℕ) (c₁ c₂ : C.Vec) : 0 ≤ C.treeFail q₀ c₁ c₂ := by
  unfold treeFail
  split_ifs
  · linarith [Dist.prob_le_one ((DescCtx.mk C c₁ c₂).valid_descentTree q₀) DescCtx.NotFail]
  · exact le_rfl

end PolyCtx

/-! ### Skeleton steps of the path telescoping (Pass 1, D9) -/

/-- **Tree step (failure localization)** (`paper.txt:3340–3352`): `DescentTree(q₀) = FAIL` implies
that some node `r ≤ r_max = ⌊(J−1)/2⌋ + 1` of a chain of nice picks goes bad. Union bound over
the children (`seqList`) along the relaxed tree; the children of the program are among the
relaxed ones, and their gates (`gcd(p, N)`, `p ∤ b`) pass since `p ∤ c_{s,d}`, `p ≤ Q₀ < N`;
the bucket index rises by `≥ 2` per level from `j₁ ≥ 2`, so the depth is `≤ r_max` and the fuel
`J` never runs out. A statement about the program. -/
theorem lemma_4_6_2_tree_local : EvParams fun P => ∀ C : PolyCtx, C.P = P → C.Hyp →
    (C.g₀, C.g₁) ∈ P.Gbox → ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁, ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt,
      ¬ (q₀ : ℤ) ∣ C.cd c₁ * C.cd c₂ → Int.gcd (C.cd c₁ * C.cd c₂) C.N = 1 →
      1 - ((DescCtx.mk C c₁ c₂).descentTree q₀).prob DescCtx.NotFail ≤
        ∑ r ∈ Finset.range ((P.J - 1) / 2 + 2), (DescCtx.mk C c₁ c₂).rootSum q₀ r := by
  sorry

/-- **Tree step (bad root)** (`paper.txt:3333–3336`, `3353–3355`): under `P_Lap^{⊗2}`,
`E[1_{B̃²_core} rootBad] ≤ 2e^{−25(ln ln N)²}`: not locally good `≤ e^{−25(ln ln N)²}`
(Lemma 4.4(2)); `q₀` is non-skewed (rationally good); timeout `≤ e^{−4(ln N)²}`; accepted
`a₀ ∈ R_{q₀}` (the trial's filters); `Pr[accept a₀] ≤ 2X_{a₀}/μ_root` and Lemma 4.4(2) give
`E_sk^{(0)}` mass `≤ 2L_N(1/3,−0.4)`; cross-divisibility `≤ 3L_N(1/3,−5)` per `p₁ ∤ b₀`
(Lemma 4.2(2),(4), shift `3(g₁X − g₀Y)uY^{d−1}`). -/
theorem lemma_4_6_2_tree_root_bad (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      C.E2 C.LNBt C.LNBt (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootBad q₀) ≤
        2 * exp (-25 * P.llN ^ 2) := by
  sorry

/-- **Tree step (bad node)** (`paper.txt:3319–3337`, `3353–3355`): at a node satisfying the
hypotheses of Lemma 4.4(1), conditioned on its history slices,
`E[1_{B̃²_core} nodeBad] ≤ e^{−25(ln ln N)²} + e^{−4(ln N)²} + L_N(1/3,−0.50) + 2L_N(1/3,−0.4)
≤ 2e^{−25(ln ln N)²}`: entry checks pass (`NodeHyp`), local goodness and `E_sk` by Lemma 4.4(1),
timeout by the size of `T_try`, the accepted pair lies in `A_alg` and
`Pr[a ∈ A_alg \ A_clean] ≤ 5L_N(1/3,1.50)/μ_node ·2` by Lemma 3.6(4). -/
theorem lemma_4_6_2_tree_node_bad (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ v : TNode, C.GoodNode v →
      C.E2 (C.slice v .one) (C.slice v .two)
          (fun c₁ c₂ => C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).nodeBad v) ≤
        2 * exp (-25 * P.llN ^ 2) := by
  sorry

/-- **Tree step (one telescoping level at the root)** (`paper.txt:3348–3360`): if the children
`k` satisfying the hypotheses of Lemma 4.4(1) have conditional (history-slice) mass `≤ K`, then
the root level has mass `≤ 3 log₂ N · K`. Condition on `(f₁(a₀), f₂(a₀))`: the children are
determined, nice picks give `GoodNode` children (or a child slice missing `B̃_core`),
`Pr[accept a₀] ≤ 2X_{a₀}/μ_root` on locally good roots with `X_{a₀}` constant on the slice, at most
`log₂ N` children, and `∑_{a₀} 2E[X_{a₀}]/μ_root ≤ 2(1 + e^{−26(ln ln N)²}) < 3` (Lemma 4.4(2)). -/
theorem lemma_4_6_2_tree_root_cancel (hC : ClassicalInputs) : EvParams fun P => ∀ C : PolyCtx,
    C.P = P → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox → ∀ q₀ ∈ P.goodRootPrimes C.g₀ C.g₁,
      ∀ (φ : TNode → C.Vec → C.Vec → ℝ) (K : ℝ), 0 ≤ K → (∀ k c₁ c₂, 0 ≤ φ k c₁ c₂) →
      (∀ k, C.GoodNode k →
        C.E2 (C.slice k .one) (C.slice k .two) (fun c₁ c₂ => C.core c₁ c₂ * φ k c₁ c₂) ≤ K) →
      C.E2 C.LNBt C.LNBt (fun c₁ c₂ =>
          C.core c₁ c₂ * (DescCtx.mk C c₁ c₂).rootStep q₀ (fun k => φ k c₁ c₂)) ≤
        3 * logb 2 P.N * K := by
  sorry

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
  sorry

/-! ### Assembly -/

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
