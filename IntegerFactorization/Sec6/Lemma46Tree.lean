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

`tree_node_cancel` (expanded) and the assembly `lemma_4_6_2_step_tree` (induction on the depth,
proved) are in `Sec6/TreeCancel.lean`.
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

end IntegerFactorization

/-! ### Failure probabilities of the descent (used by `tree_local`) -/

namespace IntegerFactorization
open Real

namespace DOut
variable {α β γ : Type}

/-- `FAIL`. -/
def IsFail : DOut α → Prop
  | .fail => True
  | _ => False

/-- Failure probability. -/
noncomputable def pfail (d : Dist (DOut α)) : ℝ := d.prob IsFail

theorem pfail_bindD_le {d : Dist (DOut α)} {f : α → Dist (DOut β)} (hd : d.Valid) {ε : ℝ}
    (hε : 0 ≤ ε) (hf : ∀ a, pfail (f a) ≤ ε) : pfail (bindD d f) ≤ pfail d + ε := by
  classical
  unfold pfail Dist.prob bindD
  rw [Dist.expect_bind]
  have h : ∀ o : DOut α, ((match o with
      | .fail => Dist.pure .fail
      | .split g => Dist.pure (.split g)
      | .ok a => f a) : Dist (DOut β)).expect (fun o => if IsFail o then (1 : ℝ) else 0) ≤
      (if IsFail o then 1 else 0) + ε := by
    intro o
    cases o with
    | fail => simp [IsFail, hε]
    | split g => simp [IsFail, hε]
    | ok a =>
      have := hf a
      unfold pfail Dist.prob at this
      have e : ¬ IsFail (DOut.ok a : DOut α) := id
      simp only [e, if_false, zero_add]
      exact this
  calc _ ≤ d.expect (fun o => (if IsFail o then (1 : ℝ) else 0) + ε) :=
        Dist.expect_mono hd.1 fun o _ => h o
    _ = _ := by
        rw [Dist.expect_add]
        have : d.expect (fun _ => ε) = ε := by
          have := Dist.expect_const_mul d ε (fun _ => 1)
          simp only [mul_one] at this; rw [this]; have := hd.2; unfold Dist.mass at this
          rw [this, mul_one]
        rw [this]

theorem valid_seqList' {l : List γ} {f : γ → Dist (DOut (List β))} (hf : ∀ x, (f x).Valid) :
    (seqList l f).Valid := valid_seqList l hf

theorem pfail_seqList_le (l : List γ) {f : γ → Dist (DOut (List β))} (hf : ∀ x, (f x).Valid) :
    pfail (seqList l f) ≤ (l.map fun x => pfail (f x)).sum := by
  induction l with
  | nil => simp [seqList, pfail, Dist.prob, IsFail]
  | cons x xs ih =>
    simp only [seqList, List.map_cons, List.sum_cons]
    have h0 : ∀ y, 0 ≤ pfail (f y) := fun y => Dist.prob_nonneg (hf y).1 _
    have hs : 0 ≤ (xs.map fun x => pfail (f x)).sum := List.sum_nonneg fun z hz => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hz; exact h0 y
    refine (pfail_bindD_le (hf x) hs fun r => ?_)
    have h1 := pfail_bindD_le (d := seqList xs f)
      (f := fun rs => (Dist.pure (.ok (r ++ rs)) : Dist (DOut (List β)))) (valid_seqList xs hf)
      le_rfl (fun _ => by simp [pfail, Dist.prob, IsFail])
    linarith

end DOut
end IntegerFactorization

namespace IntegerFactorization
open Real

theorem pfail_add_notFail {X : DescCtx} (q : ℕ) :
    DOut.pfail (X.descentTree q) = 1 - (X.descentTree q).prob DescCtx.NotFail := by
  classical
  have hv := X.valid_descentTree q
  unfold DOut.pfail Dist.prob
  rw [← Dist.expect_one_sub hv]
  apply Dist.expect_congr
  intro o _
  cases o <;> simp [DOut.IsFail, DescCtx.NotFail]

end IntegerFactorization

namespace IntegerFactorization
open Real

namespace DOut
variable {α β κ : Type}

theorem pfail_pure_ok (a : α) : pfail (Dist.pure (DOut.ok a)) = 0 := by
  simp [pfail, Dist.prob, IsFail]

/-- `h a` on `ok a`, `0` otherwise. -/
def okVal (h : α → ℝ) : DOut α → ℝ
  | .ok a => h a
  | _ => 0

/-- `pfail(d >>=_D F) = pfail(d) + E_d[1_{ok a} pfail(F a)]`. -/
theorem pfail_bindD (d : Dist (DOut α)) (f : α → Dist (DOut β)) :
    pfail (bindD d f) = pfail d + d.expect (okVal fun a => pfail (f a)) := by
  classical
  unfold pfail Dist.prob bindD
  rw [Dist.expect_bind, ← Dist.expect_add]
  congr 1; funext o
  cases o with
  | fail => simp [IsFail, okVal]
  | split g => simp [IsFail, okVal]
  | ok a => simp [IsFail, okVal]

/-- Decomposition of an expectation over `ok` outputs by a key with values in a finset. -/
theorem expect_ok_eq_sum [DecidableEq κ] (d : Dist (DOut α)) (key : α → κ) (s : Finset κ)
    (hs : d.All fun o => ∀ a, o = .ok a → key a ∈ s) (h : κ → ℝ) :
    d.expect (okVal fun a => h (key a)) =
      ∑ k ∈ s, d.prob (fun o => ∃ a, o = .ok a ∧ key a = k) * h k := by
  classical
  obtain ⟨l⟩ := d
  induction l with
  | nil => simp [Dist.expect, Dist.prob]
  | cons x l ih =>
    have hs' : (⟨l⟩ : Dist (DOut α)).All fun o => ∀ a, o = .ok a → key a ∈ s :=
      fun y hy => hs y (List.mem_cons_of_mem _ hy)
    have hx := hs x List.mem_cons_self
    simp only [Dist.expect, Dist.prob, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih hs']
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    obtain ⟨wx, ox⟩ := x
    cases ox with
    | fail => simp [okVal]
    | split g => simp [okVal]
    | ok a =>
      have ha : key a ∈ s := hx a rfl
      rw [Finset.sum_eq_single (key a)]
      · simp [okVal]
      · intro b _ hb
        simp only [DOut.ok.injEq, exists_eq_left', mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        rw [if_neg (fun hh => hb hh.symm)]
      · intro h; exact absurd ha h

end DOut
end IntegerFactorization

namespace IntegerFactorization
open Real

theorem Dist.all_bind_supp {α β : Type} {d : Dist α} {f : α → Dist β} {Q : β → Prop}
    (h : ∀ a, d.Supp a → (f a).All Q) : (Dist.bind d f).All Q := by
  intro z hz
  simp only [Dist.bind, List.mem_flatMap, List.mem_map] at hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  exact h x.2 ⟨x.1, hx⟩ y hy

theorem Dist.supp_uniform {α : Type} {s : Finset α} {a : α} (h : (Dist.uniform s).Supp a) :
    a ∈ s := by
  obtain ⟨w, hw⟩ := h
  simp only [Dist.uniform, List.mem_map, Finset.mem_toList] at hw
  obtain ⟨b, hb, hbe⟩ := hw
  cases hbe; exact hb

theorem all_trialLoop_ok {α : Type} {Q : α → Prop} (T : ℕ) {tr : Dist (TrialStep α)}
    (h : tr.All fun o => ∀ a, o = .accept a → Q a) :
    (trialLoop T tr).All fun o => ∀ a, o = .ok a → Q a := by
  induction T with
  | zero => exact Dist.all_pure (by intro a ha; cases ha)
  | succ T ih =>
    intro z hz
    unfold trialLoop Dist.bind at hz
    simp only [List.mem_flatMap, List.mem_map] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    have := h x hx
    revert hy this
    cases x.2 with
    | skip => intro hy _; exact ih y hy
    | fail => intro hy _; simp [Dist.pure] at hy; subst hy; intro a ha; cases ha
    | split g => intro hy _; simp [Dist.pure] at hy; subst hy; intro a ha; cases ha
    | accept b => intro hy h; simp [Dist.pure] at hy; subst hy; intro a ha; cases ha; exact h _ rfl

namespace DescCtx
variable (X : DescCtx)

theorem nodeTrial_acc (ι : Side) (j q rq : ℕ) (H : List HEntry) :
    (X.nodeTrial ι j q rq H).All fun o => ∀ w, o = .accept w →
      w ∈ X.C.P.latBox q rq ∧ Int.gcd w.1 w.2 = 1 ∧ (q : ℤ) ∣ X.fs ι w := by
  classical
  unfold nodeTrial
  dsimp only
  refine Dist.all_ite (fun _ => Dist.all_pure (by intro a ha; cases ha)) fun _ => ?_
  refine Dist.all_bind_supp fun w hw => ?_
  have hw' := Dist.supp_uniform hw
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  all_goals first
    | exact Dist.all_pure (by intro a ha; cases ha)
    | skip
  refine Dist.all_map fun b => ?_
  cases b
  · intro a ha; cases ha
  · intro a ha; cases ha
    exact ⟨hw', not_not.1 h1, h5⟩

theorem rootTrial_acc (q₀ : ℕ) :
    (X.rootTrial q₀).All fun o => ∀ x, o = .accept x →
      x.1 ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) ∧ Int.gcd x.1.1 x.1.2 = 1 := by
  classical
  unfold rootTrial
  dsimp only
  refine Dist.all_ite (fun _ => Dist.all_pure (by intro a ha; cases ha)) fun _ => ?_
  refine Dist.all_bind_supp fun w hw => ?_
  have hw' := Dist.supp_uniform hw
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals first
    | exact Dist.all_pure (by intro a ha; cases ha)
    | skip
  refine Dist.all_map fun b => ?_
  cases b
  · intro a ha; cases ha
  · intro a ha; cases ha
    exact ⟨hw', not_not.1 h1⟩

end DescCtx
end IntegerFactorization

namespace IntegerFactorization
open Real

/-- Buckets are unique: `q ∈ I_j`, `j < J` gives `bucket q = j`. -/
theorem Params.bucket_eq {P : Params} (hP : P.Spec) (hL : LargeN P.N) {j q : ℕ} (hj : j < P.J)
    (hq : P.InBucket j q) : P.bucket q = j := by
  classical
  have hex : ∃ j, j < P.J ∧ P.InBucket j q := ⟨j, hj, hq⟩
  unfold Params.bucket
  rw [dif_pos hex]
  have hspec := Nat.find_spec hex
  have hmin : Nat.find hex ≤ j := Nat.find_min' hex ⟨hj, hq⟩
  by_contra hne
  have hlt : Nat.find hex < j := lt_of_le_of_ne hmin hne
  -- `q ≤ Y j ≤ Y (find + 1) < q`
  have h1 : P.Y j ≤ P.Y (Nat.find hex + 1) := Params.Y_anti hP hL (by omega) hj
  have := hspec.2.1
  have := hq.2
  omega

/-- `p ∣ f(a, b)`, `p ∤ c_d`, `gcd(a, b) = 1` give `p ∤ b`. -/
theorem PolyCtx.not_dvd_snd (C : PolyCtx) {c : C.Vec} {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hab : Int.gcd a b = 1) (hf : (p : ℤ) ∣ C.f c a b) (hcd : ¬ (p : ℤ) ∣ C.cd c) :
    ¬ (p : ℤ) ∣ b := by
  intro hb
  have := Fact.mk hp
  have hb0 : (b : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hb
  have hf0 : (C.f c a b : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hf
  unfold PolyCtx.f at hf0
  push_cast at hf0
  rw [Fin.sum_univ_castSucc] at hf0
  have hrest : ∑ i : Fin C.d, ((C.coeff c (Fin.castSucc i) : ℤ) : ZMod p) * (a : ZMod p) ^ (i : ℕ) *
      (b : ZMod p) ^ (C.d - i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [hb0, zero_pow (by have := i.2; omega), mul_zero]
  simp only [Fin.coe_castSucc] at hf0
  rw [hrest, zero_add, Fin.val_last, Nat.sub_self, pow_zero, mul_one] at hf0
  rcases mul_eq_zero.1 hf0 with h | h
  · exact hcd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
  · have ha : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (pow_eq_zero_iff (by
      intro h0; rw [h0] at h; simp at h) |>.1 h)
    have : (p : ℤ) ∣ (Int.gcd a b : ℤ) := Int.dvd_coe_gcd ha hb
    rw [hab] at this
    have := Int.eq_one_of_dvd_one (by positivity) this
    exact hp.one_lt.ne' (by exact_mod_cast this)

end IntegerFactorization

namespace IntegerFactorization
open Real

namespace DescCtx
variable (X : DescCtx)

theorem mem_childPrimes {n : ℤ} {lo hi : ℕ} {c : ℤ} {p : ℕ} :
    p ∈ childPrimes n lo hi c ↔ p ∈ Finset.Ioc lo hi ∧ p.Prime ∧ (p : ℤ) ∣ n ∧ ¬ (p : ℤ) ∣ c ∧
      Odd (n.natAbs.factorization p) := by
  classical
  unfold childPrimes
  rw [Finset.mem_sort, Finset.mem_filter]

theorem childPrimes_nodup (n : ℤ) (lo hi : ℕ) (c : ℤ) : (childPrimes n lo hi c).Nodup := by
  classical
  unfold childPrimes; exact Finset.sort_nodup _ _

theorem pfail_childGate_le {β : Type} (p : ℕ) (w : ℤ × ℤ) (call : Dist (DOut β))
    (hcall : call.Valid) (hb : ¬ (p : ℤ) ∣ w.2) (hN : Nat.gcd p X.C.N ≠ X.C.N) :
    DOut.pfail (X.childGate p w call) ≤ DOut.pfail call := by
  classical
  unfold childGate
  dsimp only
  have h0 : 0 ≤ DOut.pfail call := Dist.prob_nonneg hcall.1 _
  by_cases h1 : 1 < Nat.gcd p X.C.N ∧ Nat.gcd p X.C.N < X.C.N
  · rw [if_pos h1]; simp [DOut.pfail, Dist.prob, DOut.IsFail]; exact h0
  · rw [if_neg h1, if_neg hN, if_neg hb]

theorem list_sum_finset_sum {ι κ : Type} (l : List ι) (s : Finset κ) (φ : κ → ι → ℝ) :
    (l.map fun k => ∑ r ∈ s, φ r k).sum = ∑ r ∈ s, (l.map (φ r)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih, Finset.sum_add_distrib]

end DescCtx
end IntegerFactorization

namespace IntegerFactorization
open Real

namespace DescCtx
variable (X : DescCtx)

theorem pfail_le_one {β : Type} {d : Dist (DOut β)} (hd : d.Valid) : DOut.pfail d ≤ 1 :=
  Dist.prob_le_one hd _

theorem pfail_nonneg {β : Type} {d : Dist (DOut β)} (hd : d.Valid) : 0 ≤ DOut.pfail d :=
  Dist.prob_nonneg hd.1 _

open Classical in
theorem nodeBad_ge (v : TNode) (h : X.LocGood v) :
    DOut.pfail (X.trialOut v) +
      ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w * (if X.Nice v w then 0 else 1) ≤ X.nodeBad v := by
  classical
  unfold nodeBad
  rw [if_pos h]
  have : (0 : ℝ) ≤ if Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H then 1 else 0 := by
    split_ifs <;> norm_num
  unfold DOut.pfail
  have e : (X.trialOut v).prob DOut.IsFail = (X.trialOut v).prob (fun o => o = .fail) := by
    unfold Dist.prob; congr 1; funext o; cases o <;> simp [DOut.IsFail]
  rw [e]; linarith

open Classical in
theorem one_le_nodeBad (v : TNode)
    (h : ¬ X.LocGood v ∨ Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H) :
    1 ≤ X.nodeBad v := by
  classical
  unfold nodeBad
  by_cases hg : X.LocGood v
  · rw [if_pos hg]
    have h1 : 0 ≤ (X.trialOut v).prob (fun o => o = .fail) :=
      Dist.prob_nonneg (valid_trialLoop _ (X.valid_nodeTrial _ _ _ _ _)).1 _
    have h2 : 0 ≤ ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w * (if X.Nice v w then 0 else 1) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (X.acc_nonneg v w) (by split_ifs <;> norm_num)
    have h3 : Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H := by tauto
    rw [if_pos h3]; linarith
  · rw [if_neg hg]

end DescCtx
end IntegerFactorization

namespace IntegerFactorization
open Real

namespace DescCtx
variable (X : DescCtx)

/-- The program's children of an accepted pair are among the relaxed children; union bound. -/
theorem pfail_kids_le (v : TNode) (σ : ℤ) (w : ℤ × ℤ) (F : ℕ) (Φ : TNode → ℝ)
    (hΦ : ∀ k, 0 ≤ Φ k) (hj : X.C.P.bucket v.q + 3 ≤ X.C.P.J)
    (hgcd : Int.gcd w.1 w.2 = 1) (hq : (v.q : ℤ) ∣ X.fs v.ι w) (hq0 : 0 < v.q)
    (hNbig : X.C.P.ycap (X.C.P.bucket v.q) < X.C.N)
    (Hrec : ∀ (s : Side) (p : ℕ) (σ' : ℤ), p.Prime → X.C.P.B < p →
      p ≤ X.C.P.ycap (X.C.P.bucket v.q) →
      DOut.pfail (X.algNode F s p (childRes p w) (v.H ++ [(w, X.fs .one w, X.fs .two w)]) σ') ≤
        Φ ⟨s, p, childRes p w, v.H ++ [(w, X.fs .one w, X.fs .two w)]⟩) :
    DOut.pfail (DOut.seqList
        ((childPrimes (X.Cside v.ι v.q w v.ι) X.C.P.B (X.C.P.ycap (X.C.P.bucket v.q))
            (X.cds v.ι)).map (fun p => (v.ι, p)) ++
          (childPrimes (X.Cside v.ι v.q w v.ι.other) X.C.P.B (X.C.P.ycap (X.C.P.bucket v.q))
            (X.cds v.ι.other)).map (fun p => (v.ι.other, p)))
        fun k => X.childGate k.2 w (X.algNode F k.1 k.2 (childRes k.2 w)
          (v.H ++ [(w, X.fs .one w, X.fs .two w)]) (if k.1 = v.ι then -σ else σ))) ≤
      ((X.kids v w).map Φ).sum := by
  classical
  set H' := v.H ++ [(w, X.fs .one w, X.fs .two w)]
  set yc := X.C.P.ycap (X.C.P.bucket v.q)
  have hv : ∀ k : Side × ℕ, (X.childGate k.2 w (X.algNode F k.1 k.2 (childRes k.2 w) H'
      (if k.1 = v.ι then -σ else σ))).Valid := fun k =>
    X.valid_childGate _ _ (X.valid_algNode _ _ _ _ _ _)
  refine (DOut.pfail_seqList_le _ hv).trans ?_
  -- per side
  have side : ∀ s : Side, ((childPrimes (X.Cside v.ι v.q w s) X.C.P.B yc (X.cds s)).map
      (fun p => DOut.pfail (X.childGate p w (X.algNode F s p (childRes p w) H'
        (if s = v.ι then -σ else σ))))).sum ≤
      ((((childPrimes (X.Cside v.ι v.q w s) X.C.P.B yc 1).filter fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2).map
        fun p => (⟨s, p, childRes p w, H'⟩ : TNode)).map Φ).sum := by
    intro s
    set l1 := childPrimes (X.Cside v.ι v.q w s) X.C.P.B yc (X.cds s)
    set l2 := (childPrimes (X.Cside v.ι v.q w s) X.C.P.B yc 1).filter fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2
    have hn1 : l1.Nodup := childPrimes_nodup _ _ _ _
    have hn2 : l2.Nodup := (childPrimes_nodup _ _ _ _).filter _
    -- every program child is a relaxed child
    have hsub : l1.toFinset ⊆ l2.toFinset := by
      intro p hp
      rw [List.mem_toFinset] at hp ⊢
      obtain ⟨hI, hpp, hpd, hpc, hodd⟩ := mem_childPrimes.1 hp
      -- `p ∣ f_s(a)`
      have hfs : (p : ℤ) ∣ X.fs s w := by
        unfold Cside at hpd
        split_ifs at hpd with hs
        · subst hs
          obtain ⟨t, ht⟩ := hq
          rw [ht, Int.mul_ediv_cancel_left _ (by exact_mod_cast hq0.ne')] at hpd
          rw [ht]; exact dvd_mul_of_dvd_right hpd _
        · exact hpd
      have hb : ¬ (p : ℤ) ∣ w.2 := by
        have := X.C.not_dvd_snd hpp hgcd (c := X.vec s) hfs
        exact this (by cases s <;> exact hpc)
      refine List.mem_filter.2 ⟨mem_childPrimes.2 ⟨hI, hpp, hpd, fun h => hpp.one_lt.ne'
        (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h), hodd⟩, decide_eq_true hb⟩
    -- termwise bound on the program's list
    have hterm : ∀ p ∈ l1, DOut.pfail (X.childGate p w (X.algNode F s p (childRes p w) H'
        (if s = v.ι then -σ else σ))) ≤ Φ ⟨s, p, childRes p w, H'⟩ := by
      intro p hp
      obtain ⟨hI, hpp, hpd, hpc, -⟩ := mem_childPrimes.1 hp
      obtain ⟨hBp, hpy⟩ := Finset.mem_Ioc.1 hI
      have hfs : (p : ℤ) ∣ X.fs s w := by
        unfold Cside at hpd
        split_ifs at hpd with hs
        · subst hs
          obtain ⟨t, ht⟩ := hq
          rw [ht, Int.mul_ediv_cancel_left _ (by exact_mod_cast hq0.ne')] at hpd
          rw [ht]; exact dvd_mul_of_dvd_right hpd _
        · exact hpd
      have hb : ¬ (p : ℤ) ∣ w.2 :=
        X.C.not_dvd_snd hpp hgcd (c := X.vec s) hfs (by cases s <;> exact hpc)
      have hgN : Nat.gcd p X.C.N ≠ X.C.N := by
        intro h
        have : X.C.N ∣ p := h ▸ Nat.gcd_dvd_left p X.C.N
        have := Nat.le_of_dvd hpp.pos this
        omega
      exact (X.pfail_childGate_le p w _ (X.valid_algNode _ _ _ _ _ _) hb hgN).trans
        (Hrec s p _ hpp hBp hpy)
    calc (l1.map fun p => DOut.pfail (X.childGate p w (X.algNode F s p (childRes p w) H'
            (if s = v.ι then -σ else σ)))).sum
        ≤ (l1.map fun p => Φ ⟨s, p, childRes p w, H'⟩).sum :=
          List.sum_le_sum fun p hp => hterm p hp
      _ = ∑ p ∈ l1.toFinset, Φ ⟨s, p, childRes p w, H'⟩ := (List.sum_toFinset _ hn1).symm
      _ ≤ ∑ p ∈ l2.toFinset, Φ ⟨s, p, childRes p w, H'⟩ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hΦ _
      _ = _ := by rw [List.sum_toFinset _ hn2, List.map_map]; rfl
  unfold kids
  rw [if_pos hj]
  simp only [List.map_append, List.sum_append, List.map_map]
  have h1 := side v.ι
  have h2 := side v.ι.other
  have hne : v.ι.other ≠ v.ι := by cases v.ι <;> decide
  simpa [Function.comp_def, hne] using add_le_add h1 h2

end DescCtx
end IntegerFactorization



namespace IntegerFactorization
namespace DescCtx
variable (X : DescCtx)

open Classical in
/-- The continuation of `AlgNode` after an accepted pair. -/
noncomputable def nodeCont (fuel : ℕ) (ι : Side) (q : ℕ) (H : List HEntry) (σ : ℤ) (w : ℤ × ℤ) :
    Dist (DOut (List NodeRec)) :=
  if X.C.P.bucket q + 3 ≤ X.C.P.J then
    DOut.bindD (DOut.seqList
        (((childPrimes (X.Cside ι q w ι) X.C.P.B (X.C.P.ycap (X.C.P.bucket q)) (X.cds ι)).map
            fun p => (ι, p)) ++
          ((childPrimes (X.Cside ι q w ι.other) X.C.P.B (X.C.P.ycap (X.C.P.bucket q))
            (X.cds ι.other)).map fun p => (ι.other, p)))
        fun k => X.childGate k.2 w (X.algNode fuel k.1 k.2 (childRes k.2 w)
          (H ++ [(w, X.fs .one w, X.fs .two w)]) (if k.1 = ι then -σ else σ)))
      fun rs => Dist.pure (.ok (⟨ι, w, σ⟩ :: rs))
  else Dist.pure (.ok [⟨ι, w, σ⟩])

open Classical in
theorem algNode_succ (fuel : ℕ) (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ) :
    X.algNode (fuel + 1) ι q rq H σ =
      if 1 < Nat.gcd q X.C.P.N ∧ Nat.gcd q X.C.P.N < X.C.P.N then Dist.pure (.split (Nat.gcd q X.C.P.N))
      else if Nat.gcd q X.C.P.N = X.C.P.N then Dist.pure .fail
      else if ¬ X.nodeChecks ι q rq H then Dist.pure .fail
      else DOut.bindD (trialLoop (X.C.P.Ttry q 2) (X.nodeTrial ι (X.C.P.bucket q) q rq H))
        (X.nodeCont fuel ι q H σ) := by
  rfl

end DescCtx
end IntegerFactorization

namespace IntegerFactorization
namespace DOut

theorem expect_ok_le {α β : Type} [DecidableEq α] (T : Dist (DOut α)) (hT : ∀ x ∈ T.atoms, 0 ≤ x.1)
    (G : α → Dist (DOut β)) (s : Finset α)
    (hsupp : T.All fun o => ∀ a, o = .ok a → a ∈ s) (b : α → ℝ)
    (hb : ∀ w ∈ s, pfail (G w) ≤ b w) :
    T.expect (okVal fun a => pfail (G a)) ≤ ∑ w ∈ s, T.prob (fun o => o = .ok w) * b w := by
  classical
  have E := expect_ok_eq_sum T id s hsupp (fun w => pfail (G w))
  simp only [id] at E
  rw [E]
  refine Finset.sum_le_sum fun w hw => ?_
  have hp : T.prob (fun o => ∃ a, o = .ok a ∧ a = w) = T.prob (fun o => o = .ok w) := by
    unfold Dist.prob; congr 1; funext o
    by_cases h : o = .ok w
    · subst h; simp
    · rw [if_neg h, if_neg]; rintro ⟨a, rfl, rfl⟩; exact h rfl
  rw [hp]
  exact mul_le_mul_of_nonneg_left (hb w hw) (Dist.prob_nonneg hT _)

end DOut
end IntegerFactorization

namespace IntegerFactorization
open Real

namespace DescCtx
variable (X : DescCtx)

/-- Depth budget of a node in bucket `j`. -/
noncomputable def depth (P : Params) (q : ℕ) : ℕ := (P.J - P.bucket q + 1) / 2

open Classical in
theorem algNode_pfail (hP : X.C.P.Spec) (hL : LargeN X.C.P.N) :
    ∀ (F : ℕ) (v : TNode) (σ : ℤ), (∃ j, j < X.C.P.J ∧ X.C.P.InBucket j v.q) →
      depth X.C.P v.q ≤ F →
      DOut.pfail (X.algNode F v.ι v.q v.rq v.H σ) ≤
        ∑ r ∈ Finset.range (depth X.C.P v.q), X.badSum r v := by
  intro F
  induction F with
  | zero =>
    intro v σ ⟨j, hj, hjb⟩ hF
    have := Params.bucket_eq hP hL hj hjb
    unfold depth at hF; omega
  | succ F ih =>
    intro v σ ⟨j, hj, hjb⟩ hF
    have hbk := Params.bucket_eq hP hL hj hjb
    obtain ⟨hBq, hqQ⟩ := Params.bucket_range hP hL hjb
    set D := depth X.C.P v.q with hD
    have hD1 : 1 ≤ D := by rw [hD]; unfold depth; omega
    have hsum0 : X.badSum 0 v ≤ ∑ r ∈ Finset.range D, X.badSum r v := by
      have := Finset.single_le_sum (f := fun r => X.badSum r v) (fun r _ => X.badSum_nonneg r v)
        (Finset.mem_range.2 (show 0 < D by omega))
      exact this
    have hsumnn : 0 ≤ ∑ r ∈ Finset.range D, X.badSum r v :=
      Finset.sum_nonneg fun r _ => X.badSum_nonneg r v
    have hv1 : DOut.pfail (X.algNode (F + 1) v.ι v.q v.rq v.H σ) ≤ 1 :=
      pfail_le_one (X.valid_algNode _ _ _ _ _ _)
    -- non-locally-good nodes
    by_cases hLG : ¬ X.LocGood v
    · have := X.one_le_nodeBad v (Or.inl hLG)
      have e : X.badSum 0 v = X.nodeBad v := rfl
      linarith
    push Not at hLG
    have hpf1 : DOut.pfail (Dist.pure (DOut.fail : DOut (List NodeRec))) = 1 := by
      simp [DOut.pfail, Dist.prob, DOut.IsFail]
    have e0 : X.badSum 0 v = X.nodeBad v := rfl
    rw [algNode_succ]
    by_cases h1 : 1 < Nat.gcd v.q X.C.P.N ∧ Nat.gcd v.q X.C.P.N < X.C.P.N
    · rw [if_pos h1]; simp [DOut.pfail, Dist.prob, DOut.IsFail]; exact hsumnn
    rw [if_neg h1]
    by_cases h2 : Nat.gcd v.q X.C.P.N = X.C.P.N
    · rw [if_pos h2, hpf1]
      have := X.one_le_nodeBad v (Or.inr (Or.inl h2))
      linarith
    rw [if_neg h2]
    by_cases h3 : ¬ X.nodeChecks v.ι v.q v.rq v.H
    · rw [if_pos h3, hpf1]
      have := X.one_le_nodeBad v (Or.inr (Or.inr h3))
      linarith
    rw [if_neg h3]
    rw [DOut.pfail_bindD]
    -- children budget
    set Ψ : TNode → ℝ := fun k => ∑ r ∈ Finset.range (D - 1), X.badSum r k with hΨ
    have hΨ0 : ∀ k, 0 ≤ Ψ k := fun k => Finset.sum_nonneg fun r _ => X.badSum_nonneg r k
    have hQN : X.C.P.Q0 < X.C.N := by
      have h4 := Params.Q0_spec (P := X.C.P) hP.four_le_N
      have hr : 1 ≤ 2 * X.C.P.r0 := by
        have := (Params.r0_bounds (P := X.C.P) (by
          have hΥ := abs_le.1 hP.Υh_near; have := hL.U
          have : (0 : ℝ) ≤ X.C.P.Υh := by linarith
          exact_mod_cast this)).1
        have hΥ := abs_le.1 hP.Υh_near; have := hL.U
        have : (1 : ℝ) ≤ X.C.P.r0 := by linarith
        have : 1 ≤ X.C.P.r0 := by exact_mod_cast this
        omega
      have hQ1 : 1 ≤ X.C.P.Q0 := by
        have := hBq; have := hqQ; omega
      have : X.C.P.Q0 ≤ X.C.P.Q0 ^ (2 * X.C.P.r0) := Nat.le_self_pow (by omega) _
      show X.C.P.Q0 < X.C.P.N; omega
    have hyc : X.C.P.ycap (X.C.P.bucket v.q) < X.C.N :=
      lt_of_le_of_lt (Params.Y_le_Q0 hP hL _) hQN
    have Hrec : ∀ (w : ℤ × ℤ) (s : Side) (p : ℕ) (σ' : ℤ), p.Prime → X.C.P.B < p →
        p ≤ X.C.P.ycap (X.C.P.bucket v.q) →
        DOut.pfail (X.algNode F s p (childRes p w) (v.H ++ [(w, X.fs .one w, X.fs .two w)]) σ') ≤
          Ψ ⟨s, p, childRes p w, v.H ++ [(w, X.fs .one w, X.fs .two w)]⟩ := by
      intro w s p σ' hpp hBp hpy
      obtain ⟨j', hj', hj'J, hj'b⟩ := Params.bucket_of_le_ycap hP hL hBp hpy
      rw [hbk] at hj'
      have hbk' := Params.bucket_eq hP hL hj'J hj'b
      have hdk : depth X.C.P p ≤ D - 1 := by
        rw [hD]; unfold depth; rw [hbk, hbk']; omega
      have hDF : D ≤ F + 1 := hF
      have := ih ⟨s, p, childRes p w, v.H ++ [(w, X.fs .one w, X.fs .two w)]⟩ σ' ⟨j', hj'J, hj'b⟩
        (show depth X.C.P p ≤ F by omega)
      refine this.trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdk)
        fun r _ _ => X.badSum_nonneg r _
    -- support of the trial loop
    set sS := (X.C.P.latBox v.q v.rq).filter
      (fun w => Int.gcd w.1 w.2 = 1 ∧ (v.q : ℤ) ∣ X.fs v.ι w) with hsS
    have hsupp : (trialLoop (X.C.P.Ttry v.q 2) (X.nodeTrial v.ι (X.C.P.bucket v.q) v.q v.rq v.H)).All
        fun o => ∀ a, o = .ok a → a ∈ sS := by
      have := all_trialLoop_ok (X.C.P.Ttry v.q 2) (X.nodeTrial_acc v.ι (X.C.P.bucket v.q) v.q v.rq v.H)
      intro z hz a ha
      obtain ⟨h1, h2, h3⟩ := this z hz a ha
      exact Finset.mem_filter.2 ⟨h1, h2, h3⟩
    have hTv := valid_trialLoop (X.C.P.Ttry v.q 2) (X.valid_nodeTrial v.ι (X.C.P.bucket v.q) v.q v.rq v.H)
    set bnd : ℤ × ℤ → ℝ := fun w => if X.Nice v w then ((X.kids v w).map Ψ).sum else 1 with hbnd
    have hbnd0 : ∀ w, 0 ≤ bnd w := fun w => by
      simp only [hbnd]; split_ifs
      · exact List.sum_nonneg fun z hz => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz; exact hΨ0 k
      · norm_num
    have hq0 : 0 < v.q := by have := hBq; omega
    have Hexp : ∀ w ∈ sS, DOut.pfail (X.nodeCont F v.ι v.q v.H σ w) ≤ bnd w := by
      intro w hw
      obtain ⟨-, hgcd, hqd⟩ := Finset.mem_filter.1 hw
      by_cases hN : X.Nice v w
      · simp only [hbnd, if_pos hN]
        unfold nodeCont
        split_ifs with hj3
        · refine (DOut.pfail_bindD_le (DOut.valid_seqList _ fun k =>
            X.valid_childGate _ _ (X.valid_algNode _ _ _ _ _ _)) le_rfl
            (fun _ => by simp [DOut.pfail, Dist.prob, DOut.IsFail])).trans ?_
          rw [add_zero]
          exact X.pfail_kids_le v σ w F Ψ hΨ0 hj3 hgcd hqd hq0 hyc (Hrec w)
        · rw [DOut.pfail_pure_ok]
          exact List.sum_nonneg fun z hz => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz; exact hΨ0 k
      · simp only [hbnd, if_neg hN]
        apply pfail_le_one
        unfold nodeCont
        split_ifs
        · exact DOut.valid_bindD (DOut.valid_seqList _ fun k =>
            X.valid_childGate _ _ (X.valid_algNode _ _ _ _ _ _)) fun _ => Dist.valid_pure _
        · exact Dist.valid_pure _
    have h1 := DOut.expect_ok_le _ hTv.1 (X.nodeCont F v.ι v.q v.H σ) sS hsupp bnd Hexp
    have h2 : ∑ w ∈ sS, (trialLoop (X.C.P.Ttry v.q 2)
        (X.nodeTrial v.ι (X.C.P.bucket v.q) v.q v.rq v.H)).prob (fun o => o = .ok w) * bnd w ≤
        ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w * bnd w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun w _ _ => mul_nonneg (X.acc_nonneg v w) (hbnd0 w)
    have h3 : ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w * bnd w =
        ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w * (if X.Nice v w then 0 else 1) +
        ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w *
          (if X.Nice v w then ((X.kids v w).map Ψ).sum else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      simp only [hbnd]; split_ifs <;> ring
    have h4 : ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w *
        (if X.Nice v w then ((X.kids v w).map Ψ).sum else 0) =
        ∑ r ∈ Finset.range (D - 1), X.badSum (r + 1) v := by
      have e : ∀ r, X.badSum (r + 1) v = X.nodeStep (X.badSum r) v := fun r => rfl
      simp only [e, nodeStep, if_pos hLG]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      split_ifs
      · simp only [hΨ]; rw [list_sum_finset_sum]
      · simp
    have h5 := X.nodeBad_ge v hLG
    have h6 : ∑ r ∈ Finset.range D, X.badSum r v =
        X.badSum 0 v + ∑ r ∈ Finset.range (D - 1), X.badSum (r + 1) v := by
      rw [show D = (D - 1) + 1 by omega, Finset.sum_range_succ', Nat.add_sub_cancel]; ring
    have h7 : DOut.pfail (trialLoop (X.C.P.Ttry v.q 2)
        (X.nodeTrial v.ι (X.C.P.bucket v.q) v.q v.rq v.H)) = DOut.pfail (X.trialOut v) := rfl
    rw [h6, h7, e0]
    linarith

end DescCtx
end IntegerFactorization

namespace IntegerFactorization
open Real

namespace DOut

theorem expect_ok_le_key {α β κ : Type} [DecidableEq κ] (T : Dist (DOut α))
    (hT : ∀ x ∈ T.atoms, 0 ≤ x.1) (G : α → Dist (DOut β)) (key : α → κ) (s : Finset κ)
    (hsupp : T.All fun o => ∀ a, o = .ok a → key a ∈ s) (b : κ → ℝ)
    (hb : ∀ a, key a ∈ s → pfail (G a) ≤ b (key a)) :
    T.expect (okVal fun a => pfail (G a)) ≤
      ∑ k ∈ s, T.prob (fun o => ∃ a, o = .ok a ∧ key a = k) * b k := by
  rw [← expect_ok_eq_sum T key s hsupp b]
  apply Dist.expect_mono hT
  intro o ho
  obtain ⟨wt, hw⟩ := ho
  cases o with
  | fail => simp [okVal]
  | split g => simp [okVal]
  | ok a => exact hb a (hsupp _ hw a rfl)

end DOut

namespace DescCtx
variable (X : DescCtx)

open Classical in
/-- The continuation of `DescentTree(q₀)` after the root pick. -/
noncomputable def rootCont (x : (ℤ × ℤ) × ℤ) : Dist (DOut DescRel) :=
  DOut.bindD (DOut.seqList (childPrimes (X.fs .one x.1) X.C.P.B (X.C.P.Y 2) (X.cds .one)) fun p =>
      X.childGate p x.1 (X.algNode X.C.P.J .one p (childRes p x.1)
        [(x.1, X.fs .one x.1, X.fs .two x.1)] 1))
    fun rs => Dist.pure (.ok ⟨x.1, x.2, rs⟩)

open Classical in
theorem descentTree_eq (q₀ : ℕ) :
    X.descentTree q₀ = if ¬ X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) then Dist.pure .fail
      else DOut.bindD (X.rootOut q₀) X.rootCont := by
  rfl

open Classical in
theorem rootBad_ge (q₀ : ℕ) (h : X.LocGoodRoot q₀) (hns : X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀)) :
    DOut.pfail (X.rootOut q₀) +
      ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
        X.accRoot q₀ w * (if X.NiceRoot q₀ w then 0 else 1) ≤ X.rootBad q₀ := by
  classical
  unfold rootBad
  rw [if_pos h, if_pos hns, zero_add]
  unfold DOut.pfail
  have e : (X.rootOut q₀).prob DOut.IsFail = (X.rootOut q₀).prob (fun o => o = .fail) := by
    unfold Dist.prob; congr 1; funext o; cases o <;> simp [DOut.IsFail]
  rw [e]

end DescCtx
end IntegerFactorization


namespace IntegerFactorization

open Real Polynomial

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
  classical
  refine EvParams.of_eventually ?_
  filter_upwards [eventually_LargeN] with N hL P hPN hP C hCP _ _ q₀ hq₀ c₁ _ c₂ _ _ _
  subst hPN; subst hCP
  set X := DescCtx.mk C c₁ c₂ with hX
  have hJ := Params.four_le_J hP hL
  set R := (C.P.J - 1) / 2 + 1 with hR
  rw [← pfail_add_notFail]
  have hsumnn : ∀ r, 0 ≤ X.rootSum q₀ r := X.rootSum_nonneg q₀
  have hsum0 : X.rootSum q₀ 0 ≤ ∑ r ∈ Finset.range (R + 1), X.rootSum q₀ r :=
    Finset.single_le_sum (f := fun r => X.rootSum q₀ r) (fun r _ => hsumnn r)
      (Finset.mem_range.2 (by omega))
  have hR1 : (C.P.J - 1) / 2 + 2 = R + 1 := by omega
  rw [hR1]
  have hv1 : DOut.pfail (X.descentTree q₀) ≤ 1 := DescCtx.pfail_le_one (X.valid_descentTree q₀)
  have e0 : X.rootSum q₀ 0 = X.rootBad q₀ := rfl
  by_cases hLG : ¬ X.LocGoodRoot q₀
  · have : X.rootBad q₀ = 1 := by unfold DescCtx.rootBad; rw [if_neg hLG]
    linarith
  push Not at hLG
  rw [X.descentTree_eq]
  by_cases hns : ¬ C.P.NonSkewed q₀ (Params.rrat C.g₀ C.g₁ q₀)
  · rw [if_pos hns]
    have h1 : DOut.pfail (Dist.pure (DOut.fail : DOut DescRel)) = 1 := by
      simp [DOut.pfail, Dist.prob, DOut.IsFail]
    rw [h1]
    have : 1 ≤ X.rootBad q₀ := by
      unfold DescCtx.rootBad
      rw [if_pos hLG, if_neg hns]
      have a1 : 0 ≤ (X.rootOut q₀).prob (fun o => o = .fail) :=
        Dist.prob_nonneg (valid_trialLoop _ (X.valid_rootTrial _)).1 _
      have a2 : 0 ≤ ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀),
          X.accRoot q₀ w * (if X.NiceRoot q₀ w then 0 else 1) :=
        Finset.sum_nonneg fun w _ => mul_nonneg (X.accRoot_nonneg q₀ w) (by split_ifs <;> norm_num)
      linarith
    linarith
  rw [if_neg hns, DOut.pfail_bindD]
  push Not at hns
  -- budget for the children
  set Ψ : TNode → ℝ := fun k => ∑ r ∈ Finset.range R, X.badSum r k with hΨ
  have hΨ0 : ∀ k, 0 ≤ Ψ k := fun k => Finset.sum_nonneg fun r _ => X.badSum_nonneg r k
  have hQN : C.P.Q0 < C.N := by
    have h4 := Params.Q0_spec (P := C.P) hP.four_le_N
    have hr : 1 ≤ 2 * C.P.r0 := by
      have hΥ := abs_le.1 hP.Υh_near; have := hL.U
      have := (Params.r0_bounds (P := C.P) (by
        have : (0 : ℝ) ≤ C.P.Υh := by linarith
        exact_mod_cast this)).1
      have : (1 : ℝ) ≤ C.P.r0 := by linarith
      have : 1 ≤ C.P.r0 := by exact_mod_cast this
      omega
    have hQ1 : 1 ≤ C.P.Q0 := by
      obtain ⟨h160, -, -⟩ := Params.Q0_facts hP hL
      have : (1 : ℝ) ≤ C.P.Q0 := by linarith
      exact_mod_cast this
    have : C.P.Q0 ≤ C.P.Q0 ^ (2 * C.P.r0) := Nat.le_self_pow (by omega) _
    show C.P.Q0 < C.P.N; omega
  have hY2 : C.P.Y 2 ≤ C.P.ycap 0 := by unfold Params.ycap; rw [show min (0 + 2) C.P.J = 2 by omega]
  set sS := (C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀)).filter (fun w => Int.gcd w.1 w.2 = 1)
  have hsupp : (X.rootOut q₀).All fun o => ∀ a, o = .ok a → a.1 ∈ sS := by
    have := all_trialLoop_ok (C.P.Ttry q₀ 2.75) (X.rootTrial_acc q₀)
    intro z hz a ha
    obtain ⟨h1, h2⟩ := this z hz a ha
    exact Finset.mem_filter.2 ⟨h1, h2⟩
  have hTv := valid_trialLoop (C.P.Ttry q₀ 2.75) (X.valid_rootTrial q₀)
  set bnd : ℤ × ℤ → ℝ := fun w => if X.NiceRoot q₀ w then ((X.rootKids w).map Ψ).sum else 1
    with hbnd
  have hbnd0 : ∀ w, 0 ≤ bnd w := fun w => by
    simp only [hbnd]; split_ifs
    · exact List.sum_nonneg fun z hz => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz; exact hΨ0 k
    · norm_num
  have hcv : ∀ a, (X.rootCont a).Valid := fun a =>
    DOut.valid_bindD (DOut.valid_seqList _ fun p =>
      X.valid_childGate _ _ (X.valid_algNode _ _ _ _ _ _)) fun _ => Dist.valid_pure _
  have Hexp : ∀ a : (ℤ × ℤ) × ℤ, a.1 ∈ sS → DOut.pfail (X.rootCont a) ≤ bnd a.1 := by
    intro a ha
    obtain ⟨-, hgcd⟩ := Finset.mem_filter.1 ha
    set w := a.1
    by_cases hN : X.NiceRoot q₀ w
    · simp only [hbnd, if_pos hN]
      unfold DescCtx.rootCont
      refine (DOut.pfail_bindD_le (DOut.valid_seqList _ fun p =>
        X.valid_childGate _ _ (X.valid_algNode _ _ _ _ _ _)) le_rfl
        (fun _ => by simp [DOut.pfail, Dist.prob, DOut.IsFail])).trans ?_
      rw [add_zero]
      refine (DOut.pfail_seqList_le _ fun p =>
        X.valid_childGate _ _ (X.valid_algNode _ _ _ _ _ _)).trans ?_
      set l1 := DescCtx.childPrimes (X.fs .one w) C.P.B (C.P.Y 2) (X.cds .one)
      set l2 := (DescCtx.childPrimes (X.fs .one w) C.P.B (C.P.Y 2) 1).filter fun (p : ℕ) => ¬ (p : ℤ) ∣ w.2
      have hn1 : l1.Nodup := DescCtx.childPrimes_nodup _ _ _ _
      have hn2 : l2.Nodup := (DescCtx.childPrimes_nodup _ _ _ _).filter _
      have hterm : ∀ p ∈ l1, DOut.pfail (X.childGate p w (X.algNode C.P.J .one p (DescCtx.childRes p w)
          [(w, X.fs .one w, X.fs .two w)] 1)) ≤ Ψ ⟨.one, p, DescCtx.childRes p w, [(w, X.fs .one w, X.fs .two w)]⟩ := by
        intro p hp
        obtain ⟨hI, hpp, hpd, hpc, -⟩ := DescCtx.mem_childPrimes.1 hp
        obtain ⟨hBp, hpy⟩ := Finset.mem_Ioc.1 hI
        have hb : ¬ (p : ℤ) ∣ w.2 := C.not_dvd_snd hpp hgcd (c := c₁) hpd hpc
        have hgN : Nat.gcd p X.C.N ≠ X.C.N := by
          intro h
          have : X.C.N ∣ p := h ▸ Nat.gcd_dvd_left p X.C.N
          have := Nat.le_of_dvd hpp.pos this
          have := Params.Y_le_Q0 hP hL 2
          show False; simp only [hX] at *; omega
        obtain ⟨j', hj', hj'J, hj'b⟩ := Params.bucket_of_le_ycap hP hL hBp (hpy.trans hY2)
        have hbk' := Params.bucket_eq hP hL hj'J hj'b
        have hdk : DescCtx.depth C.P p ≤ R := by unfold DescCtx.depth; rw [hbk']; omega
        have := X.algNode_pfail hP hL C.P.J ⟨.one, p, DescCtx.childRes p w, [(w, X.fs .one w, X.fs .two w)]⟩ 1
          ⟨j', hj'J, hj'b⟩ (show DescCtx.depth C.P p ≤ C.P.J by unfold DescCtx.depth; omega)
        refine (X.pfail_childGate_le p w _ (X.valid_algNode _ _ _ _ _ _) hb hgN).trans
          (this.trans ?_)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdk)
          fun r _ _ => X.badSum_nonneg r _
      have hsub : l1.toFinset ⊆ l2.toFinset := by
        intro p hp
        rw [List.mem_toFinset] at hp ⊢
        obtain ⟨hI, hpp, hpd, hpc, hodd⟩ := DescCtx.mem_childPrimes.1 hp
        have hb : ¬ (p : ℤ) ∣ w.2 := C.not_dvd_snd hpp hgcd (c := c₁) hpd hpc
        exact List.mem_filter.2 ⟨DescCtx.mem_childPrimes.2 ⟨hI, hpp, hpd, fun h => hpp.one_lt.ne'
          (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h), hodd⟩, decide_eq_true hb⟩
      calc (l1.map fun p => DOut.pfail (X.childGate p w (X.algNode C.P.J .one p (DescCtx.childRes p w)
              [(w, X.fs .one w, X.fs .two w)] 1))).sum
          ≤ (l1.map fun p => Ψ ⟨.one, p, DescCtx.childRes p w, [(w, X.fs .one w, X.fs .two w)]⟩).sum :=
            List.sum_le_sum fun p hp => hterm p hp
        _ = ∑ p ∈ l1.toFinset, Ψ ⟨.one, p, DescCtx.childRes p w, [(w, X.fs .one w, X.fs .two w)]⟩ :=
            (List.sum_toFinset _ hn1).symm
        _ ≤ ∑ p ∈ l2.toFinset, Ψ ⟨.one, p, DescCtx.childRes p w, [(w, X.fs .one w, X.fs .two w)]⟩ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hΨ0 _
        _ = ((X.rootKids w).map Ψ).sum := by
            rw [List.sum_toFinset _ hn2]; unfold DescCtx.rootKids; rw [List.map_map]; rfl
    · simp only [hbnd, if_neg hN]
      exact DescCtx.pfail_le_one (hcv a)
  have h1 := DOut.expect_ok_le_key (X.rootOut q₀) hTv.1 X.rootCont Prod.fst sS hsupp bnd Hexp
  have hacc : ∀ w, (X.rootOut q₀).prob (fun o => ∃ a, o = .ok a ∧ a.1 = w) = X.accRoot q₀ w := by
    intro w
    unfold DescCtx.accRoot Dist.prob; congr 1; funext o
    have : (∃ a : (ℤ × ℤ) × ℤ, o = .ok a ∧ a.1 = w) ↔ ∃ n, o = .ok (w, n) := by
      constructor
      · rintro ⟨⟨w', n⟩, rfl, rfl⟩; exact ⟨n, rfl⟩
      · rintro ⟨n, rfl⟩; exact ⟨(w, n), rfl, rfl⟩
    simp only [this]
  simp only [hacc] at h1
  have h2 : ∑ w ∈ sS, X.accRoot q₀ w * bnd w ≤
      ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀), X.accRoot q₀ w * bnd w :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun w _ _ => mul_nonneg (X.accRoot_nonneg q₀ w) (hbnd0 w)
  have h3 : ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀), X.accRoot q₀ w * bnd w =
      ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀),
        X.accRoot q₀ w * (if X.NiceRoot q₀ w then 0 else 1) +
      ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀),
        X.accRoot q₀ w * (if X.NiceRoot q₀ w then ((X.rootKids w).map Ψ).sum else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [hbnd]; split_ifs <;> ring
  have h4 : ∑ w ∈ C.P.latBox q₀ (Params.rrat C.g₀ C.g₁ q₀),
      X.accRoot q₀ w * (if X.NiceRoot q₀ w then ((X.rootKids w).map Ψ).sum else 0) =
      ∑ r ∈ Finset.range R, X.rootSum q₀ (r + 1) := by
    have e : ∀ r, X.rootSum q₀ (r + 1) = X.rootStep q₀ (X.badSum r) := fun r => rfl
    simp only [e, DescCtx.rootStep, if_pos hLG]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    split_ifs
    · simp only [hΨ]; rw [DescCtx.list_sum_finset_sum]
    · simp
  have h5 := X.rootBad_ge q₀ hLG hns
  have h6 : ∑ r ∈ Finset.range (R + 1), X.rootSum q₀ r =
      X.rootSum q₀ 0 + ∑ r ∈ Finset.range R, X.rootSum q₀ (r + 1) := by
    rw [Finset.sum_range_succ']; ring
  rw [h6, e0]
  linarith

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

end IntegerFactorization
