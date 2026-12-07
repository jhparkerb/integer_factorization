module

public import IntegerFactorization.Sec6.Descent
public import IntegerFactorization.Sec4.Lemma442
public import IntegerFactorization.Sec3.Lemma364

@[expose] public section

/-!
# Lemma 4.6(2), path telescoping (PDF pp. 40–41): the relaxed tree

The descent tree of Definition 4.5 is analysed through a *relaxed* tree (PDF p. 40):
the candidate children of a node are taken without the filter `p ∤ c_{s,d}`, so that they are a
deterministic function of `(a*_t, f₁(a*_t), f₂(a*_t))`.

For fixed `(c̃⁽¹⁾, c̃⁽²⁾)` (a `DescCtx`) and a node `v`:
* `nodeBad v` is the probability that the node goes *bad*: it is not locally good, its entry
  checks fail, its trial loop fails, or it accepts an `a*` that is not *nice* (`a* ∉ A_clean`,
  or `E_sk(a*)`); at the root, `E_sk^{(0)}(a*₀)`, `a*₀ ∉ R_{q₀}`, or cross-divisibility.
* `nodeStep ψ v = 1_{locally good} ∑_a Pr[accept a] 1_{a nice} ∑_{children k} ψ(k)`.
* `rootBad`, `rootStep`: the same at the root.

Steps (each with its paper reference; all proved):
* `descentTreeC_fail_le_sum_rootSumC` (failure localization, Sec6/TreeLocalC.lean):
  `Pr[DescentTree(q₀) = FAIL] ≤ ∑_{r ≤ r_max} rootSumC r`;
  a statement about the program (union bound over `seqList`, depth `≤ r_max`).
* `E2_nodeBadC_le`, `E2_rootBadC_le` (Lemma 4.4(1),(2), Lemma 3.6(4), Lemma 4.2(2),(4)): on the
  history slices, `E[1_{B̃²_core} nodeBad] ≤ 2e^{−25(ln ln N)²}`.
* `E2_nodeStep_le`, `E2_rootStep_le` (tower property, `Pr[accept a] ≤ 2X_a/μ` on locally good
  nodes, `≤ log₂ N` candidate children, smoothness-cancelling bound `< 3`): one level of the
  backward telescoping costs a factor `3 log₂ N`.

`E2_nodeStep_le` is in `Sec6/TreeCancel.lean`, `E2_rootStep_le` in `Sec6/TreeRoot.lean`,
`E2_nodeBadC_le` and `E2_rootBadC_le` in `Sec6/TreeBadC.lean`; the assembly for the capped tree is
`E2_treeFailC_le` (`Sec6/TreeBadC.lean`). -/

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
  X.C.P.acleanOf X.C.g₀ X.C.g₁ (X.nd v).anc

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
  · rw [ite_eq_left hg]
    have h1 : 0 ≤ (X.trialOut v).prob (fun o => o = .fail) :=
      Dist.prob_nonneg (valid_trialLoop _ (X.valid_nodeTrial _ _ _ _ _)).1 _
    have h2 : 0 ≤ ∑ w ∈ X.C.P.latBox v.q v.rq, X.acc v w * (if X.Nice v w then 0 else 1) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (X.acc_nonneg v w) (by split_ifs <;> norm_num)
    have h3 : (0 : ℝ) ≤ if Nat.gcd v.q X.C.N = X.C.N ∨ ¬ X.nodeChecks v.ι v.q v.rq v.H
        then 1 else 0 := by split_ifs <;> norm_num
    linarith
  · rw [ite_eq_right hg]; norm_num

theorem rootBad_nonneg (q₀ : ℕ) : 0 ≤ X.rootBad q₀ := by
  classical
  unfold rootBad
  by_cases hg : X.LocGoodRoot q₀
  · rw [ite_eq_left hg]
    have h1 : 0 ≤ (X.rootOut q₀).prob (fun o => o = .fail) :=
      Dist.prob_nonneg (valid_trialLoop _ (X.valid_rootTrial _)).1 _
    have h2 : 0 ≤ ∑ w ∈ X.C.P.latBox q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀),
        X.accRoot q₀ w * (if X.NiceRoot q₀ w then 0 else 1) :=
      Finset.sum_nonneg fun w _ => mul_nonneg (X.accRoot_nonneg q₀ w) (by split_ifs <;> norm_num)
    have h3 : (0 : ℝ) ≤ if X.C.P.NonSkewed q₀ (Params.rrat X.C.g₀ X.C.g₁ q₀) then 0 else 1 := by
      split_ifs <;> norm_num
    linarith
  · rw [ite_eq_right hg]; norm_num

end DescCtx

end IntegerFactorization

/-! ### Failure probabilities of the descent (used by `descentTreeC_fail_le_sum_rootSumC`) -/

namespace IntegerFactorization
open Real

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

end IntegerFactorization

namespace IntegerFactorization
open Real

/-- Buckets are unique: `q ∈ I_j`, `j < J` gives `bucket q = j`. -/
theorem Params.bucket_eq {P : Params} (hP : P.Spec) (hL : LargeN P.N) {j q : ℕ} (hj : j < P.J)
    (hq : P.InBucket j q) : P.bucket q = j := by
  classical
  have hex : ∃ j, j < P.J ∧ P.InBucket j q := ⟨j, hj, hq⟩
  unfold Params.bucket
  rw [dite_eq_left hex]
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
  simp only [Fin.val_castSucc] at hf0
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

/-- Depth budget of a node in bucket `j`. -/
noncomputable def depth (P : Params) (q : ℕ) : ℕ := (P.J - P.bucket q + 1) / 2

end DescCtx
end IntegerFactorization

namespace IntegerFactorization

open Real Polynomial

/-! ### Skeleton steps of the path telescoping -/

end IntegerFactorization
