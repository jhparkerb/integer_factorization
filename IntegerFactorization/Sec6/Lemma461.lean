module

public import IntegerFactorization.Sec6.DescentCostBound
public import IntegerFactorization.Sec6.DescentVisits

@[expose] public section

/-!
# Lemma 4.6(1): tree size and the range of the `Factor` calls (PDF p. 39 statement, p. 39 proof)

Lemma 4.6(1) (PDF p. 39): "Let `N ≥ N₀` have no prime factors `≤ B`, fix `(g₀, g₁) ∈ G_box`
satisfying `|Q₀(g₀, g₁)| ≥ 4/5 |P₀(g₀, g₁)|` (Lemma 4.3), and draw `c̃⁽¹⁾, c̃⁽²⁾` independently
from `P_alg` (Lemma 4.2(2)). Then: (1) … Every execution of `DescentTree(q₀)` visits at most
`(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)` nodes in total, and every integer `m` passed to `Factor`
satisfies `2 ≤ m ≤ N^{1/10} ≤ ⌊½√N⌋`." The tree is Definition 4.5's capped `DescentTree`
over `Comp` (`DescCtx.descentTreeC`), which takes the recursive `Factor` as the parameter `fac`.
`lemma_4_6_1` states it in this form; `descentTreeC_visits_factorRange` states it under weaker
hypotheses, and `lemma_4_6_1` is derived from it.

* **Visited nodes.** The nodes an execution visits are the root and every `AlgNode` called,
  whatever the execution outputs (`FAIL`, `SPLIT` or a tree). `DescCtx.descentVisits q₀ ω` counts
  them for the execution on the coin sequence `ω`: an instrumented copy of the program
  (`descentTreeV`, Sec6/DescentVisits.lean) runs the same steps on the same coins and adds the
  calls, and projects onto `descentTreeC` (`proj_descentTreeV`). "Visits at most `K` nodes" is
  `descentVisits q₀ ω ≤ K` for every `ω`, with `K = (log₂ N)^{⌈J/2⌉+1}`
  (`Params.descentNodes`), and `K ≤ exp((ln ln N)²)` (`descentNodes_le_exp`). A returned tree
  records exactly the visited nodes (its root and `nodes`).
* **The integers passed to `Factor`.** "Every integer `m` passed to `Factor` satisfies
  `2 ≤ m ≤ N^{1/10}`" is: `DescentTree(q₀)` is the same computation (on every coin sequence, with
  the same value, time and space) for every `Factor` that agrees with the given one on
  `[2, N^{1/10}]`. Taking a `Factor` that diverges off `[2, N^{1/10}]` shows that no execution
  calls it elsewhere. And `N^{1/10} ≤ ⌊½√N⌋` (`rpow_tenth_le_sqrtHalf`).

Hypotheses. `lemma_4_6_1` carries the paper's: `N ≥ N₀` without prime factors `≤ B`,
`(g₀, g₁) ∈ G_box` with `|Q₀(g₀, g₁)| ≥ 4/5 |P₀(g₀, g₁)|`, Definition 4.1's hypotheses
(`PolyCtx.Hyp`), `c̃⁽¹⁾, c̃⁽²⁾` in the support `L̃_N ∩ B̃` of `P_alg`, `q₀ ∈ P₀(g₀, g₁)`, and
`Factor` returning a value with zero error. `descentTreeC_visits_factorRange` shows what part (1)
uses of them: the visit count needs `N ≥ N₁` and `Factor` with zero error on `[2, ½√N]`
(nothing is assumed of it elsewhere); the range of the `Factor` calls needs in addition
`DescCtx.DescHyp` (`X.C.Hyp` and `c̃⁽¹⁾, c̃⁽²⁾ ∈ B̃`), `q₀` a prime in `(Q₀/2, Q₀]`, and
`Factor` returning a value on `[2, ½√N]`. No prime factor `≤ B`, `G_box` and
`|Q₀(g₀, g₁)| ≥ 4/5 |P₀(g₀, g₁)|` are not used by part (1).

The proof is the paper's: children of `q ∈ I_j` lie in `I_{j'}`, `j' ≥ j + 2` (Lemma 2.8(3)), and
a node has at most `log₂ N` children, so every execution visits at most
`1 + ⌊log₂ N⌋ · ∑_{r ≤ (J−2)/2} ⌊log₂ N⌋^r` nodes (`allOut_descentTreeV`); the size estimates
`DescCtx.Tenth` (`f_ι(a) ≤ N^{1/10}`, `n_rat ≤ N^{1/10}`, `Δ_t ≤ E²_{Q₀} ≤ N^{1/10}`, PDF p. 39)
put every argument of `Factor` in `[2, N^{1/10}]`: run with a `Factor` that diverges off that
range, the counted recursion (`cst_descentTreeC`, Sec6/DescentCostRoot.lean) still returns on
every coin sequence, and a computation that returns never reached a diverging call
(`Comp.LeDef`, `descentTreeC_leDef`).

The cost bounds of `DescentTree` (Sec6/DescentCostC.lean, Steps 2 and 4 of the proof of
Theorem 1.1) take the node count of the returned trees (`allOut_nodes_of_visits`) and the range of
the `Factor` calls from `descentTreeC_visits_factorRange`: their hypotheses are `DescHyp` or
`DescHypBox` and `q₀` a prime in `(Q₀/2, Q₀]`, which do not give those of `lemma_4_6_1`.
-/

namespace IntegerFactorization

open Real LapCost
open scoped ENNReal _root_.IntegerFactorization.Comp

/-! ### The definedness order on `Comp` -/

namespace Comp

variable {α β : Type}

/-- `c` is below `c'` in the definedness order: on every coin sequence on which `c` returns,
`c'` returns the same value at the same cost. -/
def LeDef (c c' : Comp α) : Prop := ∀ ω p, c ω = some p → c' ω = some p

theorem leDef_refl (c : Comp α) : LeDef c c := fun _ _ h => h

theorem leDef_never (c : Comp α) : LeDef never c := fun _ _ h => by cases h

/-- A computation that returns on every coin sequence is equal to every computation above it. -/
theorem LeDef.eq_of_returns {c c' : Comp α} (h : LeDef c c') (hr : c.Returns) : c' = c := by
  funext ω
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (hr ω)
  rw [hp, h ω p hp]

theorem leDef_seqWith (k : α → Cost → Cost → Cost) {c c' : Comp α} {f f' : α → Comp β}
    (hc : LeDef c c') (hf : ∀ x, LeDef (f x) (f' x)) :
    LeDef (seqWith k c f) (seqWith k c' f') := by
  intro ω p h
  simp only [seqWith] at h ⊢
  rcases hcω : c (evens ω) with _ | ⟨x, q⟩
  · rw [hcω] at h; cases h
  · rw [hcω, Option.bind_some] at h
    rw [hc _ _ hcω, Option.bind_some]
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hf x _ _ hr]; rfl

theorem leDef_bind [Sized α] {c c' : Comp α} {f f' : α → Comp β} (hc : LeDef c c')
    (hf : ∀ x, LeDef (f x) (f' x)) : LeDef (c >>=ᶜ f) (c' >>=ᶜ f') := by
  rw [bind_eq_seqWith, bind_eq_seqWith]; exact leDef_seqWith _ hc hf

theorem leDef_ite {p : Prop} [Decidable p] {c c' d d' : Comp α} (hc : LeDef c c')
    (hd : LeDef d d') : LeDef (if p then c else d) (if p then c' else d') := by
  split
  · exact hc
  · exact hd

theorem leDef_iterate {γ σ : Type} [Sized σ] {step step' : γ → σ → Comp σ}
    (h : ∀ x s, LeDef (step x s) (step' x s)) :
    ∀ l s, LeDef (iterate step l s) (iterate step' l s)
  | [], _ => leDef_refl _
  | x :: xs, s => leDef_seqWith _ (h x s) fun s' => leDef_iterate h xs s'

theorem leDef_gateC {γ : Type} (N g : ℕ) (mkSplit : ℕ → γ) (onN : γ) {k k' : Comp γ}
    (h : LeDef k k') : LeDef (gateC N g mkSplit onN k) (gateC N g mkSplit onN k') := by
  unfold gateC
  exact leDef_ite (leDef_refl _) (leDef_ite (leDef_refl _) h)

theorem leDef_allC {γ : Type} {test test' : γ → Comp Bool} (h : ∀ x, LeDef (test x) (test' x))
    (l : List γ) : LeDef (allC test l) (allC test' l) :=
  leDef_iterate (fun x b => by unfold allPass; exact leDef_ite (h x) (leDef_refl _)) l true

theorem leDef_trialLoopC {γ : Type} [Sized γ] {trial trial' : Comp (TrialStep γ)}
    (h : LeDef trial trial') (T : ℕ) : LeDef (trialLoopC trial T) (trialLoopC trial' T) :=
  leDef_bind (leDef_iterate (fun _ s => by
    rcases s with _ | _ | g | a
    · exact h
    · exact leDef_refl _
    · exact leDef_refl _
    · exact leDef_refl _) _ _) fun _ => leDef_refl _

theorem leDef_bindDC {γ δ : Type} [Sized γ] {c c' : Comp (DOut γ)} {f f' : γ → Comp (DOut δ)}
    (hc : LeDef c c') (hf : ∀ a, LeDef (f a) (f' a)) : LeDef (bindDC c f) (bindDC c' f') :=
  leDef_bind hc fun o => by
    rcases o with _ | g | a
    · exact leDef_refl _
    · exact leDef_refl _
    · exact hf a

theorem leDef_seqC {γ δ : Type} [Sized δ] {body body' : γ → Comp (DOut (List δ))}
    (h : ∀ x, LeDef (body x) (body' x)) (l : List γ) : LeDef (seqC body l) (seqC body' l) :=
  leDef_iterate (fun x s => by
    rcases s with _ | g | acc
    · exact leDef_refl _
    · exact leDef_refl _
    · exact leDef_bindDC (h x) fun _ => leDef_refl _) l _

end Comp

/-! ### `DescentTree` is monotone in `Factor` -/

namespace DescCtx

open _root_.IntegerFactorization.Comp

variable (X : DescCtx) (prim : Primitives) {fac fac' : ℕ → Comp (List (ℕ × ℕ))}

/-- `LeDef` goals on the program text: a bind, a test or a gate on both sides alike, closed by
`LeDef` hypotheses or reflexivity. -/
local macro "leDef_tac" : tactic => `(tactic| repeat' (first
  | with_reducible exact leDef_refl _
  | apply_assumption
  | refine leDef_gateC _ _ _ _ ?_
  | refine leDef_allC (fun _ => ?_) _
  | refine leDef_bindDC ?_ fun _ => ?_
  | refine leDef_trialLoopC ?_ _
  | refine leDef_bind ?_ fun _ => ?_
  | refine leDef_ite ?_ ?_
  | split))

theorem leDef_factorPosC (h : ∀ m, LeDef (fac m) (fac' m)) (m : ℤ) :
    LeDef (factorPosC fac m) (factorPosC fac' m) := by
  unfold factorPosC
  exact leDef_ite (leDef_refl _) (h _)

theorem leDef_rootTrialC [StatedStepCosts prim.C] (h : ∀ m, LeDef (fac m) (fac' m)) (s : ℤ)
    (q₀ : ℕ) (E : ℤ) (bd : BoxData) :
    LeDef (X.rootTrialC prim fac s q₀ E bd) (X.rootTrialC prim fac' s q₀ E bd) := by
  have hf := leDef_factorPosC h
  unfold rootTrialC
  dsimp only
  leDef_tac

theorem leDef_ancCheckC [StatedStepCosts prim.C] (h : ∀ m, LeDef (fac m) (fac' m)) (s : ℤ)
    (q : ℕ) (E : ℤ) (H : List HEntry) (w : ℤ × ℤ) (e : HEntry) :
    LeDef (X.ancCheckC prim fac s q E H w e) (X.ancCheckC prim fac' s q E H w e) := by
  have hf := leDef_factorPosC h
  unfold ancCheckC
  leDef_tac

theorem leDef_nodeTrialC [StatedStepCosts prim.C] (h : ∀ m, LeDef (fac m) (fac' m)) (s : ℤ)
    (ι : Side) (j q : ℕ) (E : ℤ) (bd : BoxData) (H : List HEntry) :
    LeDef (X.nodeTrialC prim fac s ι j q E bd H) (X.nodeTrialC prim fac' s ι j q E bd H) := by
  have hf := leDef_factorPosC h
  have ha := X.leDef_ancCheckC prim h s q E H
  unfold nodeTrialC
  dsimp only
  leDef_tac

theorem leDef_kidsC {γ : Type} [Sized γ] (y : ℕ) (cd : ℤ) (w : ℤ × ℤ) (fs : List (ℕ × ℕ))
    {call call' : ℕ → ℕ → Comp (DOut (List γ))} (h : ∀ p r, LeDef (call p r) (call' p r)) :
    LeDef (X.kidsC prim y cd w fs call) (X.kidsC prim y cd w fs call') := by
  unfold kidsC childGateC
  exact leDef_seqC (fun pe => leDef_bind (leDef_refl _) fun t => leDef_ite
    (leDef_bind (leDef_refl _) fun _ => leDef_gateC _ _ _ _ (leDef_bind (leDef_refl _)
      fun _ => leDef_ite (leDef_refl _) (leDef_bind (leDef_refl _) fun _ => h _ _)))
    (leDef_refl _)) fs

theorem leDef_algNodeC [StatedStepCosts prim.C] (h : ∀ m, LeDef (fac m) (fac' m)) (s : ℤ) :
    ∀ fuel ι q rq H σ,
      LeDef (X.algNodeC prim fac s fuel ι q rq H σ) (X.algNodeC prim fac' s fuel ι q rq H σ)
  | 0, _, _, _, _, _ => leDef_refl _
  | fuel + 1, ι, q, rq, H, σ => by
    have ht := fun j q E bd => X.leDef_nodeTrialC prim h s ι j q E bd H
    have ih := leDef_algNodeC h s fuel
    have hk := fun y cd w fs (ι' : Side) H' σ' =>
      X.leDef_kidsC prim y cd w fs (call := fun p r => X.algNodeC prim fac s fuel ι' p r H' σ')
        (call' := fun p r => X.algNodeC prim fac' s fuel ι' p r H' σ') fun p r => ih ι' p r H' σ'
    rw [algNodeC, algNodeC]
    dsimp only
    leDef_tac

/-- **`DescentTree(q₀)` is monotone in `Factor`**: a `Factor` below another in the definedness
order gives a `DescentTree` below the other's. -/
theorem descentTreeC_leDef [StatedStepCosts prim.C] (h : ∀ m, LeDef (fac m) (fac' m)) (q₀ : ℕ) :
    LeDef (X.descentTreeC prim fac q₀) (X.descentTreeC prim fac' q₀) := by
  have hf := leDef_factorPosC h
  have ht := fun s E bd => X.leDef_rootTrialC prim h s q₀ E bd
  have hk := fun y cd w fs s H' =>
    X.leDef_kidsC prim y cd w fs (call := fun p r => X.algNodeC prim fac s X.C.P.J .one p r H' 1)
      (call' := fun p r => X.algNodeC prim fac' s X.C.P.J .one p r H' 1)
      fun p r => X.leDef_algNodeC prim h s _ _ _ _ _ _
  unfold descentTreeC
  dsimp only
  leDef_tac

end DescCtx

/-! ### The unit of the count -/

namespace DescCtx

/-- The unit and the operand bound of the count satisfy `Sz`. -/
theorem sz_desc {X : DescCtx} {prim : Primitives} :
    X.Sz prim (Bop prim.C (lg X.C.N)) (Vu prim.C (lg X.C.N)) := by
  set n := lg X.C.N with hn
  set C := prim.C
  have hn1 : 1 ≤ n := one_le_lg _
  set B := Bop C n with hB
  have hB1 : 48 ≤ B := by
    rw [hB]; unfold Bop
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn1
    nlinarith
  have hpow : 1 ≤ n ^ C := Nat.one_le_pow _ _ hn1
  have hV : Vu C n = (C + 7) * (B + 1) ^ 2 * n ^ C := rfl
  have hBB : B ≤ (B + 1) ^ 2 := by nlinarith
  have hV1 : (C + 7) * (B + 1) ^ 2 ≤ Vu C n := by
    rw [hV]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hn3 : n ^ 3 ≤ (B + 1) ^ 2 := by
    have h1 : n ^ 2 ≤ B := by rw [hB]; unfold Bop; nlinarith
    calc n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by norm_num)
      _ = n ^ 2 * n ^ 2 := by ring
      _ ≤ B * B := Nat.mul_le_mul h1 h1
      _ ≤ (B + 1) ^ 2 := by nlinarith
  refine ⟨⟨by omega, ?_, ?_⟩, le_rfl, ?_, ?_, ?_, ?_⟩
  · calc C * B ^ 2 ≤ (C + 7) * (B + 1) ^ 2 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ _ := hV1
  · calc 7 * (B + 1) + C * B ≤ (C + 7) * (B + 1) := by nlinarith
      _ ≤ (C + 7) * (B + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
      _ ≤ _ := hV1
  · rw [hV]
    calc C * n ^ C ≤ ((C + 7) * (B + 1) ^ 2) * n ^ C :=
          Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_mul_of_pos_right _
            (pow_pos (by omega) 2)))
      _ = _ := rfl
  · -- `B = 16 (C + 3) n²` (`Bop`) and `6075 C ≤ 256 (C + 7)(C + 3)²`
    have hBe : B = (C + 3) * (16 * n ^ 2) := by rw [hB]; rfl
    have hn34 : n ^ 3 ≤ n ^ 4 := Nat.pow_le_pow_right hn1 (by norm_num)
    have h4 : 256 * (C + 3) ^ 2 * n ^ 4 ≤ (B + 1) ^ 2 := by
      have e : 256 * (C + 3) ^ 2 * n ^ 4 = B ^ 2 := by rw [hBe]; ring
      rw [e]; exact Nat.pow_le_pow_left (by omega) 2
    have hc : 6075 * C ≤ 256 * ((C + 7) * (C + 3) ^ 2) := by nlinarith
    calc 6075 * (C * n ^ 3) ≤ 6075 * C * n ^ 4 := by
          rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn34)
      _ ≤ 256 * ((C + 7) * (C + 3) ^ 2) * n ^ 4 := Nat.mul_le_mul_right _ hc
      _ = (C + 7) * (256 * (C + 3) ^ 2 * n ^ 4) := by ring
      _ ≤ (C + 7) * (B + 1) ^ 2 := Nat.mul_le_mul_left _ h4
      _ ≤ _ := hV1
  · have h3 : 194 * n ^ 2 ≤ (B + 1) ^ 2 := by
      have : 194 * n ^ 2 ≤ B * B := by
        have hB48 : 48 * n ^ 2 ≤ B := by rw [hB]; unfold Bop; nlinarith
        have h1 : 48 * n ^ 2 * 48 ≤ B * B := Nat.mul_le_mul hB48 (by omega)
        omega
      nlinarith
    calc 194 * (C * n ^ 2) = C * (194 * n ^ 2) := by ring
      _ ≤ (C + 7) * (B + 1) ^ 2 := Nat.mul_le_mul (by omega) h3
      _ ≤ _ := hV1
  · rcases Nat.eq_zero_or_pos C with hC | hC
    · rw [show prim.C = 0 from hC, zero_mul, mul_zero]; exact Nat.zero_le _
    have hnC : n ≤ n ^ C := Nat.le_self_pow (by omega) n
    have hW : wtOpBits n ≤ 4 * n ^ 2 := by unfold wtOpBits; nlinarith
    have hB2 : 48 * n ^ 2 ≤ B := by rw [hB]; unfold Bop; nlinarith
    have h4 : 96 * n ^ 4 ≤ (B + 1) ^ 2 := by
      have : (48 * n ^ 2) ^ 2 ≤ (B + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    calc (3 * n + 3) * (C * wtOpBits n ^ 2) ≤ (6 * n) * (C * (4 * n ^ 2) ^ 2) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hW 2))
      _ = C * (96 * n ^ 4) * n := by ring
      _ ≤ (C + 7) * (B + 1) ^ 2 * n ^ C := Nat.mul_le_mul (Nat.mul_le_mul (by omega) h4) hnC
      _ = Vu C n := rfl

end DescCtx

/-! ### `N^{1/10} ≤ ⌊½√N⌋` -/

/-- `N^{1/10} ≤ ⌊½√N⌋` for `N ≥ 2^{10}` (Lemma 4.6(1), PDF p. 39). -/
theorem rpow_tenth_le_sqrtHalf {N : ℕ} (hN : 2 ^ 10 ≤ N) :
    (N : ℝ) ^ ((1 : ℝ) / 10) ≤ ((Nat.sqrt N / 2 : ℕ) : ℝ) := by
  set y := (N : ℝ) ^ ((1 : ℝ) / 10) with hy
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hy2 : 2 ≤ y := by
    have h1 : ((2 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← h1, hy]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num)
  have hy5 : y ^ 5 = √(N : ℝ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hN0, Real.sqrt_eq_rpow]; norm_num
  have hs := Real.real_sqrt_lt_nat_sqrt_succ (a := N)
  have hdiv : (Nat.sqrt N : ℝ) ≤ 2 * ((Nat.sqrt N / 2 : ℕ) : ℝ) + 1 := by
    have := Nat.div_add_mod (Nat.sqrt N) 2
    have h2 := Nat.mod_lt (Nat.sqrt N) (show 0 < 2 by norm_num)
    have : Nat.sqrt N ≤ 2 * (Nat.sqrt N / 2) + 1 := by omega
    exact_mod_cast this
  have hy4 : 16 ≤ y ^ 4 := by
    have : (2 : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (by norm_num) hy2 4
    norm_num at this; exact this
  have : 16 * y ≤ y ^ 5 := by
    have : y ^ 5 = y ^ 4 * y := by ring
    rw [this]; nlinarith
  linarith

/-! ### Lemma 4.6(1) -/

namespace DescCtx

open _root_.IntegerFactorization.Comp

/-- The node bound of the trees `DescentTree(q₀)` returns, from the visit count: a returned tree
has visited its root and its `nodes`, so `|nodes| + 1 ≤ K` when every execution visits at most
`K` nodes. -/
theorem allOut_nodes_of_visits {X : DescCtx} {prim : Primitives} [StatedStepCosts prim.C]
    {fac : ℕ → Comp (List (ℕ × ℕ))} {q₀ : ℕ} {K : ℝ}
    (h1 : ∀ ω n, X.descentVisits prim fac q₀ ω = some n → (n : ℝ) ≤ K)
    (h2 : ∀ ω t, (X.descentTreeC prim fac q₀).out ω = some (.ok t) →
      X.descentVisits prim fac q₀ ω = some (t.nodes.length + 1)) :
    (X.descentTreeC prim fac q₀).AllOut fun o => ∀ t, o = .ok t →
      ((t.nodes.length + 1 : ℕ) : ℝ) ≤ K :=
  fun ω _ ho t ht => h1 ω _ (h2 ω t (ht ▸ ho))

/-- **The visit count of `DescentTree(q₀)` and the range of its `Factor` calls**, under weaker
hypotheses than Lemma 4.6's (`lemma_4_6_1` is derived from it): for `N ≥ N₁` and a `Factor`
(`fac`) with zero error on `[2, ½√N]` (nothing is assumed of it elsewhere),
1. every execution of `DescentTree(q₀)`, on any coin sequence and whatever it outputs, visits at
   most `(log₂ N)^{⌈J/2⌉+1}` nodes (`descentVisits`, `Params.descentNodes`), for every `q₀`;
2. an execution that returns a tree has visited exactly its root and its `nodes`;
3. `(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)`;
4. under `DescHyp` (`X.C.Hyp` and `c̃⁽¹⁾, c̃⁽²⁾ ∈ B̃`), for a prime `q₀ ∈ (Q₀/2, Q₀]` and a
   `Factor` that returns a value on `[2, ½√N]`, `DescentTree(q₀)` is the same computation for
   every `Factor` that agrees with `fac` on `[2, N^{1/10}]`: it passes `Factor` no integer outside
   `[2, N^{1/10}]`;
5. `N^{1/10} ≤ ⌊½√N⌋`.
The visit count needs of the descent context only the numbers `DescCtx.Num`. -/
theorem descentTreeC_visits_factorRange :
    ∃ N₁ : ℕ, ∀ X : DescCtx, X.C.P.Spec → N₁ ≤ X.C.N →
    X.C.P.descentNodes ≤ exp (log (log (X.C.N : ℝ)) ^ 2) ∧
    (X.C.N : ℝ) ^ ((1 : ℝ) / 10) ≤ X.C.P.sqrtHalf ∧
    ∀ (prim : Primitives) [StatedStepCosts prim.C] (fac : ℕ → Comp (List (ℕ × ℕ))),
      (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ √(X.C.N : ℝ) / 2 → (fac m).AllOut (· = facList m)) →
      ∀ q₀ : ℕ,
        (∀ ω n, X.descentVisits prim fac q₀ ω = some n → (n : ℝ) ≤ X.C.P.descentNodes) ∧
        (∀ ω t, (X.descentTreeC prim fac q₀).out ω = some (.ok t) →
          X.descentVisits prim fac q₀ ω = some (t.nodes.length + 1)) ∧
        (X.DescHyp → q₀.Prime → X.C.P.Q0 / 2 < q₀ → q₀ ≤ X.C.P.Q0 →
          (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ √(X.C.N : ℝ) / 2 → (fac m).Ok) →
          ∀ fac' : ℕ → Comp (List (ℕ × ℕ)),
          (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10) → fac' m = fac m) →
          X.descentTreeC prim fac' q₀ = X.descentTreeC prim fac q₀) := by
  obtain ⟨N₀, hN₀⟩ := num_eventually
  obtain ⟨N₂, hN₂⟩ := descentNodes_le_exp
  refine ⟨max (max N₀ N₂) (2 ^ 10), fun X hP hN => ?_⟩
  obtain ⟨hX, hTen⟩ := hN₀ X hP (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have hd := hN₂ X.C.P hP (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have h10 : (X.C.N : ℝ) ^ ((1 : ℝ) / 10) ≤ X.C.P.sqrtHalf :=
    rpow_tenth_le_sqrtHalf (le_trans (le_max_right _ _) hN)
  have hsq : (X.C.P.sqrtHalf : ℝ) ≤ √(X.C.N : ℝ) / 2 := by
    unfold Params.sqrtHalf
    have e2 : ((Nat.sqrt X.C.N / 2 : ℕ) : ℝ) ≤ (Nat.sqrt X.C.N : ℝ) / 2 := Nat.cast_div_le
    have e3 : (Nat.sqrt X.C.N : ℝ) ≤ √(X.C.N : ℝ) := Real.nat_sqrt_le_real_sqrt
    linarith
  refine ⟨hd, h10, fun prim _ fac hfac q₀ => ?_⟩
  have hfT : FacTo fac (X.C.P.sqrtHalf : ℤ) := fun m h1 h2 =>
    hfac m h1 ((show (m : ℝ) ≤ X.C.P.sqrtHalf by exact_mod_cast h2).trans hsq)
  have hV := X.allOut_descentTreeV (prim := prim) hX hfT q₀
  -- `nodeCnt L ⌊J/2⌋ < L^{⌊J/2⌋+1} ≤ (log₂ N)^{⌈J/2⌉+1}`
  have hK : ((nodeCnt (Nat.log 2 X.C.N) (X.C.P.J / 2) : ℕ) : ℝ) ≤ X.C.P.descentNodes := by
    have hL := five_le_log hX
    set L := Nat.log 2 X.C.N with hLd
    have h2 := nodeCnt_lt_pow (show 2 ≤ L by omega) (X.C.P.J / 2)
    have h3 : L ^ (X.C.P.J / 2 + 1) ≤ L ^ ((X.C.P.J + 1) / 2 + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : nodeCnt L (X.C.P.J / 2) ≤ L ^ ((X.C.P.J + 1) / 2 + 1) := by omega
    have h5 : ((nodeCnt L (X.C.P.J / 2) : ℕ) : ℝ) ≤ (L : ℝ) ^ ((X.C.P.J + 1) / 2 + 1) := by
      exact_mod_cast h4
    exact h5.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Real.natLog_le_logb _ _) _)
  refine ⟨fun ω n hn => ?_, fun ω t ht => ?_, fun hDH hq₀ hq1 hq2 hok fac' hfac' => ?_⟩
  · -- every execution
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hn
    exact (Nat.cast_le.2 (hV ω v hv).1).trans hK
  · -- a returned tree
    have hp := proj_descentTreeV (X := X) (prim := prim) (fac := fac) q₀ ω
    rw [ht] at hp
    obtain ⟨v, hv, hv1⟩ := Option.map_eq_some_iff.1 hp
    unfold descentVisits
    rw [hv, Option.map_some, (hV ω v hv).2 t hv1]
  · -- the range of the `Factor` calls: a `Factor` diverging off `[2, N^{1/10}]`
    have hD := hDH.box hX.G_le
    have hB : X.C.P.B < q₀ := by have := hX.two_B_le; omega
    have hTm : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → ∀ κ : ℝ, (κ = 2 ∨ κ = 2.75) →
        X.C.P.Ttry q κ ≤ Tmax X.C.N := fun q h1 h2 κ hκ =>
      Nat.le_floor (hX.Ttry_le q h1 h2 κ hκ)
    classical
    set R : ℕ → Prop := fun m => 2 ≤ m ∧ (m : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10) with hR
    set fac₂ : ℕ → Comp (List (ℕ × ℕ)) := fun m => if R m then fac m else never with hfac₂
    have hRs : ∀ m, R m → (m : ℝ) ≤ √(X.C.N : ℝ) / 2 := fun m hm => hm.2.trans (h10.trans hsq)
    have hc₂ := cst_descentTreeC (S₂ := ⊤) (T := ⊤) (sz_desc (X := X) (prim := prim)) hX hD
      (Rg := R) (Or.inr ⟨hTen hDH, fun m h1 h2 => ⟨h1, h2⟩⟩) (fac := fac₂)
      ⟨fun m hm => by
          rw [hfac₂]; beta_reduce; rw [ite_eq_left hm]; exact hok m hm.1 (hRs m hm),
        fun m hm => by
          rw [hfac₂]; beta_reduce; rw [ite_eq_left hm]; exact hfac m hm.1 (hRs m hm),
        fun _ _ => le_top, fun _ _ => le_top⟩ (Tmax X.C.N) hTm hB hq2
    have hret : (X.descentTreeC prim fac₂ q₀).Returns := fun ω => by
      obtain ⟨x, k, h, -⟩ := hc₂.sb ω
      rw [h]; rfl
    have hle : ∀ g : ℕ → Comp (List (ℕ × ℕ)), (∀ m, R m → g m = fac m) →
        X.descentTreeC prim g q₀ = X.descentTreeC prim fac₂ q₀ := fun g hg =>
      (X.descentTreeC_leDef prim (fun m => by
        by_cases hm : R m
        · rw [hfac₂]; beta_reduce; rw [ite_eq_left hm, hg m hm]; exact leDef_refl _
        · rw [hfac₂]; beta_reduce; simp only [hm, ↓reduceIte]; exact leDef_never _)
        q₀).eq_of_returns hret
    rw [hle fac' fun m hm => hfac' m hm.1 hm.2, hle fac fun _ _ => rfl]

/-- **Lemma 4.6(1)** (PDF p. 39): "Let `N ≥ N₀` have no prime factors `≤ B`, fix
`(g₀, g₁) ∈ G_box` satisfying `|Q₀(g₀, g₁)| ≥ 4/5 |P₀(g₀, g₁)|` (Lemma 4.3), and draw
`c̃⁽¹⁾, c̃⁽²⁾` independently from `P_alg` (Lemma 4.2(2)). Then: (1) … Every execution of
`DescentTree(q₀)` visits at most `(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)` nodes in total, and every
integer `m` passed to `Factor` satisfies `2 ≤ m ≤ N^{1/10} ≤ ⌊½√N⌋`", for Definition 4.5's
capped `DescentTree` (`descentTreeC`) at `q₀ ∈ P₀(g₀, g₁)` (`Params.rootPrimes`), with
Definition 4.1's hypotheses (`C.Hyp`), `c̃⁽¹⁾, c̃⁽²⁾` in the support `L̃_N ∩ B̃` of `P_alg`
(`PolyCtx.palgDist`), and `Factor` (`fac`) returning a value with zero error. The four
conjuncts: every execution, on any coin sequence and whatever it outputs, returns and visits at
most `(log₂ N)^{⌈J/2⌉+1}` nodes (`descentVisits`); `(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)`;
`DescentTree(q₀)` is the same computation for every `Factor` that agrees with `fac` on
`[2, N^{1/10}]` (it passes `Factor` no integer outside `[2, N^{1/10}]`); `N^{1/10} ≤ ⌊½√N⌋`.
Derived from `descentTreeC_visits_factorRange`, which shows that part (1) uses of these
hypotheses only `N ≥ N₀`, `C.Hyp`, `c̃⁽¹⁾, c̃⁽²⁾ ∈ B̃` and `q₀` a prime in `(Q₀/2, Q₀]`. -/
theorem lemma_4_6_1 : EvParams fun P => ∀ C : PolyCtx, C.P = P →
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → C.Hyp → (C.g₀, C.g₁) ∈ P.Gbox →
    4 * (P.rootPrimes C.g₀ C.g₁).card ≤ 5 * (P.goodRootPrimes C.g₀ C.g₁).card →
    ∀ c₁ ∈ C.LNBt, ∀ c₂ ∈ C.LNBt,
    ∀ (prim : Primitives) [StatedStepCosts prim.C] (fac : ℕ → Comp (List (ℕ × ℕ))),
      FacSpec fac P.N → (∀ m, (fac m).Ok) → ∀ q₀ ∈ P.rootPrimes C.g₀ C.g₁,
      (∀ ω, ∃ n, (⟨C, c₁, c₂⟩ : DescCtx).descentVisits prim fac q₀ ω = some n ∧
        (n : ℝ) ≤ logb 2 P.N ^ ((P.J + 1) / 2 + 1)) ∧
      logb 2 P.N ^ ((P.J + 1) / 2 + 1) ≤ exp (log (log (P.N : ℝ)) ^ 2) ∧
      (∀ fac' : ℕ → Comp (List (ℕ × ℕ)),
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ (P.N : ℝ) ^ ((1 : ℝ) / 10) → fac' m = fac m) →
        (⟨C, c₁, c₂⟩ : DescCtx).descentTreeC prim fac' q₀ =
          (⟨C, c₁, c₂⟩ : DescCtx).descentTreeC prim fac q₀) ∧
      (P.N : ℝ) ^ ((1 : ℝ) / 10) ≤ ((Nat.sqrt P.N / 2 : ℕ) : ℝ) := by
  obtain ⟨N₁, hN₁⟩ := descentTreeC_visits_factorRange
  refine ⟨N₁, fun P hP hN C hCP _ hH _ _ c₁ hc₁ c₂ hc₂ prim _ fac hfac hok q₀ hq₀ => ?_⟩
  subst hCP
  obtain ⟨hd, h10, h⟩ := hN₁ ⟨C, c₁, c₂⟩ hP hN
  -- `Factor` on `[2, ½√N] ⊆ [2, N)`
  have hlt : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ √(C.P.N : ℝ) / 2 → m < C.P.N := fun m h1 h2 => by
    by_contra hge
    have hm : (C.P.N : ℝ) ≤ m := by exact_mod_cast not_lt.1 hge
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have e1 : √(C.P.N : ℝ) ≤ √(m : ℝ) := Real.sqrt_le_sqrt hm
    have e2 : √(m : ℝ) ≤ m := by
      exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    linarith
  obtain ⟨hv, -, hr⟩ := h prim fac (fun m h1 h2 => Comp.allOut_of_out (hfac m h1 (hlt m h1 h2)))
    q₀
  obtain ⟨⟨hq1, hq2⟩, hqp, -⟩ := (Finset.mem_filter.1 hq₀).imp_left Finset.mem_Ioc.1
  -- every execution returns (`Factor` returns), so it has a visit count
  have hall : ∀ ω, ∃ n, (⟨C, c₁, c₂⟩ : DescCtx).descentVisits prim fac q₀ ω = some n :=
    fun ω => by
      apply Option.ne_none_iff_exists'.1
      rw [Ne, descentVisits_eq_none_iff]
      unfold Comp.out
      rw [Option.map_eq_none_iff]
      exact Option.isSome_iff_ne_none.1 ((DescCtx.ok_descentTreeC _ prim hok q₀).2 ω)
  refine ⟨fun ω => ?_, hd,
    hr ⟨hH, C.LNBt_subset hc₁, C.LNBt_subset hc₂⟩ hqp hq1 hq2 (fun m _ _ => hok m), h10⟩
  obtain ⟨n, hn⟩ := hall ω
  exact ⟨n, hn, hv ω n hn⟩

end DescCtx

end IntegerFactorization
