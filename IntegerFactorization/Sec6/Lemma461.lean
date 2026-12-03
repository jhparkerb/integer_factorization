import IntegerFactorization.Sec6.DescentCostBound

/-!
# Lemma 4.6(1): tree size and the range of the `Factor` calls (PDF p. 39 statement, p. 39 proof)

Lemma 4.6(1) (PDF p. 39): "Every execution of `DescentTree(q₀)` visits at most
`(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)` nodes in total, and every integer `m` passed to `Factor`
satisfies `2 ≤ m ≤ N^{1/10} ≤ ⌊½√N⌋`." The tree is Definition 4.5's capped `DescentTree`
over `Comp` (`DescCtx.descentTreeC`), which takes the recursive `Factor` as the parameter `fac`.
`lemma_4_6_1` states it as follows.

* **Visited nodes.** A visited node of an execution is the root or a node of `AlgNode` whose
  trials accepted; the execution records them in the tree it returns (the root pair `a₀` and the
  list `nodes`). So "visits at most `K` nodes" is `|nodes| + 1 ≤ K` for every tree returned on
  any coin sequence, with `K = (log₂ N)^{⌈J/2⌉+1}` (`Params.descentNodes`), and
  `K ≤ exp((ln ln N)²)` (`descentNodes_le_exp`).
* **The integers passed to `Factor`.** "Every integer `m` passed to `Factor` satisfies
  `2 ≤ m ≤ N^{1/10}`" is: `DescentTree(q₀)` is the same computation (on every coin sequence, with
  the same value, time and space) for every `Factor` that agrees with the given one on
  `[2, N^{1/10}]`. Taking a `Factor` that diverges off `[2, N^{1/10}]` shows that no execution
  calls it elsewhere. And `N^{1/10} ≤ ⌊½√N⌋` (`rpow_tenth_le_sqrtHalf`).

Hypotheses. The paper's are those of Lemma 4.6: `N ≥ N₀` without prime factors `≤ B`,
`(g₀, g₁) ∈ G_box`, `c̃⁽¹⁾, c̃⁽²⁾` drawn from `P_alg` (so in `L̃_N ∩ B̃`), `q₀ ∈ P₀(g₀, g₁)`;
`Factor` is Definition 6.1's procedure, with zero error. Here: `N ≥ N₁`; `q₀` a prime in
`(Q₀/2, Q₀]`; `Factor` returns a value on every coin sequence and has zero error on `[2, ½√N]`
(nothing is assumed of it elsewhere). The node count needs of the descent context only
`DescCtx.DescHypAll` (the sizes that hold on every coin sequence of Steps 1–2); the range of
the `Factor` calls needs `DescCtx.DescHyp` (`X.C.Hyp`, the paper's hypotheses on `N`, `g₀, g₁`,
`h₀`, and `c̃⁽¹⁾, c̃⁽²⁾ ∈ B̃`). The hypothesis `|Q₀(g₀, g₁)| ≥ ¾|P₀(g₀, g₁)|` is not needed for
part (1).

The proof is the paper's: the counted recursion of `DescentTree` (`cst_descentTreeC`,
Sec6/DescentCostRoot.lean) bounds the returned nodes by `⌊log₂ N⌋ · ∑_{r ≤ (J−2)/2} ⌊log₂ N⌋^r`
(children of `q ∈ I_j` lie in `I_{j'}`, `j' ≥ j + 2`, Lemma 2.8(3); at most `log₂ N` children per
node), and the size estimates `DescCtx.Tenth` (`f_ι(a) ≤ N^{1/10}`, `n_rat ≤ N^{1/10}`,
`Δ_t ≤ E²_{Q₀} ≤ N^{1/10}`, PDF p. 39) put every argument of `Factor` in `[2, N^{1/10}]`: run with
a `Factor` that diverges off that range, the count still returns on every coin sequence, and a
computation that returns never reached a diverging call (`Comp.LeDef`, `descentTreeC_leDef`).

The cost bounds of `DescentTree` (Sec6/DescentCostC.lean, Steps 2 and 4 of the proof of
Theorem 1.1) take the node count and the range of the `Factor` calls from `lemma_4_6_1`.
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
  refine ⟨⟨by omega, ?_, ?_⟩, le_rfl, ?_, ?_, ?_⟩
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
  · calc C * n ^ 3 ≤ (C + 7) * (B + 1) ^ 2 := Nat.mul_le_mul (by omega) hn3
      _ ≤ _ := hV1
  · have h3 : 3 * n ^ 2 ≤ (B + 1) ^ 2 := by
      have : 3 * n ^ 2 ≤ B := by rw [hB]; unfold Bop; nlinarith
      omega
    calc 3 * (C * n ^ 2) = C * (3 * n ^ 2) := by ring
      _ ≤ (C + 7) * (B + 1) ^ 2 := Nat.mul_le_mul (by omega) h3
      _ ≤ _ := hV1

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

/-- **Lemma 4.6(1)** (PDF p. 39): "Every execution of `DescentTree(q₀)` visits at most
`(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)` nodes in total, and every integer `m` passed to `Factor`
satisfies `2 ≤ m ≤ N^{1/10} ≤ ⌊½√N⌋`", for Definition 4.5's capped `DescentTree`
(`descentTreeC`). The four conjuncts:
1. every tree `DescentTree(q₀)` returns, on any coin sequence, has visited (the root and its
   `nodes`) at most `(log₂ N)^{⌈J/2⌉+1}` nodes (`Params.descentNodes`);
2. `(log₂ N)^{⌈J/2⌉+1} ≤ exp((ln ln N)²)`;
3. under the paper's hypotheses on the descent context (`DescHyp`), `DescentTree(q₀)` is the
   same computation for every `Factor` that agrees with `fac` on `[2, N^{1/10}]`: it passes
   `Factor` no integer outside `[2, N^{1/10}]`;
4. `N^{1/10} ≤ ⌊½√N⌋`.
`Factor` (`fac`) is assumed to return a value with zero error on `[2, ½√N]` only; the node count
needs of the descent context only the sizes of `DescHypAll` (see the module docstring). -/
theorem lemma_4_6_1 (prim : Primitives) [StatedStepCosts prim.C] :
    ∃ N₁ : ℕ, ∀ X : DescCtx, X.C.P.Spec → N₁ ≤ X.C.N → X.DescHypAll →
    ∀ fac : ℕ → Comp (List (ℕ × ℕ)),
      (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ √(X.C.N : ℝ) / 2 →
        (fac m).Ok ∧ (fac m).AllOut (· = facList m)) →
    ∀ q₀ : ℕ, q₀.Prime → X.C.P.Q0 / 2 < q₀ → q₀ ≤ X.C.P.Q0 →
      ((X.descentTreeC prim fac q₀).AllOut fun o => ∀ t, o = .ok t →
          ((t.nodes.length + 1 : ℕ) : ℝ) ≤ X.C.P.descentNodes) ∧
      X.C.P.descentNodes ≤ exp (log (log (X.C.N : ℝ)) ^ 2) ∧
      (X.DescHyp → ∀ fac' : ℕ → Comp (List (ℕ × ℕ)),
        (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10) → fac' m = fac m) →
        X.descentTreeC prim fac' q₀ = X.descentTreeC prim fac q₀) ∧
      (X.C.N : ℝ) ^ ((1 : ℝ) / 10) ≤ X.C.P.sqrtHalf := by
  obtain ⟨N₀, hN₀⟩ := num_eventually
  obtain ⟨N₂, hN₂⟩ := descentNodes_le_exp
  refine ⟨max (max N₀ N₂) (2 ^ 10), fun X hP hN hD fac hfac q₀ hq₀ hq1 hq2 => ?_⟩
  obtain ⟨hX, hTen⟩ := hN₀ X hP (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN)
  have hd := hN₂ X.C.P hP (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN)
  have h10 : (X.C.N : ℝ) ^ ((1 : ℝ) / 10) ≤ X.C.P.sqrtHalf :=
    rpow_tenth_le_sqrtHalf (le_trans (le_max_right _ _) hN)
  have hsq : (X.C.P.sqrtHalf : ℝ) ≤ √(X.C.N : ℝ) / 2 := by
    unfold Params.sqrtHalf
    have e2 : ((Nat.sqrt X.C.N / 2 : ℕ) : ℝ) ≤ (Nat.sqrt X.C.N : ℝ) / 2 := Nat.cast_div_le
    have e3 : (Nat.sqrt X.C.N : ℝ) ≤ √(X.C.N : ℝ) := Real.nat_sqrt_le_real_sqrt
    linarith
  have hB : X.C.P.B < q₀ := by have := hX.two_B_le; omega
  have hTm : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → ∀ κ : ℝ, (κ = 2 ∨ κ = 2.75) →
      X.C.P.Ttry q κ ≤ Tmax X.C.N := fun q h1 h2 κ hκ =>
    Nat.le_floor (hX.Ttry_le q h1 h2 κ hκ)
  -- the count of the recursion, with `Factor` on `[2, ½√N]`
  have hc := cst_descentTreeC (S₂ := ⊤) (T := ⊤) (sz_desc (X := X) (prim := prim)) hX hD
    (Rg := fun m => 2 ≤ m ∧ (m : ℝ) ≤ √(X.C.N : ℝ) / 2) (Or.inl fun m h1 h2 => ⟨h1, h2⟩)
    (fac := fac) ⟨fun m hm => (hfac m hm.1 hm.2).1, fun m hm => (hfac m hm.1 hm.2).2,
      fun _ _ => le_top, fun _ _ => le_top⟩ (Tmax X.C.N) hTm hB hq2
  refine ⟨fun ω o ho t ht => ?_, hd, fun hDH fac' hfac' => ?_, h10⟩
  · -- the visited nodes: `|nodes| + 1 ≤ nodeCnt L (J/2) < L^{J/2+1} ≤ (log₂ N)^{⌈J/2⌉+1}`
    have hlen := (hc.allOut ω o ho t ht).1
    have hL := five_le_log hX
    have hJ := hX.four_le_J
    set L := Nat.log 2 X.C.N with hLd
    have h1 : t.nodes.length + 1 ≤ nodeCnt L (X.C.P.J / 2) := by
      rw [show X.C.P.J / 2 = (X.C.P.J - 2) / 2 + 1 by omega]
      simp only [nodeCnt]; omega
    have h2 := nodeCnt_lt_pow (show 2 ≤ L by omega) (X.C.P.J / 2)
    have h3 : L ^ (X.C.P.J / 2 + 1) ≤ L ^ ((X.C.P.J + 1) / 2 + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : t.nodes.length + 1 ≤ L ^ ((X.C.P.J + 1) / 2 + 1) := by omega
    have h5 : ((t.nodes.length + 1 : ℕ) : ℝ) ≤ (L : ℝ) ^ ((X.C.P.J + 1) / 2 + 1) := by
      exact_mod_cast h4
    exact h5.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Real.natLog_le_logb _ _) _)
  · -- the range of the `Factor` calls: a `Factor` diverging off `[2, N^{1/10}]`
    classical
    set R : ℕ → Prop := fun m => 2 ≤ m ∧ (m : ℝ) ≤ (X.C.N : ℝ) ^ ((1 : ℝ) / 10) with hR
    set fac₂ : ℕ → Comp (List (ℕ × ℕ)) := fun m => if R m then fac m else never with hfac₂
    have hRs : ∀ m, R m → (m : ℝ) ≤ √(X.C.N : ℝ) / 2 := fun m hm => hm.2.trans (h10.trans hsq)
    have hc₂ := cst_descentTreeC (S₂ := ⊤) (T := ⊤) (sz_desc (X := X) (prim := prim)) hX hD
      (Rg := R) (Or.inr ⟨hTen hDH, fun m h1 h2 => ⟨h1, h2⟩⟩) (fac := fac₂)
      ⟨fun m hm => by
          rw [hfac₂]; beta_reduce; rw [ite_eq_left hm]; exact (hfac m hm.1 (hRs m hm)).1,
        fun m hm => by
          rw [hfac₂]; beta_reduce; rw [ite_eq_left hm]; exact (hfac m hm.1 (hRs m hm)).2,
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

end DescCtx

end IntegerFactorization
