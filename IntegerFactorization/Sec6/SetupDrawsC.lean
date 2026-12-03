import IntegerFactorization.Sec6.CostFrameC
import IntegerFactorization.Sec6.LapSamplerCost
import IntegerFactorization.Sec6.CharCert
import IntegerFactorization.Sec6.PhaseStep1C

/-!
# The draws of Definition 6.1 Steps 1–2: almost-sure outputs and costs (PDF pp. 45, 47–48)

The draws of Steps 1–2 (PDF p. 45: "Draw `(g₀, g₁) ∼ Unif(G_box)` (Lemma 4.3 …), draw a monic
irreducible `h₀ ∈ 𝔽₃[X]` of odd degree `d` (Section 2.1 …), and draw `c̃⁽¹⁾, c̃⁽²⁾` independently
from `P_alg` via Lemma 4.2(2)") as time judgments `Comp.TB` (Sec6/CostFrameC.lean): their stated
expected costs (PDF p. 48, "Step 1 uses `(ln N)^{O(1)}` bit operations") and the facts of their
laws, almost surely: `(g₀, g₁) ∈ G_box` (Lemma 4.3), `h₀ ∈ IrredF3 d` (§2.1), `c̃ ∈ L̃_N ∩ B̃`
(Lemma 4.2(2)).
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Comp

variable {α : Type}

/-- A computation with countably many outputs whose outputs off `Q` each have probability `0`
satisfies `Q` almost surely. -/
theorem aeOut_of_countable [Countable α] {c : Comp α} {Q : α → Prop}
    (h : ∀ v, ¬ Q v → c.outProb (· = v) = 0) : c.AEOut Q := by
  show coinMeasure {ω | ∃ v, c.out ω = some v ∧ ¬ Q v} = 0
  refine measure_mono_null (t := ⋃ v : α, {ω | ¬ Q v ∧ c.out ω = some v}) ?_
    (measure_iUnion_null fun v => ?_)
  · rintro ω ⟨v, hv, hq⟩
    exact Set.mem_iUnion.2 ⟨v, hq, hv⟩
  · by_cases hv : Q v
    · simp [hv]
    · have h0 := h v hv
      refine measure_mono_null (fun ω hω => ?_) h0
      exact ⟨v, hω.2, rfl⟩

/-- A deterministic bound is a time bound. -/
theorem DetB.tb [Sized α] {c : Comp α} {v : α} {t s : ℕ} (h : DetB c v t s) (hm : c.Meas) :
    c.TB (t : ℝ≥0∞) (· = v) :=
  ⟨hm, (expTime_le_of_time_le h.time).trans (by simp),
    aeOut_of_allOut fun ω x hx => by rw [h.out] at hx; exact (Option.some.inj hx).symm⟩

/-- A deterministic bound is a space bound. -/
theorem DetB.sb {c : Comp α} {v : α} {t s : ℕ} (h : DetB c v t s) : c.SB (s : ℕ∞) (· = v) :=
  fun ω => by
    obtain ⟨q, hq, -, hqs⟩ := h.eq_some ω
    exact ⟨v, q, hq, rfl, hqs⟩

end Comp

/-! ### Step 1's draws: time judgments (PDF pp. 45, 48) -/

namespace Params

variable (prim : Primitives) (P : Params)

/-- **The `G_box` draw, time** (Definition 6.1 Step 1, PDF p. 45: "Draw `(g₀, g₁) ∼ Unif(G_box)`
(Lemma 4.3; capped at `⌈10³(L̂₁+1)²⌉` proposals)"; PDF p. 48: "Step 1 uses `(ln N)^{O(1)}` bit
operations"): expected time `≤ 110000 C (lg N)⁴`, and an output `(g₀, g₁)` lies in `G_box`
almost surely (Lemma 4.3: given success the law is `Unif(G_box)`). -/
theorem tb_gboxDraw (hP : P.Spec) (hL : LargeN P.N) :
    (P.gboxDraw prim).TB ((110000 * prim.C * lg P.N ^ 4 : ℕ) : ℝ≥0∞)
      (fun og => ∀ g, og = some g → g ∈ P.Gbox) := by
  have hT := one_le_Tel hP (by linarith [hL.logN])
  obtain ⟨-, -, h0⟩ := gboxDraw_some prim P hT
  refine ⟨meas_gboxDraw prim P, expTime_gboxDraw_le prim P hP hL,
    Comp.aeOut_of_countable fun v hv => ?_⟩
  rcases v with _ | g
  · exact absurd (fun g h => by cases h) hv
  · have hg : g ∉ P.Gbox := fun hg => hv fun g' h => by cases h; exact hg
    exact h0 g hg

end Params

namespace PhaseC

variable (prim : Primitives) (P : Params)

/-- **The `h₀` draw, time** (Definition 6.1 Step 1, PDF p. 45: "draw a monic irreducible
`h₀ ∈ 𝔽₃[X]` of odd degree `d` (Section 2.1; capped at `⌈20d(L̂₁+1)²⌉` proposals)"; §2.1, PDF p. 8:
expected `O(d⁵)` bit operations, and given success the law is uniform on the monic irreducibles of
degree `d`): expected time `≤ C d⁵`, and an output lies in `IrredF3 d` almost surely. -/
theorem tb_drawH0 (h3 : 3 ≤ P.d) :
    (drawH0 prim P).TB ((prim.C * P.d ^ 5 : ℕ) : ℝ≥0∞)
      (fun oh => ∀ h, oh = some h → h ∈ IrredF3 P.d) := by
  classical
  set c := prim.irredF3 P.d (Th0 P) h3 ((Params.d_odd (P := P)))
  obtain ⟨⟨hm, he, -⟩, -, hunif⟩ := c.2
  have hD : drawH0 prim P = c.1 := by unfold drawH0; rw [dite_eq_left_of_eq_true (eq_true h3)]
  rw [hD]
  refine ⟨hm, he, ?_⟩
  set Q : Option (Polynomial (ZMod 3)) → Prop := fun oh => ∀ h, oh = some h → h ∈ IrredF3 P.d
  have hfin := IrredF3_finite P.d
  set T := hfin.toFinset
  have hcard : (T.card : ℝ≥0∞) = Nat.card (IrredF3 P.d) := by
    rw [Nat.card_eq_card_finite_toFinset hfin]
  have hpos := IrredF3_card_pos (d := P.d) (by omega)
  set T' : Finset (Option (Polynomial (ZMod 3))) :=
    insert none (T.map ⟨some, Option.some_injective _⟩)
  have hmeas : ∀ o, MeasurableSet {ω | c.1.out ω = some o} := fun o => by
    have := hm.measurableSet_out (· = o); simpa using this
  -- the outcomes `none` and `some h`, `h ∈ IrredF3 d`, have total probability `1`
  have hsumT' : ∑ o ∈ T', coinMeasure {ω | c.1.out ω = some o} = 1 := by
    rw [Finset.sum_insert (by simp), Finset.sum_map]
    have hs : ∀ h ∈ T, coinMeasure {ω | c.1.out ω = some (some h)} =
        (1 - failProb c.1) / Nat.card (IrredF3 P.d) := fun h hh =>
      hunif h ((Set.Finite.mem_toFinset _).1 hh)
    simp only [Function.Embedding.coeFn_mk]
    rw [Finset.sum_congr rfl hs, Finset.sum_const, nsmul_eq_mul, hcard,
      ENNReal.mul_div_cancel (by exact_mod_cast hpos.ne') (ENNReal.natCast_ne_top _)]
    change failProb c.1 + (1 - failProb c.1) = 1
    exact add_tsub_cancel_of_le prob_le_one
  have hA : 1 ≤ c.1.outProb Q := by
    refine hsumT'.symm.le.trans ?_
    rw [← measure_biUnion_finset (fun o _ o' _ hne => Set.disjoint_left.2
      fun ω h1 h2 => hne (Option.some.inj ((Set.mem_ofPred_eq ▸ h1).symm.trans h2)))
      fun o _ => hmeas o]
    refine measure_mono fun ω hω => ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hω
    obtain ⟨o, ho, hω⟩ := hω
    refine ⟨o, hω, fun h hh => ?_⟩
    subst hh
    simp only [T', Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at ho
    rcases ho with ho | ⟨h', hh', he⟩
    · cases ho
    · cases he; exact (Set.Finite.mem_toFinset _).1 hh'
  have hU : c.1.outProb Q + c.1.outProb (fun v => ¬ Q v) ≤ 1 := by
    unfold Comp.outProb
    rw [← measure_union (Set.disjoint_left.2 fun ω h1 h2 => by
        obtain ⟨v, hv, hq⟩ := h1
        obtain ⟨v', hv', hq'⟩ := h2
        rw [hv] at hv'; cases hv'; exact hq' hq)
      (hm.measurableSet_out _)]
    exact prob_le_one
  have h1 : 1 + c.1.outProb (fun v => ¬ Q v) = 1 :=
    le_antisymm ((add_le_add_left hA _).trans hU) le_self_add
  show c.1.outProb (fun v => ¬ Q v) = 0
  exact (ENNReal.add_right_inj ENNReal.one_ne_top).1 (h1.trans (add_zero 1).symm)

end PhaseC

namespace PolyCtx

variable {C : PolyCtx} (prim : Primitives)

/-- **Lemma 4.2(2), time** (PDF p. 29: "There is a uniform zero-error Las Vegas Turing machine
outputting `c̃ ∈ L̃_N ∩ B̃` … in expected time … `(ln N)^{O(1)}`"): expected time
`≤ 2^20 (C+1)³ (lg N)^(C+14)` (`expTime_lapSampler_le`), and an output lies in `L̃_N ∩ B̃` almost
surely (`lapSampler_some_out`). -/
theorem tb_lapSampler [StatedStepCosts prim.C] (hP : C.P.Spec) (hL : LargeN C.P.N) (hH : C.Hyp)
    (hR : Params.RadiusParams C.P) :
    (C.lapSampler prim).TB ((2 ^ 20 * (prim.C + 1) ^ 3 * lg C.N ^ (prim.C + 14) : ℕ) : ℝ≥0∞)
      (fun o => ∀ c, o = some c → c ∈ C.LNBt) := by
  refine ⟨C.meas_lapSampler prim, C.expTime_lapSampler_le prim hP hL hH hR,
    Comp.aeOut_of_countable fun v hv => ?_⟩
  rcases v with _ | c
  · exact absurd (fun c h => by cases h) hv
  · have hc : c ∉ C.LNBt := fun hc => hv fun c' h => by cases h; exact hc
    exact lapSampler_some_out prim hP hL hH hR hc

end PolyCtx

/-! ### Step 1's draws on every coin sequence: outputs and space (PDF pp. 45, 47) -/

namespace Comp

variable {α : Type}

/-- A computation that returns a value on every coin sequence in space `≤ s`, with every output
satisfying
`Q`, is a space bound. -/
theorem sb_of_space {c : Comp α} {s : ℕ∞} {Q : α → Prop} (hh : c.Returns)
    (hs : ∀ ω, c.space ω ≤ s) (hQ : c.AllOut Q) : c.SB s Q := fun ω => by
  rcases h : c ω with _ | ⟨x, k⟩
  · have := hh ω; rw [h] at this; cases this
  · refine ⟨x, k, rfl, hQ ω x (by simp [Comp.out, h]), ?_⟩
    have := hs ω; simpa [Comp.space, h] using this

end Comp

namespace Primitives

variable (prim : Primitives)

/-- A capped uniform draw on `{0, …, K − 1}` returns, on every coin sequence, a value below
`2^{C lg K}` (§2.1, PDF p. 8: deterministic space `O(log₂(K+1))`, and the result fits in it). -/
theorem drawU_lt (K T : ℕ) :
    (prim.drawU K T).AllOut fun o => ∀ u, o = some u → u < 2 ^ (prim.C * lg K) := by
  intro ω o ho u hu
  subst hu
  obtain ⟨o', ho', hb, -⟩ := prim.drawU_spec K T ω
  rw [ho] at ho'
  cases ho'
  have : 1 + (u.size + 1) ≤ prim.C * lg K + 1 := hb
  exact lt_of_lt_of_le (Nat.lt_size_self u) (Nat.pow_le_pow_right (by norm_num) (by omega))

end Primitives

namespace Params

variable (prim : Primitives) (P : Params)

open LapCost in
/-- The membership test of a `G_box` proposal, for `g₀, g₁, N < 2^L`: deterministic, time
`≤ 4 C E²` and space `≤ 3 C E + 2(2L + 3)`, `E = 2L + 2` (§2.1, PDF p. 7: `xgcd` and `mul` on
`n`-bit integers in `O(n²)` time and `O(n)` space). -/
theorem detB_gboxCheck {g₀ g₁ L : ℕ} (hL : 1 ≤ L) (h₀ : g₀ < 2 ^ L) (h₁ : g₁ < 2 ^ L)
    (hN : P.N < 2 ^ L) : Comp.DetB (gboxCheck prim P g₀ g₁)
      (gboxRes g₀ g₁ (prim.xgcd (g₀ : ℤ) g₁).val.1
        (prim.xgcd ((g₀ : ℤ) * g₁) (3 * (P.N : ℤ))).val.1)
      (4 * (prim.C * (2 * L + 2) ^ 2)) (3 * (prim.C * (2 * L + 2)) + 2 * (2 * L + 3)) := by
  set E := 2 * L + 2
  have hE : 1 ≤ E := by omega
  have hLE : L ≤ E := by omega
  have a₀ : ((g₀ : ℤ)).natAbs < 2 ^ E := natAbs_mono (natAbs_natCast_lt h₀) hLE
  have a₁ : ((g₁ : ℤ)).natAbs < 2 ^ E := natAbs_mono (natAbs_natCast_lt h₁) hLE
  have aN : ((P.N : ℤ)).natAbs < 2 ^ E := natAbs_mono (natAbs_natCast_lt hN) hLE
  have h3 : (3 : ℤ).natAbs < 2 ^ 2 := by norm_num
  have a3 : (3 : ℤ).natAbs < 2 ^ E := natAbs_mono h3 (by omega)
  have am : ((g₀ : ℤ) * g₁).natAbs < 2 ^ E :=
    natAbs_mono (natAbs_mul_lt (natAbs_natCast_lt h₀) (natAbs_natCast_lt h₁)) (by omega)
  have a3N : ((3 : ℤ) * P.N).natAbs < 2 ^ E :=
    natAbs_mono (natAbs_mul_lt h3 (natAbs_natCast_lt hN)) (by omega)
  have x1 := prim.detB_xgcd hE a₀ a₁
  have m1 := prim.detB_mul hE a₀ a₁
  have m2 := prim.detB_mul hE a3 aN
  have x2 := prim.detB_xgcd hE am a3N
  have f1 : Sized.bits (prim.xgcd (g₀ : ℤ) g₁).val ≤ prim.C * E :=
    (prim.xgcd _ _).cost.fits.trans (prim.cost_le hE a₀ a₁).2
  have bm := bits_int_le am
  have b3 := bits_int_le a3N
  unfold gboxCheck
  apply Comp.DetB.mono (Comp.DetB.bind x1 (Comp.DetB.bind m1 (Comp.DetB.bind m2
    (Comp.DetB.bind x2 (Comp.detB_pure (gboxRes g₀ g₁ (prim.xgcd (g₀ : ℤ) g₁).val.1
      (prim.xgcd ((g₀ : ℤ) * g₁) (3 * (P.N : ℤ))).val.1))))))
  · nlinarith
  · have f2 : Sized.bits (prim.xgcd ((g₀ : ℤ) * g₁) (3 * (P.N : ℤ))).val ≤ prim.C * E :=
      (prim.xgcd _ _).cost.fits.trans (prim.cost_le hE am a3N).2
    omega

open LapCost in
/-- `g_i = G + u_i` and the membership test, for `G + u_i, N < 2^L`: space
`≤ 3 C E + 2(2L + 3) + 2(L + 1)`, `E = 2L + 2` (two §2.1 additions, the values `g₀, g₁` held). -/
theorem space_gboxPair_le {u₀ u₁ L : ℕ} (hL : 1 ≤ L) (h₀ : P.G + u₀ < 2 ^ L)
    (h₁ : P.G + u₁ < 2 ^ L) (hN : P.N < 2 ^ L) (ω : ℕ → Bool) :
    (gboxPair prim P u₀ u₁).space ω ≤
      ((3 * (prim.C * (2 * L + 2)) + 2 * (2 * L + 3) + 2 * (L + 1) : ℕ) : ℕ∞) := by
  set E := 2 * L + 2 with hEdef
  have hCE : prim.C * E = prim.C * (2 * L + 2) := rfl
  have hE : 1 ≤ E := by omega
  have aG : ((P.G : ℤ)).natAbs < 2 ^ E :=
    natAbs_mono (natAbs_natCast_lt (show P.G < 2 ^ L by omega)) (by omega)
  have au₀ : ((u₀ : ℤ)).natAbs < 2 ^ E :=
    natAbs_mono (natAbs_natCast_lt (show u₀ < 2 ^ L by omega)) (by omega)
  have au₁ : ((u₁ : ℤ)).natAbs < 2 ^ E :=
    natAbs_mono (natAbs_natCast_lt (show u₁ < 2 ^ L by omega)) (by omega)
  have a1 := prim.detB_add hE aG au₀
  have a2 := prim.detB_add hE aG au₁
  have e₀ : ((P.G : ℤ) + u₀).toNat = P.G + u₀ := by rw [← Nat.cast_add, Int.toNat_natCast]
  have e₁ : ((P.G : ℤ) + u₁).toNat = P.G + u₁ := by rw [← Nat.cast_add, Int.toNat_natCast]
  have b₀ : Sized.bits ((P.G : ℤ) + u₀) ≤ L + 1 :=
    bits_int_le (by rw [← Nat.cast_add]; exact natAbs_natCast_lt h₀)
  have b₁ : Sized.bits ((P.G : ℤ) + u₁) ≤ L + 1 :=
    bits_int_le (by rw [← Nat.cast_add]; exact natAbs_natCast_lt h₁)
  have hc := detB_gboxCheck prim P (g₀ := ((P.G : ℤ) + u₀).toNat)
    (g₁ := ((P.G : ℤ) + u₁).toNat) hL (by rw [e₀]; exact h₀) (by rw [e₁]; exact h₁) hN
  unfold gboxPair
  refine Comp.space_bind_le (fun ω => (a1.space ω).trans (by exact_mod_cast (by omega)))
    (fun ω x hx ω' => ?_) ω
  rw [a1.out, Option.some.injEq] at hx
  subst hx
  refine (add_le_add (show (Sized.bits ((P.G : ℤ) + u₀) : ℕ∞) ≤ ((L + 1 : ℕ) : ℕ∞) by
      exact_mod_cast b₀)
    (Comp.space_bind_le (S := ((3 * (prim.C * E) + 2 * (2 * L + 3) + (L + 1) : ℕ) : ℕ∞))
      (fun ω => (a2.space ω).trans (by exact_mod_cast (by omega)))
      (fun ω y hy ω₃ => ?_) ω')).trans ?_
  · rw [a2.out, Option.some.injEq] at hy
    subst hy
    refine (add_le_add (show (Sized.bits ((P.G : ℤ) + u₁) : ℕ∞) ≤ ((L + 1 : ℕ) : ℕ∞) by
      exact_mod_cast b₁) (hc.space ω₃)).trans ?_
    rw [← Nat.cast_add]; exact_mod_cast (by omega)
  · rw [← Nat.cast_add]; exact_mod_cast (by omega)

/-- The predicate every output of the `G_box` draw satisfies on every coin sequence: the test
`gcd(g₀, g₁) = gcd(g₀g₁, 3N) = 1` passed and `g_i = G + u_i` with `u_i` a capped uniform draw,
`u_i < 2^{C lg(G+1)}` (§2.1: the draw's result fits in its `O(log₂(K+1))` space). -/
theorem allOut_gboxProp : (gboxProp prim P (P.G + 1)).AllOut fun o => ∀ g, o = some (some g) →
    P.G ≤ g.1 ∧ P.G ≤ g.2 ∧ g.1 < P.G + 2 ^ (prim.C * lg (P.G + 1)) ∧
      g.2 < P.G + 2 ^ (prim.C * lg (P.G + 1)) ∧ Nat.Coprime g.1 g.2 ∧
      Nat.Coprime (g.1 * g.2) (3 * P.N) := by
  unfold gboxProp
  refine Comp.allOut_bind (prim.drawU_lt _ _) fun o₀ h₀ => ?_
  rcases o₀ with _ | u₀
  · exact Comp.allOut_pure fun g h => by cases h
  refine Comp.allOut_bind (prim.drawU_lt _ _) fun o₁ h₁ => ?_
  rcases o₁ with _ | u₁
  · exact Comp.allOut_pure fun g h => by cases h
  have hu₀ := h₀ u₀ rfl
  have hu₁ := h₁ u₁ rfl
  intro ω v hv g hg
  subst hg
  rw [gboxPair_out] at hv
  have hv' := Option.some.inj hv
  split_ifs at hv' with hc
  · cases hv'
    exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _, by simpa using hu₀, by simpa using hu₁,
      hc.1, hc.2⟩
  · cases hv'

/-- **The `G_box` draw on every coin sequence** (Definition 6.1 Step 1, PDF p. 45): an output
`(g₀, g₁)` has `G ≤ g_i < G + 2^{C lg(G+1)}`, `gcd(g₀, g₁) = gcd(g₀g₁, 3N) = 1`. -/
theorem allOut_gboxDraw : (P.gboxDraw prim).AllOut fun og => ∀ g, og = some g →
    P.G ≤ g.1 ∧ P.G ≤ g.2 ∧ g.1 < P.G + 2 ^ (prim.C * lg (P.G + 1)) ∧
      g.2 < P.G + 2 ^ (prim.C * lg (P.G + 1)) ∧ Nat.Coprime g.1 g.2 ∧
      Nat.Coprime (g.1 * g.2) (3 * P.N) := by
  have h : (((P.G : ℤ) + 1).toNat) = P.G + 1 := by omega
  unfold gboxDraw
  refine Comp.allOut_det_bind (v := (P.G : ℤ) + 1) (fun ω => rfl) ?_
  rw [h]
  exact Comp.allOut_capLoop (allOut_gboxProp prim P) _

open LapCost in
/-- One `G_box` proposal, for `G + 2^{C lg(G+1)} ≤ N`, `L = lg N`: space
`≤ 2(C L + 1) + 3 C E + 2(2L + 3) + 2(L + 1)`, `E = 2L + 2` (two capped uniform draws, §2.1
space `O(log₂(K+1))`, each value held; the shift and test). -/
theorem space_gboxProp_le (hGN : P.G + 2 ^ (prim.C * lg (P.G + 1)) ≤ P.N) (ω : ℕ → Bool) :
    (gboxProp prim P (P.G + 1)).space ω ≤ ((2 * (prim.C * lg P.N + 1) +
      (3 * (prim.C * (2 * lg P.N + 2)) + 2 * (2 * lg P.N + 3) + 2 * (lg P.N + 1)) : ℕ) : ℕ∞) := by
  set L := lg P.N
  set Sp := 3 * (prim.C * (2 * L + 2)) + 2 * (2 * L + 3) + 2 * (L + 1)
  have hL1 : 1 ≤ L := one_le_lg _
  have hNL : P.N < 2 ^ L := lt_two_pow_lg _
  have hp1 : 1 ≤ 2 ^ (prim.C * lg (P.G + 1)) := Nat.one_le_two_pow
  have hK : prim.C * lg (P.G + 1) ≤ prim.C * L := Nat.mul_le_mul_left _ (lg_mono (by omega))
  unfold gboxProp
  refine Comp.space_bind_le (fun ω => ?_) (fun ω o₀ ho₀ ω' => ?_) ω
  · obtain ⟨o, -, -, hs⟩ := prim.drawU_spec (P.G + 1) P.Tel ω
    exact hs.trans (by exact_mod_cast (by omega))
  obtain ⟨o, ho, hb, -⟩ := prim.drawU_spec (P.G + 1) P.Tel ω
  rw [ho₀, Option.some.injEq] at ho
  subst ho
  have hu₀ := prim.drawU_lt (P.G + 1) P.Tel ω o₀ ho₀
  rcases o₀ with _ | u₀
  · simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
    exact_mod_cast (by omega)
  have hu₀' := hu₀ u₀ rfl
  refine (add_le_add (show (Sized.bits (some u₀) : ℕ∞) ≤ ((prim.C * L + 1 : ℕ) : ℕ∞) by
      exact_mod_cast (by omega))
    (Comp.space_bind_le (S := ((prim.C * L + 1 + Sp : ℕ) : ℕ∞)) (fun ω => ?_)
      (fun ω o₁ ho₁ ω₂ => ?_) ω')).trans ?_
  · obtain ⟨o, -, -, hs⟩ := prim.drawU_spec (P.G + 1) P.Tel ω
    exact hs.trans (by exact_mod_cast (by omega))
  · obtain ⟨o, ho, hb, -⟩ := prim.drawU_spec (P.G + 1) P.Tel ω
    rw [ho₁, Option.some.injEq] at ho
    subst ho
    have hu₁ := prim.drawU_lt (P.G + 1) P.Tel ω o₁ ho₁
    rcases o₁ with _ | u₁
    · simp only [Comp.space, Comp.pure, Option.elim_some, add_zero]
      exact_mod_cast (by omega)
    have hu₁' := hu₁ u₁ rfl
    refine (add_le_add (show (Sized.bits (some u₁) : ℕ∞) ≤ ((prim.C * L + 1 : ℕ) : ℕ∞) by
      exact_mod_cast (by omega))
      (space_gboxPair_le prim P hL1 (by omega) (by omega) hNL ω₂)).trans ?_
    rw [← Nat.cast_add]
  · rw [← Nat.cast_add]; exact_mod_cast (by omega)

/-- **The `G_box` draw, space** (Definition 6.1 Step 1, PDF p. 45; Step 2 of the proof of
Theorem 1.1, PDF p. 47: the workspace of Step 1 is `(ln N)^{O(1)}`): for `G + 2^{C lg(G+1)} ≤ N`,
on every coin sequence the capped draw returns a value in space `≤ 20 (C + 1)(lg N + 1)` (the
overwritten state is the last proposal's result), with an output as in `allOut_gboxDraw`. -/
theorem sb_gboxDraw (hGN : P.G + 2 ^ (prim.C * lg (P.G + 1)) ≤ P.N) :
    (P.gboxDraw prim).SB ((20 * (prim.C + 1) * (lg P.N + 1) : ℕ) : ℕ∞) (fun og => ∀ g,
      og = some g → P.G ≤ g.1 ∧ P.G ≤ g.2 ∧ g.1 < P.G + 2 ^ (prim.C * lg (P.G + 1)) ∧
        g.2 < P.G + 2 ^ (prim.C * lg (P.G + 1)) ∧ Nat.Coprime g.1 g.2 ∧
        Nat.Coprime (g.1 * g.2) (3 * P.N)) := by
  set L := lg P.N
  have hNL : P.N < 2 ^ L := LapCost.lt_two_pow_lg _
  have hout : ∀ ω o, (gboxProp prim P (P.G + 1)).out ω = some o → Sized.bits o ≤ 2 * L + 4 := by
    intro ω o ho
    have hQ := allOut_gboxProp prim P ω o ho
    rcases o with _ | _ | g
    · show 1 + 0 ≤ _; omega
    · show 1 + (1 + 0) ≤ _; omega
    · obtain ⟨-, -, h1, h2, -⟩ := hQ g rfl
      have b1 := LapCost.bits_nat_le (show g.1 < 2 ^ L by omega)
      have b2 := LapCost.bits_nat_le (show g.2 < 2 ^ L by omega)
      show 1 + (1 + (Sized.bits g.1 + Sized.bits g.2)) ≤ _
      omega
  refine Comp.sb_of_space (returns_gboxDraw prim P) (fun ω => ?_) (allOut_gboxDraw prim P)
  have hL1 : 1 ≤ L := one_le_lg _
  have hp1 : 1 ≤ 2 ^ (prim.C * lg (P.G + 1)) := Nat.one_le_two_pow
  have hlG : ilg (P.G : ℤ) ≤ L := by rw [ilg_natCast]; exact lg_mono (by omega)
  have hl1 : ilg (1 : ℤ) ≤ L := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, ilg_natCast]; exact lg_mono (by omega)
  have hCL : prim.C * max (ilg (P.G : ℤ)) (ilg (1 : ℤ)) ≤ prim.C * L :=
    Nat.mul_le_mul_left _ (max_le hlG hl1)
  have hGb : ((P.G : ℤ) + 1).natAbs < 2 ^ L := by
    omega
  unfold gboxDraw
  refine Comp.space_bind_le (S := ((20 * (prim.C + 1) * (L + 1) : ℕ) : ℕ∞))
    (fun ω => (DetCost.space_run _ ω).trans ?_) (fun ω x hx ω' => ?_) ω
  · exact_mod_cast hCL.trans (by nlinarith)
  · rw [DetCost.out_run, Option.some.injEq] at hx
    subst hx
    have h : (((P.G : ℤ) + 1).toNat) = P.G + 1 := by omega
    rw [h]
    have hb := LapCost.bits_int_le hGb
    refine (add_le_add (show (Sized.bits ((P.G : ℤ) + 1) : ℕ∞) ≤ ((L + 1 : ℕ) : ℕ∞) by
      exact_mod_cast hb)
      (Comp.space_capLoop_le P.TGbox (by omega) hout (space_gboxProp_le prim P hGN) ω')).trans ?_
    have : (L + 1) + (2 * L + 4 + (2 * (prim.C * L + 1) + (3 * (prim.C * (2 * L + 2)) +
        2 * (2 * L + 3) + 2 * (L + 1)))) ≤ 20 * (prim.C + 1) * (L + 1) := by
      ring_nf; omega
    exact_mod_cast this

/-- **The shifted draws stay below `N`** for large `N`: `G + 2^{C lg(G+1)} ≤ N`, since
`ln G ≤ 3Λ_{2/3} + 5` (`G_log`) and `ln N = Υ Λ_{2/3}` with `Υ → ∞`. -/
theorem ev_G_add_pow_le (prim : Primitives) :
    EvParams fun P => P.G + 2 ^ (prim.C * lg (P.G + 1)) ≤ P.N := by
  have hU : EvParams fun P => 8 * ((prim.C : ℝ) + 1) ≤ Ups (P.N : ℝ) :=
    EvParams.of_eventually (by
      filter_upwards [eventually_Ups_ge (8 * ((prim.C : ℝ) + 1))] with N h P hPN _
      subst hPN; exact h)
  refine (hU.and Params.evLargeN).mono fun P hP ⟨hU, hL⟩ => ?_
  obtain ⟨-, hG, hG0⟩ := Params.G_log hP hL
  obtain ⟨hΛ, -, hlN, -⟩ := Params.m_facts hP hL
  set k := lg (P.G + 1)
  have hk : (k : ℝ) ≤ Real.log ((P.G + 1 : ℕ) : ℝ) / Real.log 2 + 1 := lg_le_log _ (by omega)
  have hG1 : (1 : ℝ) ≤ P.G := by
    have : 0 < P.G := by exact_mod_cast hG0
    exact_mod_cast this
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hl2' : Real.log (2 : ℝ) < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hlogG1 : Real.log ((P.G + 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log P.G := by
    rw [← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  have hk2 : (k : ℝ) * Real.log 2 ≤ 3 * Lambda23 (P.N : ℝ) + 7 := by
    have h := mul_le_mul_of_nonneg_right hk hl2.le
    rw [add_mul, div_mul_cancel₀ _ hl2.ne', one_mul] at h
    linarith
  have hC0 : (0 : ℝ) ≤ prim.C := Nat.cast_nonneg _
  -- `((C + 1) k + 1) ln 2 ≤ ln N`
  have hm : (((prim.C + 1) * k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log P.N := by
    push_cast
    rw [hlN]
    have h1 : ((prim.C : ℝ) + 1) * (k * Real.log 2) ≤ ((prim.C : ℝ) + 1) * (4 * Lambda23 P.N - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 8 * ((prim.C : ℝ) + 1) * Lambda23 P.N ≤ Ups P.N * Lambda23 P.N :=
      mul_le_mul_of_nonneg_right hU (by linarith)
    nlinarith
  have hpow : ((2 ^ ((prim.C + 1) * k + 1) : ℕ) : ℝ) ≤ P.N := by
    have hN0 : (0 : ℝ) < P.N := by exact_mod_cast (show 0 < P.N by have := hP.four_le_N; omega)
    rw [← Real.log_le_log_iff (by positivity) hN0]
    push_cast
    rw [Real.log_pow]
    exact_mod_cast hm
  have hpow' : 2 ^ ((prim.C + 1) * k + 1) ≤ P.N := by exact_mod_cast hpow
  have hGk : P.G < 2 ^ k := lt_of_lt_of_le (Nat.lt_succ_self _) (LapCost.lt_two_pow_lg _).le
  have h1 : 2 ^ k ≤ 2 ^ ((prim.C + 1) * k) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ (by omega))
  have h2 : 2 ^ (prim.C * k) ≤ 2 ^ ((prim.C + 1) * k) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right _ (by omega))
  rw [pow_succ] at hpow'
  omega

end Params

namespace PhaseC

variable (prim : Primitives) (P : Params)

/-- **The `h₀` draw, space** (Definition 6.1 Step 1, PDF p. 45; §2.1, PDF p. 8: "deterministic
`O(d²)` space"): on every coin sequence it returns a value in space `≤ C d²` with `none` (timeout)
or an
`h₀` of at most `C d²` bits. -/
theorem sb_drawH0 : (drawH0 prim P).SB ((prim.C * P.d ^ 2 : ℕ) : ℕ∞)
    (fun oh => ∀ h, oh = some h → Sized.bits h ≤ prim.C * P.d ^ 2) := by
  refine Comp.sb_of_space (ok_drawH0 prim P).2 (fun ω => ?_) (fun ω v hv => ?_)
  · unfold drawH0
    split
    · next h3 =>
      obtain ⟨⟨-, -, hv⟩, -⟩ := (prim.irredF3 P.d (Th0 P) h3 ((Params.d_odd (P := P)))).2
      obtain ⟨v, -, -, hs⟩ := hv ω
      exact_mod_cast hs
    · simp [Comp.space, Comp.pure]
  · intro h hh
    subst hh
    unfold drawH0 at hv
    split at hv
    · next h3 =>
      obtain ⟨⟨-, -, hv'⟩, -⟩ := (prim.irredF3 P.d (Th0 P) h3 ((Params.d_odd (P := P)))).2
      obtain ⟨v, hv1, hb, -⟩ := hv' ω
      rw [hv, Option.some.injEq] at hv1
      subst hv1
      have : 1 + Sized.bits h ≤ prim.C * P.d ^ 2 := hb
      omega
    · cases hv

end PhaseC

/-! ### Lemma 4.2(2)'s sampler on every coin sequence: outputs and space (PDF pp. 29–30) -/

namespace Params

variable (prim : Primitives) (P : Params)

open LatDraw in
/-- **A capped lattice draw accepts only points of `B_R`** (PDF p. 30: "accepting iff
`c̃ ∈ B_R`"): on every coin sequence an output `c̃` has `|c̃ᵢ| ≤ Rᵢ`. -/
theorem allOut_latDraw [StatedStepCosts prim.C] (m r : ℕ) (R : Fin (P.d + 1) → ℕ) :
    (latDraw prim P m r R).AllOut fun o => ∀ c, o = some c → ∀ i, |c i| ≤ R i := by
  unfold latDraw
  refine Comp.allOut_bind_any fun st => ?_
  rcases st with _ | ⟨b, A, η⟩
  · exact Comp.allOut_pure fun c h => by cases h
  refine Comp.allOut_bind_any fun hK => Comp.allOut_capLoop ?_ _
  unfold latProp
  refine Comp.allOut_bind_any fun o => ?_
  rcases o with _ | u
  · exact Comp.allOut_pure fun c h => by cases h
  intro ω v hv c hc
  subst hc
  rw [Primitives.out_propDetC, Option.some.injEq] at hv
  split_ifs at hv with h
  · cases hv; exact h
  · cases hv

/-- `W_max = max(W_cut, W + 1) ≤ W + 1` for large `N` (`W_cut ≤ W/8`, `Wcut_bounds`). -/
theorem ev_Wm_le : EvParams fun P => P.Wm ≤ P.W + 1 :=
  Params.evLargeN.mono fun P hP hL => by
    have := (Params.Wcut_bounds hP hL).2
    show max P.Wcut (P.W + 1) ≤ P.W + 1
    omega

/-- `9W + 4 ≤ M` and `W ≥ 1` for large `N` (`M ≥ 6 K_ξ W`, `K_ξ ≥ 2`, as in
`abs_coeff_le_two_M`; `W ≥ e^{7.995 Λ_{2/3}}`, `W_ge`). -/
theorem ev_W_M : EvParams fun P => 9 * P.W + 4 ≤ P.M ∧ 1 ≤ P.W :=
  Params.evLargeN.mono fun P hP hL => by
    have hK2 : (2 : ℝ) ≤ P.Kξ := by
      have hw := (Params.expWin_bounds hP.Kξ_win).1
      have hL2 := abs_le.1 hP.L2h_near
      have hll := hL.loglog
      have h1 : (1 : ℝ) ≤ P.L2h := by linarith
      have h30 : 30 ≤ 30 * (P.L2h : ℝ) ^ 2 := by nlinarith only [h1]
      have := Real.add_one_le_exp (30 * (P.L2h : ℝ) ^ 2)
      linarith
    have hKn : 2 ≤ P.Kξ := by exact_mod_cast hK2
    have hW2 : 2 ≤ P.W := by
      have h := Params.W_ge hP hL
      obtain ⟨hm, -⟩ := Params.m_facts hP hL
      have : (2 : ℝ) ≤ P.W := by
        refine le_trans ?_ h
        have := Real.add_one_le_exp (7.995 * Lambda23 (P.N : ℝ))
        linarith
      exact_mod_cast this
    have hM12 : 12 * P.W ≤ P.M := by
      have h1 : P.W * (6 * P.Kξ) ≤ P.M := Nat.div_mul_le_self _ _
      have h2 : P.W * (6 * 2) ≤ P.W * (6 * P.Kξ) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hKn)
      omega
    exact ⟨by omega, by omega⟩

end Params

namespace PolyCtx

variable (prim : Primitives)

/-- **Lemma 4.2(2)'s sampler on every coin sequence** (PDF p. 30: radii `Rᵢ ≤ W_max`, and the
proposal accepts only `c̃ ∈ B_R`): an output `c̃` has `|c̃ᵢ| ≤ W_max`. -/
theorem allOut_lapSampler [StatedStepCosts prim.C] (C : PolyCtx) :
    (C.lapSampler prim).AllOut fun o => ∀ c, o = some c → ∀ i, |c i| ≤ (C.P.Wm : ℤ) := by
  unfold lapSampler
  intro ω v hv c hc i
  subst hc
  rw [Comp.out_bind] at hv
  obtain ⟨R, hR, hv⟩ := Option.bind_eq_some_iff.1 hv
  have hRi := C.P.radiusSampler_inv prim _ R hR i
  have h := Comp.allOut_bind_any (f := fun m => C.rNC prim >>=ᶜ fun r =>
      Params.latDraw prim C.P m r R) (c := C.mNC prim) (fun m =>
    Comp.allOut_bind_any (c := C.rNC prim) fun r => Params.allOut_latDraw prim C.P m r R)
    _ _ hv c rfl i
  exact h.trans (by exact_mod_cast hRi)

/-- **Lemma 4.2(2), space** (PDF p. 29: "… and deterministic space `(ln N)^{O(1)}`"): given the
parameter facts `LapFacts`, on every coin sequence the sampler returns a value in space
`≤ 2^20 (C+1)² (lg N)^(C+8)` (`space_lapSampler_le_of`) with an output of entries
`|c̃ᵢ| ≤ W_max`. -/
theorem sb_lapSampler [StatedStepCosts prim.C] {C : PolyCtx} (hf : C.LapFacts) :
    (C.lapSampler prim).SB ((2 ^ 20 * (prim.C + 1) ^ 2 * lg C.N ^ (prim.C + 8) : ℕ) : ℕ∞)
      (fun o => ∀ c, o = some c → ∀ i, |c i| ≤ (C.P.Wm : ℤ)) :=
  Comp.sb_of_space (C.returns_lapSampler prim) (C.space_lapSampler_le_of prim hf)
    (allOut_lapSampler prim C)

/-- The coefficients of `f_{c̃}` (`c = c̄ + 3c̃`, `c̄ᵢ = h̄ᵢ < 3` for `i < d`, `c̄_d = M + 3W + 1`)
are at most `2M` in absolute value when `|c̃ᵢ| ≤ W + 1` and `9W + 4 ≤ M` (as in Lemma 4.2(1),
PDF p. 42: `|cᵢ| ≤ 2M`). -/
theorem coeff_le_of {C : PolyCtx} {c : C.Vec} (hhb : ∀ i, C.hbar i < 3)
    (hc : ∀ i, |c i| ≤ (C.P.W : ℤ) + 1) (hWM : 9 * C.P.W + 4 ≤ C.P.M) :
    ∀ i, |C.coeff c i| ≤ 2 * (C.P.M : ℤ) := by
  intro i
  have hci := abs_le.1 (hc i)
  have hWM' : 9 * (C.P.W : ℤ) + 4 ≤ C.P.M := by exact_mod_cast hWM
  rw [abs_le]
  by_cases hi : (i : ℕ) < C.d
  · have hco : C.coeff c i = (C.hbar i : ℤ) + 3 * c i := by
      simp [PolyCtx.coeff, PolyCtx.cbar, hi]
    have hb : C.hbar i < 3 := hhb i
    rw [hco]
    constructor <;> omega
  · have hil : i = Fin.last C.d := Fin.ext (by have := i.2; simp only [Fin.val_last]; omega)
    subst hil
    rw [C.coeff_last c]
    have hci' := abs_le.1 (hc (Fin.last C.d))
    constructor <;> omega

end PolyCtx

/-! ### Step 2's characters: outputs, space and time (PDF pp. 45, 47–48) -/

namespace Comp

variable {α : Type} [Sized α]

/-- `L` i.i.d. capped draws: if every output of one draw lies in `S`, so does every entry of the
tuple. -/
theorem allOut_iidDraw {s : Comp (Option α)} {S : α → Prop}
    (hs : s.AllOut fun o => ∀ a, o = some a → S a) (L : ℕ) :
    (iidDraw s L).AllOut fun o => ∀ t, o = some t → ∀ j, S (t j) := by
  unfold iidDraw
  refine Comp.allOut_bind (R := fun st => ∀ l, st = some l → ∀ a ∈ l, S a)
    (Comp.allOut_iterate (fun x st hst => ?_) _ _ (by simp)) fun st hst => ?_
  · rcases st with _ | l
    · exact Comp.allOut_pure fun l h => by cases h
    · refine Comp.allOut_bind hs fun o ho => Comp.allOut_pure fun l' hl' a ha => ?_
      rcases o with _ | b
      · cases hl'
      · simp only [Option.map_some, Option.some.injEq] at hl'
        subst hl'
        rcases List.mem_append.1 ha with h | h
        · exact hst l rfl a h
        · rw [List.mem_singleton.1 h]; exact ho b rfl
  · refine Comp.allOut_pure fun t ht j => ?_
    rcases st with _ | l
    · cases ht
    simp only [Option.bind_some, listToFin] at ht
    split_ifs at ht with hl
    cases ht
    exact hst l rfl _ (List.getElem_mem _)

end Comp

namespace PhaseC

open Polynomial

/-- The `FormField` carrying only the coefficients `cᵢ` of `f_{c̃}` and `d` (any field; only its
`f̃` is used). It matches `(C, c̃)`. -/
noncomputable def triv (C : PolyCtx) (c : C.Vec) : FormField :=
  { K := ℚ, θ := 0, c := cfN C c, d := C.d }

theorem matches_triv (C : PolyCtx) (c : C.Vec) : Phase.Matches C c (triv C c) := by
  refine ⟨rfl, fun i => ?_, fun i hi => ?_⟩
  · simp [triv, cfN, i.2]
  · simp only [triv, cfN]
    split_ifs with h
    · omega
    · rfl

/-- `f̃_{c̃} = X^d + ∑_{i<d} cᵢ c_d^{d−1−i} Xⁱ` is monic (Definition 6.1 Step 1, PDF p. 45:
`f̃_ι` is the monic polynomial of `θ_ι = c_{ι,d} α_ι`). -/
theorem ftil_monic (C : PolyCtx) (c : C.Vec) : (C.ftil c).Monic :=
  (matches_triv C c).ftil_eq ▸ FormField.ftil_monic _

/-- `f̃_{c̃}` has degree `d`. -/
theorem ftil_natDegree (C : PolyCtx) (c : C.Vec) : (C.ftil c).natDegree = C.d := by
  rw [← (matches_triv C c).ftil_eq]
  exact natDegree_eq_of_degree_eq_some (FormField.ftil_degree _)

/-- `I_ch` of the context (`IchV`) is the sampler's `IchF` of `f̃_{c̃}`. -/
theorem IchV_eq (C : PolyCtx) (c : C.Vec) : Phase.IchV C c = IchF C.N C.P.xch (C.ftil c) := by
  classical
  ext x
  simp [Phase.IchV, IchF]

variable (prim : Primitives)

/-- **The character pairs on every coin sequence** (Definition 6.1 Step 2, PDF p. 45: "Sample
`2L_ch` character pairs `(ℓ_{ι,j}, s_{ι,j}) ∈ I_ch(ι)` … via Lemma 5.1(3) (capped …; restart on
timeout)"): every pair of an output tuple lies in `I_ch` (`chDraw_out`). -/
theorem allOut_charsC (P : Params) (C : PolyCtx) (c : C.Vec) (hCP : C.P = P) :
    (charsC prim P (C.ftil c)).AllOut fun o => ∀ t, o = some t → ∀ j, t j ∈ Phase.IchV C c := by
  subst hCP
  have hd : 0 < (C.ftil c).natDegree := by
    rw [ftil_natDegree]; show 0 < C.P.d; unfold Params.d; omega
  rw [IchV_eq]
  refine Comp.allOut_iidDraw (fun ω o ho a ha => ?_) _
  subst ha
  rcases prim.chDraw_out C.P (C.ftil c) (ftil_monic C c) hd ω _ ho with h | ⟨x, hx, h⟩
  · cases h
  · cases h; exact hx

/-- The coefficients of `f̃_{c̃}` have `≤ d lg(2M)` bits when `|cᵢ| ≤ 2M` (every coefficient
`cᵢ c_d^{d−1−i}` or the leading `1` is at most `max(1, 2M)^d`; as `ilg_ftil_le`). -/
theorem ilg_ftil_le' (C : PolyCtx) (c : C.Vec) (hc : ∀ i, |C.coeff c i| ≤ 2 * (C.P.M : ℤ)) :
    ∀ a ∈ FlPoly.repZ (C.ftil c), ilg a ≤ C.P.d * lg (2 * C.P.M) := by
  intro a ha
  set F := triv C c
  have hm := matches_triv C c
  rw [← hm.ftil_eq] at ha
  have hd : F.d = C.P.d := rfl
  have hd1 : 1 ≤ C.P.d := by unfold Params.d; omega
  have hdeg : F.ftil.natDegree = F.d := natDegree_eq_of_degree_eq_some F.ftil_degree
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
  rw [List.mem_range, hdeg] at hi
  set B := max 1 (2 * C.P.M)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hcB : ∀ k, (F.c k).natAbs ≤ B := by
    intro k
    show (cfN C c k).natAbs ≤ B
    unfold cfN
    split_ifs with hk
    · have := hc ⟨k, hk⟩
      rw [Int.abs_eq_natAbs] at this
      have : (C.coeff c ⟨k, hk⟩).natAbs ≤ 2 * C.P.M := by omega
      exact this.trans (le_max_right _ _)
    · simp
  have hbound : (F.ftil.coeff i).natAbs ≤ B ^ C.P.d := by
    rw [F.ftil_coeff i]
    split_ifs with h1 h2
    · simpa using Nat.one_le_pow _ _ hB1
    · rw [Int.natAbs_mul, Int.natAbs_pow]
      calc (F.c i).natAbs * F.cd.natAbs ^ (F.d - 1 - i)
          ≤ B * B ^ (F.d - 1 - i) := Nat.mul_le_mul (hcB i) (Nat.pow_le_pow_left (hcB _) _)
        _ = B ^ (F.d - i) := by
            rw [← pow_succ']; congr 1; omega
        _ ≤ B ^ C.P.d := Nat.pow_le_pow_right hB1 (by omega)
    · simp
  have hlB : lg B = lg (2 * C.P.M) := by
    rcases Nat.eq_zero_or_pos C.P.M with h0 | h0
    · simp [B, h0, lg]
    · show lg (max 1 (2 * C.P.M)) = _
      rw [max_eq_right (by omega)]
  exact (lg_mono hbound).trans ((lg_pow_le _ _ hd1).trans (by rw [hlB]))

/-- **The character pairs, space** (Definition 6.1 Step 2, PDF p. 45; Step 2 of the proof of
Theorem 1.1, PDF p. 47: "Step 2 uses `O(dB ln N) + L_N(1/3, 4)` space"): for every large `N`,
for every context `C` over `P` and `c̃` with `|cᵢ| ≤ 2M`, the `L_ch` capped draws halt in space
`≤ L_N(1/3, 4)` with every pair in `I_ch` (`chDraw_cost_le_of_props_le`). -/
theorem sb_charsC : EvParams fun P => ∀ (C : PolyCtx) (c : C.Vec), C.P = P →
    (∀ i, |C.coeff c i| ≤ 2 * (P.M : ℤ)) →
    (charsC prim P (C.ftil c)).SB (⌊L13 P.N 4⌋₊ : ℕ∞)
      (fun o => ∀ t, o = some t → ∀ j, t j ∈ Phase.IchV C c) :=
  (chDraw_cost_le_of_props_le prim).mono fun P _ h C c hCP hc => by
    subst hCP
    obtain ⟨-, -, hsp⟩ := h (C.ftil c) (ftil_monic C c) (ftil_natDegree C c)
      (ilg_ftil_le' C c hc)
    exact Comp.sb_of_space (ok_charsC prim C.P _).2 hsp (allOut_charsC prim C.P C c rfl)

/-- **The character pairs, time** (Lemma 5.1(3), PDF p. 41; the proof of Theorem 1.1, PDF p. 48:
the `2L_ch` character draws take `L_N(1/3, 7)` bit operations): under the classical inputs, for
every large `N` with no prime factor `≤ B`, for a context `C` over `P` satisfying Definition 4.1's
hypotheses and `c̃ ∈ L̃_N ∩ B̃` with `gcd(c_d, N) = 1`, the `L_ch` draws of one side take expected
time `≤ L_N(1/3, 7)/2` (`formStmt_of_B_lt`, Lemma 5.1(3): `lemma_5_1_3`). -/
theorem tb_charsC (hC : ClassicalInputs) : EvParams fun P =>
    (∀ p, p.Prime → p ∣ P.N → P.B < p) → ∀ (C : PolyCtx) (c : C.Vec), C.P = P → C.Hyp →
    c ∈ C.LNBt → Int.gcd (C.cd c) C.N = 1 →
    (charsC prim P (C.ftil c)).TB (ENNReal.ofReal (L13 P.N 7 / 2)) (fun _ => True) :=
  ((Phase.formStmt_of_B_lt hC).and ((lemma_5_1_3 hC).2.1 prim)).mono
    fun P _ ⟨hform, hcost⟩ hB C c hCP hH hc hg => by
    obtain ⟨F, hF, hm, hCH, -, -⟩ := hform hB C hCP hH c hc hg
    obtain ⟨h2, -⟩ := hcost F hF hCH
    refine ⟨(ok_charsC prim P _).1, ?_, Comp.aeOut_of_allOut fun _ _ _ => trivial⟩
    unfold charsC
    rw [← hm.ftil_eq]
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num), mul_comm]
    exact h2

end PhaseC

/-! ### `D_row`, `R_tot`, `M_cap` (Definition 6.1 Steps 2–3, PDF p. 45) -/

namespace PhaseC

variable (prim : Primitives) (P : Params)

open LapCost in
/-- **`R_tot` and `M_cap` by §2.1 arithmetic** (Definition 6.1 Step 2, PDF p. 45: "Set
`D_row := 3 + π(B) + |F₁(B)| + |F₂(B)| + 2L_ch` and `R_tot := D_row + 3`"; `M_cap = R_tot M_cf`;
§2.1, PDF p. 7: addition and multiplication on `n`-bit integers in `O(n²)` time and `O(n)`
space): deterministic, with value `(R_tot, R_tot M_cf)`, time `≤ 7 C E²` and space
`≤ 20 (E + 1)(C + 1)`, `E = lg((π(B) + |F₁| + |F₂| + 2L_ch + 6)(M_cf + 1)) + 1` (every operand
and result is at most `(π(B) + |F₁| + |F₂| + 2L_ch + 6)(M_cf + 1)`). -/
theorem detB_capsC (np n₁ n₂ : ℕ) : Comp.DetB (capsC prim P np n₁ n₂)
    ((3 + np + n₁ + n₂ + 2 * Lch P + 3 : ℕ), (3 + np + n₁ + n₂ + 2 * Lch P + 3) * P.Mcf)
    (7 * (prim.C * (lg ((np + n₁ + n₂ + 2 * Lch P + 6) * (P.Mcf + 1)) + 1) ^ 2))
    (20 * (lg ((np + n₁ + n₂ + 2 * Lch P + 6) * (P.Mcf + 1)) + 1 + 1) * (prim.C + 1)) := by
  set S := np + n₁ + n₂ + 2 * Lch P + 6
  set X := S * (P.Mcf + 1)
  set E := lg X + 1
  have hE : 1 ≤ E := by omega
  have hXE : X < 2 ^ E := pow_lt_pow_add 1 (lt_two_pow_lg X)
  have hSX : S ≤ X := Nat.le_mul_of_pos_right _ (by omega)
  have hMX : P.Mcf ≤ X := by
    have : P.Mcf + 1 ≤ X := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hRX : (3 + np + n₁ + n₂ + 2 * Lch P + 3) * P.Mcf ≤ X :=
    Nat.mul_le_mul (by omega) (by omega)
  have hX : ∀ n : ℕ, n ≤ X → ((n : ℤ)).natAbs < 2 ^ E := fun n hn => by
    simp only [Int.natAbs_natCast]; omega
  have hb : ∀ n : ℕ, n ≤ X → Sized.bits (n : ℤ) ≤ E + 1 := fun n hn => bits_int_le (hX n hn)
  have c2 : (2 : ℤ).natAbs < 2 ^ E := hX 2 (by omega)
  have cL : ((Lch P : ℕ) : ℤ).natAbs < 2 ^ E := hX _ (by omega)
  have c3 : (3 : ℤ).natAbs < 2 ^ E := hX 3 (by omega)
  have cnp : ((np : ℕ) : ℤ).natAbs < 2 ^ E := hX _ (by omega)
  have cn₁ : ((n₁ : ℕ) : ℤ).natAbs < 2 ^ E := hX _ (by omega)
  have cn₂ : ((n₂ : ℕ) : ℤ).natAbs < 2 ^ E := hX _ (by omega)
  have ca : ((3 + np : ℕ) : ℤ).natAbs < 2 ^ E := hX _ (by omega)
  have cb : ((3 + np + n₁ : ℕ) : ℤ).natAbs < 2 ^ E := hX _ (by omega)
  have cc : ((3 + np + n₁ + n₂ : ℕ) : ℤ).natAbs < 2 ^ E := hX _ (by omega)
  have cl2 : ((2 * Lch P : ℕ) : ℤ).natAbs < 2 ^ E := hX _ (by omega)
  have cd : ((3 + np + n₁ + n₂ + 2 * Lch P : ℕ) : ℤ).natAbs < 2 ^ E := hX _ (by omega)
  have cr : ((3 + np + n₁ + n₂ + 2 * Lch P + 3 : ℕ) : ℤ).natAbs < 2 ^ E := hX _ (by omega)
  have cM : ((P.Mcf : ℕ) : ℤ).natAbs < 2 ^ E := hX _ hMX
  push_cast at ca cb cc cl2 cd cr
  have bl2 := hb (2 * Lch P) (by omega)
  have ba := hb (3 + np) (by omega)
  have bb := hb (3 + np + n₁) (by omega)
  have bc := hb (3 + np + n₁ + n₂) (by omega)
  have bd := hb (3 + np + n₁ + n₂ + 2 * Lch P) (by omega)
  have br := hb (3 + np + n₁ + n₂ + 2 * Lch P + 3) (by omega)
  have bm := hb _ hRX
  push_cast at bl2 ba bb bc bd br bm
  have key : Comp.DetB (capsC prim P np n₁ n₂)
      ((3 + (np : ℤ) + n₁ + n₂ + 2 * (Lch P : ℤ) + 3).toNat,
        ((3 + (np : ℤ) + n₁ + n₂ + 2 * (Lch P : ℤ) + 3) * P.Mcf).toNat)
      (7 * (prim.C * E ^ 2)) (20 * (E + 1) * (prim.C + 1)) := by
    unfold capsC
    apply Comp.DetB.mono (Comp.DetB.bind (prim.detB_mul hE c2 cL)
      (Comp.DetB.bind (prim.detB_add hE c3 cnp) (Comp.DetB.bind (prim.detB_add hE ca cn₁)
      (Comp.DetB.bind (prim.detB_add hE cb cn₂) (Comp.DetB.bind (prim.detB_add hE cc cl2)
      (Comp.DetB.bind (prim.detB_add hE cd c3) (Comp.DetB.bind (prim.detB_mul hE cr cM)
      (Comp.detB_pure ((3 + (np : ℤ) + n₁ + n₂ + 2 * (Lch P : ℤ) + 3).toNat,
        ((3 + (np : ℤ) + n₁ + n₂ + 2 * (Lch P : ℤ) + 3) * P.Mcf).toNat)))))))))
    · omega
    · have : 20 * (E + 1) * (prim.C + 1) = 20 * (prim.C * E) + 20 * E + 20 * prim.C + 20 := by
        ring
      rw [this]
      omega
  convert key using 2
  · rw [show (3 + (np : ℤ) + n₁ + n₂ + 2 * (Lch P : ℤ) + 3) =
      ((3 + np + n₁ + n₂ + 2 * Lch P + 3 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  · rw [show (3 + (np : ℤ) + n₁ + n₂ + 2 * (Lch P : ℤ) + 3) * P.Mcf =
      (((3 + np + n₁ + n₂ + 2 * Lch P + 3) * P.Mcf : ℕ) : ℤ) by push_cast; ring,
      Int.toNat_natCast]

end PhaseC

end IntegerFactorization
