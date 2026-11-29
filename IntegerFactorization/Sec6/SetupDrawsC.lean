import IntegerFactorization.Sec6.CostFrameC
import IntegerFactorization.Sec6.LapSamplerCost
import IntegerFactorization.Sec6.CharCostL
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
  set c := prim.irredF3 P.d (Th0 P) h3 (odd_d P)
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
theorem tb_lapSampler (hP : C.P.Spec) (hL : LargeN C.P.N) (hH : C.Hyp)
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

/-- A computation that halts on every coin sequence in space `≤ s`, with every output satisfying
`Q`, is a space bound. -/
theorem sb_of_space {c : Comp α} {s : ℕ∞} {Q : α → Prop} (hh : c.Halts)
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
theorem allOut_gboxProp : (gboxProp prim P).AllOut fun o => ∀ g, o = some (some g) →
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
      Nat.Coprime (g.1 * g.2) (3 * P.N) :=
  Comp.allOut_capLoop (allOut_gboxProp prim P) _

open LapCost in
/-- One `G_box` proposal, for `G + 2^{C lg(G+1)} ≤ N`, `L = lg N`: space
`≤ 2(C L + 1) + 3 C E + 2(2L + 3) + 2(L + 1)`, `E = 2L + 2` (two capped uniform draws, §2.1
space `O(log₂(K+1))`, each value held; the shift and test). -/
theorem space_gboxProp_le (hGN : P.G + 2 ^ (prim.C * lg (P.G + 1)) ≤ P.N) (ω : ℕ → Bool) :
    (gboxProp prim P).space ω ≤ ((2 * (prim.C * lg P.N + 1) +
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
on every coin sequence the capped draw halts in space `≤ 20 (C + 1)(lg N + 1)` (the overwritten
state is the last proposal's result), with an output as in `allOut_gboxDraw`. -/
theorem sb_gboxDraw (hGN : P.G + 2 ^ (prim.C * lg (P.G + 1)) ≤ P.N) :
    (P.gboxDraw prim).SB ((20 * (prim.C + 1) * (lg P.N + 1) : ℕ) : ℕ∞) (fun og => ∀ g,
      og = some g → P.G ≤ g.1 ∧ P.G ≤ g.2 ∧ g.1 < P.G + 2 ^ (prim.C * lg (P.G + 1)) ∧
        g.2 < P.G + 2 ^ (prim.C * lg (P.G + 1)) ∧ Nat.Coprime g.1 g.2 ∧
        Nat.Coprime (g.1 * g.2) (3 * P.N)) := by
  set L := lg P.N
  have hNL : P.N < 2 ^ L := LapCost.lt_two_pow_lg _
  have hout : ∀ ω o, (gboxProp prim P).out ω = some o → Sized.bits o ≤ 2 * L + 4 := by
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
  refine Comp.sb_of_space (halts_gboxDraw prim P) (fun ω => ?_) (allOut_gboxDraw prim P)
  refine (Comp.space_capLoop_le P.TGbox (by omega) hout (space_gboxProp_le prim P hGN) ω).trans ?_
  have : 2 * L + 4 + (2 * (prim.C * L + 1) + (3 * (prim.C * (2 * L + 2)) + 2 * (2 * L + 3) +
      2 * (L + 1))) ≤ 20 * (prim.C + 1) * (L + 1) := by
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
`O(d²)` space"): on every coin sequence it halts in space `≤ C d²` with `none` (timeout) or an
`h₀` of at most `C d²` bits. -/
theorem sb_drawH0 : (drawH0 prim P).SB ((prim.C * P.d ^ 2 : ℕ) : ℕ∞)
    (fun oh => ∀ h, oh = some h → Sized.bits h ≤ prim.C * P.d ^ 2) := by
  refine Comp.sb_of_space (ok_drawH0 prim P).2 (fun ω => ?_) (fun ω v hv => ?_)
  · unfold drawH0
    split
    · next h3 =>
      obtain ⟨⟨-, -, hv⟩, -⟩ := (prim.irredF3 P.d (Th0 P) h3 (odd_d P)).2
      obtain ⟨v, -, -, hs⟩ := hv ω
      exact_mod_cast hs
    · simp [Comp.space, Comp.pure]
  · intro h hh
    subst hh
    unfold drawH0 at hv
    split at hv
    · next h3 =>
      obtain ⟨⟨-, -, hv'⟩, -⟩ := (prim.irredF3 P.d (Th0 P) h3 (odd_d P)).2
      obtain ⟨v, hv1, hb, -⟩ := hv' ω
      rw [hv, Option.some.injEq] at hv1
      subst hv1
      have : 1 + Sized.bits h ≤ prim.C * P.d ^ 2 := hb
      omega
    · cases hv

end PhaseC

end IntegerFactorization
