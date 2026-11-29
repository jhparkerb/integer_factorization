import IntegerFactorization.Sec6.RadiusDraw
import IntegerFactorization.Sec6.LatticeDraw

/-!
# Lemma 4.2(2), the whole sampler and its law (PDF pp. 29–30)

Lemma 4.2(2) (PDF p. 29): "There is a uniform zero-error Las Vegas Turing machine outputting
`c̃ ∈ L̃_N ∩ B̃` with law `P_alg` obeying `d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)` in expected time
and deterministic space `(ln N)^{O(1)}`. Capping its inner LLL-box rejection loop at
`⌈10(L̂₁+1)²⌉` proposals (and each coordinate uniform draw at `⌈10(L̂₁+1)²⌉` attempts) runs in
deterministic `(ln N)^{O(1)}` time and fails with probability `≤ e^{−5(ln N)²}`."

The proof (PDF p. 30) draws the radii (`Sec6/RadiusDraw.lean`), then the lattice point
(`Sec6/LatticeDraw.lean`): "Given independent `R₀, …, R_d ∼ q̃`, set `B_R := ∏ᵢ [−Rᵢ, Rᵢ]`. To
draw exactly from `Unif(L̃_N ∩ B_R)`, …". It concludes: "For every `c̃ ∈ L̃_N ∩ B̃`, telescoping
`∑_{R=m}^{W} π̂(R) = ζ̂^m` and using `(d+1) α_Lap W_cut ≤ L_N(2/3, −0.98)` gives
`P_alg(c̃) = N Ẑ₁^{−(d+1)} (1 + O(L_N(2/3, −0.98))) G_Lap(c̃)`, whence
`d_TV(P_alg, P_Lap) ≤ L_N(2/3, −1/2)`."

## The computation
* `m_N` and `r_N` (Definition 4.1(2), PDF p. 28: "Let `m_N ∈ {0, …, N−1}` satisfy
  `g₁ m_N ≡ g₀ (mod N)`, and let `r_N ∈ {0, …, N−1}` satisfy `3 g₁^d r_N ≡ −f₀(g₀, g₁) (mod N)`
  (well-defined since `gcd(3g₁, N) = 1`)"). The paper neither states nor derives a cost for
  them, so they are computed by §2.1 primitives (`mNC`, `rNC`): the inverse by `xgcd`, products
  by `mul`, the reduction mod `N` by `divmod`, `f₀(g₀, g₁)`
  by homogeneous Horner from the top coefficient (`hornC`: `mul`, `add`). The negation, the zero
  test of `N` and the loop counters are not charged (the paper charges none of them).
* `lapSampler`: the radii (`radiusSampler`), then `m_N`, `r_N`, then the capped lattice draw
  (`latDraw`).
-/

namespace IntegerFactorization

open MeasureTheory Real
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace Primitives

variable (prim : Primitives)

/-- One pass of `powC`: `p ↦ p a` by `mul` (§2.1). -/
noncomputable def powPass (a : ℤ) (_ : Unit) (p : ℤ) : Comp ℤ := (prim.mul p a).run

/-- `aᵏ` by `k` multiplications (§2.1), as an overwrite loop (`Comp.iterate`) whose state, the
power so far, is overwritten at each pass; the loop counter is not charged. -/
noncomputable def powC (a : ℤ) (k : ℕ) : Comp ℤ :=
  Comp.iterate (prim.powPass a) (List.replicate k ()) 1

theorem out_powPass (a : ℤ) (u : Unit) (p : ℤ) (ω : ℕ → Bool) :
    (prim.powPass a u p).out ω = some (p * a) := rfl

theorem foldl_mul_pow (a : ℤ) : ∀ (k : ℕ) (s : ℤ),
    (List.replicate k ()).foldl (fun s _ => s * a) s = s * a ^ k
  | 0, s => by simp
  | k + 1, s => by
    rw [List.replicate_succ, List.foldl_cons, foldl_mul_pow a k]; ring

theorem out_powC (a : ℤ) : ∀ (k : ℕ) (ω : ℕ → Bool), (prim.powC a k).out ω = some (a ^ k) := by
  intro k ω
  rw [powC, Comp.out_iterate_foldl _ (fun _ p => p * a) (prim.out_powPass a), foldl_mul_pow,
    one_mul]

theorem meas_powC (a : ℤ) : ∀ k : ℕ, (prim.powC a k).Meas :=
  fun _ => Comp.meas_iterate _ (fun _ _ => DetCost.meas_run _) _ _

theorem halts_powC (a : ℤ) (k : ℕ) : (prim.powC a k).Halts :=
  Comp.halts_of_out (prim.out_powC a k)

/-- `p mod N ∈ {0, …, N−1}` by the §2.1 `divmod` (the zero test of `N` is not charged). -/
noncomputable def modC (p : ℤ) (N : ℕ) : Comp ℤ :=
  if h : (N : ℤ) = 0 then Comp.pure 0 else (prim.divmod p N h).run >>=ᶜ fun qr => Comp.pure qr.2

/-- Its value. -/
def modV (p : ℤ) (N : ℕ) : ℤ := if (N : ℤ) = 0 then 0 else p % N

theorem out_modC (p : ℤ) (N : ℕ) (ω : ℕ → Bool) : (prim.modC p N).out ω = some (modV p N) := by
  simp only [modC, modV]
  split_ifs with h
  · rfl
  · simp only [Comp.out_bind, DetCost.out_run, Option.bind_some]; rfl

theorem meas_modC (p : ℤ) (N : ℕ) : (prim.modC p N).Meas := by
  unfold modC
  split_ifs
  · exact Comp.meas_pure _
  · exact Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _

theorem halts_modC (p : ℤ) (N : ℕ) : (prim.modC p N).Halts :=
  Comp.halts_of_out (prim.out_modC p N)

end Primitives

namespace PolyCtx

variable (C : PolyCtx) (prim : Primitives)

open Primitives

/-- **`m_N`** (Definition 4.1(2), PDF p. 28: "`m_N ∈ {0, …, N−1}` satisfy `g₁ m_N ≡ g₀
(mod N)`"): `xgcd(g₁, N)` gives `s` with `s g₁ + t N = gcd(g₁, N)`; `m_N = s g₀ mod N`. -/
noncomputable def mNC : Comp ℕ :=
  (prim.xgcd C.g₁ C.N).run >>=ᶜ fun v => (prim.mul v.2.1 C.g₀).run >>=ᶜ fun p =>
    prim.modC p C.N >>=ᶜ fun r => Comp.pure r.toNat

/-- One pass of homogeneous Horner for `f₀(g₀, g₁)`, coefficient `h̄_j`, on the state
`(acc, gp)`: `gp ← gp · g₁` and `acc ← acc · g₀ + h̄_j · gp` (three `mul`, one `add`, §2.1). -/
noncomputable def hornPass (j : ℕ) (s : ℤ × ℤ) : Comp (ℤ × ℤ) :=
  (prim.mul s.2 C.g₁).run >>=ᶜ fun gp' =>
    (prim.mul s.1 C.g₀).run >>=ᶜ fun x => (prim.mul (C.hbar j) gp').run >>=ᶜ fun y =>
    (prim.add x y).run >>=ᶜ fun acc' => Comp.pure (acc', gp')

/-- Homogeneous Horner for `f₀(g₀, g₁)`, from the top coefficient down: `k` passes
(`hornPass`) over the coefficients `h̄_{k−1}, …, h̄_0`, as an overwrite loop (`Comp.iterate`)
whose state `(acc, gp)` is overwritten at each pass; the result is the final `acc`. The loop
counter is not charged. -/
noncomputable def hornC (k : ℕ) (acc gp : ℤ) : Comp ℤ :=
  Comp.iterate (C.hornPass prim) (List.range k).reverse (acc, gp) >>=ᶜ fun s => Comp.pure s.1

theorem out_hornPass (j : ℕ) (s : ℤ × ℤ) (ω : ℕ → Bool) :
    (C.hornPass prim j s).out ω = some (s.1 * (C.g₀ : ℤ) + (C.hbar j : ℤ) * (s.2 * (C.g₁ : ℤ)),
      s.2 * (C.g₁ : ℤ)) := by
  simp only [hornPass, Comp.out_bind, DetCost.out_run, Option.bind_some]; rfl

theorem meas_hornPass (j : ℕ) (s : ℤ × ℤ) : (C.hornPass prim j s).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_pure _

/-- `k` Horner passes from `(acc, gp)`. -/
theorem hornFold : ∀ (k : ℕ) (acc gp : ℤ),
    ((List.range k).reverse.foldl (fun s j => (s.1 * (C.g₀ : ℤ) + (C.hbar j : ℤ) *
      (s.2 * (C.g₁ : ℤ)), s.2 * (C.g₁ : ℤ))) (acc, gp)).1 =
    acc * (C.g₀ : ℤ) ^ k +
      ∑ i ∈ Finset.range k, (C.hbar i : ℤ) * (C.g₀ : ℤ) ^ i * (gp * (C.g₁ : ℤ) ^ (k - i))
  | 0, acc, gp => by simp
  | k + 1, acc, gp => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.foldl_cons, hornFold k]
    rw [Finset.sum_range_succ, show k + 1 - k = 1 by omega]
    have h : ∀ i ∈ Finset.range k, (C.hbar i : ℤ) * (C.g₀ : ℤ) ^ i * (gp * (C.g₁ : ℤ) ^ (k + 1 - i))
        = (C.hbar i : ℤ) * (C.g₀ : ℤ) ^ i * (gp * C.g₁ * (C.g₁ : ℤ) ^ (k - i)) := fun i hi => by
      rw [show k + 1 - i = k - i + 1 by have := Finset.mem_range.1 hi; omega, pow_succ]; ring
    rw [Finset.sum_congr rfl h]
    ring

theorem out_hornC : ∀ (k : ℕ) (acc gp : ℤ) (ω : ℕ → Bool), (C.hornC prim k acc gp).out ω =
    some (acc * (C.g₀ : ℤ) ^ k +
      ∑ i ∈ Finset.range k, (C.hbar i : ℤ) * (C.g₀ : ℤ) ^ i * (gp * (C.g₁ : ℤ) ^ (k - i))) := by
  intro k acc gp ω
  rw [hornC, Comp.out_bind, Comp.out_iterate_foldl _ _ (C.out_hornPass prim), Option.bind_some,
    ← C.hornFold k acc gp]
  rfl

theorem meas_hornC : ∀ (k : ℕ) (acc gp : ℤ), (C.hornC prim k acc gp).Meas :=
  fun _ _ _ => Comp.meas_bind (Comp.meas_iterate _ (C.meas_hornPass prim) _ _) fun _ =>
    Comp.meas_pure _

/-- `f₀(g₀, g₁) = ∑ᵢ c̄ᵢ g₀ⁱ g₁^{d−i}`, `c̄ = (h̄₀, …, h̄_{d−1}, M + 3W + 1)` (Definition 4.1(1),
PDF p. 28): `M + 3W + 1` by `mul` and `add`, then Horner (`hornC`) from it. -/
noncomputable def f0C : Comp ℤ :=
  (prim.mul 3 C.P.W).run >>=ᶜ fun a => (prim.add C.P.M a).run >>=ᶜ fun b =>
  (prim.add b 1).run >>=ᶜ fun top => C.hornC prim C.d top 1

/-- **`r_N`** (Definition 4.1(2), PDF p. 28: "`r_N ∈ {0, …, N−1}` satisfy `3 g₁^d r_N ≡
−f₀(g₀, g₁) (mod N)`"): `u = 3 g₁^d` by `powC` and `mul`; `xgcd(u, N)` gives `s` with
`s u + t N = gcd(u, N)`; `r_N = (−f₀(g₀, g₁)) s mod N` (the negation is not charged). -/
noncomputable def rNC : Comp ℕ :=
  C.f0C prim >>=ᶜ fun F => prim.powC C.g₁ C.d >>=ᶜ fun gd => (prim.mul 3 gd).run >>=ᶜ fun u =>
  (prim.xgcd u C.N).run >>=ᶜ fun v =>
  (prim.mul (-F) v.2.1).run >>=ᶜ fun p => prim.modC p C.N >>=ᶜ fun r => Comp.pure r.toNat

theorem meas_mNC : (C.mNC prim).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
    Comp.meas_bind (prim.meas_modC _ _) fun _ => Comp.meas_pure _

theorem meas_f0C : (C.f0C prim).Meas :=
  Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
  Comp.meas_bind (DetCost.meas_run _) fun _ => C.meas_hornC prim _ _ _

theorem meas_rNC : (C.rNC prim).Meas :=
  Comp.meas_bind (C.meas_f0C prim) fun _ => Comp.meas_bind (prim.meas_powC _ _) fun _ =>
  Comp.meas_bind (DetCost.meas_run _) fun _ => Comp.meas_bind (DetCost.meas_run _) fun _ =>
  Comp.meas_bind (DetCost.meas_run _) fun _ =>
  Comp.meas_bind (prim.meas_modC _ _) fun _ => Comp.meas_pure _

/-- The value `f₀(g₀, g₁)`. -/
theorem out_f0C (ω : ℕ → Bool) : (C.f0C prim).out ω = some (C.f 0 C.g₀ C.g₁) := by
  simp only [f0C, Comp.out_bind, DetCost.out_run, Option.bind_some, C.out_hornC prim]
  congr 1
  unfold f coeff cbar
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.val_last, lt_irrefl, ite_false,
    Pi.zero_apply, mul_zero, add_zero, Nat.sub_self, pow_zero, mul_one, one_mul]
  rw [Fin.sum_univ_eq_sum_range
    (fun i => (C.hbar i : ℤ) * (C.g₀ : ℤ) ^ i * (C.g₁ : ℤ) ^ (C.d - i))]
  ring

theorem halts_mNC : (C.mNC prim).Halts :=
  Comp.halts_bind (DetCost.halts_run _) fun _ => Comp.halts_bind (DetCost.halts_run _) fun _ =>
    Comp.halts_bind (prim.halts_modC _ _) fun _ => Comp.halts_pure _

theorem halts_rNC : (C.rNC prim).Halts :=
  Comp.halts_bind (Comp.halts_of_out (C.out_f0C prim)) fun _ =>
  Comp.halts_bind (prim.halts_powC _ _) fun _ =>
  Comp.halts_bind (DetCost.halts_run _) fun _ => Comp.halts_bind (DetCost.halts_run _) fun _ =>
  Comp.halts_bind (DetCost.halts_run _) fun _ =>
  Comp.halts_bind (prim.halts_modC _ _) fun _ => Comp.halts_pure _

/-- `s a ≡ 1 (mod N)` makes `s ≡ a⁻¹` in `ZMod N`, so `(x s mod N)` is `x a⁻¹` read in
`{0, …, N−1}`. -/
theorem toNat_mod_eq_val {N : ℕ} (hN : N ≠ 0) {a s t x : ℤ} (hst : s * a + t * N = 1) :
    ((x * s) % (N : ℤ)).toNat = ((x : ZMod N) * (a : ZMod N)⁻¹).val := by
  have : NeZero N := ⟨hN⟩
  have h1 : (a : ZMod N) * (s : ZMod N) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod N)) hst
    push_cast at this
    rw [ZMod.natCast_self, mul_zero, add_zero] at this
    rw [mul_comm]; exact this
  rw [ZMod.inv_eq_of_mul_eq_one N _ _ h1, ← Int.cast_mul]
  have h2 := ZMod.val_intCast (n := N) (x * s)
  omega

/-- **`m_N` is computed** (when `gcd(g₁, N) = 1`, Definition 4.1). -/
theorem out_mNC (hN : C.N ≠ 0) (hcop : Nat.Coprime C.g₁ C.N) (ω : ℕ → Bool) :
    (C.mNC prim).out ω = some C.mN := by
  simp only [mNC, Comp.out_bind, DetPrim.run, DetCost.out_run, Option.bind_some, prim.out_modC]
  obtain ⟨h1, h2⟩ := (prim.xgcd C.g₁ C.N).spec
  have h1' : (prim.xgcd C.g₁ C.N).val.1 = 1 := by rw [h1, Int.gcd_natCast_natCast, hcop]
  rw [h1'] at h2
  have hN' : ((C.N : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hN
  show some (modV _ C.N).toNat = some C.mN
  rw [modV, ite_eq_right hN', mul_comm, toNat_mod_eq_val hN (by exact_mod_cast h2), mN,
    Int.cast_natCast, Int.cast_natCast]

/-- **`r_N` is computed** (when `gcd(3 g₁^d, N) = 1`, Definition 4.1). -/
theorem out_rNC (hN : C.N ≠ 0) (hcop : Nat.Coprime (3 * C.g₁ ^ C.d) C.N) (ω : ℕ → Bool) :
    (C.rNC prim).out ω = some C.rN := by
  simp only [rNC, Comp.out_bind, C.out_f0C prim, prim.out_powC, DetPrim.run, DetCost.out_run,
    Option.bind_some, prim.out_modC]
  obtain ⟨h1, h2⟩ := (prim.xgcd (3 * (C.g₁ : ℤ) ^ C.d) C.N).spec
  have hg : Int.gcd (3 * (C.g₁ : ℤ) ^ C.d) (C.N : ℤ) = 1 := by
    rw [show (3 * (C.g₁ : ℤ) ^ C.d) = ((3 * C.g₁ ^ C.d : ℕ) : ℤ) by push_cast; rfl,
      Int.gcd_natCast_natCast, hcop]
  have h1' : (prim.xgcd (3 * (C.g₁ : ℤ) ^ C.d) C.N).val.1 = 1 := by rw [h1, hg]
  rw [h1'] at h2
  have hN' : ((C.N : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hN
  show some (modV _ C.N).toNat = some C.rN
  rw [modV, ite_eq_right hN', toNat_mod_eq_val hN (by exact_mod_cast h2), rN]
  push_cast
  rfl

/-- **The sampler of Lemma 4.2(2)** (PDF p. 30), capped as on PDF p. 29: the radii
`R₀, …, R_d ∼ q̃` (`radiusSampler`: compute `ζ̂`, then the `d + 1` independent radius draws),
then `m_N` and `r_N` (Definition 4.1(2)), then the lattice point (`latDraw`: the `(3/4)`-LLL setup
and the rejection loop capped at `⌈10(L̂₁+1)²⌉` proposals, each coordinate draw capped at
`⌈10(L̂₁+1)²⌉` attempts). `none` is a timeout. -/
noncomputable def lapSampler : Comp (Option C.Vec) :=
  C.P.radiusSampler prim >>=ᶜ fun R => C.mNC prim >>=ᶜ fun m => C.rNC prim >>=ᶜ fun r =>
    Params.latDraw prim C.P m r R

theorem meas_lapSampler : (C.lapSampler prim).Meas :=
  Comp.meas_bind (C.P.meas_radiusSampler prim) fun _ => Comp.meas_bind (C.meas_mNC prim) fun _ =>
    Comp.meas_bind (C.meas_rNC prim) fun _ => Params.meas_latDraw prim C.P _ _ _

/-- **The capped sampler halts on every coin sequence** (Lemma 4.2(2), PDF p. 29: "Capping … runs
in deterministic `(ln N)^{O(1)}` time"). -/
theorem halts_lapSampler : (C.lapSampler prim).Halts :=
  Comp.halts_bind (C.P.halts_radiusSampler prim) fun _ =>
    Comp.halts_bind (C.halts_mNC prim) fun _ => Comp.halts_bind (C.halts_rNC prim) fun _ =>
      Params.halts_latDraw prim C.P _ _ _

/-- **`L̃_N ∩ B_R ⊆ L̃_N ∩ B̃` when every `Rᵢ ≤ W`** (`B_R ⊆ B̃ = [−W, W]^{d+1}`). -/
theorem LNR_subset_LNBt {R : Fin (C.d + 1) → ℕ} (hR : ∀ i, R i ≤ C.P.W) : C.LNR R ⊆ C.LNBt := by
  classical
  intro c hc
  obtain ⟨hcL, hcR⟩ := C.mem_LNR.1 hc
  refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_, hcL⟩
  have h1 := abs_le.1 (hcR i)
  have h2 : (R i : ℤ) ≤ C.P.W := by exact_mod_cast hR i
  constructor <;> linarith [h1.1, h1.2]

end PolyCtx

end IntegerFactorization

