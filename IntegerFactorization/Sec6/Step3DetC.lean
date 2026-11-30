import IntegerFactorization.Sec6.DescentCostC
import IntegerFactorization.Sec6.PhaseRelCheckC
import IntegerFactorization.Sec6.LapSamplerCost
import IntegerFactorization.Sec6.DescentSplitC

/-!
# Step 3 of the outer phase: the deterministic steps' time and space (Definition 6.1, PDF pp. 45–46)

The deterministic steps of one trial of Step 3 (`Sec6/PhaseTrialC.lean`) are compositions of the
§2.1 primitives (PDF p. 7: "Addition, multiplication, division with remainder, and extended
Euclidean gcd on `n`-bit integers run deterministically in `O(n²)` bit operations and `O(n)`
space"; "Modular exponentiation `aᵉ mod m` runs in `O((log₂(e+1))(log₂ m)²)` bit operations and
`O(log₂ m)` space"), combined by `bind` (the value held while the rest runs) and by the overwrite
loop `Comp.iterate`. The paper states no cost of its own for them (docs/costs.md §C: the
`z_m` arithmetic, the gcds, the verification of Step 3(b), the parity vector), so their charges are
the composed charges. This file bounds them on every coin sequence (`Comp.Bnd`,
Sec6/FlPolyCost.lean)
for operands below `2^E`: each primitive call costs `≤ C E²` bit operations and `≤ C E` space, and
every value held fits in `W E = C E + 2E + 2` bits.

These are the routine counts behind PDF p. 49 ("Step 3 … the rest is `(ln N)^{O(1)}` per trial",
inside the stated totals) and the parity vector's `D_row` entries, each `(ln N)^{O(1)}` per pair
(costs.md §C row "Parity vector").
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open LapCost

namespace Comp

variable {α β : Type}

/-- A `DetB` (Sec6/LapSamplerCost.lean) is a `Bnd`. -/
theorem Bnd.of_detB {c : Comp α} {v : α} {t s : ℕ} (h : DetB c v t s) : c.Bnd t s (· = v) :=
  fun ω => by
    obtain ⟨q, hq, ht, hs⟩ := h.eq_some ω
    exact ⟨v, q, hq, rfl, ht, hs⟩

/-- `Bnd` for an `if`. -/
theorem Bnd.ite {p : Prop} [Decidable p] {a b : Comp α} {t s : ℕ} {Q : α → Prop}
    (ha : p → a.Bnd t s Q) (hb : ¬ p → b.Bnd t s Q) : (if p then a else b).Bnd t s Q := by
  split
  · next h => exact ha h
  · next h => exact hb h

theorem bnd_pure_any {a : α} {t s : ℕ} {Q : α → Prop} (h : Q a) : (Comp.pure a).Bnd t s Q :=
  (bnd_pure h).mono (Nat.zero_le _) (Nat.zero_le _) fun _ h => h

/-- `Bnd.bind` with the bounds stated by the caller. -/
theorem Bnd.bind_le [Sized α] {c : Comp α} {f : α → Comp β} {t₁ s₁ t₂ s₂ b t s : ℕ}
    {Q : α → Prop} {R : β → Prop} (hc : c.Bnd t₁ s₁ Q)
    (hf : ∀ x, Q x → Sized.bits x ≤ b ∧ (f x).Bnd t₂ s₂ R) (ht : t₁ + t₂ ≤ t)
    (hs : s₁ ≤ s) (hs' : b + s₂ ≤ s) : (c >>=ᶜ f).Bnd t s R :=
  (hc.bind hf).mono ht (max_le hs hs') fun _ h => h

end Comp

/-! ### Sizes -/

namespace CollectCost

/-- The space unit for operands below `2^E`: one primitive's space `C E`, or a held pair of such
integers. -/
def W (C E : ℕ) : ℕ := C * E + 2 * E + 2

theorem bits_int_le_W {a : ℤ} {C E : ℕ} (h : a.natAbs < 2 ^ E) : Sized.bits a ≤ W C E := by
  have := bits_int_le h; unfold W; omega

theorem bits_pair_le_W {a b : ℤ} {C E : ℕ} (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    Sized.bits (a, b) ≤ W C E := by
  have h1 := bits_int_le ha
  have h2 := bits_int_le hb
  show Sized.bits a + Sized.bits b ≤ _
  unfold W; omega

theorem natAbs_ediv_lt {a b : ℤ} {E : ℕ} (ha : a.natAbs < 2 ^ E) : (a / b).natAbs < 2 ^ E :=
  lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs a b) ha

theorem natAbs_emod_lt {a b : ℤ} {E : ℕ} (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    (a % b).natAbs < 2 ^ E := by
  rcases eq_or_ne b 0 with rfl | hb0
  · simpa using ha
  · have h1 := Int.emod_nonneg a hb0
    have h2 := Int.emod_lt a hb0
    omega

theorem lt_pow_mono {a e e' : ℕ} (h : a < 2 ^ e) (he : e ≤ e') : a < 2 ^ e' :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) he)

theorem lg_le_of_lt {n E : ℕ} (hE : 1 ≤ E) (h : n < 2 ^ E) : lg n ≤ E :=
  max_le hE (Nat.size_le.2 h)

end CollectCost

open CollectCost

/-! ### The §2.1 primitives on operands below `2^E` -/

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

theorem bnd_dc {α : Type} [Sized α] {v : α} {t s T S : ℕ} (k : DetCost v t s) (ht : t ≤ T)
    (hs : s ≤ S) : k.run.Bnd T S (fun x => x = v ∧ Sized.bits x ≤ S) :=
  (DetCost.bnd_run k).mono ht hs fun x hx => ⟨hx, hx ▸ k.fits.trans hs⟩

theorem bnd_add {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    (prim.add a b).run.Bnd (prim.C * E ^ 2) (prim.C * E)
      (fun x => x = a + b ∧ Sized.bits x ≤ prim.C * E) :=
  bnd_dc _ (prim.cost_le hE ha hb).1 (prim.cost_le hE ha hb).2

theorem bnd_mul {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    (prim.mul a b).run.Bnd (prim.C * E ^ 2) (prim.C * E)
      (fun x => x = a * b ∧ Sized.bits x ≤ prim.C * E) :=
  bnd_dc _ (prim.cost_le hE ha hb).1 (prim.cost_le hE ha hb).2

theorem bnd_subC {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    (prim.subC a b).Bnd (prim.C * E ^ 2) (prim.C * E)
      (fun x => x = a - b ∧ Sized.bits x ≤ prim.C * E) := by
  have hb' : (-b).natAbs < 2 ^ E := by simpa using hb
  exact (prim.bnd_add hE ha hb').mono le_rfl le_rfl fun x hx => ⟨by rw [hx.1]; ring, hx.2⟩

theorem bnd_divC {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    (prim.divC a b).Bnd (prim.C * E ^ 2) (prim.C * E) (· = (a / b, a % b)) := by
  unfold divC
  split
  · next h => subst h; exact bnd_pure_any (by simp)
  · next h =>
    exact (bnd_dc (prim.divmod a b h) (prim.cost_le hE ha hb).1
      (prim.cost_le hE ha hb).2).mono le_rfl le_rfl fun x hx => hx.1

theorem bits_divmod_le_W {a b : ℤ} {E : ℕ} (C : ℕ) (ha : a.natAbs < 2 ^ E)
    (hb : b.natAbs < 2 ^ E) : Sized.bits ((a / b, a % b) : ℤ × ℤ) ≤ W C E :=
  bits_pair_le_W (natAbs_ediv_lt ha) (natAbs_emod_lt ha hb)

theorem C_mul_le_W (C E : ℕ) : C * E ≤ W C E := by unfold W; omega

/-- `p ∣ n` (`dvdC`). -/
theorem bnd_dvdC {p n : ℤ} {E : ℕ} (hE : 1 ≤ E) (hp : p.natAbs < 2 ^ E) (hn : n.natAbs < 2 ^ E) :
    (prim.dvdC p n).Bnd (prim.C * E ^ 2) (W prim.C E) (fun _ => True) := by
  unfold dvdC
  refine (prim.bnd_divC hE hn hp).bind_le (b := W prim.C E) (t₂ := 0) (s₂ := 0)
    (fun _ hx => ⟨hx ▸ bits_divmod_le_W _ hn hp, bnd_pure trivial⟩) (by omega)
    (C_mul_le_W _ _) (by omega)

/-- `gcd(a, b)` (`gcdC`). -/
theorem bnd_gcdC {a b : ℤ} {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E) :
    (prim.gcdC a b).Bnd (prim.C * E ^ 2) (W prim.C E) (· = Int.gcd a b) := by
  unfold gcdC
  have hk := bnd_dc (prim.xgcd a b).cost (prim.cost_le hE ha hb).1 (prim.cost_le hE ha hb).2
  refine Bnd.bind_le (b := prim.C * E) (t₂ := 0) (s₂ := 0) hk
    (fun x hx => ⟨hx.2, bnd_pure ?_⟩) (by omega) (C_mul_le_W _ _) (by unfold W; omega)
  rw [hx.1]; exact (prim.xgcd a b).spec.1


theorem U_mono (C : ℕ) {E E' : ℕ} (h : E ≤ E') : C * E ^ 2 ≤ C * E' ^ 2 :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)

theorem W_mono (C : ℕ) {E E' : ℕ} (h : E ≤ E') : W C E ≤ W C E' := by
  unfold W; have := Nat.mul_le_mul_left C h; omega

/-- `a b⁻¹ mod p` (`resC`): `xgcd(b, p)` on operands below `2^E`, then `a s` and its residue on
operands below `2^{E₁}`, `E₁ ≥ (C+1) E` (the Bézout coefficient `s` fits in `C E` bits). -/
theorem bnd_resC {a b : ℤ} {p : ℕ} {E E₁ : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E)
    (hb : b.natAbs < 2 ^ E) (hp : p < 2 ^ E) (hE₁ : (prim.C + 1) * E ≤ E₁) :
    (prim.resC a b p).Bnd (3 * (prim.C * E₁ ^ 2)) (3 * W prim.C E₁)
      (fun r => r < 2 ^ E₁) := by
  have hp' : ((p : ℤ)).natAbs < 2 ^ E := by simpa using hp
  have hEE : E ≤ E₁ := le_trans (by nlinarith [prim.one_le_C]) hE₁
  have hCE : prim.C * E ≤ E₁ := le_trans (by nlinarith) hE₁
  have hE1 : 1 ≤ E₁ := le_trans hE hEE
  have hk := bnd_dc (prim.xgcd b p).cost (prim.cost_le hE hb hp').1 (prim.cost_le hE hb hp').2
  unfold resC
  refine Bnd.bind_le (b := prim.C * E) (t₂ := 2 * (prim.C * E₁ ^ 2)) (s₂ := 2 * W prim.C E₁)
    hk (fun v hv => ⟨hv.2, ?_⟩)
    (by have := U_mono prim.C hEE; omega)
    (by have := C_mul_le_W prim.C E; have := W_mono prim.C hEE; omega)
    (by have := C_mul_le_W prim.C E; have := W_mono prim.C hEE; omega)
  have hs : v.2.1.natAbs < 2 ^ (prim.C * E) := hv.1 ▸ prim.xgcd_s_lt hE hb hp'
  have ha₁ : a.natAbs < 2 ^ E₁ := lt_pow_mono ha hEE
  have hs₁ : v.2.1.natAbs < 2 ^ E₁ := lt_pow_mono hs hCE
  refine Bnd.bind_le (b := prim.C * E₁) (t₂ := prim.C * E₁ ^ 2) (s₂ := W prim.C E₁)
    (prim.bnd_mul hE1 ha₁ hs₁) (fun x hx => ⟨hx.2, ?_⟩) (by omega)
    (by have := C_mul_le_W prim.C E₁; omega) (by have := C_mul_le_W prim.C E₁; omega)
  have hx₁ : x.natAbs < 2 ^ E₁ := by
    rw [hx.1]
    exact lt_pow_mono (natAbs_mul_lt ha hs) (by nlinarith)
  have hp₁ : ((p : ℤ)).natAbs < 2 ^ E₁ := lt_pow_mono hp' hEE
  refine Bnd.bind_le (b := W prim.C E₁) (t₂ := 0) (s₂ := 0) (prim.bnd_divC hE1 hx₁ hp₁)
    (fun qr hqr => ⟨hqr ▸ bits_divmod_le_W _ hx₁ hp₁, bnd_pure ?_⟩) (by omega)
    (C_mul_le_W _ _) (by omega)
  rw [hqr]
  have h2 := natAbs_emod_lt hx₁ hp₁
  simp only
  omega

/-- `v_p(n)` by repeated division (`vpC`), operands below `2^E`: at most `E` divisions. -/
theorem bnd_vpC {p : ℕ} {n : ℤ} {E : ℕ} (hE : 1 ≤ E) (hp : p < 2 ^ E)
    (hn : n.natAbs < 2 ^ E) :
    (PhaseC.vpC prim p n).Bnd (E * (prim.C * E ^ 2)) (2 * W prim.C E + 1) (· ≤ E) := by
  unfold PhaseC.vpC
  split
  · exact bnd_pure_any (Nat.zero_le _)
  · have hp' : ((p : ℤ)).natAbs < 2 ^ E := by simpa using hp
    have hk : lg n.natAbs ≤ E := lg_le_of_lt hE hn
    have hit := bnd_iterate (step := prim.vcapPass (p : ℤ)) (fun _ => True)
      (fun zs s => s.1.natAbs < 2 ^ E ∧ s.2.1 ≤ zs.length) (fun _ => prim.C * E ^ 2)
      (2 * W prim.C E + 1) (lg n.natAbs) (fun zs x s _ hzs hs => by
        have hm : s.2.1 < 2 ^ E := lt_of_le_of_lt (le_trans hs.2 (by omega))
          (Nat.lt_two_pow_self)
        have hbits : Sized.bits s ≤ W prim.C E + 1 := by
          have h1 := bits_int_le hs.1
          have h2 := bits_nat_le hm
          show Sized.bits s.1 + (Sized.bits s.2.1 + 1) ≤ _
          unfold W; omega
        refine ⟨W prim.C E, by omega, ?_⟩
        unfold vcapPass
        split
        · exact bnd_pure_any ⟨hs.1, by simp only [List.length_cons]; omega⟩
        · refine Bnd.bind_le (b := W prim.C E) (t₂ := 0) (s₂ := 0)
            (prim.bnd_divC hE hs.1 hp') (fun qr hqr => ⟨hqr ▸ bits_divmod_le_W _ hs.1 hp', ?_⟩)
            (by omega) (C_mul_le_W _ _) (by omega)
          split
          · refine bnd_pure ⟨?_, by simp only [List.length_cons]; omega⟩
            rw [hqr]; exact natAbs_ediv_lt hs.1
          · exact bnd_pure ⟨hs.1, by simp only [List.length_cons]; omega⟩)
      (List.replicate (lg n.natAbs) ()) [] (n, 0, false) (by simp) (by simp)
      ⟨hn, by simp⟩
    unfold vcapC
    refine Bnd.bind_le (b := 2 * W prim.C E + 1) (t₂ := 0) (s₂ := 0) hit
      (fun s hs => ⟨?_, bnd_pure ?_⟩) ?_ le_rfl (by omega)
    · have hm : s.2.1 < 2 ^ E := lt_of_le_of_lt (le_trans hs.2 (by simp; omega))
        (Nat.lt_two_pow_self)
      have h1 := bits_int_le hs.1
      have h2 := bits_nat_le hm
      show Sized.bits s.1 + (Sized.bits s.2.1 + 1) ≤ _
      unfold W; omega
    · simpa using le_trans hs.2 (by simp; omega)
    · simp only [List.map_replicate, List.sum_replicate, smul_eq_mul, add_zero]
      exact Nat.mul_le_mul_right _ hk

/-- Homogeneous Horner (`hornerC`) from `(cf k, 1)` over `k` passes, coefficients below `2^{Lc}`,
`a, b` below `2^K`: every operand is below `2^E` for `E ≥ Lc + (k+1)(K+2)`. -/
theorem bnd_hornerC {cf : ℕ → ℤ} {a b : ℤ} {k Lc K E : ℕ} (hcf : ∀ i, (cf i).natAbs < 2 ^ Lc)
    (ha : a.natAbs < 2 ^ K) (hb : b.natAbs < 2 ^ K) (hE : Lc + (k + 1) * (K + 2) ≤ E)
    (hE1 : 1 ≤ E) :
    (prim.hornerC cf a b k (cf k) 1).Bnd (k * (4 * (prim.C * E ^ 2))) (5 * W prim.C E)
      (fun n => n.natAbs < 2 ^ E) := by
  have hit := bnd_iterate (step := prim.hornerPass cf a b) (fun _ => True)
    (fun zs s => s.2.natAbs < 2 ^ (zs.length * K + 1) ∧
      s.1.natAbs < 2 ^ (Lc + zs.length * (K + 2))) (fun _ => 4 * (prim.C * E ^ 2))
    (5 * W prim.C E) k (fun zs i s _ hzs hs => by
      set j := zs.length
      have hjk : (j + 1) * (K + 2) ≤ k * (K + 2) := Nat.mul_le_mul_right _ (by omega)
      have hjk' : k * (K + 2) + (K + 2) = (k + 1) * (K + 2) := by ring
      have hj1 : (j + 1) * (K + 2) = j * (K + 2) + K + 2 := by ring
      have hjK : j * K ≤ j * (K + 2) := Nat.mul_le_mul_left _ (by omega)
      have hj1K : (j + 1) * K = j * K + K := by ring
      have h2 : s.2.natAbs < 2 ^ E := lt_pow_mono hs.1 (by omega)
      have h1 : s.1.natAbs < 2 ^ E := lt_pow_mono hs.2 (by omega)
      have hbE : b.natAbs < 2 ^ E := lt_pow_mono hb (by omega)
      have haE : a.natAbs < 2 ^ E := lt_pow_mono ha (by omega)
      have hcE : (cf i).natAbs < 2 ^ E := lt_pow_mono (hcf i) (by omega)
      have hbits : Sized.bits s ≤ W prim.C E := bits_pair_le_W h1 h2
      refine ⟨4 * W prim.C E, by omega, ?_⟩
      unfold hornerPass
      have hCW := C_mul_le_W prim.C E
      refine Bnd.bind_le (b := prim.C * E) (t₂ := 3 * (prim.C * E ^ 2))
        (s₂ := 3 * W prim.C E) (prim.bnd_mul hE1 h2 hbE) (fun bp hbp => ⟨hbp.2, ?_⟩)
        (by omega) (by omega) (by omega)
      have hbp : bp.natAbs < 2 ^ (j * K + 1 + K) := hbp.1 ▸ natAbs_mul_lt hs.1 hb
      have hbpE : bp.natAbs < 2 ^ E := lt_pow_mono hbp (by omega)
      refine Bnd.bind_le (b := prim.C * E) (t₂ := 2 * (prim.C * E ^ 2))
        (s₂ := 2 * W prim.C E) (prim.bnd_mul hE1 h1 haE) (fun x hx => ⟨hx.2, ?_⟩)
        (by omega) (by omega) (by omega)
      have hx' : x.natAbs < 2 ^ (Lc + j * (K + 2) + K + 1) :=
        hx.1 ▸ lt_pow_mono (natAbs_mul_lt hs.2 ha) (by omega)
      refine Bnd.bind_le (b := prim.C * E) (t₂ := prim.C * E ^ 2)
        (s₂ := W prim.C E) (prim.bnd_mul hE1 hcE hbpE) (fun y hy => ⟨hy.2, ?_⟩)
        (by omega) (by omega) (by omega)
      have hy' : y.natAbs < 2 ^ (Lc + j * (K + 2) + K + 1) :=
        hy.1 ▸ lt_pow_mono (natAbs_mul_lt (hcf i) hbp) (by omega)
      have hxE : x.natAbs < 2 ^ E := lt_pow_mono hx' (by omega)
      have hyE : y.natAbs < 2 ^ E := lt_pow_mono hy' (by omega)
      refine Bnd.bind_le (b := prim.C * E) (t₂ := 0) (s₂ := 0)
        (prim.bnd_add hE1 hxE hyE) (fun acc hacc => ⟨hacc.2, bnd_pure ⟨?_, ?_⟩⟩)
        (by omega) (by omega) (by omega)
      · simp only [List.length_cons]
        exact lt_pow_mono hbp (by rw [hj1K]; omega)
      · simp only [List.length_cons]
        rw [hacc.1, hj1]
        have := natAbs_add_lt hx' hy'
        simpa [add_assoc] using this)
    ((List.range k).reverse) [] (cf k, 1) (by simp) (by simp)
    ⟨by simp, by simpa using hcf k⟩
  unfold hornerC
  refine Bnd.bind_le (b := W prim.C E) (t₂ := 0) (s₂ := 0) hit
    (fun s hs => ⟨?_, bnd_pure ?_⟩) ?_ le_rfl (by omega)
  · have hk : k * (K + 2) + (K + 2) = (k + 1) * (K + 2) := by ring
    have hkK : k * K ≤ k * (K + 2) := Nat.mul_le_mul_left _ (by omega)
    simp only [List.length_append, List.length_reverse, List.length_range, List.length_nil,
      add_zero] at hs
    exact bits_pair_le_W (lt_pow_mono hs.2 (by omega)) (lt_pow_mono hs.1 (by omega))
  · have hk : k * (K + 2) + (K + 2) = (k + 1) * (K + 2) := by ring
    simp only [List.length_append, List.length_reverse, List.length_range, List.length_nil,
      add_zero] at hs
    exact lt_pow_mono hs.2 (by omega)
  · simp [List.map_const', List.sum_replicate]

/-- `[f x | x ∈ l]` (`listC`): `|l|` entries, each in time `≤ t`, space `≤ s`, of `≤ b` bits. -/
theorem bnd_listC {γ β : Type} [Sized β] {f : γ → Comp β} {l : List γ} {t s b : ℕ}
    {Q : β → Prop} (hf : ∀ x ∈ l, (f x).Bnd t s Q) (hb : ∀ y, Q y → Sized.bits y ≤ b) :
    (PhaseC.listC f l).Bnd (l.length * t) (l.length * b + 1 + max s b)
      (fun r => r.length = l.length ∧ ∀ y ∈ r, Q y) := by
  have hit := bnd_iterate (step := PhaseC.listPass f) (fun x => x ∈ l)
    (fun zs acc => acc.length = zs.length ∧ ∀ y ∈ acc, Q y) (fun _ => t)
    (l.length * b + 1 + max s b) l.length (fun zs x acc hx hzs hacc => by
      refine ⟨max s (b + 0), ?_, ?_⟩
      · have h1 := LapCost.bits_list_le (l := acc) (b := b) fun y hy => hb y (hacc.2 y hy)
        rw [hacc.1] at h1
        have h2 : zs.length * b ≤ l.length * b := Nat.mul_le_mul_right _ hzs.le
        simp only [add_zero]
        omega
      · unfold PhaseC.listPass
        refine ((hf x hx).bind (b := b) fun y hy => ⟨hb y hy, bnd_pure ⟨?_, ?_⟩⟩).mono
          (by omega) le_rfl fun _ h => h
        · simp [hacc.1]
        · intro z hz
          rcases List.mem_append.1 hz with hz | hz
          · exact hacc.2 z hz
          · rw [List.mem_singleton.1 hz]; exact hy)
    l [] [] (fun x hx => hx) (by simp) ⟨rfl, by simp⟩
  refine (hit.mono ?_ le_rfl fun r hr => ⟨by simpa using hr.1, hr.2⟩)
  simp [List.map_const', List.sum_replicate]

/-- `∑ l` (`sumC`) for entries of absolute value `≤ V` with `|l| V < 2^E`. -/
theorem bnd_sumC {l : List ℤ} {V E : ℕ} (hE : 1 ≤ E) (hl : ∀ x ∈ l, x.natAbs ≤ V)
    (hlen : l.length * V < 2 ^ E) :
    (PhaseC.sumC prim l).Bnd (l.length * (prim.C * E ^ 2)) (W prim.C E)
      (fun t => t.natAbs ≤ l.length * V) := by
  have hit := bnd_iterate (step := PhaseC.sumPass prim) (fun x => x ∈ l)
    (fun zs acc => acc.natAbs ≤ zs.length * V) (fun _ => prim.C * E ^ 2)
    (W prim.C E) l.length (fun zs x acc hx hzs hacc => by
      have hV : V ≤ l.length * V := Nat.le_mul_of_pos_left _ (List.length_pos_of_mem hx)
      have h1 : zs.length * V ≤ l.length * V := Nat.mul_le_mul_right _ hzs.le
      have ha : acc.natAbs < 2 ^ E := by omega
      have hxE : x.natAbs < 2 ^ E := by have := hl x hx; omega
      refine ⟨prim.C * E, ?_, ?_⟩
      · have := bits_int_le ha; unfold W; omega
      · unfold PhaseC.sumPass
        refine (prim.bnd_add hE ha hxE).mono le_rfl le_rfl fun y hy => ?_
        rw [hy.1]
        have := Int.natAbs_add_le acc x
        have := hl x hx
        simp only [List.length_cons, add_mul, one_mul]
        omega)
    l [] 0 (fun x hx => hx) (by simp) (by simp)
  unfold PhaseC.sumC
  refine hit.mono ?_ le_rfl fun t ht => by simpa using ht
  simp [List.map_const', List.sum_replicate]

/-- `∑ l mod 2` (`sum2C`). -/
theorem bnd_sum2C {l : List ℤ} {V E : ℕ} (hE : 1 ≤ E) (hl : ∀ x ∈ l, x.natAbs ≤ V)
    (hlen : l.length * V < 2 ^ E) :
    (PhaseC.sum2C prim l).Bnd (l.length * (prim.C * E ^ 2)) (W prim.C E) (fun _ => True) := by
  unfold PhaseC.sum2C
  refine Bnd.bind_le (b := W prim.C E) (t₂ := 0) (s₂ := 0) (prim.bnd_sumC hE hl hlen)
    (fun t ht => ⟨bits_int_le_W (by omega), bnd_pure trivial⟩) (by omega) le_rfl (by omega)

/-- The Legendre symbol by Euler's criterion (`legC`), operands below `2^E`, `E ≥ 2`. -/
theorem bnd_legC {t : ℤ} {ℓ : ℕ} {E : ℕ} (hE : 2 ≤ E) (ht : t.natAbs < 2 ^ E) (hℓ : ℓ < 2 ^ E) :
    (PhaseC.legC prim t ℓ).Bnd (4 * (prim.C * E ^ 3)) (4 * W prim.C E)
      (fun x => x.natAbs ≤ 1) := by
  have hE1 : 1 ≤ E := by omega
  have hpow : 4 ≤ 2 ^ E := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hE; simpa using this
  have hℓ' : ((ℓ : ℤ)).natAbs < 2 ^ E := by simpa using hℓ
  have h1E : ((1 : ℤ)).natAbs < 2 ^ E := by simp; omega
  have h2E : ((2 : ℤ)).natAbs < 2 ^ E := by simp; omega
  have hE2 : E ^ 2 ≤ E ^ 3 := Nat.pow_le_pow_right hE1 (by norm_num)
  have hU : prim.C * E ^ 2 ≤ prim.C * E ^ 3 := Nat.mul_le_mul_left _ hE2
  have hCW := C_mul_le_W prim.C E
  unfold PhaseC.legC
  refine Bnd.bind_le (b := W prim.C E) (t₂ := 3 * (prim.C * E ^ 3)) (s₂ := 3 * W prim.C E)
    (prim.bnd_divC hE1 ht hℓ') (fun qr hqr => ⟨hqr ▸ bits_divmod_le_W _ ht hℓ', ?_⟩)
    (by omega) (by omega) (by omega)
  refine Bnd.bind_le (b := prim.C * E) (t₂ := 2 * (prim.C * E ^ 3)) (s₂ := 2 * W prim.C E)
    (prim.bnd_subC hE1 hℓ' h1E) (fun l1 hl1 => ⟨hl1.2, ?_⟩) (by omega) (by omega) (by omega)
  have hl1 : l1.natAbs < 2 ^ E := by rw [hl1.1]; omega
  refine Bnd.bind_le (b := W prim.C E) (t₂ := prim.C * E ^ 3) (s₂ := W prim.C E)
    (prim.bnd_divC hE1 hl1 h2E) (fun e he => ⟨he ▸ bits_divmod_le_W _ hl1 h2E, ?_⟩)
    (by omega) (by omega) (by omega)
  split
  · next h =>
    have he1 : e.1.toNat < 2 ^ E := by
      rw [he]; have := natAbs_ediv_lt (b := 2) hl1; omega
    have hlge : lg e.1.toNat ≤ E := lg_le_of_lt hE1 he1
    have hlgl : lg ℓ ≤ E := lg_le_of_lt hE1 hℓ
    have hT : prim.C * lg e.1.toNat * lg ℓ ^ 2 ≤ prim.C * E ^ 3 := by
      have := Nat.mul_le_mul hlge (Nat.pow_le_pow_left hlgl 2)
      calc prim.C * lg e.1.toNat * lg ℓ ^ 2 = prim.C * (lg e.1.toNat * lg ℓ ^ 2) := by ring
        _ ≤ prim.C * (E * E ^ 2) := Nat.mul_le_mul_left _ this
        _ = prim.C * E ^ 3 := by ring
    have hS : prim.C * lg ℓ ≤ prim.C * E := Nat.mul_le_mul_left _ hlgl
    refine Bnd.bind_le (b := prim.C * E) (t₂ := 0) (s₂ := 0)
      (bnd_dc (prim.modpow qr.2.toNat e.1.toNat ℓ h.1 h.2) hT hS)
      (fun r hr => ⟨hr.2, bnd_pure ?_⟩) (by omega) (by omega) (by omega)
    split_ifs <;> simp
  · exact bnd_pure_any (by simp)

end Primitives

/-! ### The sizes of a returned tree -/

namespace CollectCost

theorem length_flatMap_le {γ δ : Type} {l : List γ} {f : γ → List δ} {k : ℕ}
    (h : ∀ x ∈ l, (f x).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, add_mul, one_mul]
    have := h x (by simp)
    have := ih fun y hy => h y (by simp [hy])
    omega

/-- The integers a tree of at most `K` bits carries are below `2^K`, and it has at most `K`
nodes. -/
theorem tree_bits {t : TreeOut} {K : ℕ} (h : Sized.bits t ≤ K) :
    t.a0.1.natAbs < 2 ^ K ∧ t.a0.2.natAbs < 2 ^ K ∧ t.nrat.natAbs < 2 ^ K ∧
      t.nodes.length ≤ K ∧ ∀ nd ∈ t.nodes,
        nd.a.1.natAbs < 2 ^ K ∧ nd.a.2.natAbs < 2 ^ K ∧ nd.σ.natAbs < 2 ^ K := by
  have ht : Sized.bits t = Sized.bits t.a0.1 + Sized.bits t.a0.2 + Sized.bits t.nrat +
      Sized.bits t.facRat + Sized.bits t.facAlg + Sized.bits t.facAlg' +
      ((t.nodes.map Sized.bits).sum + 1) := by
    show Sized.bits t.a0 + _ + _ + _ + _ + _ = _; rfl
  have hn : ∀ nd ∈ t.nodes, Sized.bits nd ≤ (t.nodes.map Sized.bits).sum :=
    fun nd hnd => List.le_sum_of_mem (List.mem_map_of_mem hnd)
  have hlen : t.nodes.length ≤ (t.nodes.map Sized.bits).sum := by
    have := List.length_le_sum_of_one_le (t.nodes.map Sized.bits) (fun i hi => by
      obtain ⟨nd, -, rfl⟩ := List.mem_map.1 hi
      show 1 ≤ 1 + _ + _ + _ + _; omega)
    simpa using this
  refine ⟨natAbs_lt_of_bits (by omega), natAbs_lt_of_bits (by omega),
    natAbs_lt_of_bits (by omega), by omega, fun nd hnd => ?_⟩
  have h1 := hn nd hnd
  have h2 : Sized.bits nd = 1 + (Sized.bits nd.a.1 + Sized.bits nd.a.2) + Sized.bits nd.σ +
      Sized.bits nd.facS + Sized.bits nd.facO := rfl
  exact ⟨natAbs_lt_of_bits (by omega), natAbs_lt_of_bits (by omega),
    natAbs_lt_of_bits (by omega)⟩

end CollectCost

namespace PhaseC

open _root_.IntegerFactorization.Comp Primitives Phase

variable (prim : Primitives) {P : Params} (σ : Setup P)

theorem trees_relOf (A B : List ℕ) (ts : List (ℕ × TreeOut)) :
    (relOf A B ts).trees = ts.map fun x => (x.1, treeRel x.2) := rfl

/-- The pairs of an accepted relation's side list are below `2^K`, and there are at most
`|ts| (K + 1)` of them. -/
theorem sideList_bits {A B : List ℕ} {ts : List (ℕ × TreeOut)} {K : ℕ}
    (hts : ∀ x ∈ ts, Sized.bits x.2 ≤ K) (ι : Side) :
    (sideList (relOf A B ts) ι).length ≤ ts.length * (K + 1) ∧
      ∀ x ∈ sideList (relOf A B ts) ι, x.1.1.natAbs < 2 ^ K ∧ x.1.2.natAbs < 2 ^ K := by
  unfold sideList
  rw [trees_relOf, List.flatMap_map]
  constructor
  · refine CollectCost.length_flatMap_le fun x hx => ?_
    have := (CollectCost.tree_bits (hts x hx)).2.2.2.1
    simp only [treeRel, List.length_append, List.length_map]
    split <;> simp <;> omega
  · intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    have hb := CollectCost.tree_bits (hts x hx)
    simp only [treeRel, List.mem_append, List.map_map, List.mem_map, Function.comp] at hy
    rcases hy with hy | ⟨nd, hnd, rfl⟩
    · split at hy
      · rw [List.mem_singleton.1 hy]; exact ⟨hb.1, hb.2.1⟩
      · simp at hy
    · exact ⟨(hb.2.2.2.2 nd hnd).1, (hb.2.2.2.2 nd hnd).2.1⟩

theorem expCTerms_bits {A B : List ℕ} {ts : List (ℕ × TreeOut)} {K : ℕ}
    (hts : ∀ x ∈ ts, Sized.bits x.2 ≤ K) (ι : Side) :
    (cdExponentTerms (relOf A B ts) ι).length ≤ ts.length * (K + 1) ∧
      ∀ x ∈ cdExponentTerms (relOf A B ts) ι, x.natAbs ≤ 2 ^ K := by
  unfold cdExponentTerms
  rw [trees_relOf, List.flatMap_map]
  constructor
  · refine CollectCost.length_flatMap_le fun x hx => ?_
    have := (CollectCost.tree_bits (hts x hx)).2.2.2.1
    simp only [treeRel, List.length_append, List.length_map, List.length_singleton]
    omega
  · intro y hy
    obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
    have hb := CollectCost.tree_bits (hts x hx)
    have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    simp only [treeRel, List.mem_append, List.mem_singleton, List.map_map, List.mem_map,
      Function.comp] at hy
    rcases hy with rfl | ⟨nd, hnd, rfl⟩
    · split_ifs <;> simp <;> omega
    · have := (hb.2.2.2.2 nd hnd).2.2
      split_ifs <;> simp <;> omega

/-! ### The parity vector's entries -/

/-- `l_{𝔭,A_ι}(γ_ι(a, b))` (`lvalC`): Horner, a divisibility test, `c_d a`, the residue, `v_p`. -/
theorem bnd_lvalC {ι : Side} {ps : ℕ × ℕ} {w : ℤ × ℤ} {L K Eh E₁ : ℕ}
    (hcf : ∀ i, (σ.X.cf ι i).natAbs < 2 ^ L) (hcd : (cdS σ ι).natAbs < 2 ^ L)
    (hp : ps.1 < 2 ^ L) (hw1 : w.1.natAbs < 2 ^ K) (hw2 : w.2.natAbs < 2 ^ K)
    (hEh : L + (σ.C.d + 1) * (K + 2) ≤ Eh) (hE₁ : (prim.C + 1) * Eh ≤ E₁) :
    (lvalC prim σ ι ps w).Bnd ((4 * σ.C.d + Eh + 5) * (prim.C * E₁ ^ 2)) (8 * W prim.C E₁)
      (fun v => v.natAbs ≤ Eh) := by
  have hEh1 : 1 ≤ Eh := le_trans (by nlinarith) hEh
  have hEE : Eh ≤ E₁ := le_trans (by nlinarith [prim.one_le_C]) hE₁
  have hUU := U_mono prim.C hEE
  have hWW := W_mono prim.C hEE
  have hCW := C_mul_le_W prim.C Eh
  have hCW₁ := C_mul_le_W prim.C E₁
  have hW2 : 2 ≤ W prim.C E₁ := by unfold W; omega
  have hLE : L ≤ Eh := by nlinarith
  have hKE : L + K ≤ Eh := by nlinarith
  have hp' : ((ps.1 : ℕ) : ℤ).natAbs < 2 ^ Eh := by simpa using lt_pow_mono hp hLE
  unfold lvalC
  have hd4 : σ.C.d * (4 * (prim.C * Eh ^ 2)) ≤ 4 * σ.C.d * (prim.C * E₁ ^ 2) := by
    have := Nat.mul_le_mul_left (4 * σ.C.d) hUU; nlinarith
  have hsplit : (4 * σ.C.d + Eh + 5) * (prim.C * E₁ ^ 2) =
      4 * σ.C.d * (prim.C * E₁ ^ 2) + (Eh + 5) * (prim.C * E₁ ^ 2) := by ring
  refine Bnd.bind_le (b := W prim.C Eh) (t₂ := (Eh + 5) * (prim.C * E₁ ^ 2))
    (s₂ := 7 * W prim.C E₁)
    (prim.bnd_hornerC (k := σ.C.d) hcf hw1 hw2 hEh hEh1) (fun n hn => ⟨bits_int_le_W hn, ?_⟩)
    (by omega) (by omega) (by omega)
  have hEU : Eh * (prim.C * Eh ^ 2) ≤ Eh * (prim.C * E₁ ^ 2) := Nat.mul_le_mul_left _ hUU
  have hs5 : (Eh + 5) * (prim.C * E₁ ^ 2) = Eh * (prim.C * E₁ ^ 2) + 5 * (prim.C * E₁ ^ 2) := by
    ring
  refine Bnd.bind_le (b := 1) (t₂ := (Eh + 4) * (prim.C * E₁ ^ 2)) (s₂ := 6 * W prim.C E₁)
    (prim.bnd_dvdC hEh1 hp' hn) (fun bb _ => ⟨le_rfl, ?_⟩) (by nlinarith) (by omega) (by omega)
  refine Bnd.ite (fun _ => ?_) (fun _ => bnd_pure_any (by simp))
  have hca : (cdS σ ι).natAbs < 2 ^ Eh := lt_pow_mono hcd hLE
  have hw1' : w.1.natAbs < 2 ^ Eh := lt_pow_mono hw1 (by omega)
  refine Bnd.bind_le (b := prim.C * Eh) (t₂ := (Eh + 3) * (prim.C * E₁ ^ 2))
    (s₂ := 5 * W prim.C E₁) (prim.bnd_mul hEh1 hca hw1') (fun ca hca' => ⟨hca'.2, ?_⟩)
    (by nlinarith) (by omega) (by omega)
  have hca2 : ca.natAbs < 2 ^ Eh := by
    rw [hca'.1]; exact lt_pow_mono (natAbs_mul_lt hcd hw1) hKE
  have hw2' : w.2.natAbs < 2 ^ Eh := lt_pow_mono hw2 (by omega)
  have hp2 : ps.1 < 2 ^ Eh := lt_pow_mono hp hLE
  refine Bnd.bind_le (b := W prim.C E₁) (t₂ := Eh * (prim.C * E₁ ^ 2))
    (s₂ := 3 * W prim.C E₁) (prim.bnd_resC hEh1 hca2 hw2' hp2 hE₁)
    (fun r hr => ⟨?_, ?_⟩) (by nlinarith) (by omega) (by omega)
  · have := bits_nat_le hr; unfold W at *; omega
  refine Bnd.ite (fun _ => ?_) (fun _ => bnd_pure_any (by simp))
  have hn' : n.natAbs < 2 ^ Eh := hn
  refine Bnd.bind_le (b := W prim.C Eh) (t₂ := 0) (s₂ := 0) (prim.bnd_vpC hEh1 hp2 hn')
    (fun v hv => ⟨bits_int_le_W (a := (v : ℤ)) (C := prim.C) (E := Eh)
        (by simpa using lt_of_le_of_lt hv Nat.lt_two_pow_self),
      bnd_pure (by simpa using hv)⟩) (by omega) (by omega) (by omega)

/-- A factor-base coordinate (`fbEntryC`): `|xs|` values `lvalC`, then their sum. -/
theorem bnd_fbEntryC {ι : Side} {xs : List ((ℤ × ℤ) × ℤ)} {ps : ℕ × ℕ} {L K Eh E₁ : ℕ}
    (hcf : ∀ i, (σ.X.cf ι i).natAbs < 2 ^ L) (hcd : (cdS σ ι).natAbs < 2 ^ L)
    (hp : ps.1 < 2 ^ L) (hxs : ∀ x ∈ xs, x.1.1.natAbs < 2 ^ K ∧ x.1.2.natAbs < 2 ^ K)
    (hEh : L + (σ.C.d + 1) * (K + 2) ≤ Eh) (hE₁ : (prim.C + 1) * Eh ≤ E₁)
    (hlen : xs.length * Eh < 2 ^ E₁) :
    (fbEntryC prim σ ι xs ps).Bnd (xs.length * ((4 * σ.C.d + Eh + 6) * (prim.C * E₁ ^ 2)))
      ((xs.length + 9) * W prim.C E₁) (fun _ => True) := by
  have hEh1 : 1 ≤ Eh := le_trans (by nlinarith) hEh
  have hEE : Eh ≤ E₁ := le_trans (by nlinarith [prim.one_le_C]) hE₁
  have hE1 : 1 ≤ E₁ := le_trans hEh1 hEE
  have hWW := W_mono prim.C hEE
  have hCW₁ := C_mul_le_W prim.C E₁
  have hb : ∀ v : ℤ, v.natAbs ≤ Eh → Sized.bits v ≤ W prim.C E₁ := fun v hv =>
    bits_int_le_W (lt_pow_mono (lt_of_le_of_lt hv Nat.lt_two_pow_self) hEE)
  have hl := bnd_listC (f := fun x => lvalC prim σ ι ps x.1) (l := xs)
    (fun x hx => bnd_lvalC prim σ hcf hcd hp (hxs x hx).1 (hxs x hx).2 hEh hE₁) hb
  unfold fbEntryC
  have hW1 : 1 ≤ W prim.C E₁ := by unfold W; omega
  refine Bnd.bind_le (b := xs.length * W prim.C E₁ + 1) (t₂ := xs.length * (prim.C * E₁ ^ 2))
    (s₂ := W prim.C E₁) hl (fun ls hls => ⟨?_, ?_⟩) ?_ ?_ (by nlinarith)
  · have := LapCost.bits_list_le (l := ls) (b := W prim.C E₁) fun y hy => hb y (hls.2 y hy)
    rw [hls.1] at this; exact this
  · have h := prim.bnd_sumC hE1 (l := ls) (V := Eh) hls.2 (by rw [hls.1]; exact hlen)
    exact Bnd.bind_le (b := W prim.C E₁) (t₂ := 0) (s₂ := 0) h
      (fun t ht => ⟨bits_int_le_W (lt_of_le_of_lt (ht.trans (by rw [hls.1]))
        hlen), bnd_pure trivial⟩) (by rw [hls.1]; omega) le_rfl (by omega)
  · rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by nlinarith)
  · have : max (8 * W prim.C E₁) (W prim.C E₁) = 8 * W prim.C E₁ := max_eq_left (by omega)
    rw [this]; nlinarith

/-- `χ_{ℓ,s}(γ_ι(a, b))` (`chiC`): two products, a difference, the Legendre symbol. -/
theorem bnd_chiC {ι : Side} {ls : ℕ × ℕ} {w : ℤ × ℤ} {Ea Eb Ec E : ℕ}
    (hcd : (cdS σ ι).natAbs < 2 ^ Ea) (hw1 : w.1.natAbs < 2 ^ Eb) (hw2 : w.2.natAbs < 2 ^ Eb)
    (hl1 : ls.1 < 2 ^ Ec) (hl2 : ls.2 < 2 ^ Ec) (hE : Ea + Eb + Ec + 1 ≤ E) (hE2 : 2 ≤ E) :
    (chiC prim σ ι ls w).Bnd (7 * (prim.C * E ^ 3)) (7 * W prim.C E)
      (fun x => x.natAbs ≤ 1) := by
  have hE1 : 1 ≤ E := by omega
  have hE23 : E ^ 2 ≤ E ^ 3 := Nat.pow_le_pow_right hE1 (by norm_num)
  have hU : prim.C * E ^ 2 ≤ prim.C * E ^ 3 := Nat.mul_le_mul_left _ hE23
  have hCW := C_mul_le_W prim.C E
  unfold chiC
  refine Bnd.bind_le (b := prim.C * E) (t₂ := 6 * (prim.C * E ^ 3)) (s₂ := 6 * W prim.C E)
    (prim.bnd_mul hE1 (lt_pow_mono hcd (by omega)) (lt_pow_mono hw1 (by omega)))
    (fun ca hca => ⟨hca.2, ?_⟩) (by omega) (by omega) (by omega)
  refine Bnd.bind_le (b := prim.C * E) (t₂ := 5 * (prim.C * E ^ 3)) (s₂ := 5 * W prim.C E)
    (prim.bnd_mul hE1 (lt_pow_mono hw2 (by omega))
      (show ((ls.2 : ℕ) : ℤ).natAbs < 2 ^ E by simpa using lt_pow_mono hl2 (by omega)))
    (fun bs hbs => ⟨hbs.2, ?_⟩) (by omega) (by omega) (by omega)
  have hca' : ca.natAbs < 2 ^ (Ea + Eb + Ec) := by
    rw [hca.1]; exact lt_pow_mono (natAbs_mul_lt hcd hw1) (by omega)
  have hbs' : bs.natAbs < 2 ^ (Ea + Eb + Ec) := by
    rw [hbs.1]
    exact lt_pow_mono (natAbs_mul_lt hw2 (show ((ls.2 : ℕ) : ℤ).natAbs < 2 ^ Ec by simpa))
      (by omega)
  refine Bnd.bind_le (b := prim.C * E) (t₂ := 4 * (prim.C * E ^ 3)) (s₂ := 4 * W prim.C E)
    (prim.bnd_subC hE1 (lt_pow_mono hca' (by omega)) (lt_pow_mono hbs' (by omega)))
    (fun t ht => ⟨ht.2, ?_⟩) (by omega) (by omega) (by omega)
  have ht' : t.natAbs < 2 ^ E := by
    rw [ht.1, sub_eq_add_neg]
    exact lt_pow_mono (natAbs_add_lt hca' (by simpa using hbs')) (by omega)
  exact prim.bnd_legC hE2 ht' (lt_pow_mono hl1 (by omega))

theorem bits_unit_le {x : ℤ} (h : x.natAbs ≤ 1) : Sized.bits x ≤ 2 := by
  have : x.natAbs < 2 ^ 1 := by omega
  have := bits_int_le this; omega

/-- A character coordinate (`chEntryC`): `|xs|` values `chiC`; their product is not charged. -/
theorem bnd_chEntryC {ι : Side} {xs : List ((ℤ × ℤ) × ℤ)} {ls : ℕ × ℕ} {Ea Eb Ec E : ℕ}
    (hcd : (cdS σ ι).natAbs < 2 ^ Ea)
    (hxs : ∀ x ∈ xs, x.1.1.natAbs < 2 ^ Eb ∧ x.1.2.natAbs < 2 ^ Eb)
    (hl1 : ls.1 < 2 ^ Ec) (hl2 : ls.2 < 2 ^ Ec) (hE : Ea + Eb + Ec + 1 ≤ E) (hE2 : 2 ≤ E) :
    (chEntryC prim σ ι xs ls).Bnd (xs.length * (7 * (prim.C * E ^ 3)))
      ((xs.length + 8) * W prim.C E) (fun _ => True) := by
  have hl := bnd_listC (f := fun x => chiC prim σ ι ls x.1) (l := xs) (b := 2)
    (fun x hx => bnd_chiC prim σ hcd (hxs x hx).1 (hxs x hx).2 hl1 hl2 hE hE2)
    (fun _ h => bits_unit_le h)
  have hW : 2 ≤ W prim.C E := by unfold W; omega
  unfold chEntryC
  refine Bnd.bind_le (b := xs.length * 2 + 1) (t₂ := 0) (s₂ := 0) hl
    (fun cs hcs => ⟨?_, bnd_pure trivial⟩) (by omega) ?_ (by nlinarith)
  · have := LapCost.bits_list_le (l := cs) (b := 2) fun y hy => bits_unit_le (hcs.2 y hy)
    rw [hcs.1] at this; exact this
  · have : max (7 * W prim.C E) 2 = 7 * W prim.C E := max_eq_left (by omega)
    rw [this]; nlinarith

/-- A coordinate `u_{m,p} mod 2` (`uEntryC`): `v_p(|n_rat|)` per tree, then the sum. -/
theorem bnd_uEntryC {r : PRel} {p : ℕ} {Eh E₁ : ℕ} (hEh1 : 1 ≤ Eh) (hp : p < 2 ^ Eh)
    (hr : ∀ x ∈ r.trees, x.2.nrat.natAbs < 2 ^ Eh) (hEE : Eh ≤ E₁)
    (hlen : r.trees.length * Eh < 2 ^ E₁) :
    (uEntryC prim r p).Bnd (r.trees.length * ((Eh + 1) * (prim.C * E₁ ^ 2)))
      ((r.trees.length + 4) * W prim.C E₁) (fun _ => True) := by
  have hE1 : 1 ≤ E₁ := le_trans hEh1 hEE
  have hWW := W_mono prim.C hEE
  have hUU := U_mono prim.C hEE
  have hW1 : 1 ≤ W prim.C E₁ := by unfold W; omega
  have hb : ∀ v : ℤ, v.natAbs ≤ Eh → Sized.bits v ≤ W prim.C E₁ := fun v hv =>
    bits_int_le_W (lt_pow_mono (lt_of_le_of_lt hv Nat.lt_two_pow_self) hEE)
  have hl := bnd_listC (l := r.trees) (b := W prim.C E₁) (Q := fun v : ℤ => v.natAbs ≤ Eh)
    (s := 2 * W prim.C Eh + 1) (t := Eh * (prim.C * Eh ^ 2))
    (f := fun x : ℕ × DescRel => vpC prim p x.2.nrat.natAbs >>=ᶜ fun v =>
      Comp.pure (-(if x.1 ∈ r.A then (1 : ℤ) else -1) * v))
    (fun x hx => Bnd.bind_le (b := W prim.C Eh) (t₂ := 0) (s₂ := 0)
      (prim.bnd_vpC hEh1 hp (by simpa [Int.natAbs_abs] using hr x hx))
      (fun v hv => ⟨bits_int_le_W (a := (v : ℤ)) (C := prim.C) (E := Eh)
        (by simpa using lt_of_le_of_lt hv Nat.lt_two_pow_self), bnd_pure (by
          split_ifs <;> simpa using hv)⟩) (by omega) le_rfl (by omega)) hb
  unfold uEntryC
  refine Bnd.bind_le (b := r.trees.length * W prim.C E₁ + 1)
    (t₂ := r.trees.length * (prim.C * E₁ ^ 2)) (s₂ := W prim.C E₁) hl
    (fun ls hls => ⟨?_, ?_⟩) ?_ ?_ (by nlinarith)
  · have := LapCost.bits_list_le (l := ls) (b := W prim.C E₁) fun y hy => hb y (hls.2 y hy)
    rw [hls.1] at this; exact this
  · have h := prim.bnd_sumC hE1 (l := ls) (V := Eh) hls.2 (by rw [hls.1]; exact hlen)
    exact Bnd.bind_le (b := W prim.C E₁) (t₂ := 0) (s₂ := 0) h
      (fun t ht => ⟨bits_int_le_W (lt_of_le_of_lt (ht.trans (by rw [hls.1]))
        hlen), bnd_pure trivial⟩) (by rw [hls.1]; omega) le_rfl (by omega)
  · have : Eh * (prim.C * Eh ^ 2) ≤ Eh * (prim.C * E₁ ^ 2) := Nat.mul_le_mul_left _ hUU
    have h2 : r.trees.length * (Eh * (prim.C * Eh ^ 2)) ≤
        r.trees.length * (Eh * (prim.C * E₁ ^ 2)) := Nat.mul_le_mul_left _ this
    nlinarith
  · have : max (2 * W prim.C Eh + 1) (W prim.C E₁) ≤ 3 * W prim.C E₁ := max_le (by omega)
      (by omega)
    nlinarith

theorem bits_zmod2_list (l : List (ZMod 2)) : Sized.bits l = l.length + 1 := by
  show (l.map Sized.bits).sum + 1 = _
  have : l.map (Sized.bits : ZMod 2 → ℕ) = l.map fun _ => 1 := rfl
  rw [this]; simp [List.map_const', List.sum_replicate]

/-- **The parity vector `v_m`** (`parityC`, Step 3(c), PDF p. 46) of the relation of the trees
`ts` (each of at most `K` bits): the three exponents, the `π(B)` coordinates `u_{m,p}`, the
`|F₁(B)| + |F₂(B)|` factor-base coordinates and the `2L_ch` character coordinates. With
`n = |ts| (K + 1)` (a bound on every per-relation list), operands below `2^{E₁}` for the
exponents and factor-base coordinates and below `2^{E_c}` for the characters. -/
theorem bnd_parityC (ps : List ℕ) (fb₁ fb₂ : List (ℕ × ℕ)) (A B : List ℕ)
    (ts : List (ℕ × TreeOut)) {L K Kc Eh E₁ Ec : ℕ}
    (hcf : ∀ ι i, (σ.X.cf ι i).natAbs < 2 ^ L) (hcd : ∀ ι, (cdS σ ι).natAbs < 2 ^ L)
    (hps : ∀ p ∈ ps, p < 2 ^ L) (hfb₁ : ∀ e ∈ fb₁, e.1 < 2 ^ L) (hfb₂ : ∀ e ∈ fb₂, e.1 < 2 ^ L)
    (hch : ∀ ι j, (chars σ ι j).1 < 2 ^ Kc ∧ (chars σ ι j).2 < 2 ^ Kc)
    (hts : ∀ x ∈ ts, Sized.bits x.2 ≤ K)
    (hEh : L + (σ.C.d + 1) * (K + 2) ≤ Eh) (hE₁ : (prim.C + 1) * Eh ≤ E₁)
    (hn : ts.length * (K + 1) * 2 ^ (K + Eh) < 2 ^ E₁)
    (hEc : L + K + Kc + 1 ≤ Ec) (hEc2 : 2 ≤ Ec) :
    (parityC prim σ ps fb₁ fb₂ (relOf A B ts)).Bnd
      (3 * (ts.length * (K + 1) * (prim.C * E₁ ^ 2)) +
        ps.length * (ts.length * (K + 1) * ((Eh + 1) * (prim.C * E₁ ^ 2))) +
        fb₁.length * (ts.length * (K + 1) * ((4 * σ.C.d + Eh + 6) * (prim.C * E₁ ^ 2))) +
        fb₂.length * (ts.length * (K + 1) * ((4 * σ.C.d + Eh + 6) * (prim.C * E₁ ^ 2))) +
        Lch P * (ts.length * (K + 1) * (7 * (prim.C * Ec ^ 3))) +
        Lch P * (ts.length * (K + 1) * (7 * (prim.C * Ec ^ 3))))
      ((3 + ps.length + fb₁.length + fb₂.length + 2 * Lch P) + 5 +
        (ts.length * (K + 1) + 10) * W prim.C (E₁ + Ec))
      (fun v => v.length = 3 + ps.length + fb₁.length + fb₂.length + 2 * Lch P) := by
  set r := relOf A B ts
  set n := ts.length * (K + 1) with hn_def
  set U₁ := prim.C * E₁ ^ 2
  set SP := (n + 10) * W prim.C (E₁ + Ec)
  have hEh1 : 1 ≤ Eh := le_trans (by nlinarith) hEh
  have hEE : Eh ≤ E₁ := le_trans (by nlinarith [prim.one_le_C]) hE₁
  have hE1 : 1 ≤ E₁ := le_trans hEh1 hEE
  have hLE : L ≤ Eh := by nlinarith
  have hKE : K ≤ Eh := by nlinarith
  have hW₁ : W prim.C E₁ ≤ W prim.C (E₁ + Ec) := W_mono _ (by omega)
  have hWc : W prim.C Ec ≤ W prim.C (E₁ + Ec) := W_mono _ (by omega)
  have hW1 : 1 ≤ W prim.C (E₁ + Ec) := by unfold W; omega
  have hpos : 1 ≤ 2 ^ (K + Eh) := Nat.one_le_two_pow
  have hn' : n < 2 ^ E₁ := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hpos) hn
  have hnK : n * 2 ^ K < 2 ^ E₁ :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))) hn
  have hnE : n * Eh < 2 ^ E₁ := lt_of_le_of_lt (Nat.mul_le_mul_left _
    (le_trans (Nat.lt_two_pow_self).le (Nat.pow_le_pow_right (by norm_num) (by omega)))) hn
  have hside := fun ι => sideList_bits (A := A) (B := B) hts ι
  have hexp := fun ι => expCTerms_bits (A := A) (B := B) hts ι
  have htl : r.trees.length = ts.length := by simp [r, trees_relOf]
  have hts1 : ts.length ≤ n := Nat.le_mul_of_pos_right _ (by omega)
  have hb1 : ∀ y : ZMod 2, True → Sized.bits y ≤ 1 := fun _ _ => le_rfl
  have hbl : ∀ l : List (ZMod 2), Sized.bits l = l.length + 1 := bits_zmod2_list
  -- the three exponents
  have he : ∀ ι, (sum2C prim (cdExponentTerms r ι)).Bnd (n * U₁) (W prim.C E₁) (fun _ => True) :=
    fun ι => (prim.bnd_sum2C hE1 (hexp ι).2 (lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (hexp ι).1) hnK)).mono (Nat.mul_le_mul_right _ (hexp ι).1) le_rfl
      fun _ h => h
  have heg : (sum2C prim (expGTerms r)).Bnd (n * U₁) (W prim.C E₁) (fun _ => True) := by
    have hl : (expGTerms r).length = ts.length := by simp [expGTerms, htl]
    refine (prim.bnd_sum2C hE1 (V := 1) (fun x hx => ?_) ?_).mono ?_ le_rfl fun _ h => h
    · simp only [expGTerms, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx; split_ifs <;> simp
    · rw [hl]; omega
    · rw [hl]; exact Nat.mul_le_mul_right _ hts1
  -- the `u_{m,p}` coordinates
  have hu : ∀ p ∈ ps, (uEntryC prim r p).Bnd (n * ((Eh + 1) * U₁)) SP (fun _ => True) := by
    intro p hp
    have hnr : ∀ x ∈ r.trees, x.2.nrat.natAbs < 2 ^ Eh := by
      intro x hx
      simp only [r, trees_relOf, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact lt_pow_mono (CollectCost.tree_bits (hts y hy)).2.2.1 hKE
    refine (bnd_uEntryC prim hEh1 (lt_pow_mono (hps p hp) hLE) hnr hEE
      (by rw [htl]; exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hts1) hnE)).mono ?_ ?_
      fun _ h => h
    · rw [htl]; exact Nat.mul_le_mul_right _ hts1
    · rw [htl]; exact Nat.mul_le_mul (by omega) hW₁
  -- the factor-base coordinates
  have hf : ∀ ι, ∀ e ∈ (if ι = Side.one then fb₁ else fb₂),
      (fbEntryC prim σ ι (sideList r ι) e).Bnd
        (n * ((4 * σ.C.d + Eh + 6) * U₁)) SP (fun _ => True) := by
    intro ι e he
    have hp : e.1 < 2 ^ L := by
      split_ifs at he
      · exact hfb₁ e he
      · exact hfb₂ e he
    refine (bnd_fbEntryC prim σ (hcf ι) (hcd ι) hp (hside ι).2 hEh hE₁
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ (hside ι).1) hnE)).mono
      (Nat.mul_le_mul_right _ (hside ι).1) (Nat.mul_le_mul (by have := (hside ι).1; omega) hW₁)
      fun _ h => h
  -- the character coordinates
  have hc : ∀ ι, ∀ ls ∈ List.ofFn (chars σ ι),
      (chEntryC prim σ ι (sideList r ι) ls).Bnd (n * (7 * (prim.C * Ec ^ 3))) SP
        (fun _ => True) := by
    intro ι ls hls
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hls
    refine (bnd_chEntryC prim σ (hcd ι) (hside ι).2 (hch ι j).1 (hch ι j).2
      (by omega) hEc2).mono (Nat.mul_le_mul_right _ (hside ι).1)
      (Nat.mul_le_mul (by have := (hside ι).1; omega) hWc) fun _ h => h
  have hch1 : List.ofFn σ.ch₁ = List.ofFn (chars σ .one) := rfl
  have hch2 : List.ofFn σ.ch₂ = List.ofFn (chars σ .two) := rfl
  have hSP : W prim.C E₁ ≤ SP := le_trans hW₁ (Nat.le_mul_of_pos_left _ (by omega))
  unfold parityC
  rw [hch1, hch2]
  have hlist := fun {γ : Type} (f : γ → Comp (ZMod 2)) (l : List γ) (t : ℕ)
      (h : ∀ x ∈ l, (f x).Bnd t SP (fun _ => True)) =>
    bnd_listC (f := f) (l := l) (b := 1) h hb1
  have hmax : max SP 1 = SP := max_eq_left (le_trans (by unfold W; omega) hSP)
  set a := n * U₁
  set bu := n * ((Eh + 1) * U₁)
  set bf := n * ((4 * σ.C.d + Eh + 6) * U₁)
  set bc := n * (7 * (prim.C * Ec ^ 3))
  have hlo : (List.ofFn (chars σ .one)).length = Lch P := List.length_ofFn
  have hlt : (List.ofFn (chars σ .two)).length = Lch P := List.length_ofFn
  refine Bnd.bind_le (b := 1)
    (t₂ := 2 * a + ps.length * bu + fb₁.length * bf + fb₂.length * bf + Lch P * bc + Lch P * bc)
    (s₂ := 2 + ps.length + fb₁.length + fb₂.length + 2 * Lch P + 5 + SP)
    (he .one) (fun _ _ => ⟨le_rfl, ?_⟩) (by omega) (by omega) (by omega)
  refine Bnd.bind_le (b := 1)
    (t₂ := a + ps.length * bu + fb₁.length * bf + fb₂.length * bf + Lch P * bc + Lch P * bc)
    (s₂ := 1 + ps.length + fb₁.length + fb₂.length + 2 * Lch P + 5 + SP)
    (he .two) (fun _ _ => ⟨le_rfl, ?_⟩) (by omega) (by omega) (by omega)
  refine Bnd.bind_le (b := 1)
    (t₂ := ps.length * bu + fb₁.length * bf + fb₂.length * bf + Lch P * bc + Lch P * bc)
    (s₂ := ps.length + fb₁.length + fb₂.length + 2 * Lch P + 5 + SP)
    heg (fun _ _ => ⟨le_rfl, ?_⟩) (by omega) (by omega) (by omega)
  refine Bnd.bind_le (b := ps.length + 1)
    (t₂ := fb₁.length * bf + fb₂.length * bf + Lch P * bc + Lch P * bc)
    (s₂ := fb₁.length + fb₂.length + 2 * Lch P + 4 + SP) (hlist _ _ _ hu)
    (fun us hus => ⟨by rw [hbl, hus.1], ?_⟩) (by omega) (by rw [hmax]; omega) (by omega)
  refine Bnd.bind_le (b := fb₁.length + 1)
    (t₂ := fb₂.length * bf + Lch P * bc + Lch P * bc)
    (s₂ := fb₂.length + 2 * Lch P + 3 + SP)
    (hlist _ _ _ (fun e he => hf .one e (by simpa using he)))
    (fun l₁ hl₁ => ⟨by rw [hbl, hl₁.1], ?_⟩) (by omega) (by rw [hmax]; omega) (by omega)
  refine Bnd.bind_le (b := fb₂.length + 1) (t₂ := Lch P * bc + Lch P * bc)
    (s₂ := 2 * Lch P + 2 + SP)
    (hlist _ _ _ (fun e he => hf .two e (by simpa using he)))
    (fun l₂ hl₂ => ⟨by rw [hbl, hl₂.1], ?_⟩) (by omega) (by rw [hmax]; omega) (by omega)
  refine Bnd.bind_le (b := Lch P + 1) (t₂ := Lch P * bc) (s₂ := Lch P + 1 + SP)
    (hlist _ _ _ (hc .one))
    (fun x₁ hx₁ => ⟨by rw [hbl, hx₁.1, hlo], ?_⟩) (by rw [hlo])
    (by rw [hmax, hlo]; omega) (by omega)
  refine Bnd.bind_le (b := Lch P + 1) (t₂ := 0) (s₂ := 0) (hlist _ _ _ (hc .two))
    (fun x₂ hx₂ => ⟨by rw [hbl, hx₂.1, hlt], bnd_pure ?_⟩) (by rw [hlt]; omega)
    (by rw [hmax, hlt]; omega) (by omega)
  simp only [List.length_append, List.length_cons, List.length_nil, hus.1, hl₁.1, hl₂.1,
    hx₁.1, hx₂.1, hlo, hlt]
  ring

end PhaseC

/-! ### The trial's other deterministic steps -/

namespace Comp

variable {α : Type}

/-- A bound from returning a value and per-coin-sequence time and space bounds. -/
theorem Bnd.of_le {c : Comp α} {t s : ℕ} {Q : α → Prop} (hh : c.Returns)
    (ht : ∀ ω, c.time ω ≤ t) (hs : ∀ ω, c.space ω ≤ s) (hQ : c.AllOut Q) : c.Bnd t s Q :=
  fun ω => by
    rcases h : c ω with _ | ⟨x, k⟩
    · have := hh ω; rw [h] at this; cases this
    · have h1 := ht ω
      have h2 := hs ω
      simp only [Comp.time, Comp.space, h, Option.elim_some] at h1 h2
      exact ⟨x, k, rfl, hQ ω x (by simp [Comp.out, h]), h1, h2⟩

/-- `anyC` over a list of tests each within time `t`, space `s`. -/
theorem bnd_anyC {γ : Type} {test : γ → Comp Bool} {l : List γ} {t s : ℕ}
    (h : ∀ x ∈ l, (test x).Bnd t s (fun _ => True)) :
    (anyC test l).Bnd (l.length * t) (1 + s) (fun _ => True) := by
  have hit := bnd_iterate (step := anyPass test) (fun x => x ∈ l) (fun _ _ => True)
    (fun _ => t) (1 + s) l.length (fun zs x b hx _ _ => ⟨s, by
      show 1 + s ≤ 1 + s; exact le_rfl, by
        unfold anyPass
        split
        · exact bnd_pure_any trivial
        · exact h x hx⟩) l [] false (fun x hx => hx) (by simp) trivial
  exact hit.mono (by simp [List.map_const', List.sum_replicate]) le_rfl fun _ _ => trivial

end Comp

theorem csqrtV_bounds (X : ℤ) : ∀ (f : ℕ) (lo hi : ℤ), 0 ≤ lo → lo ≤ hi →
    0 ≤ LatDraw.csqrtV X f lo hi ∧ LatDraw.csqrtV X f lo hi ≤ hi
  | 0, lo, hi, h0, h1 => ⟨by simp [LatDraw.csqrtV]; omega, by simp [LatDraw.csqrtV]⟩
  | f + 1, lo, hi, h0, h1 => by
    simp only [LatDraw.csqrtV]
    split_ifs with h2 h3
    · exact ⟨by omega, le_rfl⟩
    · have := csqrtV_bounds X f lo ((lo + hi) / 2) h0 (by omega)
      exact ⟨this.1, this.2.trans (by omega)⟩
    · exact csqrtV_bounds X f ((lo + hi) / 2) hi (by omega) (by omega)

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-- `⌊√X⌋` (`fsqrtC`) for `1 ≤ X < 2^L`, operands below `2^E`, `E ≥ 2L + 2`. -/
theorem bnd_fsqrtC {X : ℤ} {L E : ℕ} (hX1 : 1 ≤ X) (hX : X.natAbs < 2 ^ L)
    (hE : 2 * L + 2 ≤ E) :
    (prim.fsqrtC X).Bnd ((L + 2) * (3 * (prim.C * E ^ 2))) (8 * W prim.C E)
      (fun c => c.natAbs < 2 ^ E) := by
  have hE1 : 1 ≤ E := by omega
  have hXE : X.natAbs < 2 ^ E := lt_pow_mono hX (by omega)
  have hCW := C_mul_le_W prim.C E
  unfold fsqrtC
  rw [if_neg (by omega)]
  have hinv : CsqInv X (0, X) := ⟨le_rfl, by omega, le_rfl⟩
  have hpot : csqPot (0, X) ≤ L := by
    unfold csqPot; rw [Nat.size_le]; simp only; omega
  have hc := Bnd.of_detB (prim.detB_csqrtC X hX hE X.toNat hinv)
  have hcv := csqrtV_bounds X X.toNat 0 X le_rfl (by omega)
  refine Bnd.bind_le (b := W prim.C E) (t₂ := 2 * (prim.C * E ^ 2)) (s₂ := 2 * W prim.C E) hc
    (fun c hc' => ⟨?_, ?_⟩) ?_ (by unfold W; omega) (by omega)
  · rw [hc']; exact bits_int_le_W (lt_of_le_of_lt (by omega) hXE)
  · have hcE : c.natAbs < 2 ^ E := by rw [hc']; exact lt_of_le_of_lt (by omega) hXE
    refine Bnd.bind_le (b := prim.C * E) (t₂ := prim.C * E ^ 2) (s₂ := W prim.C E)
      (prim.bnd_mul hE1 hcE hcE) (fun c2 hc2 => ⟨hc2.2, ?_⟩) (by omega) (by omega) (by omega)
    split
    · exact bnd_pure_any hcE
    · have h1 : ((1 : ℤ)).natAbs < 2 ^ E := by simpa using Nat.one_lt_two_pow (by omega)
      refine (prim.bnd_subC hE1 hcE h1).mono le_rfl (by omega) fun x hx => ?_
      rw [hx.1]; rw [hc'] at hcE ⊢; omega
  · have := Nat.mul_le_mul_right (3 * (prim.C * E ^ 2)) hpot
    nlinarith

/-- `⌊½√N⌋` (`sqrtHalfC`), once per phase. -/
theorem bnd_sqrtHalfC (X : DescCtx) {L E : ℕ} (hN1 : 1 ≤ X.C.N) (hN : X.C.N < 2 ^ L)
    (hE : 2 * L + 2 ≤ E) :
    (X.sqrtHalfC prim).Bnd ((L + 3) * (3 * (prim.C * E ^ 2))) (9 * W prim.C E)
      (fun _ => True) := by
  have hE1 : 1 ≤ E := by omega
  have h2 : ((2 : ℤ)).natAbs < 2 ^ E := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show 2 ≤ E by omega)
    simp; omega
  have hCW := C_mul_le_W prim.C E
  unfold DescCtx.sqrtHalfC
  refine Bnd.bind_le (b := W prim.C E) (t₂ := prim.C * E ^ 2) (s₂ := W prim.C E)
    (prim.bnd_fsqrtC (X := (X.C.N : ℤ)) (by exact_mod_cast hN1) (by simpa using hN) hE)
    (fun s hs => ⟨bits_int_le_W hs, ?_⟩) (by nlinarith) (by omega) (by omega)
  exact Bnd.bind_le (b := W prim.C E) (t₂ := 0) (s₂ := 0) (prim.bnd_divC hE1 hs h2)
    (fun qr hqr => ⟨hqr ▸ bits_divmod_le_W _ hs h2, bnd_pure trivial⟩) (by omega)
    (by omega) (by omega)

/-- Step 3(b)'s Lagrange–Gauss on `L_w`, `0 ≤ w < N`, `2 ≤ N < 2^L`: time `≤ 32 C L³`, space
`≤ 2 (2C + 19) L` (Proposition 2.3(1) with the two squared norms of the ordering,
`time_lgOutC_le`, `space_lgOutC_le`; `B₀ ≤ N + 1 ≤ 2^L`); the output's entries are at most
`N + 1` in absolute value. -/
theorem bnd_lgOutC [StatedStepCosts prim.C] {N w L : ℕ} (hw : w < N) (hN2 : 2 ≤ N)
    (hNL : N < 2 ^ L) :
    (prim.lgOutC N w).Bnd (32 * prim.C * L ^ 3) (2 * (2 * prim.C + 19) * L)
      (fun v => v.1.natAbs ≤ N + 1 ∧ v.2.natAbs ≤ N + 1) := by
  have hlg := lg_lgB0_basis_le hw le_rfl hN2
  have hL2 : 2 ≤ L := by
    by_contra h
    have : 2 ^ L ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hLN : lg N ≤ L := lg_le_of_lt (by omega) hNL
  -- `B₀ ≤ N + 1 ≤ 2^L`, so `lg B₀ ≤ L + 1`
  have hℓ : lg (lgB0 ((N : ℤ), 0) ((w : ℤ), 1)) ≤ L + 1 :=
    lg_le_of_lt (by omega) (lt_of_le_of_lt ((lgB0_basis_le hw).trans (by omega : N + 1 ≤ 2 ^ L))
      (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  refine Bnd.of_le (prim.returns_lgOutC _ _) (fun ω => (prim.time_lgOutC_le _ _ ω).trans ?_)
    (fun ω => (prim.space_lgOutC_le _ _ ω).trans ?_) ?_
  · set ℓ := lg (lgB0 ((N : ℤ), 0) ((w : ℤ), 1))
    have key : 4 * (L + 1) ^ 3 + 12 * (L + 1) ^ 2 ≤ 32 * L ^ 3 := by
      have b1 : (2 * (L + 1)) ^ 2 ≤ (3 * L) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have b2 : (2 * (L + 1)) ^ 2 * (4 * (L + 4)) ≤ (3 * L) ^ 2 * (12 * L) :=
        Nat.mul_le_mul b1 (by omega)
      have e1 : (2 * (L + 1)) ^ 2 * (4 * (L + 4)) = 4 * (4 * (L + 1) ^ 3 + 12 * (L + 1) ^ 2) := by
        ring
      have e2 : (3 * L) ^ 2 * (12 * L) = 108 * L ^ 3 := by ring
      omega
    have c3 : prim.C * ℓ ^ 3 ≤ prim.C * (L + 1) ^ 3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓ 3)
    have c2 : prim.C * ℓ ^ 2 ≤ prim.C * (L + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hℓ 2)
    have ck := Nat.mul_le_mul_left prim.C key
    have e3 : prim.C * (4 * (L + 1) ^ 3 + 12 * (L + 1) ^ 2) =
        4 * (prim.C * (L + 1) ^ 3) + 12 * (prim.C * (L + 1) ^ 2) := by ring
    have e4 : prim.C * (32 * L ^ 3) = 32 * prim.C * L ^ 3 := by ring
    have e5 : (4 * prim.C) * ℓ ^ 3 = 4 * (prim.C * ℓ ^ 3) := by ring
    exact_mod_cast (show (4 * prim.C) * ℓ ^ 3 + 12 * (prim.C * ℓ ^ 2) ≤ 32 * prim.C * L ^ 3 by
      omega)
  · have : (2 * prim.C + 19) * lg (lgB0 ((N : ℤ), 0) ((w : ℤ), 1)) ≤
        2 * (2 * prim.C + 19) * L := by
      have := Nat.mul_le_mul_left (2 * prim.C + 19) (hlg.trans (Nat.mul_le_mul_left 2 hLN))
      nlinarith
    exact_mod_cast this
  · intro ω v hv
    have hB := lgB0_basis_le hw
    have hb := nsq_le_lgB0 ((N : ℤ), 0) ((w : ℤ), 1)
    push_cast at hb
    unfold lgOutC at hv
    rw [Comp.out_bind] at hv
    obtain ⟨x, hx, hv⟩ := Option.bind_eq_some_iff.1 hv
    have hI : nsq x.1 ≤ ((lgB0 ((N : ℤ), 0) ((w : ℤ), 1) : ℕ) : ℤ) ^ 2 :=
      (prim.out_lgC_inv hb.1 hb.2 (evens ω) x hx).1
    simp only [Comp.out, Comp.pure, Option.map_some, Option.some.injEq] at hv
    subst hv
    have hB' : ((lgB0 ((N : ℤ), 0) ((w : ℤ), 1) : ℕ) : ℤ) ≤ N + 1 := by exact_mod_cast hB
    have key : ∀ a b : ℤ, a ^ 2 + b ^ 2 ≤ ((lgB0 ((N : ℤ), 0) ((w : ℤ), 1) : ℕ) : ℤ) ^ 2 →
        a.natAbs ≤ N + 1 ∧ b.natAbs ≤ N + 1 := by
      intro a b hab
      have h0 : (0 : ℤ) ≤ ((lgB0 ((N : ℤ), 0) ((w : ℤ), 1) : ℕ) : ℤ) := by positivity
      have ha : |a| ≤ ((lgB0 ((N : ℤ), 0) ((w : ℤ), 1) : ℕ) : ℤ) :=
        abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg b]) h0 |> fun h => abs_le.2 h
      have hb' : |b| ≤ ((lgB0 ((N : ℤ), 0) ((w : ℤ), 1) : ℕ) : ℤ) :=
        abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg a]) h0 |> fun h => abs_le.2 h
      have e1 : (a.natAbs : ℤ) ≤ N + 1 := by rw [Int.natCast_natAbs]; omega
      have e2 : (b.natAbs : ℤ) ≤ N + 1 := by rw [Int.natCast_natAbs]; omega
      exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩
    unfold nsq at hI
    split_ifs
    · simpa using key _ _ hI
    · exact key _ _ hI

theorem card_primeFactors_le_lg (m : ℕ) : m.primeFactors.card ≤ lg m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 : 2 ^ m.primeFactors.card ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.mem_primeFactors.1 hp).1.two_le
  have h2 : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)
  have h3 := LapCost.lt_two_pow_lg m
  have : m.primeFactors.card < lg m :=
    (Nat.pow_lt_pow_iff_right (show 1 < 2 by norm_num)).1 (by omega)
  omega

/-- `∏_{e ∈ l} e.1` (`prodC` from `1`), entries below `2^L`, `|l| L + 1 ≤ E`. -/
theorem bnd_prodC_fst {l : List (ℕ × ℕ)} {L E : ℕ} (hE1 : 1 ≤ E) (hl : ∀ e ∈ l, e.1 < 2 ^ L)
    (hE : l.length * L + 1 ≤ E) :
    (prim.prodC (fun e : ℕ × ℕ => Comp.pure (e.1 : ℤ)) l 1).Bnd (l.length * (prim.C * E ^ 2))
      (3 * W prim.C E) (fun p => p.natAbs < 2 ^ E) := by
  have hCW := C_mul_le_W prim.C E
  have hit := bnd_iterate (step := prim.prodPass fun e : ℕ × ℕ => Comp.pure (e.1 : ℤ))
    (fun x => x ∈ l) (fun zs acc => acc.natAbs < 2 ^ (zs.length * L + 1))
    (fun _ => prim.C * E ^ 2) (3 * W prim.C E) l.length (fun zs x acc hx hzs hacc => by
      have hjl : (zs.length + 1) * L ≤ l.length * L := Nat.mul_le_mul_right _ hzs
      have hj1 : (zs.length + 1) * L = zs.length * L + L := by ring
      have haE : acc.natAbs < 2 ^ E := lt_pow_mono hacc (by omega)
      have hxE : ((x.1 : ℕ) : ℤ).natAbs < 2 ^ E := by
        simpa using lt_pow_mono (hl x hx) (by omega)
      refine ⟨2 * W prim.C E, by have := bits_int_le_W (C := prim.C) haE; omega, ?_⟩
      unfold prodPass
      refine Bnd.bind_le (b := W prim.C E) (t₂ := prim.C * E ^ 2) (s₂ := prim.C * E)
        (bnd_pure (Q := (· = (x.1 : ℤ))) rfl) (fun t ht => ⟨ht ▸ bits_int_le_W hxE, ?_⟩)
        (by omega) (by omega) (by omega)
      refine (prim.bnd_mul hE1 haE (ht ▸ hxE)).mono le_rfl le_rfl fun y hy => ?_
      rw [hy.1, ht]
      simp only [List.length_cons]
      rw [hj1]
      have := natAbs_mul_lt hacc (show ((x.1 : ℕ) : ℤ).natAbs < 2 ^ L by simpa using hl x hx)
      exact lt_pow_mono this (by omega))
    l [] 1 (fun x hx => hx) (by simp) (by simp)
  refine hit.mono (by simp [List.map_const', List.sum_replicate]) le_rfl fun p hp => ?_
  simp only [List.append_nil, List.length_reverse] at hp
  exact lt_pow_mono hp hE

end Primitives

namespace PhaseC

open _root_.IntegerFactorization.Comp Primitives Phase

variable (prim : Primitives) {P : Params} (σ : Setup P)

/-- Step 3(b)'s verification (`relCheckC`) on factorizations of length `≤ L` with entries below
`2^L`, for `N, g₀, g₁, c_{ι,d}` below `2^L`. -/
theorem bnd_relCheckC {v : ℤ × ℤ} {fa fb : List (ℕ × ℕ)} {L : ℕ} (hL : 1 ≤ L)
    (hfa : ∀ e ∈ fa, e.1 < 2 ^ L) (hfb : ∀ e ∈ fb, e.1 < 2 ^ L) (hla : fa.length ≤ L)
    (hlb : fb.length ≤ L) (hN : P.N < 2 ^ L) (hg₀ : σ.C.g₀ < 2 ^ L) (hg₁ : σ.C.g₁ < 2 ^ L)
    (hcd : ∀ ι, (cdS σ ι).natAbs < 2 ^ L) :
    (relCheckC prim σ v fa fb).Bnd ((6 * L + 4) * (prim.C * (L * L + 3 * L + 3) ^ 2))
      (12 * W prim.C (L * L + 3 * L + 3)) (fun _ => True) := by
  set E := L * L + 3 * L + 3 with hEd
  have hE1 : 1 ≤ E := by omega
  have hLL : L ≤ L * L := Nat.le_mul_self L
  have hLE : L ≤ E := by omega
  have hfaE : fa.length * L + 1 ≤ E := by have := Nat.mul_le_mul_right L hla; omega
  have hfbE : fb.length * L + 1 ≤ E := by have := Nat.mul_le_mul_right L hlb; omega
  have h3L : 2 + L + L + L ≤ E := by omega
  have hCW := C_mul_le_W prim.C E
  have hW2 : 2 ≤ W prim.C E := by unfold W; omega
  have hp4 : 4 ≤ 2 ^ (2 : ℕ) := by norm_num
  have h3 : ((3 : ℤ)).natAbs < 2 ^ 2 := by norm_num
  have hNL : ((P.N : ℕ) : ℤ).natAbs < 2 ^ L := by simpa using hN
  have hg₀' : ((σ.C.g₀ : ℕ) : ℤ).natAbs < 2 ^ L := by simpa using hg₀
  have hg₁' : ((σ.C.g₁ : ℕ) : ℤ).natAbs < 2 ^ L := by simpa using hg₁
  have hpa := prim.bnd_prodC_fst hE1 hfa hfaE
  have hpb := prim.bnd_prodC_fst hE1 hfb hfbE
  have hqs : ∀ q ∈ fa.map Prod.fst ++ fb.map Prod.fst, q < 2 ^ L := by
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq; exact hfa e he
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq; exact hfb e he
  have hlq : (fa.map Prod.fst ++ fb.map Prod.fst).length ≤ 2 * L := by simp; omega
  unfold relCheckC
  refine Bnd.bind_le (b := W prim.C E) (t₂ := (5 * L + 4) * (prim.C * E ^ 2))
    (s₂ := 11 * W prim.C E) hpa
    (fun px hpx => ⟨bits_int_le_W hpx, ?_⟩)
    (by have := Nat.mul_le_mul_right (prim.C * E ^ 2) hla; nlinarith) (by omega) (by omega)
  refine Bnd.bind_le (b := W prim.C E) (t₂ := (4 * L + 4) * (prim.C * E ^ 2))
    (s₂ := 10 * W prim.C E) hpb
    (fun py hpy => ⟨bits_int_le_W hpy, ?_⟩)
    (by have := Nat.mul_le_mul_right (prim.C * E ^ 2) hlb; nlinarith) (by omega) (by omega)
  refine Bnd.bind_le (b := prim.C * E) (t₂ := (4 * L + 3) * (prim.C * E ^ 2)) (s₂ := 9 * W prim.C E)
    (prim.bnd_mul hE1 (lt_pow_mono h3 (by omega)) (lt_pow_mono hNL hLE))
    (fun t₁ ht₁ => ⟨ht₁.2, ?_⟩) (by ring_nf; omega) (by omega) (by omega)
  have ht₁' : t₁.natAbs < 2 ^ (2 + L) := ht₁.1 ▸ natAbs_mul_lt h3 hNL
  refine Bnd.bind_le (b := prim.C * E) (t₂ := (4 * L + 2) * (prim.C * E ^ 2)) (s₂ := 8 * W prim.C E)
    (prim.bnd_mul hE1 (lt_pow_mono ht₁' (by omega)) (lt_pow_mono hg₀' hLE))
    (fun t₂ ht₂ => ⟨ht₂.2, ?_⟩) (by ring_nf; omega) (by omega) (by omega)
  have ht₂' : t₂.natAbs < 2 ^ (2 + L + L) := ht₂.1 ▸ natAbs_mul_lt ht₁' hg₀'
  refine Bnd.bind_le (b := prim.C * E) (t₂ := (4 * L + 1) * (prim.C * E ^ 2)) (s₂ := 7 * W prim.C E)
    (prim.bnd_mul hE1 (lt_pow_mono ht₂' (by omega)) (lt_pow_mono hg₁' hLE))
    (fun t ht => ⟨ht.2, ?_⟩) (by ring_nf; omega) (by omega) (by omega)
  have ht' : t.natAbs < 2 ^ (2 + L + L + L) := ht.1 ▸ natAbs_mul_lt ht₂' hg₁'
  refine Bnd.bind_le (b := prim.C * E) (t₂ := (4 * L) * (prim.C * E ^ 2)) (s₂ := 6 * W prim.C E)
    (prim.bnd_mul hE1 (lt_pow_mono (hcd .one) hLE) (lt_pow_mono (hcd .two) hLE))
    (fun cc hcc => ⟨hcc.2, ?_⟩) (by ring_nf; omega) (by omega) (by omega)
  have hcc' : cc.natAbs < 2 ^ (L + L) := by rw [hcc.1]; exact natAbs_mul_lt (hcd .one) (hcd .two)
  have hany : ∀ (n : ℤ), n.natAbs < 2 ^ E →
      (anyC (fun q : ℕ => prim.dvdC (q : ℤ) n) (fa.map Prod.fst ++ fb.map Prod.fst)).Bnd
        ((2 * L) * (prim.C * E ^ 2)) (1 + W prim.C E) (fun _ => True) := by
    intro n hn
    refine (bnd_anyC fun q hq => prim.bnd_dvdC hE1 ?_ hn).mono
      (Nat.mul_le_mul_right _ hlq) le_rfl fun _ h => h
    have := lt_pow_mono (hqs q hq) hLE
    simpa using this
  refine Bnd.bind_le (b := 1) (t₂ := (2 * L) * (prim.C * E ^ 2)) (s₂ := 2 + W prim.C E)
    (hany t (lt_pow_mono ht' h3L)) (fun _ _ => ⟨le_rfl, ?_⟩) (le_of_eq (by ring)) (by omega)
    (by omega)
  exact Bnd.bind_le (b := 1) (t₂ := 0) (s₂ := 0) (hany cc (lt_pow_mono hcc' (by omega)))
    (fun _ _ => ⟨le_rfl, bnd_pure trivial⟩) (by omega) (by omega) (by omega)

end PhaseC

end IntegerFactorization
