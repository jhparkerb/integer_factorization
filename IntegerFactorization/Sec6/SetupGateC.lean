import IntegerFactorization.Sec6.PhaseSetupC
import IntegerFactorization.Sec6.LapSamplerCost

/-!
# Step 1's gate, cost (Definition 6.1, PDF p. 45)

`gateSideC` (`g* = gcd(c_d, N)`, the value `g₁^{d−1} f̃′(c_d m_N)`, `g*′ = gcd(·, N)`) returns
`gateRes N g* g*′` deterministically within `gateT` time and `gateS` space.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open _root_.IntegerFactorization.Comp _root_.IntegerFactorization.LapCost

namespace PhaseC

/-- Bit budget of the Step 1 gate. -/
def gateE (K d L : ℕ) : ℕ := (K + 6 * d + 8) * (L + 1)
/-- Time bound of one side of the Step 1 gate. -/
def gateT (K d L : ℕ) : ℕ := 100 * (d + 2) * (K * gateE K d L ^ 2)
/-- Space bound of one side of the Step 1 gate. -/
def gateS (K d L : ℕ) : ℕ := 100 * (K + 1) * (gateE K d L + 1)


/-- The overwrite loop with a side condition `Q` on the elements (as `Comp.DetB.iterate`), also
returning the invariant of the final state. -/
theorem detB_iterate_mem {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (g : γ → σ → σ)
    (Q : γ → Prop) (I : ℕ → σ → Prop) (K t S : ℕ)
    (h : ∀ k x s, k < K → Q x → I k s → I (k + 1) (g x s) ∧
      ∃ sp, DetB (step x s) (g x s) t sp ∧ Sized.bits s + sp ≤ S) :
    ∀ (xs : List γ) (k : ℕ) (s : σ), k + xs.length ≤ K → (∀ x ∈ xs, Q x) → I k s →
      DetB (Comp.iterate step xs s) (xs.foldl (fun s x => g x s) s) (xs.length * t) S ∧
        I (k + xs.length) (xs.foldl (fun s x => g x s) s)
  | [], k, s, _, _, hs => ⟨(detB_pure s).mono (by simp) (Nat.zero_le _), by simpa using hs⟩
  | x :: xs, k, s, hk, hQ, hs => by
    simp only [List.length_cons] at hk
    obtain ⟨hI, sp, hd, hS⟩ := h k x s (by omega) (hQ x (by simp)) hs
    obtain ⟨ih, ihI⟩ := detB_iterate_mem g Q I K t S h xs (k + 1) (g x s) (by omega)
      (fun y hy => hQ y (by simp [hy])) hI
    refine ⟨⟨fun ω => ?_, fun ω => ?_, fun ω => ?_⟩, ?_⟩
    · rw [out_iterate_cons, hd.out, Option.bind_some, ih.out, List.foldl_cons]
    · rw [time_iterate_cons]
      obtain ⟨q, hq, hqt, -⟩ := hd.eq_some (evens ω)
      rw [hq]
      simp only [Option.elim_some, List.length_cons]
      have := ih.time (odds ω)
      calc q.time + (Comp.iterate step xs (g x s)).time (odds ω)
          ≤ (t : ℕ∞) + ((xs.length * t : ℕ) : ℕ∞) := add_le_add hqt this
        _ = (((xs.length + 1) * t : ℕ) : ℕ∞) := by push_cast; ring
    · rw [space_iterate_cons]
      obtain ⟨q, hq, -, hqs⟩ := hd.eq_some (evens ω)
      rw [hq]
      simp only [Option.elim_some]
      refine max_le ?_ (ih.space (odds ω))
      calc (Sized.bits s : ℕ∞) + q.space ≤ (Sized.bits s : ℕ∞) + (sp : ℕ∞) :=
            add_le_add le_rfl hqs
        _ = ((Sized.bits s + sp : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ (S : ℕ∞) := by exact_mod_cast hS
    · simpa [List.foldl_cons, show k + (xs.length + 1) = k + 1 + xs.length by omega] using ihI

theorem detB_gcdC (prim : Primitives) (a b : ℤ) {E : ℕ} (hE : 1 ≤ E) (ha : a.natAbs < 2 ^ E)
    (hb : b.natAbs < 2 ^ E) :
    DetB (prim.gcdC a b) (Int.gcd a b) (prim.C * E ^ 2) (prim.C * E) := by
  have hv : Sized.bits (prim.xgcd a b).val ≤ prim.C * E :=
    (prim.xgcd a b).cost.fits.trans (prim.cost_le hE ha hb).2
  have hv1 : Sized.bits (prim.xgcd a b).val.1 ≤ prim.C * E := by
    have : Sized.bits (prim.xgcd a b).val.1 ≤ Sized.bits (prim.xgcd a b).val := by
      show _ ≤ Sized.bits (prim.xgcd a b).val.1 + _
      omega
    omega
  unfold Primitives.gcdC
  exact (DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_xgcd hE ha hb)
    (detB_pure (prim.xgcd a b).val.1) (by omega) (by omega)).of_out (prim.out_gcdC a b)


theorem natAbs_pow_lt {a : ℤ} {L : ℕ} (h : a.natAbs < 2 ^ L) (j : ℕ) :
    (a ^ j).natAbs < 2 ^ (L * j + 1) := by
  rw [Int.natAbs_pow]
  calc a.natAbs ^ j ≤ (2 ^ L) ^ j := Nat.pow_le_pow_left h.le j
    _ = 2 ^ (L * j) := by rw [← pow_mul]
    _ < 2 ^ (L * j + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)

/-- One Horner pass of `fdC`: value and cost. -/
theorem detB_fdPass (prim : Primitives) (C : PolyCtx) (c : C.Vec) {L E : ℕ} (hE1 : 1 ≤ E)
    (hdL : C.d + 2 ≤ L) (hcd : (C.cd c).natAbs < 2 ^ L)
    (hci : ∀ i, (cfN C c i).natAbs < 2 ^ L) (x : ℤ) (hx : x.natAbs < 2 ^ (2 * L))
    (k j : ℕ) (hk : k < C.d) (hEj : 2 * (L * j) + 3 * L + j + 4 ≤ E) (st : ℤ × ℤ)
    (hst2 : st.2 = C.cd c ^ j) (hst1 : st.1.natAbs < 2 ^ (2 * (L * j) + L + j)) :
    DetB (fdPass prim C c x k st)
      (st.1 * x + ((k : ℤ) + 1) * (cfN C c (k + 1) * st.2), st.2 * C.cd c)
      (5 * (prim.C * E ^ 2)) (5 * (E + 1) + prim.C * E) ∧
    (st.1 * x + ((k : ℤ) + 1) * (cfN C c (k + 1) * st.2)).natAbs <
      2 ^ (2 * (L * (j + 1)) + L + (j + 1)) := by
  have hLpow : L < 2 ^ L := Nat.lt_two_pow_self
  have hk1 : (((k : ℤ) + 1)).natAbs < 2 ^ L := by
    have : (((k : ℤ) + 1)).natAbs = k + 1 := by omega
    rw [this]; omega
  have hpw : st.2.natAbs < 2 ^ (L * j + 1) := by rw [hst2]; exact natAbs_pow_lt hcd j
  have ha := natAbs_mul_lt (hci (k + 1)) hpw
  have hb := natAbs_mul_lt hk1 ha
  have hy := natAbs_mul_lt hst1 hx
  have hpw' := natAbs_mul_lt hpw hcd
  have hacc := natAbs_add_lt (natAbs_mono hy (le_refl (2 * (L * j) + L + j + 2 * L)))
    (natAbs_mono hb (show L + (L + (L * j + 1)) ≤ 2 * (L * j) + L + j + 2 * L by omega))
  have e1 : (cfN C c (k + 1) * st.2).natAbs < 2 ^ E := natAbs_mono ha (by omega)
  have e2 : (((k : ℤ) + 1) * (cfN C c (k + 1) * st.2)).natAbs < 2 ^ E :=
    natAbs_mono hb (by omega)
  have e3 : (st.1 * x).natAbs < 2 ^ E := natAbs_mono hy (by omega)
  have e4 : (st.1 * x + ((k : ℤ) + 1) * (cfN C c (k + 1) * st.2)).natAbs < 2 ^ E :=
    natAbs_mono hacc (by omega)
  have e5 : (st.2 * C.cd c).natAbs < 2 ^ E := natAbs_mono hpw' (by omega)
  have b1 := bits_int_le e1
  have b2 := bits_int_le e2
  have b3 := bits_int_le e3
  have b4 := bits_int_le e4
  have b5 := bits_int_le e5
  have f1 : (cfN C c (k + 1)).natAbs < 2 ^ E := natAbs_mono (hci _) (by omega)
  have f2 : (((k : ℤ) + 1)).natAbs < 2 ^ E := natAbs_mono hk1 (by omega)
  have f3 : st.1.natAbs < 2 ^ E := natAbs_mono hst1 (by omega)
  have f4 : x.natAbs < 2 ^ E := natAbs_mono hx (by omega)
  have f5 : st.2.natAbs < 2 ^ E := natAbs_mono hpw (by omega)
  have f6 : (C.cd c).natAbs < 2 ^ E := natAbs_mono hcd (by omega)
  refine ⟨?_, natAbs_mono hacc (by
    have : L * (j + 1) = L * j + L := by ring
    omega)⟩
  unfold fdPass
  refine DetB.bind_le (t₂ := 4 * (prim.C * E ^ 2)) (s₂ := 4 * (E + 1) + prim.C * E)
    (prim.detB_mul hE1 f1 f5) ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := 3 * (prim.C * E ^ 2)) (s₂ := 3 * (E + 1) + prim.C * E)
    (prim.detB_mul hE1 f2 (natAbs_mono ha (by omega))) ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := 2 * (prim.C * E ^ 2)) (s₂ := 2 * (E + 1) + prim.C * E)
    (prim.detB_mul hE1 f3 f4) ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := prim.C * E ^ 2) (s₂ := (E + 1) + prim.C * E)
    (prim.detB_add hE1 e3 e2) ?_ (by omega) (by omega)
  exact DetB.bind_le (t₂ := 0) (s₂ := 0) (prim.detB_mul hE1 f5 f6) (detB_pure _)
    (by omega) (by omega)


theorem detB_fdC (prim : Primitives) (C : PolyCtx) (c : C.Vec) {L E : ℕ} (hE1 : 1 ≤ E)
    (hdL : C.d + 2 ≤ L) (hcd : (C.cd c).natAbs < 2 ^ L)
    (hci : ∀ i, (cfN C c i).natAbs < 2 ^ L) (x : ℤ) (hx : x.natAbs < 2 ^ (2 * L))
    (hEd : 2 * (L * C.d) + 3 * L + C.d + 4 ≤ E) :
    ∃ w : ℤ, DetB (fdC prim C c x) w ((C.d - 1) * (5 * (prim.C * E ^ 2)))
      (7 * (E + 1) + prim.C * E) ∧ w.natAbs < 2 ^ (2 * (L * C.d) + L + C.d) := by
  have hLpow : L < 2 ^ L := Nat.lt_two_pow_self
  have key := detB_iterate_mem (step := fdPass prim C c x)
    (fun (k : ℕ) (st : ℤ × ℤ) =>
      (st.1 * x + ((k : ℤ) + 1) * (cfN C c (k + 1) * st.2), st.2 * C.cd c))
    (fun k => k < C.d - 1)
    (fun j st => st.2 = C.cd c ^ j ∧ st.1.natAbs < 2 ^ (2 * (L * j) + L + j))
    (C.d - 1) (5 * (prim.C * E ^ 2)) (7 * (E + 1) + prim.C * E) (by
      intro j k st hj hk hI
      obtain ⟨h2, h1⟩ := hI
      have hLj : L * j ≤ L * C.d := Nat.mul_le_mul_left _ (by omega)
      have hp := detB_fdPass prim C c hE1 hdL hcd hci x hx k j (by omega) (by omega) st h2 h1
      refine ⟨⟨by rw [pow_succ, ← h2], hp.2⟩, 5 * (E + 1) + prim.C * E, hp.1, ?_⟩
      have f1 : st.1.natAbs < 2 ^ E := natAbs_mono h1 (by omega)
      have f2 : st.2.natAbs < 2 ^ E := by
        rw [h2]; exact natAbs_mono (natAbs_pow_lt hcd j) (by omega)
      have b1 := bits_int_le f1
      have b2 := bits_int_le f2
      have : Sized.bits st = Sized.bits st.1 + Sized.bits st.2 := rfl
      omega)
    (List.range (C.d - 1)).reverse 0 ((C.d : ℤ), 1) (by simp)
    (fun y hy => by simpa using hy)
    ⟨by simp, by
      have : ((C.d : ℤ)).natAbs < 2 ^ L := by simp; omega
      simpa using this⟩
  obtain ⟨hD, hI⟩ := key
  simp only [List.length_reverse, List.length_range, zero_add] at hD hI
  generalize List.foldl (fun (st : ℤ × ℤ) (k : ℕ) =>
      (st.1 * x + ((k : ℤ) + 1) * (cfN C c (k + 1) * st.2), st.2 * C.cd c)) ((C.d : ℤ), 1)
    (List.range (C.d - 1)).reverse = F at hD hI
  have hLj : L * (C.d - 1) ≤ L * C.d := Nat.mul_le_mul_left _ (by omega)
  have hF1 : F.1.natAbs < 2 ^ (2 * (L * C.d) + L + C.d) :=
    natAbs_mono hI.2 (by omega)
  refine ⟨F.1, ?_, hF1⟩
  unfold fdC
  have hbits : Sized.bits F.1 ≤ E + 1 := bits_int_le (natAbs_mono hF1 (by omega))
  have hF2 : F.2.natAbs < 2 ^ E := by
    rw [hI.1]; exact natAbs_mono (natAbs_pow_lt hcd _) (by omega)
  have hbits2 := bits_int_le hF2
  have hbF : Sized.bits F = Sized.bits F.1 + Sized.bits F.2 := rfl
  exact DetB.bind_le (t₂ := 0) (s₂ := 0) hD (detB_pure _) (by omega) (by omega)


theorem natAbs_lt_of_abs_le {a : ℤ} {N L : ℕ} (h : |a| ≤ (N : ℤ)) (hNL : N < 2 ^ L) :
    a.natAbs < 2 ^ L := by
  rw [Int.abs_eq_natAbs] at h
  omega

theorem cfN_lt (C : PolyCtx) (c : C.Vec) {L : ℕ} (hNL : C.N < 2 ^ L)
    (hc : ∀ i, |C.coeff c i| ≤ (C.N : ℤ)) (i : ℕ) : (cfN C c i).natAbs < 2 ^ L := by
  unfold cfN
  split
  · exact natAbs_lt_of_abs_le (hc _) hNL
  · simp

/-- The value of `gateValC`: value and cost. -/
theorem detB_gateValC (prim : Primitives) (C : PolyCtx) (c : C.Vec) {L E : ℕ}
    (hN : 2 ≤ C.N) (hNL : C.N < 2 ^ L) (hL1 : 1 ≤ L) (hdL : C.d + 2 ≤ L)
    (hg0 : C.g₀ ≤ C.N) (hg1 : C.g₁ ≤ C.N) (hcop : Nat.Coprime C.g₁ C.N)
    (hcd : (C.cd c).natAbs < 2 ^ L) (hci : ∀ i, (cfN C c i).natAbs < 2 ^ L)
    (hEK : prim.C * L + L + 1 ≤ E) (hEd : 6 * (L * C.d) + 8 * L + 6 * C.d + 8 ≤ E) :
    DetB (gateValC prim C c) (gateVal C c) ((6 * C.d + 6) * (prim.C * E ^ 2))
      (9 * (E + 1) + 2 * (prim.C * E)) ∧ (gateVal C c).natAbs < 2 ^ E := by
  have hE1 : 1 ≤ E := by omega
  have hLpow : L < 2 ^ L := Nat.lt_two_pow_self
  have hLd : L * (C.d - 1) ≤ L * C.d := Nat.mul_le_mul_left _ (by omega)
  suffices h : ∃ v, DetB (gateValC prim C c) v ((6 * C.d + 6) * (prim.C * E ^ 2))
      (9 * (E + 1) + 2 * (prim.C * E)) ∧ v.natAbs < 2 ^ E by
    obtain ⟨v, hv, hb⟩ := h
    have : v = gateVal C c := Option.some.inj
      ((hv.out fun _ => false).symm.trans (out_gateValC prim C c (by omega) hcop fun _ => false))
    subst this
    exact ⟨hv, hb⟩
  unfold gateValC
  obtain ⟨m, hm, hmN⟩ := C.detB_mNC prim (E := E) (by omega) hNL hL1 hg0 hg1 hEK
  have mE : ((m : ℕ) : ℤ).natAbs < 2 ^ L := natAbs_natCast_lt (hmN.trans hNL)
  have xE : (C.cd c * (m : ℤ)).natAbs < 2 ^ (2 * L) := natAbs_mono (natAbs_mul_lt hcd mE) (by omega)
  have xE' : (C.cd c * (m : ℤ)).natAbs < 2 ^ E := natAbs_mono xE (by omega)
  have g1L : ((C.g₁ : ℕ) : ℤ).natAbs < 2 ^ L := natAbs_natCast_lt (lt_of_le_of_lt hg1 hNL)
  have hpowL := natAbs_pow_lt g1L (C.d - 1)
  have hpow : ∀ j ≤ C.d - 1, (((C.g₁ : ℕ) : ℤ) ^ j).natAbs < 2 ^ E := fun j hj =>
    natAbs_mono (natAbs_pow_lt g1L j) (by
      have : L * j ≤ L * (C.d - 1) := Nat.mul_le_mul_left _ hj
      omega)
  obtain ⟨w, hw, hwb⟩ := detB_fdC prim C c (E := E) hE1 hdL hcd hci (C.cd c * (m : ℤ)) xE
    (by omega)
  have gpE : (((C.g₁ : ℕ) : ℤ) ^ (C.d - 1)).natAbs < 2 ^ E := hpow _ le_rfl
  have wE : w.natAbs < 2 ^ E := natAbs_mono hwb (by omega)
  have pE : (((C.g₁ : ℕ) : ℤ) ^ (C.d - 1) * w).natAbs < 2 ^ E :=
    natAbs_mono (natAbs_mul_lt hpowL hwb) (by omega)
  refine ⟨((C.g₁ : ℕ) : ℤ) ^ (C.d - 1) * w, ?_, pE⟩
  have bm := bits_nat_le (hmN.trans hNL |>.trans_le
    (Nat.pow_le_pow_right (by norm_num) (by omega : L ≤ E)))
  have bx := bits_int_le xE'
  have bw := bits_int_le wE
  have bg := bits_int_le gpE
  have cdE : (C.cd c).natAbs < 2 ^ E := natAbs_mono hcd (by omega)
  have mE' : ((m : ℕ) : ℤ).natAbs < 2 ^ E := natAbs_mono mE (by omega)
  have g1E : ((C.g₁ : ℕ) : ℤ).natAbs < 2 ^ E := natAbs_mono g1L (by omega)
  have h5 : (C.d - 1) * (5 * (prim.C * E ^ 2)) = 5 * ((C.d - 1) * (prim.C * E ^ 2)) := by ring
  have h6 : (C.d - 1) * (prim.C * E ^ 2) ≤ C.d * (prim.C * E ^ 2) :=
    Nat.mul_le_mul_right _ (by omega)
  have h7 : (6 * C.d + 6) * (prim.C * E ^ 2) =
      6 * (C.d * (prim.C * E ^ 2)) + 6 * (prim.C * E ^ 2) := by
    ring
  refine DetB.bind_le (t₂ := (prim.C * E ^ 2) + (C.d - 1) * (5 * (prim.C * E ^ 2)) +
      (C.d - 1) * (prim.C * E ^ 2) + prim.C * E ^ 2) (s₂ := 8 * (E + 1) + prim.C * E)
    hm ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := (C.d - 1) * (5 * (prim.C * E ^ 2)) +
      (C.d - 1) * (prim.C * E ^ 2) + prim.C * E ^ 2) (s₂ := 7 * (E + 1) + prim.C * E)
    (prim.detB_mul hE1 cdE mE') ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := (C.d - 1) * (prim.C * E ^ 2) + prim.C * E ^ 2)
    (s₂ := E + 1 + prim.C * E) hw ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := prim.C * E ^ 2) (s₂ := prim.C * E)
    (prim.detB_powC _ (C.d - 1) hE1 g1E hpow) ?_ (by omega) (by omega)
  exact prim.detB_mul hE1 gpE wE

theorem detB_gateSideC (prim : Primitives) (C : PolyCtx) (c : C.Vec) {L : ℕ}
    (hN : 2 ≤ C.N) (hNL : C.N < 2 ^ L) (hL1 : 1 ≤ L) (hdL : C.d + 2 ≤ L)
    (hg0 : C.g₀ ≤ C.N) (hg1 : C.g₁ ≤ C.N) (hcop : Nat.Coprime C.g₁ C.N)
    (hc : ∀ i, |C.coeff c i| ≤ (C.N : ℤ)) :
    DetB (gateSideC prim C c) (gateRes C.N (Int.gcd (C.cd c) C.N) (Int.gcd (gateVal C c) C.N))
      (gateT prim.C C.d L) (gateS prim.C C.d L) := by
  have hEd : 6 * (L * C.d) + 8 * L + 6 * C.d + 8 ≤ gateE prim.C C.d L := by
    unfold gateE; nlinarith [Nat.zero_le (prim.C * (L + 1))]
  have hEK : prim.C * L + L + 1 ≤ gateE prim.C C.d L := by
    unfold gateE; nlinarith [Nat.zero_le (C.d * (L + 1))]
  generalize hEdef : gateE prim.C C.d L = E at hEd hEK
  have hE1 : 1 ≤ E := by omega
  have hLpow : L < 2 ^ L := Nat.lt_two_pow_self
  have hcd : (C.cd c).natAbs < 2 ^ L := natAbs_lt_of_abs_le (hc (Fin.last _)) hNL
  have hci := cfN_lt C c hNL hc
  obtain ⟨hV, hVb⟩ := detB_gateValC prim C c hN hNL hL1 hdL hg0 hg1 hcop hcd hci hEK hEd
  have cdE : (C.cd c).natAbs < 2 ^ E := natAbs_mono hcd (by omega)
  have NE : ((C.N : ℕ) : ℤ).natAbs < 2 ^ E :=
    natAbs_natCast_lt (lt_of_lt_of_le hNL (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have gle : ∀ a : ℤ, Int.gcd a C.N < 2 ^ E := fun a =>
    lt_of_le_of_lt (Nat.le_of_dvd (by omega) (Int.ofNat_dvd.1 (Int.gcd_dvd_right _ _)))
      (by simpa using NE)
  have bg := bits_nat_le (gle (C.cd c))
  have bg' := bits_nat_le (gle (gateVal C c))
  have bv := bits_int_le hVb
  have h7 : (6 * C.d + 6) * (prim.C * E ^ 2) =
      6 * (C.d * (prim.C * E ^ 2)) + 6 * (prim.C * E ^ 2) := by
    ring
  have h8 : 100 * (C.d + 2) * (prim.C * E ^ 2) =
      100 * (C.d * (prim.C * E ^ 2)) + 200 * (prim.C * E ^ 2) := by ring
  have h9 : 100 * (prim.C + 1) * (E + 1) = 100 * (prim.C * E) + 100 * prim.C + 100 * E + 100 := by
    ring
  unfold gateT gateS
  rw [hEdef]
  unfold gateSideC
  refine DetB.bind_le (t₂ := (6 * C.d + 6) * (prim.C * E ^ 2) + prim.C * E ^ 2)
    (s₂ := 9 * (E + 1) + 2 * (prim.C * E)) (detB_gcdC prim _ _ hE1 cdE NE) ?_ (by omega) (by omega)
  refine DetB.bind_le (t₂ := prim.C * E ^ 2) (s₂ := E + 1 + prim.C * E) hV ?_ (by omega) (by omega)
  exact DetB.bind_le (t₂ := 0) (s₂ := 0) (detB_gcdC prim _ _ hE1
    (natAbs_mono hVb (by omega)) NE) (detB_pure _) (by omega) (by omega)

end PhaseC

end IntegerFactorization
