import IntegerFactorization.Sec3.LGProg

/-!
# A toolkit of `Spec` rules for a 14-register frame with one array

Frames `enc ρ A = ⟨[ρ 0, …, ρ 13], [A]⟩`: registers are a function `ρ`, array `0` is `A`.
`Bd Z La ρ A`: every register and entry is bounded by `Z` and `|A| ≤ La`. The rules
(`specAs`, `specIt`, `specSq`, `specPu`, `specCl`, `specFor`) charge every atomic statement
at most `Cs Z La`, the common bound for expressions with at most `64` nodes whose leaves are
bounded by `Z`. In the style of `Sec3/LGProg.lean`.
-/

namespace IntegerFactorization.WP

open Model

/-- Number of scalar registers. -/
def NR : ℕ := 14

/-- The frame with registers `ρ 0, …, ρ 13` and array `0` equal to `A`. -/
def enc (ρ : ℕ → ℤ) (A : List ℤ) : Frame := ⟨(List.range NR).map ρ, [A]⟩

theorem getSc_enc (ρ : ℕ → ℤ) (A : List ℤ) (x : ℕ) :
    (enc ρ A).getSc x = if x < NR then ρ x else 0 := by
  unfold Frame.getSc enc
  rw [List.getD_eq_getElem?_getD]
  by_cases h : x < NR
  · simp [h]
  · simp [h]

theorem getAr_enc (ρ : ℕ → ℤ) (A : List ℤ) (a : ℕ) :
    (enc ρ A).getAr a = if a = 0 then A else [] := by
  rcases a with _ | a <;> simp [Frame.getAr, enc]

theorem setSc_enc (ρ : ℕ → ℤ) (A : List ℤ) {x : ℕ} (hx : x < NR) (v : ℤ) :
    (enc ρ A).setSc x v = enc (Function.update ρ x v) A := by
  have hl : x < ((List.range NR).map ρ).length := by simpa using hx
  simp only [Frame.setSc, enc, setPad_of_lt hl]
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp only [List.getElem_set, List.getElem_map, List.getElem_range, Function.update_apply]
    by_cases hj : j = x
    · simp [hj]
    · simp [hj, Ne.symm hj]

theorem setAr_enc (ρ : ℕ → ℤ) (A B : List ℤ) : (enc ρ A).setAr 0 B = enc ρ B := by
  simp [Frame.setAr, setPad, enc]

/-- Registers and entries bounded by `Z`; the array has at most `La` entries. -/
def Bd (Z La : ℕ) (ρ : ℕ → ℤ) (A : List ℤ) : Prop :=
  (∀ x < NR, |ρ x| ≤ Z) ∧ (∀ v ∈ A, |v| ≤ Z) ∧ A.length ≤ La

theorem Bd.update {Z La : ℕ} {ρ : ℕ → ℤ} {A : List ℤ} (h : Bd Z La ρ A) (x : ℕ) {v : ℤ}
    (hv : |v| ≤ Z) : Bd Z La (Function.update ρ x v) A := by
  refine ⟨fun y hy => ?_, h.2⟩
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h.1 y hy

/-- A frame in `enc` form, bounded, and satisfying `Φ`. -/
def Pf (Z La : ℕ) (Φ : (ℕ → ℤ) → List ℤ → Prop) : Frame → Prop :=
  fun fr => ∃ ρ A, fr = enc ρ A ∧ Bd Z La ρ A ∧ Φ ρ A

theorem Pf.mono {Z La : ℕ} {Φ Ψ : (ℕ → ℤ) → List ℤ → Prop}
    (h : ∀ ρ A, Bd Z La ρ A → Φ ρ A → Ψ ρ A) {fr : Frame} (hf : Pf Z La Φ fr) :
    Pf Z La Ψ fr := by
  obtain ⟨ρ, A, rfl, hb, hΦ⟩ := hf
  exact ⟨ρ, A, rfl, hb, h ρ A hb hΦ⟩

theorem bitlen_le_size {Z : ℕ} {z : ℤ} (h : |z| ≤ Z) : bitlen z ≤ Nat.size Z :=
  LG.bitlen_le_size h

/-- Frame size bound. -/
def Fb (Z La : ℕ) : ℕ := (NR + La) * (Nat.size Z + 1) + 2

theorem size_enc_le {Z La : ℕ} {ρ : ℕ → ℤ} {A : List ℤ} (h : Bd Z La ρ A) :
    (enc ρ A).size ≤ Fb Z La := by
  have h1 := Frame.listSize_le ((List.range NR).map ρ) (Nat.size Z) (by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    exact bitlen_le_size (h.1 x (List.mem_range.1 hx)))
  have h2 := Frame.listSize_le A (Nat.size Z) (fun z hz => bitlen_le_size (h.2.1 z hz))
  have h3 : ((List.range NR).map ρ).length = NR := by simp
  unfold Frame.size enc Fb
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := h.2.2
  rw [h3] at h1
  nlinarith

/-- Cost bound of one atomic statement. -/
def Cs (Z La : ℕ) : ℕ := 64 * ((wordW Z + 1) ^ 2 + Fb Z La) + 2 * Fb Z La + 2

theorem Fb_le_Cs (Z La : ℕ) :
    Fb Z La + 1 + 64 * ((wordW Z + 1) ^ 2 + Fb Z La) ≤ Cs Z La := by
  unfold Cs; nlinarith

/-- Constants are small. -/
abbrev Small := LG.Small

theorem leafB_enc {Z La : ℕ} (hZ : 4 ≤ Z) (hL : La ≤ Z) {ρ : ℕ → ℤ} {A : List ℤ}
    (h : Bd Z La ρ A) : ∀ e : Expr, Small e → e.LeafB (enc ρ A) Z := by
  intro e
  induction e with
  | const z => intro hs; simp only [Small, LG.Small, Expr.LeafB] at *; omega
  | var x =>
    intro _; simp only [Expr.LeafB, getSc_enc]
    split_ifs with hx
    · exact h.1 x hx
    · simp
  | len a =>
    intro _
    simp only [Expr.LeafB, getAr_enc]
    split_ifs
    · have := h.2.2; omega
    · simp
  | get a i ih =>
    intro hs
    refine ⟨ih hs, fun v hv => ?_⟩
    rw [getAr_enc] at hv
    split_ifs at hv
    · exact h.2.1 v hv
    · simp at hv
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb
  | lt a b iha ihb | eq a b iha ihb => intro hs; exact ⟨iha hs.1, ihb hs.2⟩

variable {Z La : ℕ} {procs : List Stmt}

theorem cost_enc (hZ : 4 ≤ Z) (hL : La ≤ Z) {ρ : ℕ → ℤ} {A : List ℤ} (h : Bd Z La ρ A)
    (e : Expr) (hs : Small e) (hn : e.nodes ≤ 64) :
    costE (enc ρ A) e ≤ 64 * ((wordW Z + 1) ^ 2 + Fb Z La) := by
  have h1 := costE_le_of_leafB (enc ρ A) (by omega : 1 ≤ Z) e (leafB_enc hZ hL h e hs) hn
  have h2 := size_enc_le h
  calc costE (enc ρ A) e ≤ _ := h1
    _ ≤ _ := by gcongr

/-! ### Rules -/

theorem specAs {Φ Ψ : (ℕ → ℤ) → List ℤ → Prop} {x : ℕ} {e : Expr} (hZ : 4 ≤ Z) (hL : La ≤ Z)
    (hx : x < NR) (hc : Small e) (hn : e.nodes ≤ 64)
    (h : ∀ ρ A, Bd Z La ρ A → Φ ρ A → |evalE (enc ρ A) e| ≤ Z ∧
      Ψ (Function.update ρ x (evalE (enc ρ A) e)) A) :
    Spec procs (.assign x e) (Pf Z La Φ) (Pf Z La Ψ) (Cs Z La) (Fb Z La) := by
  apply spec_assign
  rintro fr ⟨ρ, A, rfl, hb, hΦ⟩
  obtain ⟨hv, hΨ⟩ := h ρ A hb hΦ
  have hb' := hb.update x hv
  have h1 := cost_enc hZ hL hb e hc hn
  have h2 := size_enc_le hb
  have h3 := size_enc_le hb'
  rw [setSc_enc ρ A hx]
  exact ⟨⟨_, A, rfl, hb', hΨ⟩, by have := Fb_le_Cs Z La; omega, h2, h3⟩

theorem specIt {Φ Ψ : (ℕ → ℤ) → List ℤ → Prop} {c : Expr} {s t : Stmt} {Tb : ℕ}
    (hZ : 4 ≤ Z) (hL : La ≤ Z) (hc : Small c) (hn : c.nodes ≤ 64)
    (hs : Spec procs s (Pf Z La fun ρ A => Φ ρ A ∧ evalE (enc ρ A) c ≠ 0) (Pf Z La Ψ) Tb
      (Fb Z La))
    (ht : Spec procs t (Pf Z La fun ρ A => Φ ρ A ∧ evalE (enc ρ A) c = 0) (Pf Z La Ψ) Tb
      (Fb Z La)) :
    Spec procs (.ite c s t) (Pf Z La Φ) (Pf Z La Ψ) (Cs Z La + Tb) (Fb Z La) := by
  apply spec_ite
  · rintro fr ⟨ρ, A, rfl, hb, hΦ⟩
    have h1 := cost_enc hZ hL hb c hc hn
    have h2 := size_enc_le hb
    exact ⟨by have := Fb_le_Cs Z La; omega, h2⟩
  · refine hs.mono ?_ (fun _ h => h) le_rfl le_rfl
    rintro fr ⟨⟨ρ, A, rfl, hb, hΦ⟩, hne⟩
    exact ⟨ρ, A, rfl, hb, hΦ, hne⟩
  · refine ht.mono ?_ (fun _ h => h) le_rfl le_rfl
    rintro fr ⟨⟨ρ, A, rfl, hb, hΦ⟩, hne⟩
    exact ⟨ρ, A, rfl, hb, hΦ, hne⟩

theorem specSq {s t : Stmt} {P R Q : Frame → Prop} {T₁ T₂ : ℕ}
    (h₁ : Spec procs s P R T₁ (Fb Z La)) (h₂ : Spec procs t R Q T₂ (Fb Z La)) :
    Spec procs (.seq s t) P Q (T₁ + T₂) (Fb Z La) := by
  have := spec_seq h₁ h₂; rwa [max_self] at this

theorem specPu {Φ Ψ : (ℕ → ℤ) → List ℤ → Prop} {e : Expr} (hZ : 4 ≤ Z) (hL : La ≤ Z)
    (hc : Small e) (hn : e.nodes ≤ 64)
    (h : ∀ ρ A, Bd Z La ρ A → Φ ρ A → |evalE (enc ρ A) e| ≤ Z ∧ A.length < La ∧
      Ψ ρ (A ++ [evalE (enc ρ A) e])) :
    Spec procs (.push 0 e) (Pf Z La Φ) (Pf Z La Ψ) (Cs Z La) (Fb Z La) := by
  apply spec_push
  rintro fr ⟨ρ, A, rfl, hb, hΦ⟩
  obtain ⟨hv, hl, hΨ⟩ := h ρ A hb hΦ
  have hb' : Bd Z La ρ (A ++ [evalE (enc ρ A) e]) := by
    refine ⟨hb.1, ?_, by simp; omega⟩
    intro v hv'
    rw [List.mem_append] at hv'
    rcases hv' with h' | h'
    · exact hb.2.1 v h'
    · simp at h'; rw [h']; exact hv
  have h1 := cost_enc hZ hL hb e hc hn
  have h2 := size_enc_le hb
  have h3 := size_enc_le hb'
  have hg : (enc ρ A).getAr 0 = A := by rw [getAr_enc, ite_eq_left rfl]
  rw [hg, setAr_enc]
  exact ⟨⟨ρ, _, rfl, hb', hΨ⟩, by have := Fb_le_Cs Z La; omega, h2, h3⟩

theorem specCl {Φ Ψ : (ℕ → ℤ) → List ℤ → Prop} (hZ : 4 ≤ Z)
    (h : ∀ ρ A, Bd Z La ρ A → Φ ρ A → Ψ ρ []) :
    Spec procs (.clear 0) (Pf Z La Φ) (Pf Z La Ψ) (Cs Z La) (Fb Z La) := by
  apply spec_clear
  rintro fr ⟨ρ, A, rfl, hb, hΦ⟩
  have hb' : Bd Z La ρ [] := ⟨hb.1, by simp, by simp⟩
  have h2 := size_enc_le hb
  have h3 := size_enc_le hb'
  rw [setAr_enc]
  exact ⟨⟨ρ, [], rfl, hb', h ρ A hb hΦ⟩, by unfold Cs; omega, h2, h3⟩

/-- `for v := L; v < hi; v := v + 1 do body` with counter register `v`, the bound `hi` an
expression with value `H` and invariant `Φ t` (independent of register `v`). -/
theorem specFor {v : ℕ} {hi : Expr} {body : Stmt} (L H : ℕ) (hLH : L ≤ H) (hL4 : L ≤ 4)
    (hZ : 4 ≤ Z) (hL : La ≤ Z) (hv : v < NR) (hHZ : H + 1 ≤ Z)
    (Φ : ℕ → (ℕ → ℤ) → List ℤ → Prop)
    (hΦ : ∀ t ρ A z, Φ t ρ A → Φ t (Function.update ρ v z) A)
    (hhs : Small hi) (hhn : hi.nodes ≤ 60)
    (hhv : ∀ t ρ A, Bd Z La ρ A → Φ t ρ A → evalE (enc ρ A) hi = H) {Tb : ℕ}
    (hbody : ∀ t, L ≤ t → t < H →
      Spec procs body (Pf Z La fun ρ A => ρ v = t ∧ Φ t ρ A)
        (Pf Z La fun ρ A => ρ v = t ∧ Φ (t + 1) ρ A) Tb (Fb Z La)) :
    Spec procs (forS v (.const L) hi body) (Pf Z La (Φ L))
      (Pf Z La fun ρ A => ρ v = H ∧ Φ H ρ A)
      (Cs Z La + ((H - L) * (Cs Z La + (Tb + Cs Z La)) + Cs Z La)) (Fb Z La) := by
  have hcs := Fb_le_Cs Z La
  apply spec_for (v := v) (lo := .const L) (hi := hi) L H
    (fun t => Pf Z La fun ρ A => ρ v = t ∧ Φ t ρ A) (Ti := Cs Z La) (Tc := Cs Z La)
    (Tinc := Cs Z La) hLH
  · rintro fr ⟨ρ, A, rfl, hb, hΦ'⟩
    have hb' : Bd Z La (Function.update ρ v (L : ℤ)) A := hb.update v (by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : L ≤ Z))
    have h1 := cost_enc hZ hL hb (.const L) (by simp [Small, LG.Small]; omega)
      (by simp [Expr.nodes])
    have h2 := size_enc_le hb
    have h3 := size_enc_le hb'
    refine ⟨by simp [evalE], ?_, by omega, h2, ?_⟩
    · rw [setSc_enc ρ A hv]
      exact ⟨_, A, rfl, hb', by simp, hΦ L ρ A _ hΦ'⟩
    · rw [setSc_enc ρ A hv]; exact h3
  · rintro t fr ⟨ρ, A, rfl, hb, hvt, hΦ'⟩
    have h1 := cost_enc hZ hL hb (.lt (.var v) hi) (by simp [Small, LG.Small, hhs])
      (by simp [Expr.nodes]; omega)
    have h2 := size_enc_le hb
    refine ⟨by rw [getSc_enc, ite_eq_left hv, hvt], hhv t ρ A hb hΦ', by omega, h2⟩
  · intro t hLt htH
    refine (hbody t hLt htH).mono (fun _ h => h) ?_ le_rfl le_rfl
    rintro fr ⟨ρ, A, rfl, hb, hvt, hΦ'⟩
    have hb' : Bd Z La (Function.update ρ v ((t : ℤ) + 1)) A := hb.update v (by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : t + 1 ≤ Z))
    have h1 := cost_enc hZ hL hb (.add (.var v) (.const 1)) (by simp [Small, LG.Small])
      (by simp [Expr.nodes])
    have h2 := size_enc_le hb
    have h3 := size_enc_le hb'
    refine ⟨by rw [getSc_enc, ite_eq_left hv, hvt], ?_, by omega, h2, ?_⟩
    · rw [setSc_enc ρ A hv]
      exact ⟨_, A, rfl, hb', by simp, hΦ _ ρ A _ hΦ'⟩
    · rw [setSc_enc ρ A hv]; exact h3
  · rintro fr ⟨ρ, A, rfl, hb, h⟩
    exact ⟨ρ, A, rfl, hb, h⟩

/-- `while c do body` with the counted invariant `Φ k` ("at most `k` more iterations"). -/
theorem specWh {c : Expr} {body : Stmt} {Tb : ℕ} (hZ : 4 ≤ Z) (hL : La ≤ Z) (hc : Small c)
    (hn : c.nodes ≤ 64) (Φ : ℕ → (ℕ → ℤ) → List ℤ → Prop) (Ψ : (ℕ → ℤ) → List ℤ → Prop)
    (hstop : ∀ ρ A, Bd Z La ρ A → Φ 0 ρ A → evalE (enc ρ A) c = 0)
    (hexit : ∀ k ρ A, Bd Z La ρ A → Φ k ρ A → evalE (enc ρ A) c = 0 → Ψ ρ A)
    (hbody : ∀ k, Spec procs body (Pf Z La fun ρ A => Φ (k + 1) ρ A ∧ evalE (enc ρ A) c ≠ 0)
      (Pf Z La (Φ k)) Tb (Fb Z La)) (k : ℕ) :
    Spec procs (.while c body) (Pf Z La (Φ k)) (Pf Z La Ψ)
      (k * (Cs Z La + Tb) + Cs Z La) (Fb Z La) := by
  have hcs := Fb_le_Cs Z La
  refine spec_while (fun k => Pf Z La (Φ k)) (Pf Z La Ψ) (Tb := Tb) (Tc := Cs Z La)
    (S := Fb Z La) ?_ ?_ ?_ ?_ k
  · rintro fr ⟨ρ, A, rfl, hb, h⟩; exact hstop ρ A hb h
  · rintro k fr ⟨ρ, A, rfl, hb, h⟩ hc0
    exact ⟨ρ, A, rfl, hb, hexit k ρ A hb h hc0⟩
  · intro k
    refine (hbody k).mono ?_ (fun _ h => h) le_rfl le_rfl
    rintro fr ⟨⟨ρ, A, rfl, hb, h⟩, hne⟩
    exact ⟨ρ, A, rfl, hb, h, hne⟩
  · rintro k fr ⟨ρ, A, rfl, hb, h⟩
    have h1 := cost_enc hZ hL hb c hc hn
    have h2 := size_enc_le hb
    exact ⟨by omega, h2⟩

end IntegerFactorization.WP
