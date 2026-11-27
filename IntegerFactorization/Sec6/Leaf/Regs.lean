import IntegerFactorization.Model.Hoare
import IntegerFactorization.Sec3.LGProg

/-!
# Register frames for the leaf programs of `Sec6/LeafSpecs.lean`

A frame with `N` scalar registers and one output array `0` of at most `Lo` entries, every value
bounded by `Z` in absolute value (`Reg N Lo Z`). The `Spec` rules of `Model/Hoare.lean` are
specialised to these frames, with the uniform per-statement cost `Cs N Lo Z` and space
`Fb N Lo Z` (in the style of `Lattice/LLLProg.lean`).
-/

namespace IntegerFactorization.Leaf

open Model

/-- Constants are small. -/
def _root_.IntegerFactorization.Model.Expr.SmallK : Expr → Prop
  | .const z => |z| ≤ 4
  | .var _ | .len _ => True
  | .get _ i => i.SmallK
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .eq a b => a.SmallK ∧ b.SmallK

/-- `N` scalar registers, one output array of at most `Lo` entries, all values `≤ Z`. -/
structure Reg (N Lo Z : ℕ) (fr : Frame) : Prop where
  scl : fr.sc.length = N
  arl : fr.ar.length = 1
  sb : ∀ x, |fr.getSc x| ≤ Z
  Al : (fr.getAr 0).length ≤ Lo
  Ab : ∀ v ∈ fr.getAr 0, |v| ≤ Z

/-- Frame size bound. -/
def Fb (N Lo Z : ℕ) : ℕ := (N + Lo + 2) * (Nat.size Z + 1)

/-- Cost bound for one atomic statement. -/
def Cs (N Lo Z : ℕ) : ℕ := 128 * ((wordW Z + 1) ^ 2 + Fb N Lo Z) + 2 * Fb N Lo Z + 2

/-- Admissible value bound. -/
def ZOk (Lo Z : ℕ) : Prop := 4 ≤ Z ∧ Lo ≤ Z

section Lemmas

variable {N Lo Z : ℕ} {fr : Frame}

theorem bitlen_le_size' {z : ℤ} (h : |z| ≤ Z) : bitlen z ≤ Nat.size Z := by
  unfold bitlen
  apply Nat.size_le_size
  have : (z.natAbs : ℤ) ≤ Z := by rw [Int.natCast_natAbs]; exact h
  exact_mod_cast this

theorem Reg.ar_eq (hB : Reg N Lo Z fr) : fr.ar = [fr.getAr 0] := by
  have h := hB.arl
  match hfa : fr.ar, h with
  | [a], _ => simp [Frame.getAr, hfa]

theorem Reg.size_le (hB : Reg N Lo Z fr) : fr.size ≤ Fb N Lo Z := by
  have hbits : Frame.Bits (Nat.size Z) fr := by
    constructor
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hz
      have := hB.sb x
      simp only [Frame.getSc, List.getD_eq_getElem _ _ hx] at this
      exact bitlen_le_size' this
    · intro l hl z hz
      rw [hB.ar_eq] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      subst hl
      exact bitlen_le_size' (hB.Ab z hz)
  have := Frame.size_le_of_bits hbits
  rw [hB.scl, hB.ar_eq] at this
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil] at this
  unfold Fb
  have hA := hB.Al
  calc fr.size ≤ _ := this
    _ ≤ (N + Lo + 2) * (Nat.size Z + 1) := Nat.mul_le_mul_right _ (by omega)

theorem Reg.leafB (hB : Reg N Lo Z fr) (hZ : ZOk Lo Z) :
    ∀ e : Expr, e.SmallK → e.LeafB fr Z := by
  intro e
  induction e with
  | const z => intro h; simp only [Expr.SmallK, Expr.LeafB] at *; have := hZ.1; omega
  | var x => intro _; exact hB.sb x
  | len a =>
    intro _
    simp only [Expr.LeafB]
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; exact hB.Al.trans hZ.2
    · have : fr.getAr a = [] := by
        unfold Frame.getAr; rw [List.getD_eq_default _ _ (by rw [hB.arl]; omega)]
      rw [this]; simp
  | get a i ih =>
    intro h
    refine ⟨ih h, fun v hv => ?_⟩
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; exact hB.Ab v hv
    · have : fr.getAr a = [] := by
        unfold Frame.getAr; rw [List.getD_eq_default _ _ (by rw [hB.arl]; omega)]
      rw [this] at hv; simp at hv
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb
  | lt a b iha ihb | eq a b iha ihb =>
    intro h; exact ⟨iha h.1, ihb h.2⟩

theorem ZOk.one_le (hZ : ZOk Lo Z) : 1 ≤ Z := by have := hZ.1; omega

theorem Reg.cost (hB : Reg N Lo Z fr) (hZ : ZOk Lo Z) (e : Expr) (hc : e.SmallK)
    (hn : e.nodes ≤ 64) : costE fr e ≤ 64 * ((wordW Z + 1) ^ 2 + Fb N Lo Z) := by
  have h1 := costE_le_of_leafB fr hZ.one_le e (hB.leafB hZ e hc) hn
  have h2 := hB.size_le
  calc costE fr e ≤ _ := h1
    _ ≤ _ := by gcongr

theorem Reg.setSc (hB : Reg N Lo Z fr) {x : ℕ} (hx : x < N) {v : ℤ} (hv : |v| ≤ Z) :
    Reg N Lo Z (fr.setSc x v) where
  scl := by rw [Frame.sc_length_setSc _ (by rw [hB.scl]; exact hx)]; exact hB.scl
  arl := hB.arl
  sb := by intro y; simp only [Frame.getSc_setSc]; split_ifs; exact hv; exact hB.sb y
  Al := hB.Al
  Ab := hB.Ab

theorem Reg.setA (hB : Reg N Lo Z fr) {l : List ℤ} (hl : l.length ≤ Lo)
    (hb : ∀ v ∈ l, |v| ≤ Z) : Reg N Lo Z (fr.setAr 0 l) where
  scl := hB.scl
  arl := by simp [Frame.setAr, length_setPad, hB.arl]
  sb := hB.sb
  Al := by simpa using hl
  Ab := by simpa using hb

end Lemmas


/-! ### Register-function frames

`enc N r A` is the frame whose scalars are `r 0, …, r (N-1)` and whose array `0` is `A`;
`Bd N Lo Z r A` says that `r` vanishes from `N` on and everything is bounded by `Z`. -/

/-- The frame with registers `r 0 … r (N-1)` and output array `A`. -/
def enc (N : ℕ) (r : ℕ → ℤ) (A : List ℤ) : Frame := ⟨(List.range N).map r, [A]⟩

/-- Register function and output array are within the bounds. -/
structure Bd (N Lo Z : ℕ) (r : ℕ → ℤ) (A : List ℤ) : Prop where
  zero : ∀ i, N ≤ i → r i = 0
  sb : ∀ i, |r i| ≤ Z
  Al : A.length ≤ Lo
  Ab : ∀ v ∈ A, |v| ≤ Z

section Enc

variable {N Lo Z : ℕ} {r : ℕ → ℤ} {A : List ℤ}

theorem getSc_enc (h : ∀ i, N ≤ i → r i = 0) (x : ℕ) : (enc N r A).getSc x = r x := by
  unfold Frame.getSc enc
  by_cases hx : x < N
  · rw [List.getD_eq_getElem _ _ (by simpa using hx)]; simp
  · rw [List.getD_eq_default _ _ (by simpa using hx), h x (by omega)]

theorem getAr_enc (a : ℕ) : (enc N r A).getAr a = if a = 0 then A else [] := by
  rcases a with _ | a <;> simp [Frame.getAr, enc]

theorem setSc_enc {x : ℕ} (hx : x < N) (v : ℤ) :
    (enc N r A).setSc x v = enc N (Function.update r x v) A := by
  simp only [Frame.setSc, enc, setPad_of_lt (by simpa using hx : x < ((List.range N).map r).length)]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range, Function.update_apply]
  by_cases h : x = i
  · subst h; simp
  · simp [h, Ne.symm h]

theorem setAr_enc (B : List ℤ) : (enc N r A).setAr 0 B = enc N r B := by
  simp [Frame.setAr, setPad, enc]

theorem Bd.set (h : Bd N Lo Z r A) {x : ℕ} (hx : x < N) {v : ℤ} (hv : |v| ≤ Z) :
    Bd N Lo Z (Function.update r x v) A where
  zero := by
    intro i hi
    rw [Function.update_of_ne (by omega)]; exact h.zero i hi
  sb := by
    intro i; by_cases hi : i = x
    · subst hi; simpa using hv
    · rw [Function.update_of_ne hi]; exact h.sb i
  Al := h.Al
  Ab := h.Ab

theorem Bd.setA (h : Bd N Lo Z r A) {B : List ℤ} (hl : B.length ≤ Lo) (hb : ∀ v ∈ B, |v| ≤ Z) :
    Bd N Lo Z r B := ⟨h.zero, h.sb, hl, hb⟩

theorem Bd.reg (h : Bd N Lo Z r A) : Reg N Lo Z (enc N r A) where
  scl := by simp [enc]
  arl := by simp [enc]
  sb := by intro x; rw [getSc_enc h.zero]; exact h.sb x
  Al := by rw [getAr_enc]; simpa using h.Al
  Ab := by intro v hv; rw [getAr_enc] at hv; simp only [ite_true] at hv; exact h.Ab v hv

/-- Frames of the form `enc N r A` with bounds and a property `Φ`. -/
def Pr (N Lo Z : ℕ) (Φ : (ℕ → ℤ) → List ℤ → Prop) : Frame → Prop :=
  fun fr => ∃ r A, fr = enc N r A ∧ Bd N Lo Z r A ∧ Φ r A

end Enc

/-! ### Specification rules specialised to `Reg` frames -/

section Rules

variable {N Lo Z : ℕ} {procs : List Stmt}

theorem Fb_le_Cs : Fb N Lo Z + 1 + 64 * ((wordW Z + 1) ^ 2 + Fb N Lo Z) ≤ Cs N Lo Z := by
  unfold Cs; nlinarith

theorem specA {P Q : Frame → Prop} {x : ℕ} {e : Expr} (hZ : ZOk Lo Z) (hx : x < N)
    (hc : e.SmallK) (hn : e.nodes ≤ 64)
    (h : ∀ fr, P fr → Reg N Lo Z fr ∧ |evalE fr e| ≤ Z ∧ Q (fr.setSc x (evalE fr e))) :
    Spec procs (.assign x e) P Q (Cs N Lo Z) (Fb N Lo Z) := by
  apply spec_assign
  intro fr hfr
  obtain ⟨hB, hv, hQ⟩ := h fr hfr
  have hB' := hB.setSc hx hv
  have := hB.cost hZ e hc hn
  have := hB.size_le
  exact ⟨hQ, by have := Fb_le_Cs (N := N) (Lo := Lo) (Z := Z); omega, hB.size_le, hB'.size_le⟩

theorem specPush {P Q : Frame → Prop} {e : Expr} (hZ : ZOk Lo Z) (hc : e.SmallK)
    (hn : e.nodes ≤ 64)
    (h : ∀ fr, P fr → Reg N Lo Z fr ∧ |evalE fr e| ≤ Z ∧ (fr.getAr 0).length < Lo ∧
      Q (fr.setAr 0 (fr.getAr 0 ++ [evalE fr e]))) :
    Spec procs (.push 0 e) P Q (Cs N Lo Z) (Fb N Lo Z) := by
  apply spec_push
  intro fr hfr
  obtain ⟨hB, hv, hl, hQ⟩ := h fr hfr
  have hB' : Reg N Lo Z (fr.setAr 0 (fr.getAr 0 ++ [evalE fr e])) := by
    apply hB.setA (by simp; omega)
    intro v hv'
    rw [List.mem_append] at hv'
    rcases hv' with h' | h'
    · exact hB.Ab v h'
    · simp at h'; rw [h']; exact hv
  have := hB.cost hZ e hc hn
  have := hB.size_le
  exact ⟨hQ, by have := Fb_le_Cs (N := N) (Lo := Lo) (Z := Z); omega, hB.size_le, hB'.size_le⟩

theorem specClear {P Q : Frame → Prop}
    (h : ∀ fr, P fr → Reg N Lo Z fr ∧ Q (fr.setAr 0 [])) :
    Spec procs (.clear 0) P Q (Cs N Lo Z) (Fb N Lo Z) := by
  apply spec_clear
  intro fr hfr
  obtain ⟨hB, hQ⟩ := h fr hfr
  have := hB.size_le
  have hB' : Reg N Lo Z (fr.setAr 0 []) := hB.setA (by simp) (by simp)
  exact ⟨hQ, by unfold Cs; omega, this, hB'.size_le⟩

theorem specSkip {P : Frame → Prop} (h : ∀ fr, P fr → Reg N Lo Z fr) :
    Spec procs .skip P P (Cs N Lo Z) (Fb N Lo Z) :=
  (spec_skip (fun fr hfr => (h fr hfr).size_le)).mono (fun _ h => h) (fun _ h => h)
    (by unfold Cs; omega) le_rfl

theorem specIte {P Q : Frame → Prop} {c : Expr} {s t : Stmt} {Tb : ℕ} (hZ : ZOk Lo Z)
    (hc : c.SmallK) (hn : c.nodes ≤ 64) (hP : ∀ fr, P fr → Reg N Lo Z fr)
    (hs : Spec procs s (fun fr => P fr ∧ evalE fr c ≠ 0) Q Tb (Fb N Lo Z))
    (ht : Spec procs t (fun fr => P fr ∧ evalE fr c = 0) Q Tb (Fb N Lo Z)) :
    Spec procs (.ite c s t) P Q (Cs N Lo Z + Tb) (Fb N Lo Z) := by
  apply spec_ite _ hs ht
  intro fr hfr
  have hB := hP fr hfr
  have := hB.cost hZ c hc hn
  have := hB.size_le
  exact ⟨by have := Fb_le_Cs (N := N) (Lo := Lo) (Z := Z); omega, this⟩

theorem specSeq {s t : Stmt} {P R Q : Frame → Prop} {T₁ T₂ : ℕ}
    (h₁ : Spec procs s P R T₁ (Fb N Lo Z)) (h₂ : Spec procs t R Q T₂ (Fb N Lo Z)) :
    Spec procs (.seq s t) P Q (T₁ + T₂) (Fb N Lo Z) := by
  have := spec_seq h₁ h₂; rwa [max_self] at this

/-- `for` loops over `Reg` frames. The counter `v` is a register, and the bound `H ≤ Z`. -/
theorem specFor {v : ℕ} {lo hi : Expr} {body : Stmt} {P Q : Frame → Prop} (L H : ℕ)
    (I : ℕ → Frame → Prop) {Tb : ℕ} (hZ : ZOk Lo Z) (hv : v < N)
    (hclo : lo.SmallK) (hnlo : lo.nodes ≤ 64) (hchi : hi.SmallK) (hnhi : hi.nodes ≤ 62)
    (hLH : L ≤ H) (hHZ : H ≤ Z)
    (hinit : ∀ fr, P fr → Reg N Lo Z fr ∧ evalE fr lo = L ∧ I L (fr.setSc v L))
    (hI : ∀ t fr, I t fr → Reg N Lo Z fr ∧ fr.getSc v = t ∧ evalE fr hi = H)
    (hbody : ∀ t, L ≤ t → t < H → Spec procs body (I t) (fun fr => Reg N Lo Z fr ∧
      fr.getSc v = t ∧ I (t + 1) (fr.setSc v ((t : ℤ) + 1))) Tb (Fb N Lo Z))
    (hpost : ∀ fr, I H fr → Q fr) :
    Spec procs (forS v lo hi body) P Q
      (Cs N Lo Z + ((H - L) * (Cs N Lo Z + (Tb + Cs N Lo Z)) + Cs N Lo Z)) (Fb N Lo Z) := by
  have hC := Fb_le_Cs (N := N) (Lo := Lo) (Z := Z)
  apply spec_for L H I hLH
  · intro fr hfr
    obtain ⟨hB, hlo, hIL⟩ := hinit fr hfr
    have hB' := hB.setSc hv (v := L) (by simp; omega)
    have := hB.cost hZ lo hclo hnlo
    refine ⟨hlo, hIL, by have := hB.size_le; omega, hB.size_le, hB'.size_le⟩
  · intro t fr hfr
    obtain ⟨hB, hvt, hhi⟩ := hI t fr hfr
    have := hB.cost hZ (.lt (.var v) hi) ⟨trivial, hchi⟩ (by simp [Expr.nodes]; omega)
    exact ⟨hvt, hhi, by have := hB.size_le; omega, hB.size_le⟩
  · intro t hLt htH
    refine (hbody t hLt htH).mono (fun _ h => h) ?_ le_rfl le_rfl
    rintro fr ⟨hB, hvt, hI'⟩
    have hB' := hB.setSc hv (v := (t : ℤ) + 1) (by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : t + 1 ≤ Z))
    have := hB.cost hZ (.add (.var v) (.const 1)) ⟨trivial, by simp [Expr.SmallK]⟩
      (by simp [Expr.nodes])
    exact ⟨hvt, hI', by have := hB.size_le; omega, hB.size_le, hB'.size_le⟩
  · exact hpost

/-- `while` loops over `Reg` frames, with a counted invariant. -/
theorem specWhile {c : Expr} {body : Stmt} (I : ℕ → Frame → Prop) (Q : Frame → Prop)
    {Tb : ℕ} (hZ : ZOk Lo Z) (hc : c.SmallK) (hn : c.nodes ≤ 64)
    (hstop : ∀ fr, I 0 fr → evalE fr c = 0)
    (hexit : ∀ k fr, I k fr → evalE fr c = 0 → Q fr)
    (hI : ∀ k fr, I k fr → Reg N Lo Z fr)
    (hbody : ∀ k, Spec procs body (fun fr => I (k + 1) fr ∧ evalE fr c ≠ 0) (I k) Tb
      (Fb N Lo Z)) (k : ℕ) :
    Spec procs (.while c body) (I k) Q (k * (Cs N Lo Z + Tb) + Cs N Lo Z) (Fb N Lo Z) := by
  apply spec_while I Q hstop hexit hbody _ k
  intro k fr hfr
  have hB := hI k fr hfr
  have := hB.cost hZ c hc hn
  have := hB.size_le
  have := Fb_le_Cs (N := N) (Lo := Lo) (Z := Z)
  exact ⟨by omega, hB.size_le⟩

end Rules

/-! ### Rules for `Pr` frames -/

section PrRules

variable {N Lo Z : ℕ} {procs : List Stmt}

theorem specAR {Φ Ψ : (ℕ → ℤ) → List ℤ → Prop} {x : ℕ} {e : Expr} (hZ : ZOk Lo Z) (hx : x < N)
    (hc : e.SmallK) (hn : e.nodes ≤ 64)
    (h : ∀ r A, Bd N Lo Z r A → Φ r A → |evalE (enc N r A) e| ≤ Z ∧
      Ψ (Function.update r x (evalE (enc N r A) e)) A) :
    Spec procs (.assign x e) (Pr N Lo Z Φ) (Pr N Lo Z Ψ) (Cs N Lo Z) (Fb N Lo Z) := by
  apply specA hZ hx hc hn
  rintro fr ⟨r, A, rfl, hb, hΦ⟩
  obtain ⟨h1, h2⟩ := h r A hb hΦ
  exact ⟨hb.reg, h1, Function.update r x (evalE (enc N r A) e), A, setSc_enc hx _,
    hb.set hx h1, h2⟩

theorem specPushR {Φ Ψ : (ℕ → ℤ) → List ℤ → Prop} {e : Expr} (hZ : ZOk Lo Z) (hc : e.SmallK)
    (hn : e.nodes ≤ 64)
    (h : ∀ r A, Bd N Lo Z r A → Φ r A → |evalE (enc N r A) e| ≤ Z ∧ A.length < Lo ∧
      Ψ r (A ++ [evalE (enc N r A) e])) :
    Spec procs (.push 0 e) (Pr N Lo Z Φ) (Pr N Lo Z Ψ) (Cs N Lo Z) (Fb N Lo Z) := by
  apply specPush hZ hc hn
  rintro fr ⟨r, A, rfl, hb, hΦ⟩
  obtain ⟨h1, h2, h3⟩ := h r A hb hΦ
  have hA : (enc N r A).getAr 0 = A := by rw [getAr_enc]; simp
  rw [hA]
  refine ⟨hb.reg, h1, h2, ?_⟩
  refine ⟨r, A ++ [evalE (enc N r A) e], by rw [setAr_enc], hb.setA (by simp; omega) ?_, h3⟩
  intro v hv
  rw [List.mem_append] at hv
  rcases hv with hv | hv
  · exact hb.Ab v hv
  · simp at hv; rw [hv]; exact h1

theorem specClearR {Φ Ψ : (ℕ → ℤ) → List ℤ → Prop}
    (h : ∀ r A, Bd N Lo Z r A → Φ r A → Ψ r []) :
    Spec procs (.clear 0) (Pr N Lo Z Φ) (Pr N Lo Z Ψ) (Cs N Lo Z) (Fb N Lo Z) := by
  apply specClear
  rintro fr ⟨r, A, rfl, hb, hΦ⟩
  exact ⟨hb.reg, r, [], by rw [setAr_enc], hb.setA (by simp) (by simp), h r A hb hΦ⟩

theorem specSkipR {Φ : (ℕ → ℤ) → List ℤ → Prop} :
    Spec procs .skip (Pr N Lo Z Φ) (Pr N Lo Z Φ) (Cs N Lo Z) (Fb N Lo Z) := by
  apply specSkip
  rintro fr ⟨r, A, rfl, hb, hΦ⟩
  exact hb.reg

theorem specIteR {Φ Ψ : (ℕ → ℤ) → List ℤ → Prop} {c : Expr} {s t : Stmt} {Tb : ℕ}
    (hZ : ZOk Lo Z) (hc : c.SmallK) (hn : c.nodes ≤ 64)
    (hs : Spec procs s (Pr N Lo Z fun r A => Φ r A ∧ evalE (enc N r A) c ≠ 0) (Pr N Lo Z Ψ) Tb
      (Fb N Lo Z))
    (ht : Spec procs t (Pr N Lo Z fun r A => Φ r A ∧ evalE (enc N r A) c = 0) (Pr N Lo Z Ψ) Tb
      (Fb N Lo Z)) :
    Spec procs (.ite c s t) (Pr N Lo Z Φ) (Pr N Lo Z Ψ) (Cs N Lo Z + Tb) (Fb N Lo Z) := by
  apply specIte hZ hc hn
  · rintro fr ⟨r, A, rfl, hb, hΦ⟩; exact hb.reg
  · refine hs.mono ?_ (fun _ h => h) le_rfl le_rfl
    rintro fr ⟨⟨r, A, rfl, hb, hΦ⟩, hne⟩
    exact ⟨r, A, rfl, hb, hΦ, hne⟩
  · refine ht.mono ?_ (fun _ h => h) le_rfl le_rfl
    rintro fr ⟨⟨r, A, rfl, hb, hΦ⟩, hne⟩
    exact ⟨r, A, rfl, hb, hΦ, hne⟩

theorem specForR {v : ℕ} {lo hi : Expr} {body : Stmt} {P Q : Frame → Prop} (L H : ℕ)
    (Φ : ℕ → (ℕ → ℤ) → List ℤ → Prop) {Tb : ℕ} (hZ : ZOk Lo Z) (hv : v < N)
    (hclo : lo.SmallK) (hnlo : lo.nodes ≤ 64) (hchi : hi.SmallK) (hnhi : hi.nodes ≤ 62)
    (hLH : L ≤ H) (hHZ : H ≤ Z)
    (hinit : ∀ fr, P fr → ∃ r A, fr = enc N r A ∧ Bd N Lo Z r A ∧ evalE (enc N r A) lo = L ∧
      Φ L (Function.update r v L) A)
    (hI : ∀ t r A, Bd N Lo Z r A → Φ t r A → r v = t ∧ evalE (enc N r A) hi = H)
    (hbody : ∀ t, L ≤ t → t < H → Spec procs body (Pr N Lo Z (Φ t))
      (Pr N Lo Z fun r A => r v = t ∧ Φ (t + 1) (Function.update r v ((t : ℤ) + 1)) A) Tb
      (Fb N Lo Z))
    (hpost : ∀ r A, Bd N Lo Z r A → Φ H r A → Q (enc N r A)) :
    Spec procs (forS v lo hi body) P Q
      (Cs N Lo Z + ((H - L) * (Cs N Lo Z + (Tb + Cs N Lo Z)) + Cs N Lo Z)) (Fb N Lo Z) := by
  apply specFor L H (fun t => Pr N Lo Z (Φ t)) hZ hv hclo hnlo hchi hnhi hLH hHZ
  · intro fr hfr
    obtain ⟨r, A, rfl, hb, hlo, hΦ⟩ := hinit fr hfr
    refine ⟨hb.reg, hlo, Function.update r v L, A, setSc_enc hv _, hb.set hv ?_, hΦ⟩
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : L ≤ Z)
  · rintro t fr ⟨r, A, rfl, hb, hΦ⟩
    obtain ⟨h1, h2⟩ := hI t r A hb hΦ
    exact ⟨hb.reg, by rw [getSc_enc hb.zero]; exact h1, h2⟩
  · intro t hLt htH
    refine (hbody t hLt htH).mono (fun _ h => h) ?_ le_rfl le_rfl
    rintro fr ⟨r, A, rfl, hb, hvt, hΦ⟩
    refine ⟨hb.reg, by rw [getSc_enc hb.zero]; exact hvt, Function.update r v ((t : ℤ) + 1), A,
      setSc_enc hv _, hb.set hv ?_, hΦ⟩
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : t + 1 ≤ Z)
  · rintro fr ⟨r, A, rfl, hb, hΦ⟩; exact hpost r A hb hΦ

theorem specWhileR {c : Expr} {body : Stmt} (Φ : ℕ → (ℕ → ℤ) → List ℤ → Prop)
    (Q : Frame → Prop) {Tb : ℕ} (hZ : ZOk Lo Z) (hc : c.SmallK) (hn : c.nodes ≤ 64)
    (hstop : ∀ r A, Bd N Lo Z r A → Φ 0 r A → evalE (enc N r A) c = 0)
    (hexit : ∀ k r A, Bd N Lo Z r A → Φ k r A → evalE (enc N r A) c = 0 → Q (enc N r A))
    (hbody : ∀ k, Spec procs body
      (Pr N Lo Z fun r A => Φ (k + 1) r A ∧ evalE (enc N r A) c ≠ 0) (Pr N Lo Z (Φ k)) Tb
      (Fb N Lo Z)) (k : ℕ) :
    Spec procs (.while c body) (Pr N Lo Z (Φ k)) Q (k * (Cs N Lo Z + Tb) + Cs N Lo Z)
      (Fb N Lo Z) := by
  apply specWhile (fun k => Pr N Lo Z (Φ k)) Q hZ hc hn
  · rintro fr ⟨r, A, rfl, hb, hΦ⟩; exact hstop r A hb hΦ
  · rintro k fr ⟨r, A, rfl, hb, hΦ⟩ he; exact hexit k r A hb hΦ he
  · rintro k fr ⟨r, A, rfl, hb, hΦ⟩; exact hb.reg
  · intro k
    refine (hbody k).mono ?_ (fun _ h => h) le_rfl le_rfl
    rintro fr ⟨⟨r, A, rfl, hb, hΦ⟩, hne⟩
    exact ⟨r, A, rfl, hb, hΦ, hne⟩

end PrRules

end IntegerFactorization.Leaf
