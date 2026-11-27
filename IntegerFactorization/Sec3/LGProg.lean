import IntegerFactorization.Sec3.LGCount
import IntegerFactorization.Model.Hoare

/-!
# Lagrange–Gauss reduction as a frame-local RAM program (Prop. 2.3(1), PDF pp. 7–9, cost half)

Scalars `0 x₁, 1 y₁, 2 x₂, 3 y₂, 4 n₁, 5 nn, 6 ip, 7 k, 8 nx, 9 ny, 10 done, 11 tmp`; array `0`
is the output. The loop is `lagrangeGaussAux` (one pass per iteration); the proof is the
`Spec` calculus of `Model/Hoare.lean`, in the style of `Lattice/LLLProg.lean`.
-/

namespace IntegerFactorization.LG

open Model

/-- The twelve scalar registers. -/
structure R where
  r0 : ℤ
  r1 : ℤ
  r2 : ℤ
  r3 : ℤ
  r4 : ℤ
  r5 : ℤ
  r6 : ℤ
  r7 : ℤ
  r8 : ℤ
  r9 : ℤ
  r10 : ℤ
  r11 : ℤ

def R.get (r : R) : ℕ → ℤ
  | 0 => r.r0 | 1 => r.r1 | 2 => r.r2 | 3 => r.r3 | 4 => r.r4 | 5 => r.r5 | 6 => r.r6
  | 7 => r.r7 | 8 => r.r8 | 9 => r.r9 | 10 => r.r10 | 11 => r.r11 | _ => 0

def R.set (r : R) : ℕ → ℤ → R
  | 0, v => { r with r0 := v } | 1, v => { r with r1 := v } | 2, v => { r with r2 := v }
  | 3, v => { r with r3 := v } | 4, v => { r with r4 := v } | 5, v => { r with r5 := v }
  | 6, v => { r with r6 := v } | 7, v => { r with r7 := v } | 8, v => { r with r8 := v }
  | 9, v => { r with r9 := v } | 10, v => { r with r10 := v } | 11, v => { r with r11 := v }
  | _, _ => r

def R.toList (r : R) : List ℤ :=
  [r.r0, r.r1, r.r2, r.r3, r.r4, r.r5, r.r6, r.r7, r.r8, r.r9, r.r10, r.r11]

/-- The frame with registers `r` and output array `A`. -/
def enc (r : R) (A : List ℤ) : Frame := ⟨r.toList, [A]⟩

theorem getSc_enc (r : R) (A : List ℤ) (x : ℕ) : (enc r A).getSc x = r.get x := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | x <;>
    simp [Frame.getSc, enc, R.toList, R.get]

theorem getAr_enc (r : R) (A : List ℤ) (a : ℕ) :
    (enc r A).getAr a = if a = 0 then A else [] := by
  rcases a with _ | a <;> simp [Frame.getAr, enc]

theorem setSc_enc (r : R) (A : List ℤ) {x : ℕ} (hx : x < 12) (v : ℤ) :
    (enc r A).setSc x v = enc (r.set x v) A := by
  interval_cases x <;> simp [Frame.setSc, setPad, enc, R.toList, R.set]

theorem setAr_enc (r : R) (A B : List ℤ) :
    (enc r A).setAr 0 B = enc r B := by
  simp [Frame.setAr, setPad, enc]

theorem get_set (r : R) (x y : ℕ) (v : ℤ) :
    (r.set x v).get y = if y = x ∧ x < 12 then v else r.get y := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | x <;>
    rcases y with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | y <;>
    simp [R.get, R.set]

/-- All registers and output cells are bounded by `Z`; the output has at most 4 cells. -/
def Bd (Z : ℕ) (r : R) (A : List ℤ) : Prop :=
  (∀ x, |r.get x| ≤ Z) ∧ (∀ v ∈ A, |v| ≤ Z) ∧ A.length ≤ 4

theorem Bd.set {Z : ℕ} {r : R} {A : List ℤ} (h : Bd Z r A) (x : ℕ) {v : ℤ} (hv : |v| ≤ Z) :
    Bd Z (r.set x v) A := by
  refine ⟨fun y => ?_, h.2⟩
  rw [get_set]
  split_ifs
  · exact hv
  · exact h.1 y

theorem Bd.setA {Z : ℕ} {r : R} {A : List ℤ} (h : Bd Z r A) {B : List ℤ}
    (hB : ∀ v ∈ B, |v| ≤ Z) (hl : B.length ≤ 4) : Bd Z r B := ⟨h.1, hB, hl⟩

/-- Frame bounded by `Z`. -/
def Ok (Z : ℕ) (fr : Frame) : Prop := ∃ r A, fr = enc r A ∧ Bd Z r A

theorem bitlen_le_size {Z : ℕ} {z : ℤ} (h : |z| ≤ Z) : bitlen z ≤ Nat.size Z := by
  unfold bitlen
  apply Nat.size_le_size
  have : (z.natAbs : ℤ) ≤ Z := by rw [Int.natCast_natAbs]; exact h
  exact_mod_cast this

theorem mem_toList {r : R} {z : ℤ} (hz : z ∈ r.toList) : ∃ x, z = r.get x := by
  simp only [R.toList, List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨0, by simp [R.get, h]⟩
  · exact ⟨1, by simp [R.get, h]⟩
  · exact ⟨2, by simp [R.get, h]⟩
  · exact ⟨3, by simp [R.get, h]⟩
  · exact ⟨4, by simp [R.get, h]⟩
  · exact ⟨5, by simp [R.get, h]⟩
  · exact ⟨6, by simp [R.get, h]⟩
  · exact ⟨7, by simp [R.get, h]⟩
  · exact ⟨8, by simp [R.get, h]⟩
  · exact ⟨9, by simp [R.get, h]⟩
  · exact ⟨10, by simp [R.get, h]⟩
  · exact ⟨11, by simp [R.get, h]⟩

/-- Frame size bound. -/
def Fb (Z : ℕ) : ℕ := 16 * (Nat.size Z + 1) + 2

theorem size_enc_le {Z : ℕ} {r : R} {A : List ℤ} (h : Bd Z r A) : (enc r A).size ≤ Fb Z := by
  have h1 := Frame.listSize_le r.toList (Nat.size Z) (by
    intro z hz
    obtain ⟨x, rfl⟩ := mem_toList hz
    exact bitlen_le_size (h.1 x))
  have h2 := Frame.listSize_le A (Nat.size Z) (fun z hz => bitlen_le_size (h.2.1 z hz))
  have h3 : r.toList.length = 12 := rfl
  unfold Frame.size enc Fb
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have := h.2.2
  rw [h3] at h1
  nlinarith

/-- Cost bound of one atomic statement. -/
def Cs (Z : ℕ) : ℕ := 64 * ((wordW Z + 1) ^ 2 + Fb Z) + 2 * Fb Z + 2

theorem Fb_le_Cs (Z : ℕ) : Fb Z + 1 + 64 * ((wordW Z + 1) ^ 2 + Fb Z) ≤ Cs Z := by
  unfold Cs; nlinarith

/-- Constants are small. -/
def Small : Expr → Prop
  | .const z => |z| ≤ 4
  | .var _ | .len _ => True
  | .get _ i => Small i
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .eq a b =>
      Small a ∧ Small b

theorem leafB_enc {Z : ℕ} (hZ : 4 ≤ Z) {r : R} {A : List ℤ} (h : Bd Z r A) :
    ∀ e : Expr, Small e → e.LeafB (enc r A) Z := by
  intro e
  induction e with
  | const z => intro hs; simp only [Small, Expr.LeafB] at *; omega
  | var x => intro _; simp only [Expr.LeafB, getSc_enc]; exact h.1 x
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

theorem Ok.size_le {Z : ℕ} {fr : Frame} (h : Ok Z fr) : fr.size ≤ Fb Z := by
  obtain ⟨r, A, rfl, hb⟩ := h; exact size_enc_le hb

theorem Ok.cost {Z : ℕ} (hZ : 4 ≤ Z) {fr : Frame} (h : Ok Z fr) (e : Expr) (hs : Small e)
    (hn : e.nodes ≤ 64) : costE fr e ≤ 64 * ((wordW Z + 1) ^ 2 + Fb Z) := by
  have hZ1 : 1 ≤ Z := by omega
  obtain ⟨r, A, rfl, hb⟩ := h
  have h1 := costE_le_of_leafB (enc r A) hZ1 e (leafB_enc hZ hb e hs) hn
  have h2 := size_enc_le hb
  calc costE (enc r A) e ≤ _ := h1
    _ ≤ _ := by gcongr

theorem Ok.setSc {Z : ℕ} {fr : Frame} (h : Ok Z fr) {x : ℕ} (hx : x < 12) {v : ℤ}
    (hv : |v| ≤ Z) : Ok Z (fr.setSc x v) := by
  obtain ⟨r, A, rfl, hb⟩ := h
  exact ⟨r.set x v, A, setSc_enc r A hx v, hb.set x hv⟩

theorem Ok.setAr {Z : ℕ} {fr : Frame} (h : Ok Z fr) {B : List ℤ} (hB : ∀ v ∈ B, |v| ≤ Z)
    (hl : B.length ≤ 4) : Ok Z (fr.setAr 0 B) := by
  obtain ⟨r, A, rfl, hb⟩ := h
  exact ⟨r, B, setAr_enc r A B, hb.setA hB hl⟩

/-! ### Specification rules for `Ok` frames -/

section Rules

variable {Z : ℕ} {procs : List Stmt}

theorem specA {P Q : Frame → Prop} {x : ℕ} {e : Expr} (hZ : 4 ≤ Z) (hx : x < 12)
    (hc : Small e) (hn : e.nodes ≤ 64)
    (h : ∀ fr, P fr → Ok Z fr ∧ |evalE fr e| ≤ Z ∧ Q (fr.setSc x (evalE fr e))) :
    Spec procs (.assign x e) P Q (Cs Z) (Fb Z) := by
  apply spec_assign
  intro fr hfr
  obtain ⟨hB, hv, hQ⟩ := h fr hfr
  have hB' := hB.setSc hx hv
  have := hB.cost hZ e hc hn
  have := hB.size_le
  exact ⟨hQ, by have := Fb_le_Cs Z; omega, hB.size_le, hB'.size_le⟩

theorem specPush {P Q : Frame → Prop} {e : Expr} (hZ : 4 ≤ Z) (hc : Small e)
    (hn : e.nodes ≤ 64)
    (h : ∀ fr, P fr → Ok Z fr ∧ |evalE fr e| ≤ Z ∧ (fr.getAr 0).length < 4 ∧
      Q (fr.setAr 0 (fr.getAr 0 ++ [evalE fr e]))) :
    Spec procs (.push 0 e) P Q (Cs Z) (Fb Z) := by
  apply spec_push
  intro fr hfr
  obtain ⟨hB, hv, hl, hQ⟩ := h fr hfr
  have hB' : Ok Z (fr.setAr 0 (fr.getAr 0 ++ [evalE fr e])) := by
    obtain ⟨r, A, hfe, hb⟩ := id hB
    have hgA : fr.getAr 0 = A := by rw [hfe, getAr_enc, if_pos rfl]
    rw [hgA] at hl ⊢
    refine hB.setAr (B := A ++ [evalE fr e]) ?_ (by simp; omega)
    intro v hv'
    rw [List.mem_append] at hv'
    rcases hv' with h' | h'
    · exact hb.2.1 v h'
    · simp at h'; rw [h']; exact hv
  have := hB.cost hZ e hc hn
  have := hB.size_le
  exact ⟨hQ, by have := Fb_le_Cs Z; omega, hB.size_le, hB'.size_le⟩

theorem specClear {P Q : Frame → Prop}
    (h : ∀ fr, P fr → Ok Z fr ∧ Q (fr.setAr 0 [])) :
    Spec procs (.clear 0) P Q (Cs Z) (Fb Z) := by
  apply spec_clear
  intro fr hfr
  obtain ⟨hB, hQ⟩ := h fr hfr
  have hB' : Ok Z (fr.setAr 0 []) := hB.setAr (by simp) (by simp)
  exact ⟨hQ, by unfold Cs; have := hB.size_le; omega, hB.size_le, hB'.size_le⟩

theorem specIte {P Q : Frame → Prop} {c : Expr} {s t : Stmt} {Tb : ℕ} (hZ : 4 ≤ Z)
    (hc : Small c) (hn : c.nodes ≤ 64) (hP : ∀ fr, P fr → Ok Z fr)
    (hs : Spec procs s (fun fr => P fr ∧ evalE fr c ≠ 0) Q Tb (Fb Z))
    (ht : Spec procs t (fun fr => P fr ∧ evalE fr c = 0) Q Tb (Fb Z)) :
    Spec procs (.ite c s t) P Q (Cs Z + Tb) (Fb Z) := by
  apply spec_ite _ hs ht
  intro fr hfr
  have hB := hP fr hfr
  have := hB.cost hZ c hc hn
  have := hB.size_le
  exact ⟨by have := Fb_le_Cs Z; omega, this⟩

theorem specSeq {s t : Stmt} {P R Q : Frame → Prop} {T₁ T₂ : ℕ}
    (h₁ : Spec procs s P R T₁ (Fb Z)) (h₂ : Spec procs t R Q T₂ (Fb Z)) :
    Spec procs (.seq s t) P Q (T₁ + T₂) (Fb Z) := by
  have := spec_seq h₁ h₂; rwa [max_self] at this

end Rules

end IntegerFactorization.LG
