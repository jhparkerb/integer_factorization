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
    have hgA : fr.getAr 0 = A := by rw [hfe, getAr_enc, ite_eq_left rfl]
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

/-! ### The program -/

abbrev V (x : ℕ) : Expr := .var x
abbrev C (z : ℤ) : Expr := .const z

/-- `x_a² + x_b²`. -/
def nsqE (a b : ℕ) : Expr := .add (.mul (V a) (V a)) (.mul (V b) (V b))

/-- Swap the two vectors. -/
def swapS : Stmt :=
  .seq (.assign 11 (V 0)) (.seq (.assign 0 (V 2)) (.seq (.assign 2 (V 11))
    (.seq (.assign 11 (V 1)) (.seq (.assign 1 (V 3)) (.assign 3 (V 11))))))

/-- Initialisation: order the two vectors by norm. -/
def initS : Stmt :=
  .seq (.assign 4 (nsqE 0 1)) (.seq (.assign 5 (nsqE 2 3))
    (.seq (.ite (.lt (V 5) (V 4)) swapS .skip) (.assign 10 (C 0))))

/-- Compute the size reduction `w₂ - k w₁` and its norm. -/
def passS : Stmt :=
  .seq (.assign 4 (nsqE 0 1)) (.seq (.assign 6 (.add (.mul (V 0) (V 2)) (.mul (V 1) (V 3))))
    (.seq (.assign 7 (.div (.add (.mul (C 2) (V 6)) (V 4)) (.mul (C 2) (V 4))))
      (.seq (.assign 8 (.sub (V 2) (.mul (V 7) (V 0))))
        (.seq (.assign 9 (.sub (V 3) (.mul (V 7) (V 1)))) (.assign 5 (nsqE 8 9))))))

/-- Stop test: `n₁ ≤ nn` or `nn = 0`. -/
def stopC : Expr := .add (.lt (V 4) (.add (V 5) (C 1))) (.eq (V 5) (C 0))

/-- One pass of the loop. -/
def bodyS : Stmt :=
  .seq passS (.ite stopC
    (.seq (.assign 2 (V 8)) (.seq (.assign 3 (V 9)) (.assign 10 (C 1))))
    (.seq (.assign 2 (V 0)) (.seq (.assign 3 (V 1))
      (.seq (.assign 0 (V 8)) (.assign 1 (V 9))))))

/-- Output the pair. -/
def outS : Stmt :=
  .seq (.clear 0) (.seq (.push 0 (V 0)) (.seq (.push 0 (V 1))
    (.seq (.push 0 (V 2)) (.push 0 (V 3)))))

/-- The whole procedure: scalars `[x₁, y₁, x₂, y₂]`; output `[v₁.1, v₁.2, v₂.1, v₂.2]` in
array `0`. -/
def lgS : Stmt :=
  .seq (.seq (.assign 11 (C 0)) (.clear 0))
    (.seq initS (.seq (.while (.eq (V 10) (C 0)) bodyS) outS))

/-- The program. -/
def lgProg : Prog := ⟨[lgS], 0⟩

/-! ### Invariants -/

/-- Registers `0..3` hold `w₁, w₂`. -/
def Reg (r : R) (w₁ w₂ : ℤ × ℤ) : Prop :=
  r.r0 = w₁.1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₂.1 ∧ r.r3 = w₂.2

/-- Loop state: `w₁ ≠ 0`, `‖w₁‖² ≤ ‖w₂‖² ≤ 2 S₀²`. -/
def Live (S₀ : ℕ) (w₁ w₂ : ℤ × ℤ) : Prop :=
  w₁ ≠ 0 ∧ nsq w₁ ≤ nsq w₂ ∧ nsq w₂ ≤ 2 * (S₀ : ℤ) ^ 2

/-- Value bound for all registers. -/
def Zb (S₀ : ℕ) : ℕ := 1000 * S₀ ^ 6

theorem abs_le_of_nsq {S₀ : ℕ} {w : ℤ × ℤ} (h : nsq w ≤ 2 * (S₀ : ℤ) ^ 2) :
    |w.1| ≤ 2 * S₀ ∧ |w.2| ≤ 2 * S₀ := by
  have h1 : 0 ≤ w.1 ^ 2 := sq_nonneg _
  have h2 : 0 ≤ w.2 ^ 2 := sq_nonneg _
  unfold nsq at h
  constructor <;> apply abs_le_of_sq_le_sq _ (by positivity) <;> nlinarith

theorem abs_ip_le (w₁ w₂ : ℤ × ℤ) : |ip w₁ w₂| ≤ nsq w₁ + nsq w₂ := by
  unfold ip nsq
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (w₁.1 + w₂.1), sq_nonneg (w₁.1 - w₂.1),
    sq_nonneg (w₁.2 + w₂.2), sq_nonneg (w₁.2 - w₂.2)]

theorem abs_round_le {S₀ : ℕ} {w₁ w₂ : ℤ × ℤ} (hl : Live S₀ w₁ w₂) :
    |roundDiv (ip w₁ w₂) (nsq w₁)| ≤ 10 * (S₀ : ℤ) ^ 2 := by
  have h1 := abs_ip_le w₁ w₂
  have h2 := hl.2.1
  have h3 := hl.2.2
  have hn := nsq_nonneg w₁
  unfold roundDiv
  refine (Int.abs_ediv_le_abs _ _).trans ?_
  have := abs_add_le (2 * ip w₁ w₂) (nsq w₁)
  rw [abs_mul, abs_two, abs_of_nonneg hn] at this
  nlinarith

theorem abs_red_le {S₀ : ℕ} (hS : 1 ≤ S₀) {w₁ w₂ : ℤ × ℤ} (hl : Live S₀ w₁ w₂) :
    |(sizeReduce w₁ w₂).1| ≤ 22 * (S₀ : ℤ) ^ 3 ∧ |(sizeReduce w₁ w₂).2| ≤ 22 * (S₀ : ℤ) ^ 3 := by
  have hk := abs_round_le hl
  have e1 := abs_le_of_nsq (w := w₁) (by have := hl.2.1; have := hl.2.2; linarith)
  have e2 := abs_le_of_nsq hl.2.2
  have hS' : (1 : ℤ) ≤ S₀ := by exact_mod_cast hS
  have p2 : (S₀ : ℤ) ≤ (S₀ : ℤ) ^ 3 := by nlinarith
  simp only [sizeReduce, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  constructor
  · calc |w₂.1 - roundDiv (ip w₁ w₂) (nsq w₁) * w₁.1|
        ≤ |w₂.1| + |roundDiv (ip w₁ w₂) (nsq w₁)| * |w₁.1| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul]
      _ ≤ 2 * S₀ + 10 * (S₀ : ℤ) ^ 2 * (2 * S₀) := by
          exact add_le_add e2.1 (mul_le_mul hk e1.1 (abs_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith
  · calc |w₂.2 - roundDiv (ip w₁ w₂) (nsq w₁) * w₁.2|
        ≤ |w₂.2| + |roundDiv (ip w₁ w₂) (nsq w₁)| * |w₁.2| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul]
      _ ≤ 2 * S₀ + 10 * (S₀ : ℤ) ^ 2 * (2 * S₀) := by
          exact add_le_add e2.2 (mul_le_mul hk e1.2 (abs_nonneg _) (by positivity))
      _ ≤ _ := by nlinarith

theorem nsq_red_le {S₀ : ℕ} (hS : 1 ≤ S₀) {w₁ w₂ : ℤ × ℤ} (hl : Live S₀ w₁ w₂) :
    nsq (sizeReduce w₁ w₂) ≤ 968 * (S₀ : ℤ) ^ 6 := by
  obtain ⟨h1, h2⟩ := abs_red_le hS hl
  unfold nsq
  have a1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
  have a2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
  nlinarith

/-! ### Register-level rules -/

/-- Frames `enc r []` with bounded registers satisfying `Φ`. -/
def Pr (Z : ℕ) (Φ : R → Prop) : Frame → Prop := fun fr => ∃ r, fr = enc r [] ∧ Bd Z r [] ∧ Φ r

section RegRules

variable {Z : ℕ} {procs : List Stmt}

theorem specAR {Φ Ψ : R → Prop} {x : ℕ} {e : Expr} (hZ : 4 ≤ Z) (hx : x < 12) (hc : Small e)
    (hn : e.nodes ≤ 64)
    (h : ∀ r, Bd Z r [] → Φ r → |evalE (enc r []) e| ≤ Z ∧
      Ψ (r.set x (evalE (enc r []) e))) :
    Spec procs (.assign x e) (Pr Z Φ) (Pr Z Ψ) (Cs Z) (Fb Z) := by
  apply specA hZ hx hc hn
  rintro fr ⟨r, rfl, hb, hr⟩
  obtain ⟨hv, hΨ⟩ := h r hb hr
  exact ⟨⟨r, [], rfl, hb⟩, hv, r.set x _, by rw [setSc_enc r [] hx], hb.set x hv, hΨ⟩

theorem specIteR {Φ Ψ : R → Prop} {c : Expr} {s t : Stmt} {Tb : ℕ} (hZ : 4 ≤ Z)
    (hc : Small c) (hn : c.nodes ≤ 64)
    (hs : Spec procs s (Pr Z fun r => Φ r ∧ evalE (enc r []) c ≠ 0) (Pr Z Ψ) Tb (Fb Z))
    (ht : Spec procs t (Pr Z fun r => Φ r ∧ evalE (enc r []) c = 0) (Pr Z Ψ) Tb (Fb Z)) :
    Spec procs (.ite c s t) (Pr Z Φ) (Pr Z Ψ) (Cs Z + Tb) (Fb Z) := by
  apply specIte hZ hc hn (fun fr ⟨r, hfr, hb, _⟩ => ⟨r, [], hfr, hb⟩)
  · refine hs.mono ?_ (fun _ h => h) le_rfl le_rfl
    rintro fr ⟨⟨r, rfl, hb, hr⟩, hne⟩
    exact ⟨r, rfl, hb, hr, hne⟩
  · refine ht.mono ?_ (fun _ h => h) le_rfl le_rfl
    rintro fr ⟨⟨r, rfl, hb, hr⟩, hne⟩
    exact ⟨r, rfl, hb, hr, hne⟩

end RegRules

/-! ### One pass -/

section Pass

variable {S₀ : ℕ} {procs : List Stmt}

theorem Zb_ge (hS : 2 ≤ S₀) : 4 ≤ Zb S₀ := by
  unfold Zb
  have : 1 ≤ S₀ ^ 6 := Nat.one_le_pow _ _ (by omega)
  omega

theorem Zb_ge_pow (hS : 2 ≤ S₀) {m : ℕ} (hm : m ≤ 6) : S₀ ^ m ≤ Zb S₀ := by
  unfold Zb
  have : S₀ ^ m ≤ S₀ ^ 6 := Nat.pow_le_pow_right (by omega) hm
  omega

/-- After `passS`: registers `4..9` hold the pass data. -/
def PassOut (w₁ w₂ : ℤ × ℤ) (r : R) : Prop :=
  Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r5 = nsq (sizeReduce w₁ w₂) ∧
    r.r8 = (sizeReduce w₁ w₂).1 ∧ r.r9 = (sizeReduce w₁ w₂).2

theorem Zb_int (S₀ : ℕ) : ((Zb S₀ : ℕ) : ℤ) = 1000 * (S₀ : ℤ) ^ 6 := by
  unfold Zb; push_cast; ring

theorem live_bd (hS : 2 ≤ S₀) {w₁ w₂ : ℤ × ℤ} (hl : Live S₀ w₁ w₂) :
    |nsq w₁| ≤ Zb S₀ ∧ |ip w₁ w₂| ≤ Zb S₀ ∧ |roundDiv (ip w₁ w₂) (nsq w₁)| ≤ Zb S₀ ∧
    |(sizeReduce w₁ w₂).1| ≤ Zb S₀ ∧ |(sizeReduce w₁ w₂).2| ≤ Zb S₀ ∧
    |nsq (sizeReduce w₁ w₂)| ≤ Zb S₀ := by
  have hS1 : (2 : ℤ) ≤ S₀ := by exact_mod_cast hS
  have p2 : (S₀ : ℤ) ^ 2 ≤ (S₀ : ℤ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p3 : (S₀ : ℤ) ^ 3 ≤ (S₀ : ℤ) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have p0 : (0 : ℤ) ≤ (S₀ : ℤ) ^ 2 := by positivity
  have hk := abs_round_le hl
  obtain ⟨hr1, hr2⟩ := abs_red_le (by omega) hl
  have hn := nsq_red_le (by omega) hl
  have hn1 := nsq_nonneg w₁
  have hn2 := nsq_nonneg (sizeReduce w₁ w₂)
  have hip := abs_ip_le w₁ w₂
  have h12 := hl.2.1
  have h22 := hl.2.2
  rw [Zb_int]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg hn1]; linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · rw [abs_of_nonneg hn2]; linarith

theorem passS_spec (hS : 2 ≤ S₀) {w₁ w₂ : ℤ × ℤ} (hl : Live S₀ w₁ w₂) :
    Spec procs passS (Pr (Zb S₀) fun r => Reg r w₁ w₂ ∧ r.r10 = 0)
      (Pr (Zb S₀) (PassOut w₁ w₂)) (Cs (Zb S₀) + (Cs (Zb S₀) + (Cs (Zb S₀) + (Cs (Zb S₀) +
        (Cs (Zb S₀) + Cs (Zb S₀)))))) (Fb (Zb S₀)) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := live_bd hS hl
  have hZ := Zb_ge hS
  unfold passS
  have s1 := specAR (procs := procs) (Z := Zb S₀) (x := 4) (e := nsqE 0 1)
    (Φ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0)
    (Ψ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁) hZ (by norm_num)
    (by simp [nsqE, Small]) (by simp [nsqE, Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3⟩, h10⟩
      have e : evalE (enc r []) (nsqE 0 1) = nsq w₁ := by
        simp [nsqE, evalE, getSc_enc, R.get, h0, h1, nsq, sq]
      rw [e]
      refine ⟨b1, ?_⟩
      simp [R.set, Reg, h0, h1, h2, h3, h10])
  have s2 := specAR (procs := procs) (Z := Zb S₀) (x := 6)
    (e := .add (.mul (V 0) (V 2)) (.mul (V 1) (V 3)))
    (Φ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁)
    (Ψ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r6 = ip w₁ w₂) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3⟩, h10, h4⟩
      have e : evalE (enc r []) (.add (.mul (V 0) (V 2)) (.mul (V 1) (V 3))) = ip w₁ w₂ := by
        simp [evalE, getSc_enc, R.get, h0, h1, h2, h3, ip]
      rw [e]
      refine ⟨b2, ?_⟩
      simp [R.set, Reg, h0, h1, h2, h3, h10, h4])
  have s3 := specAR (procs := procs) (Z := Zb S₀) (x := 7)
    (e := .div (.add (.mul (C 2) (V 6)) (V 4)) (.mul (C 2) (V 4)))
    (Φ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r6 = ip w₁ w₂)
    (Ψ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r6 = ip w₁ w₂ ∧
      r.r7 = roundDiv (ip w₁ w₂) (nsq w₁)) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3⟩, h10, h4, h6⟩
      have e : evalE (enc r []) (.div (.add (.mul (C 2) (V 6)) (V 4)) (.mul (C 2) (V 4))) =
          roundDiv (ip w₁ w₂) (nsq w₁) := by
        simp [evalE, getSc_enc, R.get, h4, h6, roundDiv]
      rw [e]
      refine ⟨b3, ?_⟩
      simp [R.set, Reg, h0, h1, h2, h3, h10, h4, h6])
  have s4 := specAR (procs := procs) (Z := Zb S₀) (x := 8) (e := .sub (V 2) (.mul (V 7) (V 0)))
    (Φ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r6 = ip w₁ w₂ ∧
      r.r7 = roundDiv (ip w₁ w₂) (nsq w₁))
    (Ψ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r6 = ip w₁ w₂ ∧
      r.r7 = roundDiv (ip w₁ w₂) (nsq w₁) ∧ r.r8 = (sizeReduce w₁ w₂).1) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3⟩, h10, h4, h6, h7⟩
      have e : evalE (enc r []) (.sub (V 2) (.mul (V 7) (V 0))) = (sizeReduce w₁ w₂).1 := by
        simp [evalE, getSc_enc, R.get, h0, h2, h7, sizeReduce]
      rw [e]
      refine ⟨b4, ?_⟩
      simp [R.set, Reg, h0, h1, h2, h3, h10, h4, h6, h7])
  have s5 := specAR (procs := procs) (Z := Zb S₀) (x := 9) (e := .sub (V 3) (.mul (V 7) (V 1)))
    (Φ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r6 = ip w₁ w₂ ∧
      r.r7 = roundDiv (ip w₁ w₂) (nsq w₁) ∧ r.r8 = (sizeReduce w₁ w₂).1)
    (Ψ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r6 = ip w₁ w₂ ∧
      r.r7 = roundDiv (ip w₁ w₂) (nsq w₁) ∧ r.r8 = (sizeReduce w₁ w₂).1 ∧
      r.r9 = (sizeReduce w₁ w₂).2) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3⟩, h10, h4, h6, h7, h8⟩
      have e : evalE (enc r []) (.sub (V 3) (.mul (V 7) (V 1))) = (sizeReduce w₁ w₂).2 := by
        simp [evalE, getSc_enc, R.get, h1, h3, h7, sizeReduce]
      rw [e]
      refine ⟨b5, ?_⟩
      simp [R.set, Reg, h0, h1, h2, h3, h10, h4, h6, h7, h8])
  have s6 := specAR (procs := procs) (Z := Zb S₀) (x := 5) (e := nsqE 8 9)
    (Φ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r6 = ip w₁ w₂ ∧
      r.r7 = roundDiv (ip w₁ w₂) (nsq w₁) ∧ r.r8 = (sizeReduce w₁ w₂).1 ∧
      r.r9 = (sizeReduce w₁ w₂).2)
    (Ψ := PassOut w₁ w₂) hZ (by norm_num)
    (by simp [nsqE, Small]) (by simp [nsqE, Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3⟩, h10, h4, h6, h7, h8, h9⟩
      have e : evalE (enc r []) (nsqE 8 9) = nsq (sizeReduce w₁ w₂) := by
        simp [nsqE, evalE, getSc_enc, R.get, h8, h9, nsq, sq]
      rw [e]
      refine ⟨b6, ?_⟩
      simp [R.set, PassOut, Reg, h0, h1, h2, h3, h10, h4, h8, h9])
  exact specSeq s1 (specSeq s2 (specSeq s3 (specSeq s4 (specSeq s5 s6))))

/-- After a pass: the loop stops (with `w₂ := red`) or continues with `(red, w₁)`. -/
def Post (w₁ w₂ : ℤ × ℤ) (r : R) : Prop :=
  (¬ LgCont w₁ w₂ ∧ r.r10 = 1 ∧ Reg r w₁ (sizeReduce w₁ w₂)) ∨
  (LgCont w₁ w₂ ∧ r.r10 = 0 ∧ Reg r (sizeReduce w₁ w₂) w₁)

theorem stop_val {w₁ w₂ : ℤ × ℤ} (hw : w₁ ≠ 0) {r : R} (h4 : r.r4 = nsq w₁)
    (h5 : r.r5 = nsq (sizeReduce w₁ w₂)) :
    evalE (enc r []) stopC ≠ 0 ↔ ¬ LgCont w₁ w₂ := by
  have hp := nsq_pos_of_ne hw
  have hz : nsq (sizeReduce w₁ w₂) = 0 ↔ sizeReduce w₁ w₂ = 0 := nsq_eq_zero
  simp only [stopC, evalE, getSc_enc, R.get, h4, h5, LgCont]
  by_cases a : nsq w₁ ≤ nsq (sizeReduce w₁ w₂)
  · have : nsq w₁ < nsq (sizeReduce w₁ w₂) + 1 := by omega
    have hnz : nsq (sizeReduce w₁ w₂) ≠ 0 := by omega
    simp [this, a, hnz]
  · push Not at a
    have : ¬ nsq w₁ < nsq (sizeReduce w₁ w₂) + 1 := by omega
    by_cases b : sizeReduce w₁ w₂ = 0
    · have e0 : nsq (sizeReduce w₁ w₂) = 0 := hz.2 b
      rw [e0]
      simp [b]
      split_ifs <;> omega
    · have : nsq (sizeReduce w₁ w₂) ≠ 0 := fun h => b (hz.1 h)
      simp [*]

theorem live_entry (hS : 2 ≤ S₀) {w₁ w₂ : ℤ × ℤ} (hl : Live S₀ w₁ w₂) :
    |w₁.1| ≤ Zb S₀ ∧ |w₁.2| ≤ Zb S₀ := by
  obtain ⟨e1, e2⟩ := abs_le_of_nsq (w := w₁) (hl.2.1.trans hl.2.2)
  have h1 : (S₀ : ℤ) ≤ (S₀ : ℤ) ^ 6 := by
    have : (2 : ℤ) ≤ S₀ := by exact_mod_cast hS
    calc (S₀ : ℤ) = (S₀ : ℤ) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : (0 : ℤ) ≤ (S₀ : ℤ) := by positivity
  rw [Zb_int]
  constructor <;> nlinarith

theorem stopBranch_spec (hS : 2 ≤ S₀) {w₁ w₂ : ℤ × ℤ} (hl : Live S₀ w₁ w₂) :
    Spec procs (.seq (.assign 2 (V 8)) (.seq (.assign 3 (V 9)) (.assign 10 (C 1))))
      (Pr (Zb S₀) fun r => PassOut w₁ w₂ r ∧ evalE (enc r []) stopC ≠ 0)
      (Pr (Zb S₀) (Post w₁ w₂)) (Cs (Zb S₀) + (Cs (Zb S₀) + Cs (Zb S₀))) (Fb (Zb S₀)) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := live_bd hS hl
  have hZ := Zb_ge hS
  have hZ1 : (1 : ℤ) ≤ Zb S₀ := by exact_mod_cast (by omega : 1 ≤ Zb S₀)
  have s1 := specAR (procs := procs) (Z := Zb S₀) (x := 2) (e := V 8)
    (Φ := fun r => PassOut w₁ w₂ r ∧ evalE (enc r []) stopC ≠ 0)
    (Ψ := fun r => (r.r0 = w₁.1 ∧ r.r1 = w₁.2 ∧ r.r2 = (sizeReduce w₁ w₂).1 ∧
      r.r9 = (sizeReduce w₁ w₂).2 ∧ r.r10 = 0) ∧ ¬ LgCont w₁ w₂) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨⟨h0, h1, h2, h3⟩, h10, h4, h5, h8, h9⟩, hc⟩
      have hn := (stop_val hl.1 h4 h5).1 hc
      simp only [evalE, getSc_enc, R.get, h8]
      refine ⟨b4, ?_⟩
      simp [R.set, h0, h1, h9, h10, hn])
  have s2 := specAR (procs := procs) (Z := Zb S₀) (x := 3) (e := V 9)
    (Φ := fun r => (r.r0 = w₁.1 ∧ r.r1 = w₁.2 ∧ r.r2 = (sizeReduce w₁ w₂).1 ∧
      r.r9 = (sizeReduce w₁ w₂).2 ∧ r.r10 = 0) ∧ ¬ LgCont w₁ w₂)
    (Ψ := fun r => (r.r0 = w₁.1 ∧ r.r1 = w₁.2 ∧ r.r2 = (sizeReduce w₁ w₂).1 ∧
      r.r3 = (sizeReduce w₁ w₂).2 ∧ r.r10 = 0) ∧ ¬ LgCont w₁ w₂) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h9, h10⟩, hn⟩
      simp only [evalE, getSc_enc, R.get, h9]
      refine ⟨b5, ?_⟩
      simp [R.set, h0, h1, h2, h9, h10, hn])
  have s3 := specAR (procs := procs) (Z := Zb S₀) (x := 10) (e := C 1)
    (Φ := fun r => (r.r0 = w₁.1 ∧ r.r1 = w₁.2 ∧ r.r2 = (sizeReduce w₁ w₂).1 ∧
      r.r3 = (sizeReduce w₁ w₂).2 ∧ r.r10 = 0) ∧ ¬ LgCont w₁ w₂)
    (Ψ := Post w₁ w₂) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3, h10⟩, hn⟩
      simp only [evalE]
      refine ⟨by simpa using hZ1, ?_⟩
      left
      simp [R.set, Reg, h0, h1, h2, h3, hn])
  exact specSeq s1 (specSeq s2 s3)

theorem contBranch_spec (hS : 2 ≤ S₀) {w₁ w₂ : ℤ × ℤ} (hl : Live S₀ w₁ w₂) :
    Spec procs (.seq (.assign 2 (V 0)) (.seq (.assign 3 (V 1))
      (.seq (.assign 0 (V 8)) (.assign 1 (V 9)))))
      (Pr (Zb S₀) fun r => PassOut w₁ w₂ r ∧ evalE (enc r []) stopC = 0)
      (Pr (Zb S₀) (Post w₁ w₂))
      (Cs (Zb S₀) + (Cs (Zb S₀) + (Cs (Zb S₀) + Cs (Zb S₀)))) (Fb (Zb S₀)) := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := live_bd hS hl
  obtain ⟨e1, e2⟩ := live_entry hS hl
  have hZ := Zb_ge hS
  have s1 := specAR (procs := procs) (Z := Zb S₀) (x := 2) (e := V 0)
    (Φ := fun r => PassOut w₁ w₂ r ∧ evalE (enc r []) stopC = 0)
    (Ψ := fun r => (r.r0 = w₁.1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₁.1 ∧ r.r8 = (sizeReduce w₁ w₂).1 ∧
      r.r9 = (sizeReduce w₁ w₂).2 ∧ r.r10 = 0) ∧ LgCont w₁ w₂) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨⟨h0, h1, h2, h3⟩, h10, h4, h5, h8, h9⟩, hc⟩
      have hn : LgCont w₁ w₂ := by
        by_contra hnc
        exact (stop_val hl.1 h4 h5).2 hnc hc
      simp only [evalE, getSc_enc, R.get, h0]
      refine ⟨e1, ?_⟩
      simp [R.set, h0, h1, h8, h9, h10, hn])
  have s2 := specAR (procs := procs) (Z := Zb S₀) (x := 3) (e := V 1)
    (Φ := fun r => (r.r0 = w₁.1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₁.1 ∧ r.r8 = (sizeReduce w₁ w₂).1 ∧
      r.r9 = (sizeReduce w₁ w₂).2 ∧ r.r10 = 0) ∧ LgCont w₁ w₂)
    (Ψ := fun r => (r.r0 = w₁.1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₁.1 ∧ r.r3 = w₁.2 ∧
      r.r8 = (sizeReduce w₁ w₂).1 ∧ r.r9 = (sizeReduce w₁ w₂).2 ∧ r.r10 = 0) ∧ LgCont w₁ w₂)
    hZ (by norm_num) (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h8, h9, h10⟩, hn⟩
      simp only [evalE, getSc_enc, R.get, h1]
      refine ⟨e2, ?_⟩
      simp [R.set, h0, h1, h2, h8, h9, h10, hn])
  have s3 := specAR (procs := procs) (Z := Zb S₀) (x := 0) (e := V 8)
    (Φ := fun r => (r.r0 = w₁.1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₁.1 ∧ r.r3 = w₁.2 ∧
      r.r8 = (sizeReduce w₁ w₂).1 ∧ r.r9 = (sizeReduce w₁ w₂).2 ∧ r.r10 = 0) ∧ LgCont w₁ w₂)
    (Ψ := fun r => (r.r0 = (sizeReduce w₁ w₂).1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₁.1 ∧ r.r3 = w₁.2 ∧
      r.r9 = (sizeReduce w₁ w₂).2 ∧ r.r10 = 0) ∧ LgCont w₁ w₂)
    hZ (by norm_num) (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3, h8, h9, h10⟩, hn⟩
      simp only [evalE, getSc_enc, R.get, h8]
      refine ⟨b4, ?_⟩
      simp [R.set, h1, h2, h3, h9, h10, hn])
  have s4 := specAR (procs := procs) (Z := Zb S₀) (x := 1) (e := V 9)
    (Φ := fun r => (r.r0 = (sizeReduce w₁ w₂).1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₁.1 ∧ r.r3 = w₁.2 ∧
      r.r9 = (sizeReduce w₁ w₂).2 ∧ r.r10 = 0) ∧ LgCont w₁ w₂)
    (Ψ := Post w₁ w₂)
    hZ (by norm_num) (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3, h9, h10⟩, hn⟩
      simp only [evalE, getSc_enc, R.get, h9]
      refine ⟨b5, ?_⟩
      right
      simp [R.set, Reg, h0, h2, h3, h9, h10, hn])
  exact specSeq s1 (specSeq s2 (specSeq s3 s4))

/-- Time of one pass. -/
def Tbody (Z : ℕ) : ℕ := 11 * Cs Z

theorem bodyS_spec (hS : 2 ≤ S₀) {w₁ w₂ : ℤ × ℤ} (hl : Live S₀ w₁ w₂) :
    Spec procs bodyS (Pr (Zb S₀) fun r => Reg r w₁ w₂ ∧ r.r10 = 0)
      (Pr (Zb S₀) (Post w₁ w₂)) (Tbody (Zb S₀)) (Fb (Zb S₀)) := by
  have hZ := Zb_ge hS
  have hite := specIteR (procs := procs) (Z := Zb S₀) (Φ := PassOut w₁ w₂) (Ψ := Post w₁ w₂)
    (c := stopC) (s := .seq (.assign 2 (V 8)) (.seq (.assign 3 (V 9)) (.assign 10 (C 1))))
    (t := .seq (.assign 2 (V 0)) (.seq (.assign 3 (V 1))
      (.seq (.assign 0 (V 8)) (.assign 1 (V 9))))) (Tb := 4 * Cs (Zb S₀)) hZ
    (by simp [stopC, Small]) (by simp [stopC, Expr.nodes])
    ((stopBranch_spec hS hl).mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl)
    ((contBranch_spec hS hl).mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl)
  have := specSeq (passS_spec hS hl) hite
  exact this.mono (fun _ h => h) (fun _ h => h) (by unfold Tbody; omega) le_rfl

/-! ### The loop -/

/-- Loop condition. -/
def condL : Expr := .eq (V 10) (C 0)

/-- Loop invariant: at most `k` more passes. -/
def LI (S₀ : ℕ) (R₀ : (ℤ × ℤ) × (ℤ × ℤ)) (k : ℕ) : Frame → Prop :=
  Pr (Zb S₀) fun r =>
    (r.r10 = 0 ∧ ∃ w₁ w₂, Reg r w₁ w₂ ∧ Live S₀ w₁ w₂ ∧ lagrangeGaussAux w₁ w₂ = R₀ ∧
      lgIter w₁ w₂ ≤ k) ∨ (r.r10 = 1 ∧ Reg r R₀.1 R₀.2)

theorem condL_val (r : R) : evalE (enc r []) condL = if r.r10 = 0 then 1 else 0 := by
  simp [condL, evalE, getSc_enc, R.get]

theorem loopBody (hS : 2 ≤ S₀) (R₀ : (ℤ × ℤ) × (ℤ × ℤ)) (k : ℕ) :
    Spec procs bodyS (fun fr => LI S₀ R₀ (k + 1) fr ∧ evalE fr condL ≠ 0) (LI S₀ R₀ k)
      (Tbody (Zb S₀)) (Fb (Zb S₀)) := by
  have key : ∀ w : (ℤ × ℤ) × (ℤ × ℤ),
      Spec procs bodyS (fun fr => (Live S₀ w.1 w.2 ∧ lagrangeGaussAux w.1 w.2 = R₀ ∧
        lgIter w.1 w.2 ≤ k + 1) ∧ Pr (Zb S₀) (fun r => Reg r w.1 w.2 ∧ r.r10 = 0) fr)
        (LI S₀ R₀ k) (Tbody (Zb S₀)) (Fb (Zb S₀)) := by
    intro w
    refine Spec.pure_pre (φ := Live S₀ w.1 w.2 ∧ lagrangeGaussAux w.1 w.2 = R₀ ∧
      lgIter w.1 w.2 ≤ k + 1) (fun fr h => h.1) (fun ⟨hl, haux, hit⟩ => ?_)
    refine (bodyS_spec hS hl).mono (fun fr h => h.2) ?_ le_rfl le_rfl
    rintro fr ⟨r, rfl, hb, hp⟩
    refine ⟨r, rfl, hb, ?_⟩
    rcases hp with ⟨hnc, h10, hreg⟩ | ⟨hc, h10, hreg⟩
    · right
      refine ⟨h10, ?_⟩
      rw [aux_of_not_cont hl.1 hnc] at haux
      rw [← haux]; exact hreg
    · left
      refine ⟨h10, sizeReduce w.1 w.2, w.1, hreg, ⟨hc.2, hc.1.le, hl.2.1.trans hl.2.2⟩, ?_, ?_⟩
      · rw [aux_of_cont hl.1 hc] at haux; exact haux
      · rw [lgIter_of_cont hl.1 hc] at hit; omega
  have := Spec.of_forall key
  refine this.mono ?_ (fun _ h => h) le_rfl le_rfl
  rintro fr ⟨⟨r, rfl, hb, hr⟩, hne⟩
  rw [condL_val] at hne
  rcases hr with ⟨h10, w₁, w₂, hreg, hl, haux, hit⟩ | ⟨h10, _⟩
  · exact ⟨(w₁, w₂), ⟨hl, haux, hit⟩, r, rfl, hb, hreg, h10⟩
  · simp [h10] at hne

theorem loop_spec (hS : 2 ≤ S₀) (R₀ : (ℤ × ℤ) × (ℤ × ℤ)) (k : ℕ) :
    Spec procs (.while condL bodyS) (LI S₀ R₀ k)
      (Pr (Zb S₀) fun r => r.r10 = 1 ∧ Reg r R₀.1 R₀.2)
      (k * (Cs (Zb S₀) + Tbody (Zb S₀)) + Cs (Zb S₀)) (Fb (Zb S₀)) := by
  have hZ := Zb_ge hS
  apply spec_while (LI S₀ R₀) _ (Tb := Tbody (Zb S₀)) (Tc := Cs (Zb S₀)) (S := Fb (Zb S₀))
    _ _ (loopBody hS R₀) _ k
  · rintro fr ⟨r, rfl, hb, hr⟩
    rw [condL_val]
    rcases hr with ⟨h10, w₁, w₂, hreg, hl, haux, hit⟩ | ⟨h10, _⟩
    · have := lgIter_pos (w₂ := w₂) hl.1
      omega
    · simp [h10]
  · rintro k fr ⟨r, rfl, hb, hr⟩ hc
    rw [condL_val] at hc
    rcases hr with ⟨h10, w₁, w₂, hreg, hl, haux, hit⟩ | ⟨h10, hreg⟩
    · simp [h10] at hc
    · exact ⟨r, rfl, hb, h10, hreg⟩
  · intro k fr hfr
    obtain ⟨r, rfl, hb, -⟩ := hfr
    have hok : Ok (Zb S₀) (enc r []) := ⟨r, [], rfl, hb⟩
    have := hok.cost hZ condL (by simp [condL, Small]) (by simp [condL, Expr.nodes])
    have := hok.size_le
    exact ⟨by have := Fb_le_Cs (Zb S₀); omega, hok.size_le⟩

/-! ### Initialisation -/

/-- Entries of the pair are at most `S₀`. -/
def Ent (S₀ : ℕ) (w₁ w₂ : ℤ × ℤ) : Prop :=
  |w₁.1| ≤ S₀ ∧ |w₁.2| ≤ S₀ ∧ |w₂.1| ≤ S₀ ∧ |w₂.2| ≤ S₀

theorem S0_le_Zb (hS : 2 ≤ S₀) : S₀ ≤ Zb S₀ := by
  have := Zb_ge_pow hS (m := 1) (by norm_num)
  simpa using this

theorem swapS_spec (hS : 2 ≤ S₀) {w₁ w₂ : ℤ × ℤ} (he : Ent S₀ w₁ w₂) :
    Spec procs swapS (Pr (Zb S₀) fun r => Reg r w₁ w₂ ∧ r.r10 = 0)
      (Pr (Zb S₀) fun r => Reg r w₂ w₁ ∧ r.r10 = 0)
      (Cs (Zb S₀) + (Cs (Zb S₀) + (Cs (Zb S₀) + (Cs (Zb S₀) + (Cs (Zb S₀) + Cs (Zb S₀))))))
      (Fb (Zb S₀)) := by
  have hZ := Zb_ge hS
  have hle : (S₀ : ℤ) ≤ Zb S₀ := by exact_mod_cast S0_le_Zb hS
  obtain ⟨e1, e2, e3, e4⟩ := he
  have s1 := specAR (procs := procs) (Z := Zb S₀) (x := 11) (e := V 0)
    (Φ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0)
    (Ψ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r11 = w₁.1) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3⟩, h10⟩
      simp only [evalE, getSc_enc, R.get, h0]
      refine ⟨by linarith, ?_⟩
      simp [R.set, Reg, h0, h1, h2, h3, h10])
  have s2 := specAR (procs := procs) (Z := Zb S₀) (x := 0) (e := V 2)
    (Φ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r11 = w₁.1)
    (Ψ := fun r => r.r0 = w₂.1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₂.1 ∧ r.r3 = w₂.2 ∧ r.r10 = 0 ∧
      r.r11 = w₁.1) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3⟩, h10, h11⟩
      simp only [evalE, getSc_enc, R.get, h2]
      refine ⟨by linarith, ?_⟩
      simp [R.set, h1, h2, h3, h10, h11])
  have s3 := specAR (procs := procs) (Z := Zb S₀) (x := 2) (e := V 11)
    (Φ := fun r => r.r0 = w₂.1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₂.1 ∧ r.r3 = w₂.2 ∧ r.r10 = 0 ∧
      r.r11 = w₁.1)
    (Ψ := fun r => r.r0 = w₂.1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₁.1 ∧ r.r3 = w₂.2 ∧ r.r10 = 0) hZ
    (by norm_num) (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨h0, h1, h2, h3, h10, h11⟩
      simp only [evalE, getSc_enc, R.get, h11]
      refine ⟨by linarith, ?_⟩
      simp [R.set, h0, h1, h3, h10])
  have s4 := specAR (procs := procs) (Z := Zb S₀) (x := 11) (e := V 1)
    (Φ := fun r => r.r0 = w₂.1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₁.1 ∧ r.r3 = w₂.2 ∧ r.r10 = 0)
    (Ψ := fun r => r.r0 = w₂.1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₁.1 ∧ r.r3 = w₂.2 ∧ r.r10 = 0 ∧
      r.r11 = w₁.2) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨h0, h1, h2, h3, h10⟩
      simp only [evalE, getSc_enc, R.get, h1]
      refine ⟨by linarith, ?_⟩
      simp [R.set, h0, h1, h2, h3, h10])
  have s5 := specAR (procs := procs) (Z := Zb S₀) (x := 1) (e := V 3)
    (Φ := fun r => r.r0 = w₂.1 ∧ r.r1 = w₁.2 ∧ r.r2 = w₁.1 ∧ r.r3 = w₂.2 ∧ r.r10 = 0 ∧
      r.r11 = w₁.2)
    (Ψ := fun r => r.r0 = w₂.1 ∧ r.r1 = w₂.2 ∧ r.r2 = w₁.1 ∧ r.r3 = w₂.2 ∧ r.r10 = 0 ∧
      r.r11 = w₁.2) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨h0, h1, h2, h3, h10, h11⟩
      simp only [evalE, getSc_enc, R.get, h3]
      refine ⟨by linarith, ?_⟩
      simp [R.set, h0, h2, h3, h10, h11])
  have s6 := specAR (procs := procs) (Z := Zb S₀) (x := 3) (e := V 11)
    (Φ := fun r => r.r0 = w₂.1 ∧ r.r1 = w₂.2 ∧ r.r2 = w₁.1 ∧ r.r3 = w₂.2 ∧ r.r10 = 0 ∧
      r.r11 = w₁.2)
    (Ψ := fun r => Reg r w₂ w₁ ∧ r.r10 = 0) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨h0, h1, h2, h3, h10, h11⟩
      simp only [evalE, getSc_enc, R.get, h11]
      refine ⟨by linarith, ?_⟩
      simp [R.set, Reg, h0, h1, h2, h10])
  have := specSeq s1 (specSeq s2 (specSeq s3 (specSeq s4 (specSeq s5 s6))))
  exact this.mono (fun fr ⟨r, h, hb, h2⟩ => ⟨r, h, hb, h2⟩) (fun _ h => h) le_rfl le_rfl

/-- The two vectors ordered by norm (as in `lagrangeGauss`). -/
def ord (w₁ w₂ : ℤ × ℤ) : (ℤ × ℤ) × (ℤ × ℤ) := if nsq w₂ < nsq w₁ then (w₂, w₁) else (w₁, w₂)

theorem initS_spec (hS : 2 ≤ S₀) {w₁ w₂ : ℤ × ℤ} (he : Ent S₀ w₁ w₂) :
    Spec procs initS (Pr (Zb S₀) fun r => Reg r w₁ w₂ ∧ r.r10 = 0)
      (Pr (Zb S₀) fun r => Reg r (ord w₁ w₂).1 (ord w₁ w₂).2 ∧ r.r10 = 0)
      (Cs (Zb S₀) + (Cs (Zb S₀) + ((Cs (Zb S₀) + 6 * Cs (Zb S₀)) + Cs (Zb S₀))))
      (Fb (Zb S₀)) := by
  have hZ := Zb_ge hS
  have hle : (S₀ : ℤ) ≤ Zb S₀ := by exact_mod_cast S0_le_Zb hS
  have hZ1 : (1 : ℤ) ≤ Zb S₀ := by exact_mod_cast (by omega : 1 ≤ Zb S₀)
  have hnb : ∀ w : ℤ × ℤ, |w.1| ≤ S₀ → |w.2| ≤ S₀ → |nsq w| ≤ Zb S₀ := by
    intro w h1 h2
    have p2 : (S₀ : ℤ) ^ 2 ≤ (S₀ : ℤ) ^ 6 := pow_le_pow_right₀ (by omega) (by norm_num)
    have a1 := sq_le_sq' (abs_le.1 h1).1 (abs_le.1 h1).2
    have a2 := sq_le_sq' (abs_le.1 h2).1 (abs_le.1 h2).2
    rw [abs_of_nonneg (nsq_nonneg w), Zb_int]
    unfold nsq
    nlinarith
  obtain ⟨e1, e2, e3, e4⟩ := he
  have s1 := specAR (procs := procs) (Z := Zb S₀) (x := 4) (e := nsqE 0 1)
    (Φ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0)
    (Ψ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁) hZ (by norm_num)
    (by simp [nsqE, Small]) (by simp [nsqE, Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3⟩, h10⟩
      have e : evalE (enc r []) (nsqE 0 1) = nsq w₁ := by
        simp [nsqE, evalE, getSc_enc, R.get, h0, h1, nsq, sq]
      rw [e]
      exact ⟨hnb _ e1 e2, by simp [R.set, Reg, h0, h1, h2, h3, h10]⟩)
  have s2 := specAR (procs := procs) (Z := Zb S₀) (x := 5) (e := nsqE 2 3)
    (Φ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁)
    (Ψ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r5 = nsq w₂) hZ (by norm_num)
    (by simp [nsqE, Small]) (by simp [nsqE, Expr.nodes]) (by
      rintro r hb ⟨⟨h0, h1, h2, h3⟩, h10, h4⟩
      have e : evalE (enc r []) (nsqE 2 3) = nsq w₂ := by
        simp [nsqE, evalE, getSc_enc, R.get, h2, h3, nsq, sq]
      rw [e]
      exact ⟨hnb _ e3 e4, by simp [R.set, Reg, h0, h1, h2, h3, h10, h4]⟩)
  have hcond : ∀ r : R, r.r4 = nsq w₁ → r.r5 = nsq w₂ →
      (evalE (enc r []) (.lt (V 5) (V 4)) ≠ 0 ↔ nsq w₂ < nsq w₁) := by
    intro r h4 h5
    simp [evalE, getSc_enc, R.get, h4, h5]
  have sw := swapS_spec (procs := procs) hS (w₁ := w₁) (w₂ := w₂) ⟨e1, e2, e3, e4⟩
  have sk : Spec procs .skip
      (Pr (Zb S₀) fun r => (Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r5 = nsq w₂) ∧
        evalE (enc r []) (.lt (V 5) (V 4)) = 0)
      (Pr (Zb S₀) fun r => Reg r (ord w₁ w₂).1 (ord w₁ w₂).2 ∧ r.r10 = 0) (Fb (Zb S₀) + 1)
      (Fb (Zb S₀)) := by
    have := spec_skip (procs := procs)
      (P := Pr (Zb S₀) fun r => (Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r5 = nsq w₂) ∧
        evalE (enc r []) (.lt (V 5) (V 4)) = 0) (S := Fb (Zb S₀))
      (by rintro fr ⟨r, rfl, hb, -⟩; exact size_enc_le hb)
    refine this.mono (fun _ h => h) ?_ le_rfl le_rfl
    rintro fr ⟨r, rfl, hb, ⟨⟨hreg, h10, h4, h5⟩, hc0⟩⟩
    have : ¬ nsq w₂ < nsq w₁ := fun h => by
      have := (hcond r h4 h5).2 h; exact this hc0
    refine ⟨r, rfl, hb, ?_, h10⟩
    simp only [ord, ite_eq_right this]; exact hreg
  have s3 := specIteR (procs := procs) (Z := Zb S₀)
    (Φ := fun r => Reg r w₁ w₂ ∧ r.r10 = 0 ∧ r.r4 = nsq w₁ ∧ r.r5 = nsq w₂)
    (Ψ := fun r => Reg r (ord w₁ w₂).1 (ord w₁ w₂).2 ∧ r.r10 = 0)
    (c := .lt (V 5) (V 4)) (s := swapS) (t := .skip) (Tb := 6 * Cs (Zb S₀)) hZ
    (by simp [Small]) (by simp [Expr.nodes])
    (by
      refine Spec.pure_pre (φ := nsq w₂ < nsq w₁)
        (fun fr ⟨r, hfr, hb, ⟨⟨_, _, h4, h5⟩, hc⟩⟩ => (hcond r h4 h5).1 hc) (fun hlt => ?_)
      refine (sw.mono ?_ ?_ le_rfl le_rfl).mono (fun _ h => h) (fun _ h => h) (by omega) le_rfl
      · rintro fr ⟨r, rfl, hb, ⟨⟨hreg, h10, h4, h5⟩, hc⟩⟩
        exact ⟨r, rfl, hb, hreg, h10⟩
      · rintro fr ⟨r, rfl, hb, hreg, h10⟩
        refine ⟨r, rfl, hb, ?_, h10⟩
        simp only [ord, ite_eq_left hlt]; exact hreg)
    (sk.mono (fun _ h => h) (fun _ h => h) (by unfold Cs; omega) le_rfl)
  have s4 := specAR (procs := procs) (Z := Zb S₀) (x := 10) (e := C 0)
    (Φ := fun r => Reg r (ord w₁ w₂).1 (ord w₁ w₂).2 ∧ r.r10 = 0)
    (Ψ := fun r => Reg r (ord w₁ w₂).1 (ord w₁ w₂).2 ∧ r.r10 = 0) hZ (by norm_num)
    (by simp [Small]) (by simp [Expr.nodes]) (by
      rintro r hb ⟨hreg, h10⟩
      simp only [evalE]
      exact ⟨by simp, by simp [R.set, Reg] at hreg ⊢; simp [hreg]⟩)
  exact specSeq s1 (specSeq s2 (specSeq s3 s4))

/-- Initial registers. -/
def r₀ (a b c d : ℤ) : R := ⟨a, b, c, d, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem listSize_le_Z {Z : ℕ} {l : List ℤ} (h : ∀ z ∈ l, |z| ≤ Z) :
    Frame.listSize l ≤ l.length * (Nat.size Z + 1) + 1 :=
  Frame.listSize_le l _ (fun z hz => bitlen_le_size (h z hz))

theorem pre_spec (hS : 2 ≤ S₀) {a b c d : ℤ} (he : Ent S₀ (a, b) (c, d)) :
    Spec procs (.seq (.assign 11 (C 0)) (.clear 0)) (fun fr => fr = ⟨[a, b, c, d], []⟩)
      (Pr (Zb S₀) fun r => Reg r (a, b) (c, d) ∧ r.r10 = 0) (Cs (Zb S₀) + Cs (Zb S₀))
      (Fb (Zb S₀)) := by
  have hle : (S₀ : ℤ) ≤ Zb S₀ := by exact_mod_cast S0_le_Zb hS
  have hZ := Zb_ge hS
  obtain ⟨e1, e2, e3, e4⟩ := he
  simp only at e1 e2 e3 e4
  have hb0 : Bd (Zb S₀) (r₀ a b c d) [] := by
    refine ⟨fun x => ?_, by simp, by simp⟩
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | x <;>
      simp [R.get, r₀] <;> linarith
  have hL : ∀ z ∈ (r₀ a b c d).toList, |z| ≤ Zb S₀ := by
    intro z hz
    obtain ⟨x, rfl⟩ := mem_toList hz
    exact hb0.1 x
  have hL0 := listSize_le_Z hL
  have hL4 : ∀ z ∈ [a, b, c, d], |z| ≤ Zb S₀ := by
    intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> linarith
  have hL1 := listSize_le_Z hL4
  have f1 : (⟨[a, b, c, d], []⟩ : Frame).setSc 11 (evalE ⟨[a, b, c, d], []⟩ (C 0)) =
      ⟨(r₀ a b c d).toList, []⟩ := by
    simp [Frame.setSc, setPad, evalE, r₀, R.toList]
  have h1 := spec_assign (procs := procs) (x := 11) (e := C 0)
    (P := fun fr => fr = ⟨[a, b, c, d], []⟩)
    (Q := fun fr => fr = ⟨(r₀ a b c d).toList, []⟩) (T := Cs (Zb S₀)) (S := Fb (Zb S₀)) (by
      rintro fr rfl
      refine ⟨f1, ?_, ?_, ?_⟩
      · have : (⟨[a, b, c, d], []⟩ : Frame).size ≤ Fb (Zb S₀) := by
          unfold Frame.size Fb; simp only [List.map_nil, List.sum_nil]
          simp only [List.length_cons, List.length_nil] at hL1
          omega
        simp only [costE, bitlen, Int.natAbs_zero, Nat.size_zero]
        unfold Cs; omega
      · unfold Frame.size Fb; simp only [List.map_nil, List.sum_nil]
        simp only [List.length_cons, List.length_nil] at hL1
        omega
      · rw [f1]
        unfold Frame.size Fb; simp only [List.map_nil, List.sum_nil]
        have h3 : (r₀ a b c d).toList.length = 12 := rfl
        rw [h3] at hL0
        omega)
  have f2 : (⟨(r₀ a b c d).toList, []⟩ : Frame).setAr 0 [] = enc (r₀ a b c d) [] := by
    simp [Frame.setAr, setPad, enc]
  have h2 := spec_clear (procs := procs) (arr := 0)
    (P := fun fr => fr = ⟨(r₀ a b c d).toList, []⟩)
    (Q := Pr (Zb S₀) fun r => Reg r (a, b) (c, d) ∧ r.r10 = 0)
    (T := Cs (Zb S₀)) (S := Fb (Zb S₀)) (by
      rintro fr rfl
      rw [f2]
      have hs : (⟨(r₀ a b c d).toList, []⟩ : Frame).size ≤ Fb (Zb S₀) := by
        unfold Frame.size Fb; simp only [List.map_nil, List.sum_nil]
        have h3 : (r₀ a b c d).toList.length = 12 := rfl
        rw [h3] at hL0
        omega
      have hs2 := size_enc_le hb0
      refine ⟨⟨r₀ a b c d, rfl, hb0, ?_, rfl⟩, ?_, hs, hs2⟩
      · simp [Reg, r₀]
      · unfold Cs; omega)
  have := spec_seq h1 h2
  simpa using this

/-! ### Output -/

/-- Frames with output list `A` and registers `0..3` equal to `R₀`. -/
def Pq (S₀ : ℕ) (R₀ : (ℤ × ℤ) × (ℤ × ℤ)) (A : List ℤ) : Frame → Prop := fun fr =>
  ∃ r, fr = enc r A ∧ Bd (Zb S₀) r A ∧ Reg r R₀.1 R₀.2

theorem pushStep (hS : 2 ≤ S₀) (R₀ : (ℤ × ℤ) × (ℤ × ℤ)) {i : ℕ} {v : ℤ} (A : List ℤ)
    (hlen : A.length < 4) (hv : ∀ r : R, Reg r R₀.1 R₀.2 → r.get i = v) :
    Spec procs (.push 0 (V i)) (Pq S₀ R₀ A) (Pq S₀ R₀ (A ++ [v])) (Cs (Zb S₀)) (Fb (Zb S₀)) := by
  apply specPush (Zb_ge hS) (by simp [Small]) (by simp [Expr.nodes])
  rintro fr ⟨r, rfl, hb, hreg⟩
  have ev : evalE (enc r A) (V i) = v := by simp [evalE, getSc_enc, hv r hreg]
  have hvb : |v| ≤ Zb S₀ := by rw [← hv r hreg]; exact hb.1 i
  have hgA : (enc r A).getAr 0 = A := by rw [getAr_enc, ite_eq_left rfl]
  rw [hgA, ev]
  refine ⟨⟨r, A, rfl, hb⟩, hvb, hlen, ?_⟩
  rw [setAr_enc]
  refine ⟨r, rfl, hb.setA ?_ (by simp; omega), hreg⟩
  intro z hz
  rw [List.mem_append] at hz
  rcases hz with hz | hz
  · exact hb.2.1 z hz
  · simp at hz; rw [hz]; exact hvb

theorem outS_spec (hS : 2 ≤ S₀) (R₀ : (ℤ × ℤ) × (ℤ × ℤ)) :
    Spec procs outS (Pr (Zb S₀) fun r => r.r10 = 1 ∧ Reg r R₀.1 R₀.2)
      (fun fr => fr.getAr 0 = [R₀.1.1, R₀.1.2, R₀.2.1, R₀.2.2])
      (Cs (Zb S₀) + (Cs (Zb S₀) + (Cs (Zb S₀) + (Cs (Zb S₀) + Cs (Zb S₀))))) (Fb (Zb S₀)) := by
  have c0 := specClear (procs := procs) (Z := Zb S₀)
    (P := Pr (Zb S₀) fun r => r.r10 = 1 ∧ Reg r R₀.1 R₀.2) (Q := Pq S₀ R₀ []) (by
      rintro fr ⟨r, rfl, hb, h10, hreg⟩
      refine ⟨⟨r, [], rfl, hb⟩, r, ?_, hb, hreg⟩
      rw [setAr_enc])
  have p0 := pushStep (procs := procs) hS R₀ (i := 0) (v := R₀.1.1) [] (by simp)
    (fun r h => by simp [R.get, h.1])
  have p1 := pushStep (procs := procs) hS R₀ (i := 1) (v := R₀.1.2) [R₀.1.1] (by simp)
    (fun r h => by simp [R.get, h.2.1])
  have p2 := pushStep (procs := procs) hS R₀ (i := 2) (v := R₀.2.1) [R₀.1.1, R₀.1.2] (by simp)
    (fun r h => by simp [R.get, h.2.2.1])
  have p3 := pushStep (procs := procs) hS R₀ (i := 3) (v := R₀.2.2) [R₀.1.1, R₀.1.2, R₀.2.1]
    (by simp) (fun r h => by simp [R.get, h.2.2.2])
  have := specSeq c0 (specSeq p0 (specSeq p1 (specSeq p2 p3)))
  refine this.mono (fun _ h => h) ?_ le_rfl le_rfl
  rintro fr ⟨r, rfl, hb, hreg⟩
  simp [getAr_enc]

/-! ### The whole procedure -/

theorem lagrangeGauss_eq_ord (w₁ w₂ : ℤ × ℤ) :
    lagrangeGauss w₁ w₂ = lagrangeGaussAux (ord w₁ w₂).1 (ord w₁ w₂).2 := by
  unfold lagrangeGauss ord
  by_cases h : nsq w₂ < nsq w₁
  · rw [ite_eq_right (by omega), ite_eq_left h]
  · rw [ite_eq_left (by omega), ite_eq_right h]

theorem ord_live {w₁ w₂ : ℤ × ℤ} (h1 : w₁ ≠ 0) (h2 : w₂ ≠ 0) (he : Ent S₀ w₁ w₂) :
    Live S₀ (ord w₁ w₂).1 (ord w₁ w₂).2 := by
  obtain ⟨e1, e2, e3, e4⟩ := he
  have b1 : nsq w₁ ≤ 2 * (S₀ : ℤ) ^ 2 := by
    have a1 := sq_le_sq' (abs_le.1 e1).1 (abs_le.1 e1).2
    have a2 := sq_le_sq' (abs_le.1 e2).1 (abs_le.1 e2).2
    unfold nsq; nlinarith
  have b2 : nsq w₂ ≤ 2 * (S₀ : ℤ) ^ 2 := by
    have a1 := sq_le_sq' (abs_le.1 e3).1 (abs_le.1 e3).2
    have a2 := sq_le_sq' (abs_le.1 e4).1 (abs_le.1 e4).2
    unfold nsq; nlinarith
  unfold ord
  by_cases h : nsq w₂ < nsq w₁
  · rw [ite_eq_left h]; exact ⟨h2, h.le, b1⟩
  · rw [ite_eq_right h]; exact ⟨h1, not_lt.1 h, b2⟩

/-- Pass bound. -/
def K0 (S₀ : ℕ) : ℕ := 2 * Nat.size (2 * S₀ ^ 2) + 1

/-- Time of `initS; loop; outS`. -/
def Tmid (S₀ : ℕ) : ℕ :=
  (Cs (Zb S₀) + (Cs (Zb S₀) + ((Cs (Zb S₀) + 6 * Cs (Zb S₀)) +
    Cs (Zb S₀)))) + ((K0 S₀ * (Cs (Zb S₀) + Tbody (Zb S₀)) + Cs (Zb S₀)) +
    (Cs (Zb S₀) + (Cs (Zb S₀) + (Cs (Zb S₀) + (Cs (Zb S₀) + Cs (Zb S₀))))))

/-- Total time. -/
def Tlg (S₀ : ℕ) : ℕ := (Cs (Zb S₀) + Cs (Zb S₀)) + Tmid S₀

theorem lgS_spec (hS : 2 ≤ S₀) {a b c d : ℤ} (he : Ent S₀ (a, b) (c, d))
    (hdet : det2 (a, b) (c, d) ≠ 0) :
    Spec procs lgS (fun fr => fr = ⟨[a, b, c, d], []⟩)
      (fun fr => fr.getAr 0 = (let rr := lagrangeGauss (a, b) (c, d)
        [rr.1.1, rr.1.2, rr.2.1, rr.2.2])) (Tlg S₀) (Fb (Zb S₀)) := by
  have h1 : (a, b) ≠ 0 := by rintro h; apply hdet; simp at h; simp [det2, h.1, h.2]
  have h2 : (c, d) ≠ 0 := by rintro h; apply hdet; simp at h; simp [det2, h.1, h.2]
  have hlive := ord_live h1 h2 he
  have hmid : Spec procs (.seq initS (.seq (.while condL bodyS) outS))
      (Pr (Zb S₀) fun r => Reg r (a, b) (c, d) ∧ r.r10 = 0)
      (fun fr => fr.getAr 0 = (let rr := lagrangeGauss (a, b) (c, d)
        [rr.1.1, rr.1.2, rr.2.1, rr.2.2])) (Tmid S₀) (Fb (Zb S₀)) := by
    have hi := initS_spec (procs := procs) hS he
    have hl := loop_spec (procs := procs) hS (lagrangeGauss (a, b) (c, d)) (K0 S₀)
    have ho := outS_spec (procs := procs) hS (lagrangeGauss (a, b) (c, d))
    refine (specSeq (hi.mono (fun _ h => h) ?_ le_rfl le_rfl) (specSeq hl ho)).mono
      (fun _ h => h) (fun _ h => h) (by unfold Tmid; omega) le_rfl
    rintro fr ⟨r, rfl, hb, hreg, h10⟩
    refine ⟨r, rfl, hb, Or.inl ⟨h10, (ord (a, b) (c, d)).1, (ord (a, b) (c, d)).2, hreg, hlive,
      (lagrangeGauss_eq_ord _ _).symm, ?_⟩⟩
    have := lgIter_le (nsq (ord (a, b) (c, d)).1).toNat (ord (a, b) (c, d)).1
      (ord (a, b) (c, d)).2 rfl hlive.1 hlive.2.1
    have hm : (nsq (ord (a, b) (c, d)).1).toNat ≤ 2 * S₀ ^ 2 := by
      rw [Int.toNat_le]
      push_cast
      exact hlive.2.1.trans hlive.2.2
    have := Nat.size_le_size hm
    unfold K0; omega
  have hp := pre_spec (procs := procs) hS he
  exact (specSeq hp hmid).mono (fun _ h => h) (fun _ h => h) (by unfold Tlg; omega) le_rfl

end Pass

/-! ### From `Spec` to `runFr` -/

theorem spec_runFr {p : Prog} {P Q : Frame → Prop} {T S : ℕ}
    (h : Spec p.procs (p.procs.getD p.main .skip) P Q T S) {fr : Frame} (hP : P fr)
    (ω : ℕ → Bool) :
    ∃ r, p.runFr fr ω = some r ∧ ∃ fr' : Frame, r.out = fr'.getAr 0 ∧ Q fr' ∧ r.time ≤ T ∧
      r.space ≤ S := by
  obtain ⟨o, ⟨f, he⟩, -, hq, ht, hs⟩ := h ω 0 fr hP
  generalize hs0 : p.procs.getD p.main .skip = s0 at he
  have key : ∀ fuel, p.runFuelFr fr ω fuel = (exec p.procs ω fuel s0 fr 0).map
      (fun o => (⟨o.fr.getAr 0, o.time, o.space⟩ : Result)) := by
    intro fuel; rw [← hs0]; rfl
  have hH : p.HaltsFr fr ω := ⟨f, by rw [key, he]; rfl⟩
  have hr : p.runFr fr ω = p.runFuelFr fr ω (Nat.find hH) := by
    simp [Prog.runFr, hH]
  obtain ⟨o0, ho0⟩ : ∃ o0, exec p.procs ω (Nat.find hH) s0 fr 0 = some o0 := by
    have := Nat.find_spec hH
    rw [key] at this
    cases hx : exec p.procs ω (Nat.find hH) s0 fr 0 with
    | none => simp [hx] at this
    | some o0 => exact ⟨o0, rfl⟩
  have hoo : o0 = o := by
    have h1 := exec_mono p.procs ω _ ho0
      (Nat.find_min' hH (by rw [key, he]; rfl) : Nat.find hH ≤ f)
    rw [he] at h1
    exact (Option.some.inj h1).symm
  subst hoo
  refine ⟨⟨o0.fr.getAr 0, o0.time, o0.space⟩, ?_, o0.fr, rfl, hq, ht, hs⟩
  rw [hr, key, ho0]
  rfl

/-! ### Real bounds -/

theorem size_Zb_le (S₀ : ℕ) : Nat.size (Zb S₀) ≤ 6 * Nat.size S₀ + 10 := by
  rw [Nat.size_le]
  have h1 : S₀ < 2 ^ Nat.size S₀ := Nat.lt_size_self S₀
  have h2 : S₀ ^ 6 < (2 ^ Nat.size S₀) ^ 6 := Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : (2 ^ Nat.size S₀) ^ 6 = 2 ^ (6 * Nat.size S₀) := by rw [← pow_mul]; ring_nf
  rw [h3] at h2
  have h4 : 2 ^ (6 * Nat.size S₀ + 10) = 1024 * 2 ^ (6 * Nat.size S₀) := by
    rw [pow_add]; ring
  unfold Zb
  rw [h4]
  omega

theorem wordW_Zb_le (S₀ : ℕ) : wordW (Zb S₀) ≤ 64 * (6 * Nat.size S₀ + 10) + 1 := by
  unfold wordW
  have hz : Zb S₀ + 1 ≤ 2 ^ (6 * Nat.size S₀ + 10) := Nat.size_le.1 (size_Zb_le S₀)
  have : (Zb S₀ + 1) ^ 64 ≤ 2 ^ (64 * (6 * Nat.size S₀ + 10)) := by
    calc (Zb S₀ + 1) ^ 64 ≤ (2 ^ (6 * Nat.size S₀ + 10)) ^ 64 := Nat.pow_le_pow_left hz 64
      _ = _ := by rw [← pow_mul, mul_comm]
  have h2 : (Zb S₀ + 1) ^ 64 < 2 ^ (64 * (6 * Nat.size S₀ + 10) + 1) :=
    this.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  exact Nat.size_le.2 h2

theorem Cs_le {S₀ : ℕ} (hS : 2 ≤ S₀) : Cs (Zb S₀) ≤ 10 ^ 8 * Nat.size S₀ ^ 2 := by
  have hL : 2 ≤ Nat.size S₀ := by
    have : 2 ≤ Nat.size S₀ := Nat.lt_size.2 (by simpa using hS)
    exact this
  set L := Nat.size S₀
  have h1 := size_Zb_le S₀
  have h2 := wordW_Zb_le S₀
  unfold Cs Fb
  set W := wordW (Zb S₀)
  have hF : Nat.size (Zb S₀) ≤ 6 * L + 10 := h1
  have hW : W ≤ 384 * L + 641 := by omega
  have hq : (W + 1) ^ 2 ≤ (384 * L + 642) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

theorem Tlg_le {S₀ : ℕ} (hS : 2 ≤ S₀) : Tlg S₀ ≤ 10 ^ 11 * Nat.size S₀ ^ 3 := by
  have hL : 2 ≤ Nat.size S₀ := Nat.lt_size.2 (by simpa using hS)
  set L := Nat.size S₀
  have hC := Cs_le hS
  have hK : K0 S₀ ≤ 4 * L + 3 := by
    unfold K0
    have : Nat.size (2 * S₀ ^ 2) ≤ 2 * L + 1 := by
      rw [Nat.size_le]
      have h1 : S₀ < 2 ^ L := Nat.lt_size_self S₀
      have h2 : S₀ ^ 2 < (2 ^ L) ^ 2 := Nat.pow_lt_pow_left h1 (by norm_num)
      have h3 : (2 ^ L) ^ 2 = 2 ^ (2 * L) := by rw [← pow_mul]; ring_nf
      rw [h3] at h2
      have h4 : 2 ^ (2 * L + 1) = 2 * 2 ^ (2 * L) := by rw [pow_succ]; ring
      rw [h4]; omega
    omega
  have : Tlg S₀ ≤ Cs (Zb S₀) * (54 + 48 * L) := by
    unfold Tlg Tmid Tbody
    nlinarith [Nat.zero_le (Cs (Zb S₀)), Nat.mul_le_mul_left (Cs (Zb S₀)) hK]
  calc Tlg S₀ ≤ Cs (Zb S₀) * (54 + 48 * L) := this
    _ ≤ (10 ^ 8 * L ^ 2) * (54 + 48 * L) := Nat.mul_le_mul_right _ hC
    _ ≤ _ := by nlinarith [pow_pos (by omega : 0 < L) 3]

theorem Fb_le (S₀ : ℕ) : Fb (Zb S₀) ≤ 96 * Nat.size S₀ + 178 := by
  unfold Fb; have := size_Zb_le S₀; omega

/-- The Lagrange–Gauss program, run from the frame `⟨[w₁, w₂], []⟩`. -/
theorem lg_runFr (w₁ w₂ : ℤ × ℤ) (hdet : det2 w₁ w₂ ≠ 0) (ω : ℕ → Bool) :
    ∃ r, lgProg.runFr ⟨[w₁.1, w₁.2, w₂.1, w₂.2], []⟩ ω = some r ∧
      r.out = (let rr := lagrangeGauss w₁ w₂; [rr.1.1, rr.1.2, rr.2.1, rr.2.2]) ∧
      r.time ≤ 10 ^ 11 * Nat.size (2 + (w₁.1.natAbs + w₁.2.natAbs + w₂.1.natAbs +
        w₂.2.natAbs)) ^ 3 ∧
      r.space ≤ 96 * Nat.size (2 + (w₁.1.natAbs + w₁.2.natAbs + w₂.1.natAbs +
        w₂.2.natAbs)) + 178 := by
  set S₀ : ℕ := 2 + (w₁.1.natAbs + w₁.2.natAbs + w₂.1.natAbs + w₂.2.natAbs) with hS₀
  have hS : 2 ≤ S₀ := by omega
  have he : Ent S₀ w₁ w₂ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [Int.abs_eq_natAbs, hS₀]; omega)
  obtain ⟨r, hr, fr', hout, hq, ht, hs⟩ := spec_runFr (p := lgProg) (P := fun fr => fr =
    ⟨[w₁.1, w₁.2, w₂.1, w₂.2], []⟩) (lgS_spec (procs := [lgS]) hS (a := w₁.1) (b := w₁.2)
    (c := w₂.1) (d := w₂.2) he hdet) rfl ω
  refine ⟨r, hr, ?_, ht.trans (Tlg_le hS), hs.trans (Fb_le S₀)⟩
  rw [hout]; exact hq

end IntegerFactorization.LG
