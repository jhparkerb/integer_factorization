import IntegerFactorization.Lattice.LLLBound
import IntegerFactorization.Model.Hoare

/-!
# The integral LLL algorithm as a frame-local RAM program (T0.4b, part 7): the program

Scalars: `0 n, 1 m, 2 done, 3 j, 4 i, 5 l, 6 s, 7 u, 8 t, 9 d, 10 found, 11 fj, 12 fi, 13 fk,
14 r, 15 ii, 16 k`. Arrays: `0 B` (the basis, row-major, `n·m` entries), `1 T` (the integral
Gram–Schmidt table, row-major `n × n`, `T[j n + i] = U_i(b_j, b_i)` for `i ≤ j`, else `0`).

One iteration of the main loop recomputes `T` from scratch, scans for the first size violation
(rows ascending, columns descending), and either size-reduces, or scans for the first Lovász
violation and swaps, or stops. This is exactly `stepO`.
-/

namespace IntegerFactorization.LLL

open Model

namespace P

/-- Scalar. -/
abbrev V (x : ℕ) : Expr := .var x
/-- Constant. -/
abbrev C (z : ℤ) : Expr := .const z
/-- `a * (scalar w) + b`. -/
abbrev idx2 (a b : Expr) (w : ℕ) : Expr := .add (.mul a (.var w)) b
/-- `B[a m + b]`. -/
abbrev Bat (a b : Expr) : Expr := .get 0 (idx2 a b 1)
/-- `T[a n + b]`. -/
abbrev Tat (a b : Expr) : Expr := .get 1 (idx2 a b 0)

/-- `u := ⟪b_j, b_i⟫`. -/
def ipS : Stmt :=
  .seq (.assign 7 (C 0))
    (forS 6 (C 0) (V 1) (.assign 7 (.add (V 7) (.mul (Bat (V 3) (V 6)) (Bat (V 4) (V 6))))))

/-- One level of the fraction-free recurrence. -/
def lvBody : Stmt :=
  .seq (.assign 7 (.div (.sub (.mul (Tat (V 5) (V 5)) (V 7))
      (.mul (Tat (V 3) (V 5)) (Tat (V 4) (V 5)))) (V 9)))
    (.assign 9 (Tat (V 5) (V 5)))

/-- `u := U_i(b_j, b_i)` from `u = ⟪b_j, b_i⟫`. -/
def lvS : Stmt := .seq (.assign 9 (C 1)) (forS 5 (C 0) (V 4) lvBody)

/-- Compute and push table entry `(j, i)`. -/
def entS : Stmt :=
  .ite (.eq (.lt (V 3) (V 4)) (C 0)) (.seq ipS (.seq lvS (.push 1 (V 7)))) (.push 1 (C 0))

/-- Recompute the table. -/
def gsS : Stmt := .seq (.clear 1) (forS 3 (C 0) (V 0) (forS 4 (C 0) (V 0) entS))

/-- `t := |T[j n + i]|`. -/
def absS : Stmt :=
  .seq (.assign 8 (Tat (V 3) (V 4))) (.ite (.lt (V 8) (C 0)) (.assign 8 (.sub (C 0) (V 8))) .skip)

/-- Inspect position `(j, i)` with `i = j - 1 - ii`. -/
def svS : Stmt :=
  .seq (.assign 4 (.sub (.sub (V 3) (C 1)) (V 15)))
    (.seq absS
      (.ite (.mul (.eq (V 10) (C 0)) (.lt (Tat (V 4) (V 4)) (.mul (C 2) (V 8))))
        (.seq (.assign 10 (C 1)) (.seq (.assign 11 (V 3)) (.assign 12 (V 4)))) .skip))

/-- Scan for the first size violation. -/
def findS : Stmt := .seq (.assign 10 (C 0)) (forS 3 (C 0) (V 0) (forS 15 (C 0) (V 3) svS))

/-- Size reduction of row `fj` by row `fi`. -/
def redS : Stmt :=
  .seq (.assign 14 (.div (.add (.mul (C 2) (Tat (V 11) (V 12))) (Tat (V 12) (V 12)))
      (.mul (C 2) (Tat (V 12) (V 12)))))
    (forS 6 (C 0) (V 1)
      (.set 0 (idx2 (V 11) (V 6) 1) (.sub (Bat (V 11) (V 6)) (.mul (V 14) (Bat (V 12) (V 6))))))

/-- `d := d_k`. -/
def dkS : Stmt :=
  .ite (.eq (V 16) (C 0)) (.assign 9 (C 1))
      (.assign 9 (Tat (.sub (V 16) (C 1)) (.sub (V 16) (C 1))))

/-- The Lovász test at `k`. -/
def lvTest : Expr :=
  .lt (.mul (.mul (C 4) (V 9)) (Tat (.add (V 16) (C 1)) (.add (V 16) (C 1))))
    (.sub (.mul (C 3) (.mul (Tat (V 16) (V 16)) (Tat (V 16) (V 16))))
      (.mul (C 4) (.mul (Tat (.add (V 16) (C 1)) (V 16)) (Tat (.add (V 16) (C 1)) (V 16)))))

/-- Inspect `k`. -/
def lkS : Stmt :=
  .seq dkS (.ite (.mul (.eq (V 10) (C 0)) lvTest)
      (.seq (.assign 10 (C 1)) (.assign 13 (V 16))) .skip)

/-- Scan for the first Lovász violation. -/
def findLS : Stmt := .seq (.assign 10 (C 0)) (forS 16 (C 0) (.sub (V 0) (C 1)) lkS)

/-- Swap rows `fk` and `fk + 1`. -/
def swS : Stmt :=
  forS 6 (C 0) (V 1)
    (.seq (.assign 8 (Bat (V 13) (V 6)))
      (.seq (.set 0 (idx2 (V 13) (V 6) 1) (Bat (.add (V 13) (C 1)) (V 6)))
        (.set 0 (idx2 (.add (V 13) (C 1)) (V 6) 1) (V 8))))

/-- One LLL step. -/
def bodyS : Stmt :=
  .seq gsS (.seq findS (.ite (V 10) redS (.seq findLS (.ite (V 10) swS (.assign 2 (C 1))))))

/-- The LLL procedure: scalars `[n, m]`, array `0` = the basis; returns the reduced basis in
array `0`. -/
def lllS : Stmt :=
  .seq (.assign 16 (C 0)) (.seq (.clear 1)
      (.seq (.assign 2 (C 0)) (.while (.eq (V 2) (C 0)) bodyS)))

end P

/-! ### Frames of the procedure -/

/-- Row-major encoding of the first `n` rows. -/
def encB (n m : ℕ) (bz : ℕ → Fin m → ℤ) : List ℤ :=
  (List.range (n * m)).map fun p => if h : p % m < m then bz (p / m) ⟨p % m, h⟩ else 0

/-- Constants are small. -/
def _root_.IntegerFactorization.Model.Expr.SmallC : Expr → Prop
  | .const z => |z| ≤ 4
  | .var _ | .len _ => True
  | .get _ i => i.SmallC
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .eq a b => a.SmallC ∧ b.SmallC

/-- Shape and value bounds of the procedure's frames. -/
structure Base (n m Z : ℕ) (fr : Frame) : Prop where
  scl : fr.sc.length = 17
  arl : fr.ar.length = 2
  hn : fr.getSc 0 = n
  hm : fr.getSc 1 = m
  sb : ∀ x, |fr.getSc x| ≤ Z
  Bl : (fr.getAr 0).length = n * m
  Bb : ∀ v ∈ fr.getAr 0, |v| ≤ Z
  Tl : (fr.getAr 1).length ≤ n * n
  Tb : ∀ v ∈ fr.getAr 1, |v| ≤ Z

/-- Frame size bound. -/
def Fb (n m Z : ℕ) : ℕ := (17 + n * m + n * n + 3) * (Nat.size Z + 1)

/-- Cost bound for one atomic statement. -/
def Cs (n m Z : ℕ) : ℕ := 128 * ((wordW Z + 1) ^ 2 + Fb n m Z) + 2 * Fb n m Z + 2

/-- Admissible value bound. -/
def ZOk (n m Z : ℕ) : Prop := 4 ≤ Z ∧ n * m ≤ Z ∧ n * n ≤ Z

section BaseLemmas

variable {n m Z : ℕ} {fr : Frame}

theorem bitlen_le_size {z : ℤ} (h : |z| ≤ Z) : bitlen z ≤ Nat.size Z := by
  unfold bitlen
  apply Nat.size_le_size
  have : (z.natAbs : ℤ) ≤ Z := by rw [Int.natCast_natAbs]; exact h
  exact_mod_cast this

theorem Base.getAr_ge (hB : Base n m Z fr) {a : ℕ} (ha : 2 ≤ a) : fr.getAr a = [] := by
  unfold Frame.getAr; rw [List.getD_eq_default _ _ (by rw [hB.arl]; omega)]

theorem Base.ar_eq (hB : Base n m Z fr) : fr.ar = [fr.getAr 0, fr.getAr 1] := by
  have h := hB.arl
  match hfa : fr.ar, h with
  | [a, b], _ => simp [Frame.getAr, hfa]

theorem Base.size_le (hB : Base n m Z fr) : fr.size ≤ Fb n m Z := by
  have hbits : Frame.Bits (Nat.size Z) fr := by
    constructor
    · intro z hz
      obtain ⟨x, hx, rfl⟩ := List.getElem_of_mem hz
      have := hB.sb x
      simp only [Frame.getSc, List.getD_eq_getElem _ _ hx] at this
      exact bitlen_le_size this
    · intro l hl z hz
      rw [hB.ar_eq] at hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact bitlen_le_size (hB.Bb z hz)
      · exact bitlen_le_size (hB.Tb z hz)
  have := Frame.size_le_of_bits hbits
  rw [hB.scl, hB.ar_eq] at this
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
    List.length_nil, hB.Bl] at this
  unfold Fb
  have hT := hB.Tl
  calc fr.size ≤ _ := this
    _ ≤ (17 + n * m + n * n + 3) * (Nat.size Z + 1) := Nat.mul_le_mul_right _ (by omega)

theorem Base.leafB (hB : Base n m Z fr) (hZ : ZOk n m Z) :
    ∀ e : Expr, e.SmallC → e.LeafB fr Z := by
  intro e
  induction e with
  | const z => intro h; simp only [Expr.SmallC, Expr.LeafB] at *; have := hZ.1; omega
  | var x => intro _; exact hB.sb x
  | len a =>
    intro _
    simp only [Expr.LeafB]
    rcases Nat.lt_or_ge a 2 with h | h
    · interval_cases a
      · rw [hB.Bl]; exact hZ.2.1
      · exact hB.Tl.trans hZ.2.2
    · rw [hB.getAr_ge h]; simp
  | get a i ih =>
    intro h
    refine ⟨ih h, fun v hv => ?_⟩
    rcases Nat.lt_or_ge a 2 with ha | ha
    · interval_cases a
      · exact hB.Bb v hv
      · exact hB.Tb v hv
    · rw [hB.getAr_ge ha] at hv; simp at hv
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb
  | lt a b iha ihb | eq a b iha ihb =>
    intro h; exact ⟨iha h.1, ihb h.2⟩

theorem ZOk.one_le (hZ : ZOk n m Z) : 1 ≤ Z := by have := hZ.1; omega

theorem Base.cost (hB : Base n m Z fr) (hZ : ZOk n m Z) (e : Expr) (hc : e.SmallC)
    (hn : e.nodes ≤ 64) : costE fr e ≤ 64 * ((wordW Z + 1) ^ 2 + Fb n m Z) := by
  have h1 := costE_le_of_leafB fr hZ.one_le e (hB.leafB hZ e hc) hn
  have h2 := hB.size_le
  calc costE fr e ≤ _ := h1
    _ ≤ _ := by gcongr

theorem Base.setSc (hB : Base n m Z fr) {x : ℕ} (hx : x < 17) (h0 : x ≠ 0) (h1 : x ≠ 1)
    {v : ℤ} (hv : |v| ≤ Z) : Base n m Z (fr.setSc x v) where
  scl := by rw [Frame.sc_length_setSc _ (by rw [hB.scl]; exact hx)]; exact hB.scl
  arl := hB.arl
  hn := by simp [h0.symm, hB.hn]
  hm := by simp [h1.symm, hB.hm]
  sb := by intro y; simp only [Frame.getSc_setSc]; split_ifs; exact hv; exact hB.sb y
  Bl := hB.Bl
  Bb := hB.Bb
  Tl := hB.Tl
  Tb := hB.Tb

theorem Base.setB (hB : Base n m Z fr) {l : List ℤ} (hl : l.length = n * m)
    (hb : ∀ v ∈ l, |v| ≤ Z) : Base n m Z (fr.setAr 0 l) where
  scl := hB.scl
  arl := by simp [Frame.setAr, length_setPad, hB.arl]
  hn := hB.hn
  hm := hB.hm
  sb := hB.sb
  Bl := by simp [hl]
  Bb := by simpa using hb
  Tl := by simpa using hB.Tl
  Tb := by simpa using hB.Tb

theorem Base.setT (hB : Base n m Z fr) {l : List ℤ} (hl : l.length ≤ n * n)
    (hb : ∀ v ∈ l, |v| ≤ Z) : Base n m Z (fr.setAr 1 l) where
  scl := hB.scl
  arl := by simp [Frame.setAr, length_setPad, hB.arl]
  hn := hB.hn
  hm := hB.hm
  sb := hB.sb
  Bl := by simpa using hB.Bl
  Bb := by simpa using hB.Bb
  Tl := by simp [hl]
  Tb := by simpa using hb

end BaseLemmas

/-! ### Specification rules specialised to `Base` frames -/

section Rules

variable {n m Z : ℕ} {procs : List Stmt}

theorem Fb_le_Cs : Fb n m Z + 1 + 64 * ((wordW Z + 1) ^ 2 + Fb n m Z) ≤ Cs n m Z := by
  unfold Cs; nlinarith

theorem specA {P Q : Frame → Prop} {x : ℕ} {e : Expr} (hZ : ZOk n m Z) (hx : x < 17)
    (h0 : x ≠ 0) (h1 : x ≠ 1) (hc : e.SmallC) (hn : e.nodes ≤ 64)
    (h : ∀ fr, P fr → Base n m Z fr ∧ |evalE fr e| ≤ Z ∧ Q (fr.setSc x (evalE fr e))) :
    Spec procs (.assign x e) P Q (Cs n m Z) (Fb n m Z) := by
  apply spec_assign
  intro fr hfr
  obtain ⟨hB, hv, hQ⟩ := h fr hfr
  have hB' := hB.setSc hx h0 h1 hv
  have := hB.cost hZ e hc hn
  have := hB.size_le
  exact ⟨hQ, by have := Fb_le_Cs (n := n) (m := m) (Z := Z); omega, hB.size_le, hB'.size_le⟩

theorem specSetB {P Q : Frame → Prop} {ie e : Expr} (hZ : ZOk n m Z) (hci : ie.SmallC)
    (hni : ie.nodes ≤ 64) (hc : e.SmallC) (hn : e.nodes ≤ 64)
    (h : ∀ fr, P fr → Base n m Z fr ∧ |evalE fr e| ≤ Z ∧ 0 ≤ evalE fr ie ∧
      (evalE fr ie).toNat < n * m ∧
      Q (fr.setAr 0 ((fr.getAr 0).set (evalE fr ie).toNat (evalE fr e)))) :
    Spec procs (.set 0 ie e) P Q (Cs n m Z) (Fb n m Z) := by
  apply spec_set
  intro fr hfr
  obtain ⟨hB, hv, -, hi, hQ⟩ := h fr hfr
  have hpad : setPad (fr.getAr 0) (evalE fr ie).toNat (evalE fr e) 0 =
      (fr.getAr 0).set (evalE fr ie).toNat (evalE fr e) :=
          setPad_of_lt (by rw [hB.Bl]; exact hi) _ _
  rw [hpad]
  have hB' : Base n m Z (fr.setAr 0 ((fr.getAr 0).set (evalE fr ie).toNat (evalE fr e))) := by
    apply hB.setB (by simp [hB.Bl])
    intro v hv'
    rcases List.mem_or_eq_of_mem_set hv' with h' | h'
    · exact hB.Bb v h'
    · rw [h']; exact hv
  have c1 := hB.cost hZ ie hci hni
  have c2 := hB.cost hZ e hc hn
  have := hB.size_le
  have := Frame.listSize_getAr_le fr 0
  have hpad0 : (evalE fr ie).toNat + 1 - (fr.getAr 0).length = 0 := by
    rw [hB.Bl]; omega
  refine ⟨hQ, ?_, hB.size_le, hB'.size_le⟩
  rw [hpad0, Nat.add_zero]
  unfold Cs; nlinarith

theorem specPushT {P Q : Frame → Prop} {e : Expr} (hZ : ZOk n m Z) (hc : e.SmallC)
    (hn : e.nodes ≤ 64)
    (h : ∀ fr, P fr → Base n m Z fr ∧ |evalE fr e| ≤ Z ∧ (fr.getAr 1).length < n * n ∧
      Q (fr.setAr 1 (fr.getAr 1 ++ [evalE fr e]))) :
    Spec procs (.push 1 e) P Q (Cs n m Z) (Fb n m Z) := by
  apply spec_push
  intro fr hfr
  obtain ⟨hB, hv, hl, hQ⟩ := h fr hfr
  have hB' : Base n m Z (fr.setAr 1 (fr.getAr 1 ++ [evalE fr e])) := by
    apply hB.setT (by simp; omega)
    intro v hv'
    rw [List.mem_append] at hv'
    rcases hv' with h' | h'
    · exact hB.Tb v h'
    · simp at h'; rw [h']; exact hv
  have := hB.cost hZ e hc hn
  have := hB.size_le
  exact ⟨hQ, by have := Fb_le_Cs (n := n) (m := m) (Z := Z); omega, hB.size_le, hB'.size_le⟩

theorem specClearT {P Q : Frame → Prop}
    (h : ∀ fr, P fr → Base n m Z fr ∧ Q (fr.setAr 1 [])) :
    Spec procs (.clear 1) P Q (Cs n m Z) (Fb n m Z) := by
  apply spec_clear
  intro fr hfr
  obtain ⟨hB, hQ⟩ := h fr hfr
  have := hB.size_le
  have hB' : Base n m Z (fr.setAr 1 []) := hB.setT (by simp) (by simp)
  exact ⟨hQ, by unfold Cs; omega, this, hB'.size_le⟩

theorem specSkip {P : Frame → Prop} (h : ∀ fr, P fr → Base n m Z fr) :
    Spec procs .skip P P (Cs n m Z) (Fb n m Z) :=
  (spec_skip (fun fr hfr => (h fr hfr).size_le)).mono (fun _ h => h) (fun _ h => h)
    (by unfold Cs; omega) le_rfl

theorem specIte {P Q : Frame → Prop} {c : Expr} {s t : Stmt} {Tb : ℕ} (hZ : ZOk n m Z)
    (hc : c.SmallC) (hn : c.nodes ≤ 64) (hP : ∀ fr, P fr → Base n m Z fr)
    (hs : Spec procs s (fun fr => P fr ∧ evalE fr c ≠ 0) Q Tb (Fb n m Z))
    (ht : Spec procs t (fun fr => P fr ∧ evalE fr c = 0) Q Tb (Fb n m Z)) :
    Spec procs (.ite c s t) P Q (Cs n m Z + Tb) (Fb n m Z) := by
  apply spec_ite _ hs ht
  intro fr hfr
  have hB := hP fr hfr
  have := hB.cost hZ c hc hn
  have := hB.size_le
  exact ⟨by have := Fb_le_Cs (n := n) (m := m) (Z := Z); omega, this⟩

theorem specSeq {s t : Stmt} {P R Q : Frame → Prop} {T₁ T₂ : ℕ}
    (h₁ : Spec procs s P R T₁ (Fb n m Z)) (h₂ : Spec procs t R Q T₂ (Fb n m Z)) :
    Spec procs (.seq s t) P Q (T₁ + T₂) (Fb n m Z) := by
  have := spec_seq h₁ h₂; rwa [max_self] at this

/-- `for` loops over `Base` frames. -/
theorem specFor {v : ℕ} {lo hi : Expr} {body : Stmt} {P Q : Frame → Prop} (L H : ℕ)
    (I : ℕ → Frame → Prop) {Tb : ℕ} (hZ : ZOk n m Z) (hv : v < 17) (h0 : v ≠ 0) (h1 : v ≠ 1)
    (hclo : lo.SmallC) (hnlo : lo.nodes ≤ 64) (hchi : hi.SmallC) (hnhi : hi.nodes ≤ 62)
    (hLH : L ≤ H) (hHZ : H ≤ Z)
    (hinit : ∀ fr, P fr → Base n m Z fr ∧ evalE fr lo = L ∧ I L (fr.setSc v L))
    (hI : ∀ t fr, I t fr → Base n m Z fr ∧ fr.getSc v = t ∧ evalE fr hi = H)
    (hbody : ∀ t, L ≤ t → t < H → Spec procs body (I t) (fun fr => Base n m Z fr ∧
      fr.getSc v = t ∧ I (t + 1) (fr.setSc v ((t : ℤ) + 1))) Tb (Fb n m Z))
    (hpost : ∀ fr, I H fr → Q fr) :
    Spec procs (forS v lo hi body) P Q
      (Cs n m Z + ((H - L) * (Cs n m Z + (Tb + Cs n m Z)) + Cs n m Z)) (Fb n m Z) := by
  have hC := Fb_le_Cs (n := n) (m := m) (Z := Z)
  apply spec_for L H I hLH
  · intro fr hfr
    obtain ⟨hB, hlo, hIL⟩ := hinit fr hfr
    have hB' := hB.setSc hv h0 h1 (v := L) (by simp; omega)
    have := hB.cost hZ lo hclo hnlo
    refine ⟨hlo, hIL, by have := hB.size_le; omega, hB.size_le, hB'.size_le⟩
  · intro t fr hfr
    obtain ⟨hB, hvt, hhi⟩ := hI t fr hfr
    have := hB.cost hZ (.lt (.var v) hi) ⟨trivial, hchi⟩ (by simp [Expr.nodes]; omega)
    exact ⟨hvt, hhi, by have := hB.size_le; omega, hB.size_le⟩
  · intro t hLt htH
    refine (hbody t hLt htH).mono (fun _ h => h) ?_ le_rfl le_rfl
    rintro fr ⟨hB, hvt, hI'⟩
    have hB' := hB.setSc hv h0 h1 (v := (t : ℤ) + 1) (by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : t + 1 ≤ Z))
    have := hB.cost hZ (.add (.var v) (.const 1)) ⟨trivial, by simp [Expr.SmallC]⟩
      (by simp [Expr.nodes])
    exact ⟨hvt, hI', by have := hB.size_le; omega, hB.size_le, hB'.size_le⟩
  · exact hpost

end Rules

/-! ### Reading the arrays -/

section Read

variable {n m : ℕ}

theorem encB_length (c : ℕ → Fin m → ℤ) : (encB n m c).length = n * m := by simp [encB]

theorem encB_getD (c : ℕ → Fin m → ℤ) {j s : ℕ} (hj : j < n) (hs : s < m) :
    (encB n m c).getD (j * m + s) 0 = c j ⟨s, hs⟩ := by
  have hlt : j * m + s < n * m := by nlinarith
  rw [List.getD_eq_getElem _ _ (by simp [encB]; exact hlt)]
  simp only [encB, List.getElem_map, List.getElem_range]
  have h1 : (j * m + s) % m = s := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  have h2 : (j * m + s) / m = j := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, add_zero]
  rw [dite_eq_left (by rw [h1]; exact hs)]
  have e1 : (⟨(j * m + s) % m, by rw [h1]; exact hs⟩ : Fin m) = ⟨s, hs⟩ := Fin.ext h1
  rw [e1, h2]

theorem eval_Bat {fr : Frame} (c : ℕ → Fin m → ℤ) (hB0 : fr.getAr 0 = encB n m c)
    (hm : fr.getSc 1 = m) {a b : Expr} {j s : ℕ} (ha : evalE fr a = j) (hb : evalE fr b = s)
    (hj : j < n) (hs : s < m) : evalE fr (P.Bat a b) = c j ⟨s, hs⟩ := by
  simp only [P.Bat, P.idx2, evalE, ha, hb, hm, hB0]
  rw [show ((j : ℤ) * m + s).toNat = j * m + s by omega]
  exact encB_getD c hj hs

theorem eval_Tat {fr : Frame} (hn : fr.getSc 0 = n) {a b : Expr} {j i : ℕ}
    (ha : evalE fr a = j) (hb : evalE fr b = i) :
    evalE fr (P.Tat a b) = (fr.getAr 1).getD (j * n + i) 0 := by
  simp only [P.Tat, P.idx2, evalE, ha, hb, hn]
  rw [show ((j : ℤ) * n + i).toNat = j * n + i by omega]

end Read

/-! ### The inner product loop -/

/-- Partial inner product. -/
def psum {m : ℕ} (x y : Fin m → ℤ) (s : ℕ) : ℤ := ∑ t : Fin m, if (t : ℕ) < s then x t * y t else 0

theorem psum_zero {m : ℕ} (x y : Fin m → ℤ) : psum x y 0 = 0 := by simp [psum]

theorem psum_succ {m : ℕ} (x y : Fin m → ℤ) {s : ℕ} (hs : s < m) :
    psum x y (s + 1) = psum x y s + x ⟨s, hs⟩ * y ⟨s, hs⟩ := by
  unfold psum
  have key : ∀ t : Fin m, (if (t : ℕ) < s + 1 then x t * y t else 0) =
      (if (t : ℕ) < s then x t * y t else 0) + (if t = ⟨s, hs⟩ then x t * y t else 0) := by
    intro t
    by_cases h1 : (t : ℕ) < s
    · have : t ≠ ⟨s, hs⟩ := fun h => by rw [h] at h1; simp at h1
      simp [h1, this, show (t : ℕ) < s + 1 by omega]
    · by_cases h2 : (t : ℕ) = s
      · have : t = ⟨s, hs⟩ := Fin.ext h2
        subst this; simp
      · have : t ≠ ⟨s, hs⟩ := fun h => h2 (by rw [h])
        simp [h1, this, show ¬ (t : ℕ) < s + 1 by omega]
  rw [Finset.sum_congr rfl (fun t _ => key t), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

theorem psum_m {m : ℕ} (x y : Fin m → ℤ) : psum x y m = ipz x y := by
  simp [psum, ipz]

section IP

variable {n m Z : ℕ} {procs : List Stmt}

/-- Time of `ipS`. -/
def Tip (n m Z : ℕ) : ℕ := Cs n m Z + (Cs n m Z + ((m - 0) * (Cs n m Z + (Cs n m Z + Cs n m Z)) +
  Cs n m Z))

theorem ipS_spec (hZ : ZOk n m Z) (c : ℕ → Fin m → ℤ) {j i : ℕ} (hj : j < n) (hi : i < n)
    (hbd : ∀ s ≤ m, |psum (c j) (c i) s| ≤ Z) (hmZ : m ≤ Z) (fr0 : Frame)
    (h0B : Base n m Z fr0) (h0A : fr0.getAr 0 = encB n m c) (h03 : fr0.getSc 3 = j)
    (h04 : fr0.getSc 4 = i) :
    Spec procs P.ipS (fun fr => fr = fr0)
      (fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 7 = ipz (c j) (c i) ∧
        ∀ x, x ≠ 6 → x ≠ 7 → fr.getSc x = fr0.getSc x)
      (Tip n m Z) (Fb n m Z) := by
  unfold P.ipS Tip
  apply specSeq
  · apply specA (Q := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 7 = 0 ∧
      ∀ x, x ≠ 6 → x ≠ 7 → fr.getSc x = fr0.getSc x) hZ (by norm_num) (by norm_num)
      (by norm_num) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
    rintro fr rfl
    refine ⟨h0B, by simp [evalE], h0B.setSc (by norm_num) (by norm_num) (by norm_num)
      (by simp [evalE]), rfl, by simp [evalE], fun x h6 h7 => by simp [h7]⟩
  · apply specFor 0 m (fun s fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 6 = s ∧
        fr.getSc 7 = psum (c j) (c i) s ∧ ∀ x, x ≠ 6 → x ≠ 7 → fr.getSc x = fr0.getSc x)
      hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
      (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (Nat.zero_le _) hmZ
    · rintro fr ⟨hB, har, h7, hx⟩
      refine ⟨hB, by simp [evalE], hB.setSc (by norm_num) (by norm_num) (by norm_num)
        (by simp [evalE]), by simp [har], by simp [evalE], by simp [h7, psum_zero],
        fun x h6 h7' => by simp [h6, hx x h6 h7']⟩
    · rintro t fr ⟨hB, -, h6, -, -⟩
      exact ⟨hB, h6, by simp [evalE, hB.hm]⟩
    · intro t _ htm
      apply specA hZ (by norm_num) (by norm_num) (by norm_num)
        (by simp [Expr.SmallC]) (by simp [Expr.nodes])
      rintro fr ⟨hB, har, h6, h7, hx⟩
      have hA : fr.getAr 0 = encB n m c := by simp only [Frame.getAr, har]; exact h0A
      have e1 : evalE fr (P.Bat (P.V 3) (P.V 6)) = c j ⟨t, htm⟩ :=
        eval_Bat c hA hB.hm (by simp [evalE, hx 3 (by norm_num) (by norm_num), h03])
          (by simp [evalE, h6]) hj htm
      have e2 : evalE fr (P.Bat (P.V 4) (P.V 6)) = c i ⟨t, htm⟩ :=
        eval_Bat c hA hB.hm (by simp [evalE, hx 4 (by norm_num) (by norm_num), h04])
          (by simp [evalE, h6]) hi htm
      have ev : evalE fr (.add (P.V 7) (.mul (P.Bat (P.V 3) (P.V 6)) (P.Bat (P.V 4) (P.V 6)))) =
          psum (c j) (c i) (t + 1) := by
        rw [psum_succ _ _ htm]; simp only [evalE] at e1 e2 ⊢; rw [e1, e2, h7]
      rw [ev]
      have hv := hbd (t + 1) htm
      have hB1 := hB.setSc (x := 7) (by norm_num) (by norm_num) (by norm_num) hv
      refine ⟨hB, hv, hB1, by simp [h6], ?_⟩
      refine ⟨hB1.setSc (by norm_num) (by norm_num) (by norm_num) (by
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : t + 1 ≤ Z)), by simp [har],
        by simp, by simp, fun x h6' h7' => by simp [h6', h7', hx x h6' h7']⟩
    · rintro fr ⟨hB, har, -, h7, hx⟩
      exact ⟨hB, har, by rw [h7, psum_m], hx⟩

end IP

/-! ### The level loop -/

section LV

variable {n m Z : ℕ} {procs : List Stmt}

/-- Time of `lvS`. -/
def Tlv (n m Z i : ℕ) : ℕ :=
  Cs n m Z + (Cs n m Z + ((i - 0) * (Cs n m Z + ((Cs n m Z + Cs n m Z) + Cs n m Z)) + Cs n m Z))

theorem lvS_spec (hZ : ZOk n m Z) (c : ℕ → Fin m → ℤ) {j i : ℕ} (hj : j < n) (hij : i ≤ j)
    (hbdU : ∀ l ≤ i, |Uz c l (c j) (c i)| ≤ Z) (hbdd : ∀ l ≤ i, |dz c l| ≤ Z)
    (fr0 : Frame) (h0B : Base n m Z fr0) (h03 : fr0.getSc 3 = j) (h04 : fr0.getSc 4 = i)
    (h07 : fr0.getSc 7 = ipz (c j) (c i))
    (hT : ∀ l < i, (fr0.getAr 1).getD (l * n + l) 0 = dz c (l + 1) ∧
      (fr0.getAr 1).getD (j * n + l) 0 = Uz c l (c j) (c l) ∧
      (fr0.getAr 1).getD (i * n + l) 0 = Uz c l (c i) (c l)) :
    Spec procs P.lvS (fun fr => fr = fr0)
      (fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 7 = Uz c i (c j) (c i) ∧
        ∀ x, x ≠ 5 → x ≠ 7 → x ≠ 9 → fr.getSc x = fr0.getSc x)
      (Tlv n m Z i) (Fb n m Z) := by
  have hiZ : i ≤ Z := le_trans (by nlinarith) hZ.2.2
  unfold P.lvS Tlv
  apply specSeq
  · apply specA (Q := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 9 = 1 ∧
      ∀ x, x ≠ 9 → fr.getSc x = fr0.getSc x) hZ (by norm_num) (by norm_num)
      (by norm_num) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
    rintro fr rfl
    refine ⟨h0B, by simp [evalE]; have := hZ.1; omega, h0B.setSc (by norm_num) (by norm_num)
      (by norm_num) (by simp [evalE]; have := hZ.1; omega), rfl, by simp [evalE],
      fun x h9 => by simp [h9]⟩
  · apply specFor 0 i (fun l fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 5 = l ∧
        fr.getSc 7 = Uz c l (c j) (c i) ∧ fr.getSc 9 = dz c l ∧
        ∀ x, x ≠ 5 → x ≠ 7 → x ≠ 9 → fr.getSc x = fr0.getSc x)
      hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
      (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (Nat.zero_le _) hiZ
    · rintro fr ⟨hB, har, h9, hx⟩
      refine ⟨hB, by simp [evalE], hB.setSc (by norm_num) (by norm_num) (by norm_num)
        (by simp [evalE]), by simp [har], by simp [evalE], ?_, ?_, ?_⟩
      · simp [hx 7 (by norm_num), h07, Uz]
      · simp [h9, dz]
      · intro x h5 h7 h9'; simp [h5, hx x h9']
    · rintro t fr ⟨hB, -, h5, -, -, hx⟩
      exact ⟨hB, h5, by simp [evalE, hx 4 (by norm_num) (by norm_num) (by norm_num), h04]⟩
    · intro l _ hli
      obtain ⟨T1, T2, T3⟩ := hT l hli
      unfold P.lvBody
      apply specSeq
      · apply specA (Q := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 5 = l ∧
          fr.getSc 7 = Uz c (l + 1) (c j) (c i) ∧ fr.getSc 9 = dz c l ∧
          ∀ x, x ≠ 5 → x ≠ 7 → x ≠ 9 → fr.getSc x = fr0.getSc x) hZ (by norm_num) (by norm_num)
          (by norm_num) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
        rintro fr ⟨hB, har, h5, h7, h9, hx⟩
        have hA1 : fr.getAr 1 = fr0.getAr 1 := by simp only [Frame.getAr, har]
        have e5 : evalE fr (P.V 5) = (l : ℤ) := by simp [evalE, h5]
        have e3 : evalE fr (P.V 3) = (j : ℤ) := by
          simp [evalE, hx 3 (by norm_num) (by norm_num) (by norm_num), h03]
        have e4 : evalE fr (P.V 4) = (i : ℤ) := by
          simp [evalE, hx 4 (by norm_num) (by norm_num) (by norm_num), h04]
        have t1 := eval_Tat hB.hn e5 e5
        have t2 := eval_Tat hB.hn e3 e5
        have t3 := eval_Tat hB.hn e4 e5
        rw [hA1] at t1 t2 t3
        have ev : evalE fr (.div (.sub (.mul (P.Tat (P.V 5) (P.V 5)) (P.V 7))
            (.mul (P.Tat (P.V 3) (P.V 5)) (P.Tat (P.V 4) (P.V 5)))) (P.V 9)) =
            Uz c (l + 1) (c j) (c i) := by
          rw [Uz_succ]
          simp only [evalE] at t1 t2 t3 ⊢
          rw [t1, t2, t3, T1, T2, T3, h7, h9]
        rw [ev]
        have hv := hbdU (l + 1) hli
        refine ⟨hB, hv, hB.setSc (by norm_num) (by norm_num) (by norm_num) hv, by simp [har],
          by simp [h5], by simp, by simp [h9], fun x h5' h7' h9' => by simp [h7', hx x h5' h7' h9']⟩
      · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
          (by simp [Expr.nodes])
        rintro fr ⟨hB, har, h5, h7, h9, hx⟩
        have hA1 : fr.getAr 1 = fr0.getAr 1 := by simp only [Frame.getAr, har]
        have e5 : evalE fr (P.V 5) = (l : ℤ) := by simp [evalE, h5]
        have t1 := eval_Tat hB.hn e5 e5
        rw [hA1, T1] at t1
        rw [t1]
        have hv := hbdd (l + 1) hli
        have hB1 := hB.setSc (x := 9) (by norm_num) (by norm_num) (by norm_num) hv
        refine ⟨hB, hv, hB1, by simp [h5], ?_⟩
        refine ⟨hB1.setSc (by norm_num) (by norm_num) (by norm_num) (by
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : l + 1 ≤ Z)),
          by simp [har], by simp, by simp [h7], by simp,
          fun x h5' h7' h9' => by simp [h5', h9', hx x h5' h7' h9']⟩
    · rintro fr ⟨hB, har, -, h7, -, hx⟩
      exact ⟨hB, har, h7, hx⟩

end LV

/-! ### The Gram–Schmidt table -/

/-- Table entry `p = j n + i`. -/
def tval {m : ℕ} (c : ℕ → Fin m → ℤ) (n p : ℕ) : ℤ :=
  if p % n ≤ p / n then Uz c (p % n) (c (p / n)) (c (p % n)) else 0

/-- The first `k` table entries. -/
def tab {m : ℕ} (c : ℕ → Fin m → ℤ) (n k : ℕ) : List ℤ := (List.range k).map (tval c n)

theorem tab_getD {m : ℕ} (c : ℕ → Fin m → ℤ) (n : ℕ) {k p : ℕ} (hp : p < k) :
    (tab c n k).getD p 0 = tval c n p := by
  rw [List.getD_eq_getElem _ _ (by simp [tab]; exact hp)]; simp [tab]

theorem tval_ji {m : ℕ} (c : ℕ → Fin m → ℤ) {n j i : ℕ} (hi : i < n) :
    tval c n (j * n + i) = if i ≤ j then Uz c i (c j) (c i) else 0 := by
  have h1 : (j * n + i) % n = i := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
  have h2 : (j * n + i) / n = j := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]
  simp [tval, h1, h2]

theorem tab_succ {m : ℕ} (c : ℕ → Fin m → ℤ) (n k : ℕ) :
    tab c n (k + 1) = tab c n k ++ [tval c n k] := by simp [tab, List.range_succ]

theorem tab_length {m : ℕ} (c : ℕ → Fin m → ℤ) (n k : ℕ) : (tab c n k).length = k := by simp [tab]

/-- The value bounds needed by the table computation. -/
structure GSB (n m Z : ℕ) (c : ℕ → Fin m → ℤ) : Prop where
  ps : ∀ j < n, ∀ i ≤ j, ∀ s ≤ m, |psum (c j) (c i) s| ≤ Z
  U : ∀ j < n, ∀ i ≤ j, ∀ l ≤ i, |Uz c l (c j) (c i)| ≤ Z
  d : ∀ l ≤ n, |dz c l| ≤ Z

section GS

variable {n m Z : ℕ} {procs : List Stmt}

/-- Time of `entS`. -/
def Tent (n m Z : ℕ) : ℕ := Cs n m Z + (Tip n m Z + (Tlv n m Z n + Cs n m Z))

theorem entS_spec (hZ : ZOk n m Z) (c : ℕ → Fin m → ℤ) (hG : GSB n m Z c) {j i : ℕ}
    (hj : j < n) (hi : i < n) (hmZ : m ≤ Z) (fr0 : Frame) (h0B : Base n m Z fr0)
    (h0A : fr0.getAr 0 = encB n m c) (h0T : fr0.getAr 1 = tab c n (j * n + i))
    (h03 : fr0.getSc 3 = j) (h04 : fr0.getSc 4 = i) :
    Spec procs P.entS (fun fr => fr = fr0)
      (fun fr => Base n m Z fr ∧ fr.getAr 0 = encB n m c ∧ fr.getAr 1 = tab c n (j * n + i + 1) ∧
        ∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 9 → fr.getSc x = fr0.getSc x)
      (Tent n m Z) (Fb n m Z) := by
  have hlen : j * n + i < n * n := by nlinarith
  unfold P.entS Tent
  apply specIte hZ (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (by rintro fr rfl; exact h0B)
  · -- `i ≤ j`: compute the entry
    apply Spec.pure_pre (φ := i ≤ j)
    · rintro fr ⟨rfl, hc⟩
      by_contra hji
      apply hc
      simp [evalE, h03, h04, show (j : ℤ) < i by omega]
    intro hij
    apply specSeq (R := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 7 = ipz (c j) (c i) ∧
        ∀ x, x ≠ 6 → x ≠ 7 → fr.getSc x = fr0.getSc x)
    · exact (ipS_spec hZ c hj hi (fun s hs => hG.ps j hj i hij s hs) hmZ fr0 h0B h0A h03 h04).mono
        (fun fr h => h.1) (fun _ h => h) le_rfl le_rfl
    apply specSeq (R := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧
        fr.getSc 7 = Uz c i (c j) (c i) ∧
        ∀ x, x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 9 → fr.getSc x = fr0.getSc x)
    · apply Spec.of_eq
      rintro fr1 ⟨h1B, h1ar, h17, h1x⟩
      have hA1 : fr1.getAr 1 = tab c n (j * n + i) := by
        simp only [Frame.getAr, h1ar]; exact h0T
      refine (lvS_spec hZ c hj hij (fun l hl => hG.U j hj i hij l hl)
        (fun l hl => hG.d l (by omega)) fr1 h1B
        (by rw [h1x 3 (by norm_num) (by norm_num), h03])
        (by rw [h1x 4 (by norm_num) (by norm_num), h04]) h17 ?_).mono (fun _ h => h) ?_
        (by unfold Tlv; gcongr <;> omega) le_rfl
      · intro l hl
        rw [hA1]
        refine ⟨?_, ?_, ?_⟩
        · rw [tab_getD _ _ (by nlinarith), tval_ji _ (by omega), ite_eq_left le_rfl]; rfl
        · rw [tab_getD _ _ (by nlinarith), tval_ji _ (by omega), ite_eq_left (by omega)]
        · rw [tab_getD _ _ (by
            rcases Nat.lt_or_ge i j with h | h
            · have : i * n + n ≤ j * n := by nlinarith
              omega
            · have : i = j := by omega
              subst this; omega), tval_ji _ (by omega), ite_eq_left (by omega)]
      · rintro fr ⟨h2B, h2ar, h27, h2x⟩
        refine ⟨h2B, by rw [h2ar, h1ar], h27, fun x h5 h6 h7 h9 => ?_⟩
        rw [h2x x h5 h7 h9, h1x x h6 h7]
    · apply specPushT hZ (by simp [Expr.SmallC]) (by simp [Expr.nodes])
      rintro fr ⟨hB, har, h7, hx⟩
      have hT1 : fr.getAr 1 = tab c n (j * n + i) := by simp only [Frame.getAr, har]; exact h0T
      have hv : |evalE fr (P.V 7)| ≤ Z := by simp [evalE, h7]; exact hG.U j hj i hij i le_rfl
      refine ⟨hB, hv, by rw [hT1, tab_length]; exact hlen, ?_⟩
      refine ⟨hB.setT (by simp [hT1, tab_length]; omega) ?_, ?_, ?_, fun x h5 h6 h7' h9 => ?_⟩
      · intro v hv'
        rw [List.mem_append] at hv'
        rcases hv' with h' | h'
        · exact hB.Tb v h'
        · simp at h'; rw [h']; exact hv
      · simp only [Frame.getAr_setAr]; simp only [Frame.getAr, har]; exact h0A
      · simp [hT1, tab_succ, tval_ji _ hi, hij, evalE, h7]
      · simp [hx x h5 h6 h7' h9]
  · -- `i > j`: push `0`
    apply Spec.pure_pre (φ := j < i)
    · rintro fr ⟨rfl, hc⟩
      by_contra hji
      revert hc
      simp [evalE, h03, h04, show ¬ (j : ℤ) < i by omega]
    intro hji
    refine (specPushT hZ (by simp [Expr.SmallC]) (by simp [Expr.nodes]) ?_).mono
      (fun _ h => h) (fun _ h => h) (by omega) le_rfl
    rintro fr ⟨hfr, -⟩
    rw [hfr]
    have hv : |evalE fr0 (P.C 0)| ≤ Z := by simp [evalE]
    refine ⟨h0B, hv, by rw [h0T, tab_length]; exact hlen, ?_⟩
    refine ⟨h0B.setT (by simp [h0T, tab_length]; omega) ?_, ?_, ?_, fun x _ _ _ _ => by simp⟩
    · intro v hv'
      rw [List.mem_append] at hv'
      rcases hv' with h' | h'
      · exact h0B.Tb v h'
      · simp at h'; rw [h']; simp [evalE]
    · simpa using h0A
    · simp [h0T, tab_succ, tval_ji _ hi, show ¬ i ≤ j by omega, evalE]

theorem ZOk.n_le {n m Z : ℕ} (hZ : ZOk n m Z) : n ≤ Z := by
  have := hZ.2.2; rcases n with _ | n
  · omega
  · nlinarith

/-- Time of the inner (`i`) loop of `gsS`. -/
def Tgi (n m Z : ℕ) : ℕ := Cs n m Z + ((n - 0) * (Cs n m Z + (Tent n m Z + Cs n m Z)) + Cs n m Z)

/-- Time of `gsS`. -/
def Tgs (n m Z : ℕ) : ℕ :=
  Cs n m Z + (Cs n m Z + ((n - 0) * (Cs n m Z + (Tgi n m Z + Cs n m Z)) + Cs n m Z))

theorem gsS_spec (hZ : ZOk n m Z) (c : ℕ → Fin m → ℤ) (hG : GSB n m Z c) (hmZ : m ≤ Z)
    (fr0 : Frame) (h0B : Base n m Z fr0) (h0A : fr0.getAr 0 = encB n m c) :
    Spec procs P.gsS (fun fr => fr = fr0)
      (fun fr => Base n m Z fr ∧ fr.getAr 0 = encB n m c ∧ fr.getAr 1 = tab c n (n * n) ∧
        ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 9 → fr.getSc x = fr0.getSc x)
      (Tgs n m Z) (Fb n m Z) := by
  unfold P.gsS Tgs
  apply specSeq (R := fun fr => Base n m Z fr ∧ fr.getAr 0 = encB n m c ∧
      fr.getAr 1 = tab c n 0 ∧ ∀ x, fr.getSc x = fr0.getSc x)
  · apply specClearT
    rintro fr rfl
    exact ⟨h0B, h0B.setT (by simp) (by simp), by simpa using h0A, by simp [tab], fun x => rfl⟩
  apply specFor 0 n (fun j fr => Base n m Z fr ∧ fr.getAr 0 = encB n m c ∧
      fr.getAr 1 = tab c n (j * n) ∧ fr.getSc 3 = j ∧
      ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 9 → fr.getSc x = fr0.getSc x)
    hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
    (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (Nat.zero_le _) hZ.n_le
  · rintro fr ⟨hB, hA, hT, hx⟩
    refine ⟨hB, by simp [evalE], hB.setSc (by norm_num) (by norm_num) (by norm_num)
      (by simp [evalE]), by simpa using hA, by simpa using hT, by simp [evalE],
      fun x h3 _ _ _ _ _ => by simp [h3, hx x]⟩
  · rintro t fr ⟨hB, -, -, h3, -⟩
    exact ⟨hB, h3, by simp [evalE, hB.hn]⟩
  · intro j _ hj
    apply specFor 0 n (fun i fr => Base n m Z fr ∧ fr.getAr 0 = encB n m c ∧
        fr.getAr 1 = tab c n (j * n + i) ∧ fr.getSc 3 = j ∧ fr.getSc 4 = i ∧
        ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 9 → fr.getSc x = fr0.getSc x)
      hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
      (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (Nat.zero_le _) hZ.n_le
    · rintro fr ⟨hB, hA, hT, h3, hx⟩
      refine ⟨hB, by simp [evalE], hB.setSc (by norm_num) (by norm_num) (by norm_num)
        (by simp [evalE]), by simpa using hA, by simpa using hT, by simp [h3], by simp [evalE],
        fun x h3' h4 h5 h6 h7 h9 => by simp [h4, hx x h3' h4 h5 h6 h7 h9]⟩
    · rintro t fr ⟨hB, -, -, -, h4, -⟩
      exact ⟨hB, h4, by simp [evalE, hB.hn]⟩
    · intro i _ hi
      apply Spec.of_eq
      rintro fr1 ⟨h1B, h1A, h1T, h13, h14, h1x⟩
      refine (entS_spec hZ c hG hj hi hmZ fr1 h1B h1A h1T h13 h14).mono (fun _ h => h) ?_
        le_rfl le_rfl
      rintro fr ⟨hB, hA, hT, hx⟩
      have hB' := hB.setSc (x := 4) (v := (i : ℤ) + 1) (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by have := hZ.n_le; omega))
      refine ⟨hB, by rw [hx 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h14], hB',
        by simpa using hA, by simpa [← add_assoc] using hT,
        by rw [Frame.getSc_setSc, ite_eq_right (by norm_num), hx 3 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num), h13], by simp, ?_⟩
      intro x h3 h4 h5 h6 h7 h9
      simp [h4, hx x h5 h6 h7 h9, h1x x h3 h4 h5 h6 h7 h9]
    · rintro fr ⟨hB, hA, hT, h3, -, hx⟩
      have hB' := hB.setSc (x := 3) (v := (j : ℤ) + 1) (by norm_num) (by norm_num) (by norm_num)
        (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by have := hZ.n_le; omega))
      refine ⟨hB, h3, hB', by simpa using hA, by simpa [Nat.succ_mul] using hT, by simp,
        fun x h3' h4 h5 h6 h7 h9 => by simp [h3', hx x h3' h4 h5 h6 h7 h9]⟩
  · rintro fr ⟨hB, hA, hT, -, hx⟩
    exact ⟨hB, hA, hT, hx⟩

end GS

/-! ### Scanning for the first size violation -/

theorem findSize_eq_some_of {n m : ℕ} {c : ℕ → Fin m → ℤ} {j i : ℕ} (hj : j < n) (hi : i < j)
    (hv : sizeViol c j i = true) (hprev : ∀ j' < j, ∀ i' < j', sizeViol c j' i' = false)
    (hcol : ∀ i', i < i' → i' < j → sizeViol c j i' = false) : findSize n c = some (j, i) := by
  cases h : findSize n c with
  | none => rw [findSize_none h j hj i hi] at hv; cases hv
  | some p =>
    obtain ⟨j', i'⟩ := p
    obtain ⟨hj', hi', hv', hprev', hcol'⟩ := findSize_some h
    have e1 : j' = j := by
      rcases Nat.lt_trichotomy j' j with h1 | h1 | h1
      · rw [hprev j' h1 i' hi'] at hv'; cases hv'
      · exact h1
      · rw [hprev' j h1 i hi] at hv; cases hv
    subst e1
    have e2 : i' = i := by
      rcases Nat.lt_trichotomy i' i with h1 | h1 | h1
      · rw [hcol' i h1 hi] at hv; cases hv
      · exact h1
      · rw [hcol i' h1 hi'] at hv'; cases hv'
    rw [e2]

theorem findSize_eq_none_of {n m : ℕ} {c : ℕ → Fin m → ℤ}
    (h : ∀ j < n, ∀ i < j, sizeViol c j i = false) : findSize n c = none := by
  cases hf : findSize n c with
  | none => rfl
  | some p =>
    obtain ⟨j, i⟩ := p
    obtain ⟨hj, hi, hv, -⟩ := findSize_some hf
    rw [h j hj i hi] at hv; cases hv

theorem sizeViol_tab {n m : ℕ} (c : ℕ → Fin m → ℤ) {j i : ℕ} (hj : j < n) (hi : i < j) :
    sizeViol c j i = decide ((tab c n (n * n)).getD (i * n + i) 0 <
      2 * |(tab c n (n * n)).getD (j * n + i) 0|) := by
  rw [tab_getD _ _ (by nlinarith), tab_getD _ _ (by nlinarith), tval_ji _ (by omega),
    tval_ji _ (by omega), ite_eq_left le_rfl, ite_eq_left hi.le]
  rfl

/-- Invariant of the size-violation scan after rows `< j0` and, in row `j0`, the columns
`≥ j0 - ii0`. -/
def FoundSz (n : ℕ) {m : ℕ} (c : ℕ → Fin m → ℤ) (fr : Frame) (j0 ii0 : ℕ) : Prop :=
  (fr.getSc 10 = 0 ∧ ∀ j' i', i' < j' → (j' < j0 ∨ (j' = j0 ∧ j0 - ii0 ≤ i')) →
      sizeViol c j' i' = false) ∨
  (fr.getSc 10 = 1 ∧ ∃ fj fi : ℕ, fr.getSc 11 = fj ∧ fr.getSc 12 = fi ∧ fj < n ∧ fi < fj ∧
      sizeViol c fj fi = true ∧ (∀ j' < fj, ∀ i' < j', sizeViol c j' i' = false) ∧
      ∀ i', fi < i' → i' < fj → sizeViol c fj i' = false)

theorem FoundSz.congr {n m : ℕ} {c : ℕ → Fin m → ℤ} {fr fr' : Frame} {j0 ii0 : ℕ}
    (h : FoundSz n c fr j0 ii0) (h10 : fr'.getSc 10 = fr.getSc 10)
    (h11 : fr'.getSc 11 = fr.getSc 11) (h12 : fr'.getSc 12 = fr.getSc 12) :
    FoundSz n c fr' j0 ii0 := by
  unfold FoundSz at *; rw [h10, h11, h12]; exact h

section FS

variable {n m Z : ℕ} {procs : List Stmt}

/-- Time of `svS`. -/
def Tsv (n m Z : ℕ) : ℕ :=
  Cs n m Z + ((Cs n m Z + (Cs n m Z + Cs n m Z)) + (Cs n m Z + (Cs n m Z + (Cs n m Z + Cs n m Z))))

theorem svS_spec (hZ : ZOk n m Z) (c : ℕ → Fin m → ℤ) {j0 ii0 : ℕ} (hj : j0 < n)
    (hii : ii0 < j0) (fr0 : Frame) (h0B : Base n m Z fr0) (h0T : fr0.getAr 1 = tab c n (n * n))
    (h03 : fr0.getSc 3 = j0) (h015 : fr0.getSc 15 = ii0) (hF : FoundSz n c fr0 j0 ii0) :
    Spec procs P.svS (fun fr => fr = fr0)
      (fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ FoundSz n c fr j0 (ii0 + 1) ∧
        ∀ x, x ≠ 4 → x ≠ 8 → x ≠ 10 → x ≠ 11 → x ≠ 12 → fr.getSc x = fr0.getSc x)
      (Tsv n m Z) (Fb n m Z) := by
  set i := j0 - 1 - ii0 with hi_def
  have hij : i < j0 := by omega
  have hZn := hZ.n_le
  -- the relevant table entries
  set Tji := (tab c n (n * n)).getD (j0 * n + i) 0
  set Tii := (tab c n (n * n)).getD (i * n + i) 0
  have hTji : |Tji| ≤ Z := by
    have := h0B.Tb Tji (by
      rw [h0T]; simp only [Tji]
      rw [List.getD_eq_getElem _ _ (by rw [tab_length]; nlinarith)]
      exact List.getElem_mem _)
    exact this
  unfold P.svS Tsv
  apply specSeq (R := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 4 = i ∧
      ∀ x, x ≠ 4 → fr.getSc x = fr0.getSc x)
  · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
      (by simp [Expr.nodes])
    intro fr hfr
    rw [hfr]
    have ev : evalE fr0 (.sub (.sub (P.V 3) (P.C 1)) (P.V 15)) = (i : ℤ) := by
      simp [evalE, h03, h015, hi_def]; omega
    rw [ev]
    have hv : |(i : ℤ)| ≤ Z := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : i ≤ Z)
    exact ⟨h0B, hv, h0B.setSc (by norm_num) (by norm_num) (by norm_num) hv, rfl, by simp,
      fun x h4 => by simp [h4]⟩
  apply specSeq (R := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 4 = i ∧
      fr.getSc 8 = |Tji| ∧ ∀ x, x ≠ 4 → x ≠ 8 → fr.getSc x = fr0.getSc x)
  · unfold P.absS
    apply specSeq (R := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 4 = i ∧
        fr.getSc 8 = Tji ∧ ∀ x, x ≠ 4 → x ≠ 8 → fr.getSc x = fr0.getSc x)
    · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
        (by simp [Expr.nodes])
      rintro fr ⟨hB, har, h4, hx⟩
      have hT : fr.getAr 1 = tab c n (n * n) := by simp only [Frame.getAr, har]; exact h0T
      have ev : evalE fr (P.Tat (P.V 3) (P.V 4)) = Tji := by
        rw [eval_Tat hB.hn (j := j0) (i := i) (by simp [evalE, hx 3 (by norm_num), h03])
          (by simp [evalE, h4]), hT]
      rw [ev]
      exact ⟨hB, hTji, hB.setSc (by norm_num) (by norm_num) (by norm_num) hTji, har, by simp [h4],
        by simp, fun x h4' h8 => by simp [h8, hx x h4']⟩
    · apply specIte hZ (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (fun _ h => h.1)
      · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
          (by simp [Expr.nodes])
        rintro fr ⟨⟨hB, har, h4, h8, hx⟩, hc⟩
        have hneg : Tji < 0 := by
          by_contra h; apply hc; simp [evalE, h8]; omega
        have ev : evalE fr (.sub (P.C 0) (P.V 8)) = |Tji| := by
          simp [evalE, h8, abs_of_neg hneg]
        rw [ev]
        have hv : |(|Tji|)| ≤ Z := by rw [abs_abs]; exact hTji
        exact ⟨hB, hv, hB.setSc (by norm_num) (by norm_num) (by norm_num) hv, har, by simp [h4],
          by simp, fun x h4' h8' => by simp [h8', hx x h4' h8']⟩
      · refine (specSkip (fun fr h => h.1.1)).mono (fun _ h => h) ?_ le_rfl le_rfl
        rintro fr ⟨⟨hB, har, h4, h8, hx⟩, hc⟩
        have hnn : 0 ≤ Tji := by
          by_contra h; revert hc; simp [evalE, h8]; omega
        exact ⟨hB, har, h4, by rw [h8, abs_of_nonneg hnn], hx⟩
  · have hcond : ∀ fr, (Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 4 = i ∧ fr.getSc 8 = |Tji| ∧
        ∀ x, x ≠ 4 → x ≠ 8 → fr.getSc x = fr0.getSc x) →
        (evalE fr (.mul (.eq (P.V 10) (P.C 0)) (.lt (P.Tat (P.V 4) (P.V 4)) (.mul (P.C 2) (P.V 8))))
          ≠ 0 ↔ fr0.getSc 10 = 0 ∧ Tii < 2 * |Tji|) := by
      rintro fr ⟨hB, har, h4, h8, hx⟩
      have hT : fr.getAr 1 = tab c n (n * n) := by simp only [Frame.getAr, har]; exact h0T
      have e1 : evalE fr (P.Tat (P.V 4) (P.V 4)) = Tii := by
        rw [eval_Tat hB.hn (j := i) (i := i) (by simp [evalE, h4]) (by simp [evalE, h4]), hT]
      have e10 : evalE fr (P.V 10) = fr0.getSc 10 := by
        simp [evalE, hx 10 (by norm_num) (by norm_num)]
      have e8 : evalE fr (.mul (P.C 2) (P.V 8)) = 2 * |Tji| := by simp [evalE, h8]
      show ((if evalE fr (P.V 10) = evalE fr (P.C 0) then 1 else 0) *
        (if evalE fr (P.Tat (P.V 4) (P.V 4)) < evalE fr (.mul (P.C 2) (P.V 8)) then 1 else 0) : ℤ)
          ≠ 0 ↔ _
      simp only [e1, e10, e8, show evalE fr (P.C 0) = 0 from rfl]
      by_cases h1 : fr0.getSc 10 = 0 <;> by_cases h2 : Tii < 2 * |Tji| <;> simp [h1, h2]
    have hviolT : sizeViol c j0 i = decide (Tii < 2 * |Tji|) := sizeViol_tab c hj hij
    apply specIte hZ (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (fun _ h => h.1)
    · -- record the violation
      apply Spec.pure_pre (φ := fr0.getSc 10 = 0 ∧ sizeViol c j0 i = true)
      · rintro fr ⟨hfr, hc⟩
        obtain ⟨h1, h2⟩ := (hcond fr hfr).1 hc
        exact ⟨h1, by rw [hviolT]; simpa using h2⟩
      rintro ⟨h10, hviol⟩
      apply specSeq (R := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 4 = i ∧
          fr.getSc 10 = 1 ∧ ∀ x, x ≠ 4 → x ≠ 8 → x ≠ 10 → fr.getSc x = fr0.getSc x)
      · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
          (by simp [Expr.nodes])
        rintro fr ⟨⟨hB, har, h4, h8, hx⟩, -⟩
        have hv1 : |evalE fr (P.C 1)| ≤ Z := by simp [evalE]; have := hZ.1; omega
        exact ⟨hB, hv1, hB.setSc (by norm_num) (by norm_num) (by norm_num) hv1, har, by simp [h4],
          by simp [evalE], fun x h4' h8' h10' => by simp [h10', hx x h4' h8']⟩
      apply specSeq (R := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 4 = i ∧
          fr.getSc 10 = 1 ∧ fr.getSc 11 = j0 ∧
          ∀ x, x ≠ 4 → x ≠ 8 → x ≠ 10 → x ≠ 11 → fr.getSc x = fr0.getSc x)
      · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
          (by simp [Expr.nodes])
        rintro fr ⟨hB, har, h4, h10', hx⟩
        have ev : evalE fr (P.V 3) = (j0 : ℤ) := by simp [evalE, hx 3 (by norm_num), h03]
        rw [ev]
        have hv : |(j0 : ℤ)| ≤ Z := by
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : j0 ≤ Z)
        exact ⟨hB, hv, hB.setSc (by norm_num) (by norm_num) (by norm_num) hv, har, by simp [h4],
          by simp [h10'], by simp, fun x h4' h8' h10'' h11 => by simp [h11, hx x h4' h8' h10'']⟩
      · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
          (by simp [Expr.nodes])
        rintro fr ⟨hB, har, h4, h10', h11, hx⟩
        have ev : evalE fr (P.V 4) = (i : ℤ) := by simp [evalE, h4]
        rw [ev]
        have hv : |(i : ℤ)| ≤ Z := by
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : i ≤ Z)
        refine ⟨hB, hv, hB.setSc (by norm_num) (by norm_num) (by norm_num) hv, har, ?_,
          fun x h4' h8' h10'' h11' h12 => by simp [h12, hx x h4' h8' h10'' h11']⟩
        right
        refine ⟨by simp [h10'], j0, i, by simp [h11], by simp, hj, hij, hviol, ?_, ?_⟩
        · rcases hF with ⟨-, hF⟩ | ⟨h1, -⟩
          · intro j' hj' i' hi'; exact hF j' i' hi' (Or.inl hj')
          · rw [h10] at h1; cases h1
        · rcases hF with ⟨-, hF⟩ | ⟨h1, -⟩
          · intro i' h1 h2; exact hF j0 i' h2 (Or.inr ⟨rfl, by omega⟩)
          · rw [h10] at h1; cases h1
    · -- nothing to record
      refine (specSkip (fun fr h => h.1.1)).mono (fun _ h => h) ?_ (by omega) le_rfl
      rintro fr ⟨⟨hB, har, h4, h8, hx⟩, hc⟩
      refine ⟨hB, har, ?_, fun x h4' h8' _ _ _ => hx x h4' h8'⟩
      have hc' : ¬ (fr0.getSc 10 = 0 ∧ Tii < 2 * |Tji|) := by
        rw [← hcond fr ⟨hB, har, h4, h8, hx⟩]; simpa using hc
      have hF' := hF.congr (fr' := fr) (hx 10 (by norm_num) (by norm_num))
        (hx 11 (by norm_num) (by norm_num)) (hx 12 (by norm_num) (by norm_num))
      rcases hF' with ⟨h10, hF'⟩ | hF'
      · left
        refine ⟨h10, fun j' i' hi' hp => ?_⟩
        rcases hp with hp | ⟨rfl, hp⟩
        · exact hF' j' i' hi' (Or.inl hp)
        · rcases Nat.lt_or_ge i' (j' - ii0) with h1 | h1
          · have : i' = i := by omega
            subst this
            rw [hviolT]
            rw [hx 10 (by norm_num) (by norm_num)] at h10
            simpa using fun h => hc' ⟨h10, h⟩
          · exact hF' j' i' hi' (Or.inr ⟨rfl, h1⟩)
      · right; exact hF'

theorem FoundSz.next {fr : Frame} {j0 : ℕ} {c : ℕ → Fin m → ℤ}
    (h : FoundSz n c fr j0 j0) : FoundSz n c fr (j0 + 1) 0 := by
  rcases h with ⟨h10, h⟩ | h
  · left
    refine ⟨h10, fun j' i' hi' hp => h j' i' hi' ?_⟩
    rcases hp with hp | ⟨rfl, hp⟩
    · rcases Nat.lt_or_ge j' j0 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨by omega, by omega⟩
    · omega
  · exact Or.inr h

theorem FoundSz.result {fr : Frame} {c : ℕ → Fin m → ℤ} (h : FoundSz n c fr n 0) :
    (fr.getSc 10 = 0 ∧ findSize n c = none) ∨
    (fr.getSc 10 = 1 ∧ ∃ fj fi : ℕ, fr.getSc 11 = fj ∧ fr.getSc 12 = fi ∧
      findSize n c = some (fj, fi)) := by
  rcases h with ⟨h10, h⟩ | ⟨h10, fj, fi, h11, h12, hj, hi, hv, hprev, hcol⟩
  · exact Or.inl ⟨h10, findSize_eq_none_of fun j hj i hi => h j i hi (Or.inl hj)⟩
  · exact Or.inr ⟨h10, fj, fi, h11, h12, findSize_eq_some_of hj hi hv hprev hcol⟩

/-- Time of the inner loop of `findS`. -/
def Tfi (n m Z : ℕ) : ℕ := Cs n m Z + (n * (Cs n m Z + (Tsv n m Z + Cs n m Z)) + Cs n m Z)

/-- Time of `findS`. -/
def TfindS (n m Z : ℕ) : ℕ :=
  Cs n m Z + (Cs n m Z + ((n - 0) * (Cs n m Z + (Tfi n m Z + Cs n m Z)) + Cs n m Z))

theorem findS_spec (hZ : ZOk n m Z) (c : ℕ → Fin m → ℤ) (fr0 : Frame) (h0B : Base n m Z fr0)
    (h0T : fr0.getAr 1 = tab c n (n * n)) :
    Spec procs P.findS (fun fr => fr = fr0)
      (fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ FoundSz n c fr n 0 ∧
        ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 8 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 15 →
          fr.getSc x = fr0.getSc x)
      (TfindS n m Z) (Fb n m Z) := by
  have hZn := hZ.n_le
  unfold P.findS TfindS
  apply specSeq (R := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ FoundSz n c fr 0 0 ∧
      ∀ x, x ≠ 10 → fr.getSc x = fr0.getSc x)
  · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
      (by simp [Expr.nodes])
    intro fr hfr; rw [hfr]
    refine ⟨h0B, by simp [evalE], h0B.setSc (by norm_num) (by norm_num) (by norm_num)
      (by simp [evalE]), rfl, Or.inl ⟨by simp [evalE], fun j' i' hi' hp => by omega⟩,
      fun x h10 => by simp [h10]⟩
  apply specFor 0 n (fun j0 fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 3 = j0 ∧
      FoundSz n c fr j0 0 ∧
      ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 8 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 15 → fr.getSc x = fr0.getSc x)
    hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
    (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (Nat.zero_le _) hZn
  · rintro fr ⟨hB, har, hF, hx⟩
    refine ⟨hB, by simp [evalE], hB.setSc (by norm_num) (by norm_num) (by norm_num)
      (by simp [evalE]), har, by simp [evalE], hF.congr (by simp) (by simp) (by simp),
      fun x h3 _ _ h10 _ _ _ => by simp [h3, hx x h10]⟩
  · rintro t fr ⟨hB, -, h3, -, -⟩
    exact ⟨hB, h3, by simp [evalE, hB.hn]⟩
  · intro j0 _ hj0
    refine (specFor (Tb := Tsv n m Z) 0 j0 (fun ii0 fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧
        fr.getSc 3 = j0 ∧ fr.getSc 15 = ii0 ∧ FoundSz n c fr j0 ii0 ∧
        ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 8 → x ≠ 10 → x ≠ 11 → x ≠ 12 → x ≠ 15 →
          fr.getSc x = fr0.getSc x)
      hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
      (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (Nat.zero_le _) (by omega) ?_ ?_ ?_ ?_).mono
      (fun _ h => h) (fun _ h => h) (by unfold Tfi; gcongr; omega) le_rfl
    · rintro fr ⟨hB, har, h3, hF, hx⟩
      refine ⟨hB, by simp [evalE], hB.setSc (by norm_num) (by norm_num) (by norm_num)
        (by simp [evalE]), har, by simp [h3], by simp [evalE],
        hF.congr (by simp) (by simp) (by simp),
        fun x h3' h4 h8 h10 h11 h12 h15 => by simp [h15, hx x h3' h4 h8 h10 h11 h12 h15]⟩
    · rintro t fr ⟨hB, -, h3, h15, -, -⟩
      exact ⟨hB, h15, by simp [evalE, h3]⟩
    · intro ii0 _ hii0
      apply Spec.of_eq
      rintro fr1 ⟨h1B, h1ar, h13, h115, h1F, h1x⟩
      have h1T : fr1.getAr 1 = tab c n (n * n) := by simp only [Frame.getAr, h1ar]; exact h0T
      refine (svS_spec hZ c hj0 hii0 fr1 h1B h1T h13 h115 h1F).mono (fun _ h => h) ?_
        le_rfl le_rfl
      rintro fr ⟨hB, har, hF, hx⟩
      have h15 : fr.getSc 15 = ii0 := by
        rw [hx 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h115]
      have hB' := hB.setSc (x := 15) (v := (ii0 : ℤ) + 1) (by norm_num) (by norm_num)
        (by norm_num) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega))
      refine ⟨hB, h15, hB', by simp [har, h1ar], ?_, by simp, ?_, ?_⟩
      · simp only [Frame.getSc_setSc, ite_eq_right (show (3 : ℕ) ≠ 15 by norm_num)]
        rw [hx 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), h13]
      · exact hF.congr (by simp) (by simp) (by simp)
      · intro x h3 h4 h8 h10 h11 h12 h15'
        simp [h15', hx x h4 h8 h10 h11 h12, h1x x h3 h4 h8 h10 h11 h12 h15']
    · rintro fr ⟨hB, har, h3, -, hF, hx⟩
      have hB' := hB.setSc (x := 3) (v := (j0 : ℤ) + 1) (by norm_num) (by norm_num)
        (by norm_num) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega))
      refine ⟨hB, h3, hB', har, by simp, (hF.next).congr (by simp) (by simp) (by simp), ?_⟩
      intro x h3' h4 h8 h10 h11 h12 h15
      simp [h3', hx x h3' h4 h8 h10 h11 h12 h15]
  · rintro fr ⟨hB, har, -, hF, hx⟩
    exact ⟨hB, har, hF, hx⟩

end FS

/-! ### Updating the basis array -/

theorem encB_set {n m : ℕ} (c : ℕ → Fin m → ℤ) {j s : ℕ} (_hj : j < n) (hs : s < m) (v : ℤ) :
    (encB n m c).set (j * m + s) v =
      encB n m (fun row col => if row = j ∧ (col : ℕ) = s then v else c row col) := by
  apply List.ext_getElem (by simp [encB])
  intro p h1 h2
  rw [List.getElem_set]
  simp only [encB, List.getElem_map, List.getElem_range]
  have hm : 0 < m := by omega
  have hpm : p % m < m := Nat.mod_lt _ hm
  rw [dite_eq_left hpm, dite_eq_left hpm]
  split_ifs with h3 h4 h4
  · rfl
  · exfalso; apply h4
    subst h3
    constructor
    · rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hs, add_zero]
    · simp [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  · exfalso; apply h3
    obtain ⟨h4a, h4b⟩ := h4
    have := Nat.div_add_mod p m
    rw [← h4a, ← h4b]; linarith [this, Nat.mul_comm m (p / m)]
  · rfl

section Red

variable {n m Z : ℕ} {procs : List Stmt}

/-- Time of `redS`. -/
def Tred (n m Z : ℕ) : ℕ :=
  Cs n m Z + (Cs n m Z + ((m - 0) * (Cs n m Z + (Cs n m Z + Cs n m Z)) + Cs n m Z))

theorem redS_spec (hZ : ZOk n m Z) (hmZ : m ≤ Z) (c : ℕ → Fin m → ℤ) {fj fi : ℕ}
    (hfj : fj < n) (hfi : fi < fj) (fr0 : Frame) (h0B : Base n m Z fr0)
    (h0A : fr0.getAr 0 = encB n m c) (h0T : fr0.getAr 1 = tab c n (n * n))
    (h011 : fr0.getSc 11 = fj) (h012 : fr0.getSc 12 = fi)
    (hr : |roundQ (lam c fj fi) (dz c (fi + 1))| ≤ Z)
    (hnew : ∀ s : Fin m, |c fj s - roundQ (lam c fj fi) (dz c (fi + 1)) * c fi s| ≤ Z) :
    Spec procs P.redS (fun fr => fr = fr0)
      (fun fr => Base n m Z fr ∧
        fr.getAr 0 = encB n m (reduce c fj fi (roundQ (lam c fj fi) (dz c (fi + 1)))) ∧
        fr.getAr 1 = fr0.getAr 1 ∧ ∀ x, x ≠ 6 → x ≠ 14 → fr.getSc x = fr0.getSc x)
      (Tred n m Z) (Fb n m Z) := by
  set r := roundQ (lam c fj fi) (dz c (fi + 1))
  unfold P.redS Tred
  apply specSeq (R := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 14 = r ∧
      ∀ x, x ≠ 14 → fr.getSc x = fr0.getSc x)
  · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
      (by simp [Expr.nodes])
    intro fr hfr; rw [hfr]
    have e1 : evalE fr0 (P.Tat (P.V 11) (P.V 12)) = lam c fj fi := by
      rw [eval_Tat h0B.hn (j := fj) (i := fi) (by simp [evalE, h011]) (by simp [evalE, h012]), h0T,
        tab_getD _ _ (by nlinarith), tval_ji _ (by omega), ite_eq_left hfi.le]; rfl
    have e2 : evalE fr0 (P.Tat (P.V 12) (P.V 12)) = dz c (fi + 1) := by
      rw [eval_Tat h0B.hn (j := fi) (i := fi) (by simp [evalE, h012]) (by simp [evalE, h012]), h0T,
        tab_getD _ _ (by nlinarith), tval_ji _ (by omega), ite_eq_left le_rfl]; rfl
    have ev : evalE fr0 (.div (.add (.mul (P.C 2) (P.Tat (P.V 11) (P.V 12)))
        (P.Tat (P.V 12) (P.V 12))) (.mul (P.C 2) (P.Tat (P.V 12) (P.V 12)))) = r := by
      simp only [evalE] at e1 e2 ⊢; rw [e1, e2]; rfl
    rw [ev]
    exact ⟨h0B, hr, h0B.setSc (by norm_num) (by norm_num) (by norm_num) hr, rfl, by simp,
      fun x h14 => by simp [h14]⟩
  -- partial updates of row `fj`
  set cs : ℕ → ℕ → Fin m → ℤ := fun t row col =>
    if row = fj ∧ (col : ℕ) < t then c fj col - r * c fi col else c row col
  have cs0 : cs 0 = c := by funext row col; simp [cs]
  have csm : cs m = reduce c fj fi r := by
    funext row col
    simp only [cs, reduce, Function.update_apply]
    by_cases h : row = fj
    · subst h; simp [col.2]
    · simp [h]
  apply specFor 0 m (fun t fr => Base n m Z fr ∧ fr.getAr 0 = encB n m (cs t) ∧
      fr.getAr 1 = fr0.getAr 1 ∧ fr.getSc 6 = t ∧ fr.getSc 14 = r ∧
      ∀ x, x ≠ 6 → x ≠ 14 → fr.getSc x = fr0.getSc x)
    hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
    (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (Nat.zero_le _) hmZ
  · rintro fr ⟨hB, har, h14, hx⟩
    refine ⟨hB, by simp [evalE], hB.setSc (by norm_num) (by norm_num) (by norm_num)
      (by simp [evalE]), ?_, ?_, by simp [evalE], by simp [h14], fun x h6 h14' => by
        simp [h6, hx x h14']⟩
    · rw [Frame.getAr_setSc, cs0]; simp only [Frame.getAr, har]; exact h0A
    · rw [Frame.getAr_setSc]; simp only [Frame.getAr, har]
  · rintro t fr ⟨hB, -, -, h6, -, -⟩
    exact ⟨hB, h6, by simp [evalE, hB.hm]⟩
  · intro t _ htm
    apply specSetB hZ (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (by simp [Expr.SmallC])
      (by simp [Expr.nodes])
    rintro fr ⟨hB, hA, hT, h6, h14, hx⟩
    have e11 : evalE fr (P.V 11) = (fj : ℤ) := by
      simp [evalE, hx 11 (by norm_num) (by norm_num), h011]
    have e12 : evalE fr (P.V 12) = (fi : ℤ) := by
      simp [evalE, hx 12 (by norm_num) (by norm_num), h012]
    have e6 : evalE fr (P.V 6) = (t : ℤ) := by simp [evalE, h6]
    have b1 := eval_Bat (cs t) hA hB.hm e11 e6 hfj htm
    have b2 := eval_Bat (cs t) hA hB.hm e12 e6 (by omega) htm
    have hidx : evalE fr (P.idx2 (P.V 11) (P.V 6) 1) = ((fj * m + t : ℕ) : ℤ) := by
      show evalE fr (P.V 11) * evalE fr (P.V 1) + evalE fr (P.V 6) = _
      rw [e11, e6, show evalE fr (P.V 1) = m from hB.hm]; push_cast; ring
    have hval : evalE fr (.sub (P.Bat (P.V 11) (P.V 6)) (.mul (P.V 14) (P.Bat (P.V 12) (P.V 6)))) =
        c fj ⟨t, htm⟩ - r * c fi ⟨t, htm⟩ := by
      simp only [evalE] at b1 b2 ⊢
      rw [b1, b2]
      simp [cs, h14, show fi ≠ fj by omega]
    rw [hval, hidx]
    simp only [Int.toNat_natCast]
    have hlt : fj * m + t < n * m := by nlinarith
    have hnewB : (fr.getAr 0).set (fj * m + t) (c fj ⟨t, htm⟩ - r * c fi ⟨t, htm⟩) =
        encB n m (cs (t + 1)) := by
      rw [hA, encB_set _ hfj htm]
      congr 1
      funext row col
      simp only [cs]
      by_cases h1 : row = fj
      · subst h1
        by_cases h2 : (col : ℕ) = t
        · have : col = ⟨t, htm⟩ := Fin.ext h2
          subst this; simp
        · simp [h2]; split_ifs <;> first | rfl | omega
      · simp [h1]
    rw [hnewB]
    have hB1 : Base n m Z (fr.setAr 0 (encB n m (cs (t + 1)))) := by
      apply hB.setB (encB_length _)
      intro v hv
      simp only [encB, List.mem_map, List.mem_range] at hv
      obtain ⟨p, hp, rfl⟩ := hv
      split_ifs with hpm
      · simp only [cs]
        split_ifs
        · exact hnew _
        · exact hB.Bb _ (by rw [hA]; simp only [encB, List.mem_map, List.mem_range]
                            exact ⟨p, hp, by rw [dite_eq_left hpm]; simp [cs]; intro h1 h2; omega⟩)
      · simp
    refine ⟨hB, hnew ⟨t, htm⟩, by positivity, hlt, hB1, by simp [h6], ?_⟩
    refine ⟨hB1.setSc (by norm_num) (by norm_num) (by norm_num) (by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : t + 1 ≤ Z)),
      by simp, by simp [hT], by simp, by simp [h14], fun x h6' h14' => by simp [h6', hx x h6' h14']⟩
  · rintro fr ⟨hB, hA, hT, -, -, hx⟩
    exact ⟨hB, by rw [hA, csm], hT, hx⟩

end Red

/-! ### Scanning for the first Lovász violation -/

theorem findLov_eq_some_of {n m : ℕ} {c : ℕ → Fin m → ℤ} {k : ℕ} (hk : k + 1 < n)
    (hv : lovViol c k = true) (hprev : ∀ k' < k, lovViol c k' = false) : findLov n c = some k := by
  unfold findLov
  rw [List.find?_range_eq_some, List.mem_range]
  exact ⟨hv, by omega, fun k' hk' => by simp [hprev k' hk']⟩

theorem findLov_eq_none_of {n m : ℕ} {c : ℕ → Fin m → ℤ}
    (h : ∀ k, k + 1 < n → lovViol c k = false) : findLov n c = none := by
  unfold findLov
  rw [List.find?_range_eq_none]
  intro k hk; simp [h k (by omega)]

/-- Invariant of the Lovász scan after `k < k0`. -/
def FoundLv (n : ℕ) {m : ℕ} (c : ℕ → Fin m → ℤ) (fr : Frame) (k0 : ℕ) : Prop :=
  (fr.getSc 10 = 0 ∧ ∀ k < k0, lovViol c k = false) ∨
  (fr.getSc 10 = 1 ∧ ∃ fk : ℕ, fr.getSc 13 = fk ∧ fk + 1 < n ∧ lovViol c fk = true ∧
    ∀ k < fk, lovViol c k = false)

theorem FoundLv.congr {n m : ℕ} {c : ℕ → Fin m → ℤ} {fr fr' : Frame} {k0 : ℕ}
    (h : FoundLv n c fr k0) (h10 : fr'.getSc 10 = fr.getSc 10)
    (h13 : fr'.getSc 13 = fr.getSc 13) : FoundLv n c fr' k0 := by
  unfold FoundLv at *; rw [h10, h13]; exact h

theorem FoundLv.result {n m : ℕ} {c : ℕ → Fin m → ℤ} {fr : Frame} (hn : 1 ≤ n)
    (h : FoundLv n c fr (n - 1)) :
    (fr.getSc 10 = 0 ∧ findLov n c = none) ∨
    (fr.getSc 10 = 1 ∧ ∃ fk : ℕ, fr.getSc 13 = fk ∧ findLov n c = some fk) := by
  rcases h with ⟨h10, h⟩ | ⟨h10, fk, h13, hk, hv, hprev⟩
  · exact Or.inl ⟨h10, findLov_eq_none_of fun k hk => h k (by omega)⟩
  · exact Or.inr ⟨h10, fk, h13, findLov_eq_some_of hk hv hprev⟩

section FL

variable {n m Z : ℕ} {procs : List Stmt}

/-- Time of `lkS`. -/
def TlkS (n m Z : ℕ) : ℕ :=
  (Cs n m Z + Cs n m Z) + (Cs n m Z + (Cs n m Z + Cs n m Z))

theorem lkS_spec (hZ : ZOk n m Z) (c : ℕ → Fin m → ℤ) (hd : ∀ l ≤ n, |dz c l| ≤ Z) {k0 : ℕ}
    (hk : k0 + 1 < n) (fr0 : Frame) (h0B : Base n m Z fr0) (h0T : fr0.getAr 1 = tab c n (n * n))
    (h016 : fr0.getSc 16 = k0) (hF : FoundLv n c fr0 k0) :
    Spec procs P.lkS (fun fr => fr = fr0)
      (fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ FoundLv n c fr (k0 + 1) ∧
        ∀ x, x ≠ 9 → x ≠ 10 → x ≠ 13 → fr.getSc x = fr0.getSc x)
      (TlkS n m Z) (Fb n m Z) := by
  have hZn := hZ.n_le
  have T1 : (tab c n (n * n)).getD ((k0 + 1) * n + (k0 + 1)) 0 = dz c (k0 + 2) := by
    rw [tab_getD _ _ (by nlinarith), tval_ji _ hk, ite_eq_left le_rfl]; rfl
  have T2 : (tab c n (n * n)).getD (k0 * n + k0) 0 = dz c (k0 + 1) := by
    rw [tab_getD _ _ (by nlinarith), tval_ji _ (by omega), ite_eq_left le_rfl]; rfl
  have T3 : (tab c n (n * n)).getD ((k0 + 1) * n + k0) 0 = lam c (k0 + 1) k0 := by
    rw [tab_getD _ _ (by nlinarith), tval_ji _ (by omega), ite_eq_left (by omega)]; rfl
  unfold P.lkS TlkS
  apply specSeq (R := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 9 = dz c k0 ∧
      ∀ x, x ≠ 9 → fr.getSc x = fr0.getSc x)
  · unfold P.dkS
    apply specIte hZ (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (fun fr h => by
      rw [h]; exact h0B)
    · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
        (by simp [Expr.nodes])
      rintro fr ⟨hfr, hc⟩
      rw [hfr] at hc ⊢
      have hk0 : k0 = 0 := by
        by_contra h; apply hc; simp [evalE, h016, h]
      have hv : |evalE fr0 (P.C 1)| ≤ Z := by simp [evalE]; have := hZ.1; omega
      exact ⟨h0B, hv, h0B.setSc (by norm_num) (by norm_num) (by norm_num) hv, rfl,
        by simp [evalE, hk0, dz], fun x h9 => by simp [h9]⟩
    · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
        (by simp [Expr.nodes])
      rintro fr ⟨hfr, hc⟩
      rw [hfr] at hc ⊢
      have hk0 : k0 ≠ 0 := by
        intro h; revert hc; simp [evalE, h016, h]
      obtain ⟨k1, rfl⟩ : ∃ k1, k0 = k1 + 1 := ⟨k0 - 1, by omega⟩
      have ev : evalE fr0 (P.Tat (.sub (P.V 16) (P.C 1)) (.sub (P.V 16) (P.C 1))) =
          dz c (k1 + 1) := by
        rw [eval_Tat h0B.hn (j := k1) (i := k1) (by simp [evalE, h016]) (by simp [evalE, h016]),
            h0T,
          tab_getD _ _ (by nlinarith), tval_ji _ (by omega), ite_eq_left le_rfl]; rfl
      rw [ev]
      have hv := hd (k1 + 1) (by omega)
      exact ⟨h0B, hv, h0B.setSc (by norm_num) (by norm_num) (by norm_num) hv, rfl, by simp,
        fun x h9 => by simp [h9]⟩
  · have hcond : ∀ fr, (Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 9 = dz c k0 ∧
        ∀ x, x ≠ 9 → fr.getSc x = fr0.getSc x) →
        (evalE fr (.mul (.eq (P.V 10) (P.C 0)) P.lvTest) ≠ 0 ↔
          fr0.getSc 10 = 0 ∧ lovViol c k0 = true) := by
      rintro fr ⟨hB, har, h9, hx⟩
      have hT : fr.getAr 1 = tab c n (n * n) := by simp only [Frame.getAr, har]; exact h0T
      have e16 : evalE fr (P.V 16) = (k0 : ℤ) := by simp [evalE, hx 16 (by norm_num), h016]
      have e16' : evalE fr (.add (P.V 16) (P.C 1)) = ((k0 + 1 : ℕ) : ℤ) := by
        show evalE fr (P.V 16) + 1 = _; rw [e16]; push_cast; ring
      have t1 := eval_Tat hB.hn e16' e16'
      have t2 := eval_Tat hB.hn e16 e16
      have t3 := eval_Tat hB.hn e16' e16
      rw [hT] at t1 t2 t3
      rw [T1] at t1; rw [T2] at t2; rw [T3] at t3
      have e10 : evalE fr (P.V 10) = fr0.getSc 10 := by simp [evalE, hx 10 (by norm_num)]
      have e9 : evalE fr (P.V 9) = dz c k0 := by simp [evalE, h9]
      show ((if evalE fr (P.V 10) = evalE fr (P.C 0) then 1 else 0) *
        (if evalE fr (P.C 4) * evalE fr (P.V 9) *
            evalE fr (P.Tat (.add (P.V 16) (P.C 1)) (.add (P.V 16) (P.C 1))) <
          evalE fr (P.C 3) * (evalE fr (P.Tat (P.V 16) (P.V 16)) *
            evalE fr (P.Tat (P.V 16) (P.V 16))) -
          evalE fr (P.C 4) * (evalE fr (P.Tat (.add (P.V 16) (P.C 1)) (P.V 16)) *
            evalE fr (P.Tat (.add (P.V 16) (P.C 1)) (P.V 16))) then 1 else 0) : ℤ) ≠ 0 ↔ _
      simp only [e10, e9, t1, t2, t3, show evalE fr (P.C 0) = 0 from rfl,
        show evalE fr (P.C 3) = 3 from rfl, show evalE fr (P.C 4) = 4 from rfl, lovViol,
        decide_eq_true_eq, sq]
      by_cases h1 : fr0.getSc 10 = 0 <;>
        by_cases h2 : 4 * dz c k0 * dz c (k0 + 2) <
          3 * (dz c (k0 + 1) * dz c (k0 + 1)) - 4 * (lam c (k0 + 1) k0 * lam c (k0 + 1) k0) <;>
        simp [h1, h2]
    apply specIte hZ (by simp [Expr.SmallC, P.lvTest]) (by simp [Expr.nodes, P.lvTest])
      (fun _ h => h.1)
    · apply Spec.pure_pre (φ := fr0.getSc 10 = 0 ∧ lovViol c k0 = true)
      · rintro fr ⟨hfr, hc⟩; exact (hcond fr hfr).1 hc
      rintro ⟨h10, hv⟩
      apply specSeq (R := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 10 = 1 ∧
          ∀ x, x ≠ 9 → x ≠ 10 → fr.getSc x = fr0.getSc x)
      · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
          (by simp [Expr.nodes])
        rintro fr ⟨⟨hB, har, h9, hx⟩, -⟩
        have hv1 : |evalE fr (P.C 1)| ≤ Z := by simp [evalE]; have := hZ.1; omega
        exact ⟨hB, hv1, hB.setSc (by norm_num) (by norm_num) (by norm_num) hv1, har,
          by simp [evalE], fun x h9' h10' => by simp [h10', hx x h9']⟩
      · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
          (by simp [Expr.nodes])
        rintro fr ⟨hB, har, h10', hx⟩
        have ev : evalE fr (P.V 16) = (k0 : ℤ) := by
          simp [evalE, hx 16 (by norm_num) (by norm_num), h016]
        rw [ev]
        have hv' : |(k0 : ℤ)| ≤ Z := by
          rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : k0 ≤ Z)
        refine ⟨hB, hv', hB.setSc (by norm_num) (by norm_num) (by norm_num) hv', har, ?_,
          fun x h9 h10'' h13 => by simp [h13, hx x h9 h10'']⟩
        right
        refine ⟨by simp [h10'], k0, by simp, hk, hv, ?_⟩
        rcases hF with ⟨-, hF⟩ | ⟨h1, -⟩
        · exact hF
        · rw [h10] at h1; cases h1
    · refine (specSkip (fun fr h => h.1.1)).mono (fun _ h => h) ?_ (by omega) le_rfl
      rintro fr ⟨hfr, hc⟩
      obtain ⟨hB, har, h9, hx⟩ := hfr
      refine ⟨hB, har, ?_, fun x h9' _ _ => hx x h9'⟩
      have hc' := (hcond fr ⟨hB, har, h9, hx⟩).not.1 (by simpa using hc)
      have hF' := hF.congr (fr' := fr) (hx 10 (by norm_num)) (hx 13 (by norm_num))
      rcases hF' with ⟨h10, hF'⟩ | hF'
      · left
        refine ⟨h10, fun k hk' => ?_⟩
        rcases Nat.lt_or_ge k k0 with h1 | h1
        · exact hF' k h1
        · have : k = k0 := by omega
          subst this
          rw [hx 10 (by norm_num)] at h10
          simpa [h10] using hc'
      · exact Or.inr hF'

/-- Time of `findLS`. -/
def TfindLS (n m Z : ℕ) : ℕ :=
  Cs n m Z + (Cs n m Z + ((n - 1 - 0) * (Cs n m Z + (TlkS n m Z + Cs n m Z)) + Cs n m Z))

theorem findLS_spec (hZ : ZOk n m Z) (hn : 1 ≤ n) (c : ℕ → Fin m → ℤ)
    (hd : ∀ l ≤ n, |dz c l| ≤ Z) (fr0 : Frame) (h0B : Base n m Z fr0)
    (h0T : fr0.getAr 1 = tab c n (n * n)) :
    Spec procs P.findLS (fun fr => fr = fr0)
      (fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ FoundLv n c fr (n - 1) ∧
        ∀ x, x ≠ 9 → x ≠ 10 → x ≠ 13 → x ≠ 16 → fr.getSc x = fr0.getSc x)
      (TfindLS n m Z) (Fb n m Z) := by
  have hZn := hZ.n_le
  unfold P.findLS TfindLS
  apply specSeq (R := fun fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ FoundLv n c fr 0 ∧
      ∀ x, x ≠ 10 → fr.getSc x = fr0.getSc x)
  · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
      (by simp [Expr.nodes])
    intro fr hfr; rw [hfr]
    refine ⟨h0B, by simp [evalE], h0B.setSc (by norm_num) (by norm_num) (by norm_num)
      (by simp [evalE]), rfl, Or.inl ⟨by simp [evalE], fun k hk => by omega⟩,
      fun x h10 => by simp [h10]⟩
  apply specFor 0 (n - 1) (fun k0 fr => Base n m Z fr ∧ fr.ar = fr0.ar ∧ fr.getSc 16 = k0 ∧
      FoundLv n c fr k0 ∧ ∀ x, x ≠ 9 → x ≠ 10 → x ≠ 13 → x ≠ 16 → fr.getSc x = fr0.getSc x)
    hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
    (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (Nat.zero_le _) (by omega)
  · rintro fr ⟨hB, har, hF, hx⟩
    refine ⟨hB, by simp [evalE], hB.setSc (by norm_num) (by norm_num) (by norm_num)
      (by simp [evalE]), har, by simp [evalE], hF.congr (by simp) (by simp),
      fun x _ h10 _ h16 => by simp [h16, hx x h10]⟩
  · rintro t fr ⟨hB, -, h16, -, -⟩
    exact ⟨hB, h16, by simp [evalE, hB.hn]; omega⟩
  · intro k0 _ hk0
    apply Spec.of_eq
    rintro fr1 ⟨h1B, h1ar, h116, h1F, h1x⟩
    have h1T : fr1.getAr 1 = tab c n (n * n) := by simp only [Frame.getAr, h1ar]; exact h0T
    refine (lkS_spec hZ c hd (by omega) fr1 h1B h1T h116 h1F).mono (fun _ h => h) ?_ le_rfl le_rfl
    rintro fr ⟨hB, har, hF, hx⟩
    have h16 : fr.getSc 16 = k0 := by rw [hx 16 (by norm_num) (by norm_num) (by norm_num), h116]
    have hB' := hB.setSc (x := 16) (v := (k0 : ℤ) + 1) (by norm_num) (by norm_num)
      (by norm_num) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega))
    refine ⟨hB, h16, hB', by simp [har, h1ar], by simp, hF.congr (by simp) (by simp), ?_⟩
    intro x h9 h10 h13 h16'
    simp [h16', hx x h9 h10 h13, h1x x h9 h10 h13 h16']
  · rintro fr ⟨hB, har, -, hF, hx⟩
    exact ⟨hB, har, hF, hx⟩

end FL

/-! ### Swapping two rows -/

section SW

variable {n m Z : ℕ} {procs : List Stmt}

/-- Time of `swS`. -/
def Tsw (n m Z : ℕ) : ℕ :=
  Cs n m Z + ((m - 0) * (Cs n m Z + ((Cs n m Z + (Cs n m Z + Cs n m Z)) + Cs n m Z)) + Cs n m Z)

theorem swS_spec (hZ : ZOk n m Z) (hmZ : m ≤ Z) (c : ℕ → Fin m → ℤ) {fk : ℕ} (hk : fk + 1 < n)
    (fr0 : Frame) (h0B : Base n m Z fr0) (h0A : fr0.getAr 0 = encB n m c)
    (h013 : fr0.getSc 13 = fk) :
    Spec procs P.swS (fun fr => fr = fr0)
      (fun fr => Base n m Z fr ∧ fr.getAr 0 = encB n m (swapRows c fk) ∧
        fr.getAr 1 = fr0.getAr 1 ∧ ∀ x, x ≠ 6 → x ≠ 8 → fr.getSc x = fr0.getSc x)
      (Tsw n m Z) (Fb n m Z) := by
  set cs : ℕ → ℕ → Fin m → ℤ := fun t row col =>
    if (col : ℕ) < t then swapRows c fk row col else c row col
  have cs0 : cs 0 = c := by funext row col; simp [cs]
  have csm : cs m = swapRows c fk := by funext row col; simp [cs, col.2]
  -- entries of the basis are bounded
  have hbd : ∀ row < n, ∀ col : Fin m, |c row col| ≤ Z := by
    intro row hrow col
    apply h0B.Bb
    have hlt : row * m + col < (encB n m c).length := by rw [encB_length]; nlinarith [col.2]
    rw [h0A, ← encB_getD c hrow col.2, List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem _
  have hswap_bd : ∀ t row, row < n → ∀ col : Fin m, |cs t row col| ≤ Z := by
    intro t row hrow col
    simp only [cs, swapRows]
    split_ifs
    · apply hbd
      rw [Equiv.swap_apply_def]; split_ifs <;> omega
    · exact hbd row hrow col
  unfold P.swS Tsw
  apply specFor 0 m (fun t fr => Base n m Z fr ∧ fr.getAr 0 = encB n m (cs t) ∧
      fr.getAr 1 = fr0.getAr 1 ∧ fr.getSc 6 = t ∧ ∀ x, x ≠ 6 → x ≠ 8 → fr.getSc x = fr0.getSc x)
    hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC]) (by simp [Expr.nodes])
    (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (Nat.zero_le _) hmZ
  · intro fr hfr; rw [hfr]
    refine ⟨h0B, by simp [evalE], h0B.setSc (by norm_num) (by norm_num) (by norm_num)
      (by simp [evalE]), by rw [Frame.getAr_setSc, cs0, h0A], by simp, by simp [evalE],
      fun x h6 _ => by simp [h6]⟩
  · rintro t fr ⟨hB, -, -, h6, -⟩
    exact ⟨hB, h6, by simp [evalE, hB.hm]⟩
  · intro t _ htm
    have e13 : ∀ fr : Frame, fr.getSc 13 = fk → evalE fr (P.V 13) = (fk : ℤ) :=
      fun fr h => by simp [evalE, h]
    have e13' : ∀ fr : Frame, fr.getSc 13 = fk → evalE fr (.add (P.V 13) (P.C 1)) =
        ((fk + 1 : ℕ) : ℤ) :=
      fun fr h => by simp [evalE, h]
    have e6 : ∀ fr : Frame, fr.getSc 6 = t → evalE fr (P.V 6) = (t : ℤ) := fun fr h => by
      simp [evalE, h]
    set cs1 : ℕ → Fin m → ℤ := fun row col =>
      if row = fk ∧ (col : ℕ) = t then c (fk + 1) ⟨t, htm⟩ else cs t row col
    apply specSeq (R := fun fr => Base n m Z fr ∧ fr.getAr 0 = encB n m (cs t) ∧
        fr.getAr 1 = fr0.getAr 1 ∧ fr.getSc 6 = t ∧ fr.getSc 8 = c fk ⟨t, htm⟩ ∧
        ∀ x, x ≠ 6 → x ≠ 8 → fr.getSc x = fr0.getSc x)
    · apply specA hZ (by norm_num) (by norm_num) (by norm_num) (by simp [Expr.SmallC])
        (by simp [Expr.nodes])
      rintro fr ⟨hB, hA, hT, h6, hx⟩
      have h13 : fr.getSc 13 = fk := by rw [hx 13 (by norm_num) (by norm_num), h013]
      rw [eval_Bat (cs t) hA hB.hm (e13 fr h13) (e6 fr h6) (by omega) htm]
      have hv : cs t fk ⟨t, htm⟩ = c fk ⟨t, htm⟩ := by simp [cs]
      rw [hv]
      have hb := hbd fk (by omega) ⟨t, htm⟩
      exact ⟨hB, hb, hB.setSc (by norm_num) (by norm_num) (by norm_num) hb, hA, hT, by simp [h6],
        by simp, fun x h6' h8 => by simp [h8, hx x h6' h8]⟩
    apply specSeq (R := fun fr => Base n m Z fr ∧ fr.getAr 0 = encB n m cs1 ∧
        fr.getAr 1 = fr0.getAr 1 ∧ fr.getSc 6 = t ∧ fr.getSc 8 = c fk ⟨t, htm⟩ ∧
        ∀ x, x ≠ 6 → x ≠ 8 → fr.getSc x = fr0.getSc x)
    · apply specSetB hZ (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (by simp [Expr.SmallC])
        (by simp [Expr.nodes])
      rintro fr ⟨hB, hA, hT, h6, h8, hx⟩
      have h13 : fr.getSc 13 = fk := by rw [hx 13 (by norm_num) (by norm_num), h013]
      rw [eval_Bat (cs t) hA hB.hm (e13' fr h13) (e6 fr h6) (by omega) htm]
      have hv : cs t (fk + 1) ⟨t, htm⟩ = c (fk + 1) ⟨t, htm⟩ := by simp [cs]
      rw [hv]
      have hidx : evalE fr (P.idx2 (P.V 13) (P.V 6) 1) = ((fk * m + t : ℕ) : ℤ) := by
        show evalE fr (P.V 13) * evalE fr (P.V 1) + evalE fr (P.V 6) = _
        rw [e13 fr h13, e6 fr h6, show evalE fr (P.V 1) = m from hB.hm]; push_cast; ring
      rw [hidx, Int.toNat_natCast, hA, encB_set _ (by omega) htm]
      have hb := hbd (fk + 1) hk ⟨t, htm⟩
      have hB1 : Base n m Z (fr.setAr 0 (encB n m cs1)) := by
        apply hB.setB (encB_length _)
        intro v hv
        simp only [encB, List.mem_map, List.mem_range] at hv
        obtain ⟨p, hp, rfl⟩ := hv
        split_ifs with hpm
        · simp only [cs1]
          split_ifs
          · exact hb
          · exact hswap_bd t _ (by
              have := Nat.div_lt_iff_lt_mul (k := m) (by omega) |>.2 hp; exact this) _
        · simp
      exact ⟨hB, hb, by positivity, by nlinarith, hB1, by simp; rfl, by simp [hT], by simp [h6],
        by simp [h8], fun x h6' h8' => by simp [hx x h6' h8']⟩
    · apply specSetB hZ (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (by simp [Expr.SmallC])
        (by simp [Expr.nodes])
      rintro fr ⟨hB, hA, hT, h6, h8, hx⟩
      have h13 : fr.getSc 13 = fk := by rw [hx 13 (by norm_num) (by norm_num), h013]
      have hidx : evalE fr (P.idx2 (.add (P.V 13) (P.C 1)) (P.V 6) 1) =
          (((fk + 1) * m + t : ℕ) : ℤ) := by
        show evalE fr (.add (P.V 13) (P.C 1)) * evalE fr (P.V 1) + evalE fr (P.V 6) = _
        rw [e13' fr h13, e6 fr h6, show evalE fr (P.V 1) = m from hB.hm]; push_cast; ring
      have ev8 : evalE fr (P.V 8) = c fk ⟨t, htm⟩ := by simp [evalE, h8]
      rw [hidx, ev8, Int.toNat_natCast, hA, encB_set _ hk htm]
      have hnext : (fun row (col : Fin m) => if row = fk + 1 ∧ (col : ℕ) = t then c fk ⟨t, htm⟩
          else cs1 row col) = cs (t + 1) := by
        funext row col
        simp only [cs1, cs, swapRows]
        by_cases hc : (col : ℕ) = t
        · have : col = ⟨t, htm⟩ := Fin.ext hc
          subst this
          simp only [lt_add_iff_pos_right, Nat.lt_one_iff, pos_of_gt, lt_irrefl, ite_true,
            ite_false, and_true, Nat.lt_succ_self]
          by_cases h1 : row = fk + 1
          · subst h1; simp
          · by_cases h2 : row = fk
            · subst h2; simp
            · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h2 h1]
        · have : ((col : ℕ) < t + 1 ↔ (col : ℕ) < t) := by omega
          simp [hc, this]
      rw [hnext]
      have hb := hbd fk (by omega) ⟨t, htm⟩
      have hB1 : Base n m Z (fr.setAr 0 (encB n m (cs (t + 1)))) := by
        apply hB.setB (encB_length _)
        intro v hv
        simp only [encB, List.mem_map, List.mem_range] at hv
        obtain ⟨p, hp, rfl⟩ := hv
        split_ifs with hpm
        · exact hswap_bd _ _ (Nat.div_lt_iff_lt_mul (k := m) (by omega) |>.2 hp) _
        · simp
      refine ⟨hB, hb, by positivity, by nlinarith, hB1, by simp [h6], ?_⟩
      refine ⟨hB1.setSc (by norm_num) (by norm_num) (by norm_num) (by
        rw [abs_of_nonneg (by positivity)]; exact_mod_cast (by omega : t + 1 ≤ Z)),
        by simp, by simp [hT], by simp, fun x h6' h8' => by simp [h6', hx x h6' h8']⟩
  · rintro fr ⟨hB, hA, hT, -, hx⟩
    exact ⟨hB, by rw [hA, csm], hT, hx⟩

end SW

/-! ### One step -/

section Body

variable {n m Z : ℕ} {procs : List Stmt}

/-- Time of the branch after the size scan. -/
def Tbr (n m Z : ℕ) : ℕ := Tred n m Z + TfindLS n m Z + Cs n m Z + Tsw n m Z + Cs n m Z

/-- Time of one step. -/
def Tbody (n m Z : ℕ) : ℕ := Tgs n m Z + (TfindS n m Z + (Cs n m Z + Tbr n m Z))

/-- Bounds needed by the size-reduction step. -/
def RedB (n m Z : ℕ) (c : ℕ → Fin m → ℤ) : Prop :=
  ∀ fj fi, findSize n c = some (fj, fi) →
    |roundQ (lam c fj fi) (dz c (fi + 1))| ≤ Z ∧
    ∀ s : Fin m, |c fj s - roundQ (lam c fj fi) (dz c (fi + 1)) * c fi s| ≤ Z

theorem bodyS_spec (hZ : ZOk n m Z) (hmZ : m ≤ Z) (hn : 1 ≤ n) (c : ℕ → Fin m → ℤ)
    (hG : GSB n m Z c) (hR : RedB n m Z c) (fr0 : Frame) (h0B : Base n m Z fr0)
    (h0A : fr0.getAr 0 = encB n m c) :
    Spec procs P.bodyS (fun fr => fr = fr0)
      (fun fr => Base n m Z fr ∧
        ((stepO n c = none ∧ fr.getAr 0 = encB n m c ∧ fr.getSc 2 = 1) ∨
         (∃ c', stepO n c = some c' ∧ fr.getAr 0 = encB n m c' ∧ fr.getSc 2 = fr0.getSc 2)))
      (Tbody n m Z) (Fb n m Z) := by
  unfold P.bodyS Tbody
  apply specSeq (R := fun fr => Base n m Z fr ∧ fr.getAr 0 = encB n m c ∧
      fr.getAr 1 = tab c n (n * n) ∧ fr.getSc 2 = fr0.getSc 2)
  · exact (gsS_spec hZ c hG hmZ fr0 h0B h0A).mono (fun _ h => h)
      (fun fr ⟨hB, hA, hT, hx⟩ => ⟨hB, hA, hT, hx 2 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)⟩) le_rfl le_rfl
  apply specSeq (R := fun fr => Base n m Z fr ∧ fr.getAr 0 = encB n m c ∧
      fr.getAr 1 = tab c n (n * n) ∧ fr.getSc 2 = fr0.getSc 2 ∧ FoundSz n c fr n 0)
  · apply Spec.of_eq
    rintro fr1 ⟨h1B, h1A, h1T, h12⟩
    refine (findS_spec hZ c fr1 h1B h1T).mono (fun _ h => h) ?_ le_rfl le_rfl
    rintro fr ⟨hB, har, hF, hx⟩
    refine
        ⟨hB, by simp only [Frame.getAr, har]; exact h1A, by simp only [Frame.getAr, har]; exact h1T,
      by rw [hx 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num), h12], hF⟩
  apply specIte hZ (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (fun _ h => h.1)
  · -- a size violation was found
    apply Spec.of_eq
    rintro fr2 ⟨⟨h2B, h2A, h2T, h22, h2F⟩, hc⟩
    rcases h2F.result with ⟨h10, -⟩ | ⟨-, fj, fi, h11, h12, hfs⟩
    · exact absurd (by simp [evalE, h10]) hc
    obtain ⟨hfj, hfi, -⟩ := findSize_some hfs
    obtain ⟨hr, hnew⟩ := hR fj fi hfs
    refine (redS_spec hZ hmZ c hfj hfi fr2 h2B h2A h2T h11 h12 hr hnew).mono (fun _ h => h) ?_
      (by unfold Tbr; omega) le_rfl
    rintro fr ⟨hB, hA, -, hx⟩
    refine ⟨hB, Or.inr ⟨_, by simp [stepO, hfs], hA, ?_⟩⟩
    rw [hx 2 (by norm_num) (by norm_num), h22]
  · -- no size violation
    apply Spec.pure_pre (φ := findSize n c = none)
    · rintro fr ⟨⟨hB, -, -, -, hF⟩, hc⟩
      rcases hF.result with ⟨-, h⟩ | ⟨h10, -⟩
      · exact h
      · exact absurd hc (by simp [evalE, h10])
    intro hfs
    refine Spec.mono (specSeq (T₁ := TfindLS n m Z) (T₂ := Cs n m Z + (Tsw n m Z + Cs n m Z))
      (R := fun fr => Base n m Z fr ∧ fr.getAr 0 = encB n m c ∧ fr.getSc 2 = fr0.getSc 2 ∧
        FoundLv n c fr (n - 1)) ?_ ?_) (fun _ h => h) (fun _ h => h) (by unfold Tbr; omega) le_rfl
    · apply Spec.of_eq
      rintro fr2 ⟨⟨h2B, h2A, h2T, h22, -⟩, -⟩
      refine (findLS_spec hZ hn c hG.d fr2 h2B h2T).mono (fun _ h => h) ?_ le_rfl le_rfl
      rintro fr ⟨hB, har, hF, hx⟩
      exact ⟨hB, by simp only [Frame.getAr, har]; exact h2A,
        by rw [hx 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num), h22], hF⟩
    apply specIte hZ (by simp [Expr.SmallC]) (by simp [Expr.nodes]) (fun _ h => h.1)
    · apply Spec.of_eq
      rintro fr3 ⟨⟨h3B, h3A, h32, h3F⟩, hc⟩
      rcases h3F.result hn with ⟨h10, -⟩ | ⟨-, fk, h13, hfl⟩
      · exact absurd (by simp [evalE, h10]) hc
      have hk := (findLov_some hfl).1
      refine (swS_spec hZ hmZ c hk fr3 h3B h3A h13).mono (fun _ h => h) ?_ (by omega) le_rfl
      rintro fr ⟨hB, hA, -, hx⟩
      refine ⟨hB, Or.inr ⟨_, by simp [stepO, hfs, hfl], hA, ?_⟩⟩
      rw [hx 2 (by norm_num) (by norm_num), h32]
    · refine Spec.mono (specA (x := 2) (e := P.C 1) hZ (by norm_num) (by norm_num) (by norm_num)
        (by simp [Expr.SmallC]) (by simp [Expr.nodes]) ?_) (fun _ h => h) (fun _ h => h)
        (by omega) le_rfl
      rintro fr ⟨⟨hB, hA, h2, hF⟩, hc⟩
      have hfl : findLov n c = none := by
        rcases hF.result hn with ⟨-, h⟩ | ⟨h10, -⟩
        · exact h
        · exact absurd hc (by simp [evalE, h10])
      have hv : |evalE fr (P.C 1)| ≤ Z := by simp [evalE]; have := hZ.1; omega
      exact ⟨hB, hv, hB.setSc (by norm_num) (by norm_num) (by norm_num) hv,
        Or.inl ⟨by simp [stepO, hfs, hfl], by simpa using hA, by simp [evalE]⟩⟩

end Body

end IntegerFactorization.LLL
