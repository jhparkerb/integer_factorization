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
  .ite (.eq (V 16) (C 0)) (.assign 9 (C 1)) (.assign 9 (Tat (.sub (V 16) (C 1)) (.sub (V 16) (C 1))))

/-- The Lovász test at `k`. -/
def lvTest : Expr :=
  .lt (.mul (.mul (C 4) (V 9)) (Tat (.add (V 16) (C 1)) (.add (V 16) (C 1))))
    (.sub (.mul (C 3) (.mul (Tat (V 16) (V 16)) (Tat (V 16) (V 16))))
      (.mul (C 4) (.mul (Tat (.add (V 16) (C 1)) (V 16)) (Tat (.add (V 16) (C 1)) (V 16)))))

/-- Inspect `k`. -/
def lkS : Stmt :=
  .seq dkS (.ite (.mul (.eq (V 10) (C 0)) lvTest) (.seq (.assign 10 (C 1)) (.assign 13 (V 16))) .skip)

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
  .seq (.assign 16 (C 0)) (.seq (.clear 1) (.seq (.assign 2 (C 0)) (.while (.eq (V 2) (C 0)) bodyS)))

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
      (fr.getAr 0).set (evalE fr ie).toNat (evalE fr e) := setPad_of_lt (by rw [hB.Bl]; exact hi) _ _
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
  refine ⟨hQ, ?_, hB.size_le, hB'.size_le⟩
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
  exact ⟨hQ, by unfold Cs; omega, this⟩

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

end IntegerFactorization.LLL
