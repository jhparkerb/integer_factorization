import IntegerFactorization.Model.Compile.ArithBits

/-!
# Stages of the arithmetic subroutines

Unpacking an integer from `E` into a work stack (magnitude on the stack, sign in a flag), and
the helper lemmas for stacks and registers that the assembly uses.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-! ### Register preservation of the transfer loops -/

theorem rsame_setFlag {fl bf} {i : Fin 8} (h : ¬ fl i) (r : Reg A) (b : Bool) :
    RSame fl bf r (r.setFlag i b) := by
  refine ⟨fun j hj => ?_, fun _ _ => rfl, rfl, rfl⟩
  have : j ≠ i := fun e => h (e ▸ hj)
  simp [Reg.setFlag, Function.update_of_ne this]

theorem rsame_setBuf {fl bf} {i : Fin 2} (h : ¬ bf i) (r : Reg A) (x : Option (Sym A)) :
    RSame fl bf r (r.setBuf i x) := by
  refine ⟨fun _ _ => rfl, fun j hj => ?_, rfl, rfl⟩
  have : j ≠ i := fun e => h (e ▸ hj)
  simp [Reg.setBuf, Function.update_of_ne this]

theorem pres_stepXfer {fl bf} (h0 : ¬ bf 0) (src dst : Stk A) :
    Pres fl bf (stepXfer src dst) :=
  ⟨fun r y => rsame_setBuf h0 r y, trivial⟩

theorem pres_moveLoop {fl bf} (hf : ¬ fl 0) (hb : ¬ bf 0) (src dst : Stk A)
    (stop : Sym A → Bool) : Pres fl bf (moveLoop src dst stop) :=
  ⟨pres_stepXfer hb src dst, fun r => rsame_setFlag hf r _⟩

theorem pres_moveThrough {fl bf} (hf : ¬ fl 0) (hb : ¬ bf 0) (src dst : Stk A)
    (stop : Sym A → Bool) : Pres fl bf (moveThrough src dst stop) :=
  ⟨fun r => rsame_setFlag hf r _, pres_moveLoop hf hb src dst stop⟩

theorem pres_moveAll {fl bf} (hf : ¬ fl 0) (hb : ¬ bf 0) (src dst : Stk A) :
    Pres fl bf (moveAll src dst) :=
  ⟨fun r => rsame_setFlag hf r _, ⟨fun r y => rsame_setBuf hb r y, trivial,
    fun r => rsame_setFlag hf r _⟩⟩

/-! ### Stacks -/

/-- Pointwise form of two successive updates. -/
theorem pt_of_upd2 {c c' : MCfg A} {a b : Stk A} {la lb : List (Sym A)} (hab : a ≠ b)
    (h : c'.stk = Function.update (Function.update c.stk a la) b lb) :
    c'.stk a = la ∧ c'.stk b = lb ∧ ∀ k, k ≠ a → k ≠ b → c'.stk k = c.stk k := by
  refine ⟨?_, ?_, fun k h1 h2 => ?_⟩
  · rw [h, Function.update_of_ne hab, Function.update_self]
  · rw [h, Function.update_self]
  · rw [h, Function.update_of_ne h2, Function.update_of_ne h1]

/-! ### Unpacking an integer -/

/-- Move the integer on top of `E` to the work stack `dst` (least significant bit on top, no
sign cell) and set flag `fl` to whether it is negative. Uses `W 0` as scratch (empty). -/
def unpackCode (dst : Stk A) (fl : Fin 8) : Code A :=
  .seq (moveThrough .E (.W 0) isTerm)
    (.seq (.pop (.W 0) fun r y => r.setBuf 0 y)
      (.seq (.op fun r => r.setFlag fl (match r.buf 0 with | some .neg => true | _ => false))
        (moveAll (.W 0) dst)))

theorem unpack_sp (dst : Stk A) (fl : Fin 8) (hE : dst ≠ .E) (hW : dst ≠ .W 0) (hfl : fl ≠ 0)
    (v : ℤ) (rest : List (Sym A)) (c : MCfg A) (hcE : c.stk .E = encInt A v ++ rest)
    (hcW : c.stk (.W 0) = []) :
    Sp A (unpackCode dst fl) c (fun c' => c'.stk .E = rest ∧ c'.stk (.W 0) = [] ∧
      c'.stk dst = bitsL A v.natAbs ++ c.stk dst ∧
      (∀ k, k ≠ .E → k ≠ .W 0 → k ≠ dst → c'.stk k = c.stk k) ∧
      c'.reg.flag fl = decide (v < 0) ∧
      RSame (fun i => i ≠ 0 ∧ i ≠ fl) (fun j => j ≠ 0) c.reg c'.reg ∧ c'.size + 1 = c.size)
      (11 * bitlen v + 25) c.size := by
  have hne : (Stk.E : Stk A) ≠ .W 0 := by simp
  have hdW : (Stk.W 0 : Stk A) ≠ dst := hW.symm
  have hys : ∀ x ∈ (Nat.bits v.natAbs).map (bitSym A), isTerm x = false := by
    intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx; simp
  have hE' : c.stk .E = (Nat.bits v.natAbs).map (bitSym A) ++ signSym v :: rest := by
    rw [hcE, encInt_eq]; simp
  have hlen : ((Nat.bits v.natAbs).map (bitSym A)).length = bitlen v := by
    simp [length_bits_natAbs]
  have h1 := moveThrough_sp .E (.W 0) hne isTerm _ hys (signSym v) (isTerm_signSym v) rest c hE'
  rw [hlen] at h1
  have hmain : Sp A (unpackCode dst fl) c (fun c' => c'.stk .E = rest ∧ c'.stk (.W 0) = [] ∧
      c'.stk dst = bitsL A v.natAbs ++ c.stk dst ∧
      (∀ k, k ≠ .E → k ≠ .W 0 → k ≠ dst → c'.stk k = c.stk k) ∧
      c'.reg.flag fl = decide (v < 0) ∧ c'.size + 1 = c.size)
      (11 * bitlen v + 25) c.size := by
    refine Sp.seq (T₁ := 6 * bitlen v + 9) (T₂ := 5 * bitlen v + 12) (S₂ := c.size) h1
      (fun c₁ ⟨q1, q2⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
    obtain ⟨p1, p2, p3⟩ := pt_of_upd2 hne q1
    have hW1 : c₁.stk (.W 0) = signSym v :: ((Nat.bits v.natAbs).map (bitSym A)).reverse := by
      rw [p2, hcW]; simp
    refine Sp.seq (T₁ := 1) (T₂ := 5 * bitlen v + 10) (S₂ := c.size)
      (popBuf_sp (.W 0) c₁ _ _ hW1) (fun c₂ ⟨r1, r2, r3⟩ => ?_) |>.mono (fun c' h => h)
      (by omega) (by simp; omega)
    refine Sp.seq (T₁ := 1) (T₂ := 5 * bitlen v + 8) (S₂ := c.size) (Sp.op _ c₂)
      (fun c₃ hc₃ => ?_) |>.mono (fun c' h => h) (by omega) (by simp; omega)
    subst hc₃
    have hW2 : c₂.stk (.W 0) = ((Nat.bits v.natAbs).map (bitSym A)).reverse := by
      rw [r1]; simp
    have h4 := moveAll_sp (.W 0) dst hdW _ ⟨c₂.reg.setFlag fl
      (match c₂.reg.buf 0 with | some .neg => true | _ => false), c₂.stk⟩ hW2
    refine (h4.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
      (pres_moveAll (by simp) (by simp) _ _)).mono (fun c' ⟨⟨s1, s2⟩, s3⟩ => ?_)
      (by simp only [List.length_reverse, List.length_map, length_bits_natAbs]; omega)
      (by show c₂.size ≤ c.size; omega)
    obtain ⟨t1, t2, t3⟩ := pt_of_upd2 hdW s1
    have hd1 : c₂.stk dst = c.stk dst := by
      rw [r1, Function.update_of_ne hW, p3 _ hE hW]
    have hE2 : c₂.stk .E = rest := by rw [r1, Function.update_of_ne hne, p1]
    have hsz : c'.size = c₂.size := s2
    refine ⟨(t3 _ hne hE.symm).trans hE2, t1, ?_, fun k h1 h2 h3 => ?_, ?_, by omega⟩
    · rw [t2]
      show (((Nat.bits v.natAbs).map (bitSym A)).reverse.reverse ++ c₂.stk dst) = _
      rw [hd1]; simp [bitsL]
    · rw [t3 k h2 h3]
      show c₂.stk k = _
      rw [r1, Function.update_of_ne h2, p3 k h1 h2]
    · have := s3.1 fl hfl
      rw [this]
      show (c₂.reg.setFlag fl _).flag fl = _
      rw [Reg.setFlag_flag_same, r2]
      by_cases hv : v < 0 <;> simp [hv, signSym]
  refine (hmain.pres (fl := fun i => i ≠ 0 ∧ i ≠ fl) (bf := fun j => j ≠ 0) ?_).mono
    (fun c' ⟨⟨q1, q2, q3, q4, q5, q6⟩, q7⟩ => ⟨q1, q2, q3, q4, q5, q7, q6⟩) le_rfl le_rfl
  refine ⟨pres_moveThrough (by simp) (by simp) _ _ _, fun r x => rsame_setBuf (by simp) r x,
    fun r => rsame_setFlag (by simp) r _, pres_moveAll (by simp) (by simp) _ _⟩

/-! ### Running the zip loop -/

/-- Set `flag 0` and run the zip loop. -/
def zipRunCode (X Y Z T : Stk A) (st : ZSpec A) : Code A :=
  .seq (.op fun r => r.setFlag 0 true) (zipWhile X Y Z T st)

theorem zipRun_sp (X Y Z T : Stk A) (hxy : X ≠ Y) (hxz : X ≠ Z) (hxt : X ≠ T) (hyz : Y ≠ Z)
    (hyt : Y ≠ T) (hzt : Z ≠ T) (st : ZSpec A) (c : MCfg A) (n : ℕ) (res : ZRes A)
    (h : zipSem st n (c.stk X) (c.stk Y) (c.reg.setFlag 0 true) = some res) :
    Sp A (zipRunCode X Y Z T st) c (fun c' => c'.reg = res.r ∧ c'.stk X = res.xs ∧
      c'.stk Y = res.ys ∧ c'.stk Z = res.zs.reverse ++ c.stk Z ∧
      c'.stk T = res.ts.reverse ++ c.stk T ∧
      (∀ k, k ≠ X → k ≠ Y → k ≠ Z → k ≠ T → c'.stk k = c.stk k) ∧
      c'.size ≤ c.size + 2 * res.iters) (1 + (12 * res.iters + 1) + 1)
      (c.size + 2 * res.iters) := by
  have hz := zipWhile_sp X Y Z T hxy hxz hxt hyz hyt hzt st n
    (⟨c.reg.setFlag 0 true, c.stk⟩ : MCfg A) res (by simp) h
  exact Sp.op_seq _ hz (by omega)

/-- Magnitude addition: `W 2 = X`, `W 1 = Y` (normalized), carry `flag 3` clear. The sum is
left on `W 0` (most significant bit on top). -/
theorem addRun_sp (X Y : ℕ) (c : MCfg A) (h2 : c.stk (.W 2) = bitsL A X)
    (h1 : c.stk (.W 1) = bitsL A Y) (hc : c.reg.flag 3 = false) :
    Sp A (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) addSpec) c (fun c' =>
      c'.stk (.W 2) = [] ∧ c'.stk (.W 1) = [] ∧
      c'.stk (.W 0) = (bitsL A (X + Y)).reverse ++ c.stk (.W 0) ∧
      c'.stk (.W 3) = c.stk (.W 3) ∧
      (∀ k, k ≠ .W 2 → k ≠ .W 1 → k ≠ .W 0 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
      c'.reg.flag 3 = false ∧ c'.reg.flag 0 = false ∧
      RSame (fun i => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c.reg c'.reg ∧
      c'.size ≤ c.size + 2 * (max X.size Y.size + 2))
      (12 * (max X.size Y.size + 2) + 3) (c.size + 2 * (max X.size Y.size + 2)) := by
  obtain ⟨res, hres, r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
    add_sem_aux (A := A) (X + Y + ((c.reg.setFlag 0 true).flag 3).toNat) X Y
      (c.reg.setFlag 0 true) rfl
  have hz := zipRun_sp (.W 2) (.W 1) (.W 0) (.W 3) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) addSpec c res.iters res (by rw [h2, h1]; exact hres _ le_rfl)
  have hf3 : (c.reg.setFlag 0 true).flag 3 = false := by
    show (Function.update c.reg.flag 0 true) 3 = false
    rw [Function.update_of_ne (by decide)]; exact hc
  refine hz.mono (fun c' ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_) (by omega) (by omega)
  have hrs : RSame (fun i : Fin 8 => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c.reg c'.reg := by
    rw [q1]
    refine RSame.trans (r₂ := c.reg.setFlag 0 true) ⟨fun i hi => ?_, fun _ h => h.elim, rfl, rfl⟩ r7
    simp [Reg.setFlag, Function.update_of_ne hi.1]
  refine ⟨by rw [q2, r1], by rw [q3, r2], ?_, by rw [q5, r3]; simp, q6, by rw [q1]; exact r5,
    by rw [q1]; exact r6, hrs, by omega⟩
  rw [q4, r4]
  simp [hf3]

theorem setFlag0_flag3 (r : Reg A) : (r.setFlag 0 true).flag 3 = r.flag 3 := by
  show (Function.update r.flag 0 true) 3 = r.flag 3
  rw [Function.update_of_ne (by decide)]

/-- Magnitude subtraction on digit lists: `W 2 = digsL m x`, `W 1 = digsL m' y`. The `max m m'`
low digits of `x - y - borrow` are left on `W 0` (most significant digit on top), the borrow out
in `flag 3`. -/
theorem subRun_sp (m m' x y : ℕ) (hx : x < 2 ^ m) (hy : y < 2 ^ m') (c : MCfg A)
    (h2 : c.stk (.W 2) = digsL A m x) (h1 : c.stk (.W 1) = digsL A m' y) :
    Sp A (zipRunCode (.W 2) (.W 1) (.W 0) (.W 3) subSpec) c (fun c' =>
      c'.stk (.W 2) = [] ∧ c'.stk (.W 1) = [] ∧
      c'.stk (.W 0) = (digsL A (max m m') (subVal (max m m') x y (c.reg.flag 3).toNat)).reverse ++
        c.stk (.W 0) ∧
      c'.stk (.W 3) = c.stk (.W 3) ∧
      (∀ k, k ≠ .W 2 → k ≠ .W 1 → k ≠ .W 0 → k ≠ .W 3 → c'.stk k = c.stk k) ∧
      c'.reg.flag 3 = decide (x < y + (c.reg.flag 3).toNat) ∧ c'.reg.flag 0 = false ∧
      RSame (fun i => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c.reg c'.reg ∧
      c'.size ≤ c.size + 2 * (max m m' + 1))
      (12 * (max m m' + 1) + 3) (c.size + 2 * (max m m' + 1)) := by
  obtain ⟨res, hres, r1, r2, r3, r4, r5, r6, r7, r8⟩ :=
    sub_sem_aux (A := A) (m + m') m m' x y (c.reg.setFlag 0 true) rfl hx hy
  have hz := zipRun_sp (.W 2) (.W 1) (.W 0) (.W 3) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp) subSpec c res.iters res (by rw [h2, h1]; exact hres _ le_rfl)
  rw [setFlag0_flag3] at r4 r5
  refine hz.mono (fun c' ⟨q1, q2, q3, q4, q5, q6, q7⟩ => ?_) (by omega) (by omega)
  have hrs : RSame (fun i : Fin 8 => i ≠ 0 ∧ i ≠ 3) (fun _ => False) c.reg c'.reg := by
    rw [q1]
    refine RSame.trans (r₂ := c.reg.setFlag 0 true) ⟨fun i hi => ?_, fun _ h => h.elim, rfl, rfl⟩ r7
    simp [Reg.setFlag, Function.update_of_ne hi.1]
  refine ⟨by rw [q2, r1], by rw [q3, r2], by rw [q4, r4], by rw [q5, r3]; simp, q6,
    by rw [q1, r5], by rw [q1]; exact r6, hrs, by omega⟩

/-! ### Stripping leading zeros -/

/-- Is the cell `b0`? -/
def isB0 : Option (Sym A) → Bool
  | some .b0 => true
  | _ => false

/-- Pop cells off `Z` while they are `b0`; leave the first other cell (if any) in place. Flag
`fnz` records whether a cell was left. -/
def stripBody (Z : Stk A) (fnz : Fin 8) : Code A :=
  .seq (.pop Z fun r y => r.setBuf 0 y)
    (.ite (fun r => isB0 (r.buf 0)) (.op id)
      (.seq (condPush Z fun r => r.buf 0)
        (.op fun r => (r.setFlag 0 false).setFlag fnz (r.buf 0).isSome)))

/-- The strip loop. -/
def stripLoop (Z : Stk A) (fnz : Fin 8) : Code A := .while (fun r => r.flag 0) (stripBody Z fnz)

theorem stripBody_zero_sp (Z : Stk A) (fnz : Fin 8) (c : MCfg A) (rest : List (Sym A))
    (hs : c.stk Z = .b0 :: rest) :
    Sp A (stripBody Z fnz) c (fun c' => c'.stk = Function.update c.stk Z rest ∧
      c'.reg.flag 0 = c.reg.flag 0 ∧ c'.size + 1 = c.size) 4 c.size := by
  unfold stripBody
  refine Sp.seq (T₁ := 1) (T₂ := 2) (S₂ := c.size) (popBuf_sp Z c _ _ hs)
    (fun c₁ ⟨q2, q1, q3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  refine (Sp.ite (T := 1) (S := c.size) ?_ ?_).mono (fun c' h => h) le_rfl le_rfl
  · intro _
    refine (Sp.op id c₁).mono (fun c' hc' => ?_) le_rfl (by omega)
    subst hc'
    refine ⟨q2, ?_, q3⟩
    show c₁.reg.flag 0 = _; rw [q1]; simp [Reg.setBuf]
  · intro hf
    exfalso
    rw [q1] at hf
    simp [isB0] at hf

theorem stripBody_stop_sp (Z : Stk A) (fnz : Fin 8) (hfnz : fnz ≠ 0) (c : MCfg A)
    (hs : isB0 (c.stk Z).head? = false) :
    Sp A (stripBody Z fnz) c (fun c' => c'.stk = c.stk ∧ c'.reg.flag 0 = false ∧
      c'.reg.flag fnz = (c.stk Z).head?.isSome ∧ c'.size ≤ c.size) 8 (c.size + 1) := by
  unfold stripBody
  have key : ∀ c₁ : MCfg A, c₁.reg.buf 0 = (c.stk Z).head? → c₁.stk = Function.update c.stk Z
      (c.stk Z).tail → c₁.size ≤ c.size →
      Sp A (.ite (fun r => isB0 (r.buf 0)) (.op id)
        (.seq (condPush Z fun r => r.buf 0)
          (.op fun r => (r.setFlag 0 false).setFlag fnz (r.buf 0).isSome))) c₁
        (fun c' => c'.stk = c.stk ∧ c'.reg.flag 0 = false ∧
          c'.reg.flag fnz = (c.stk Z).head?.isSome ∧ c'.size ≤ c.size) 6 (c.size + 1) := by
    intro c₁ hb hst hsz
    refine (Sp.ite (T := 5) (S := c.size + 1) ?_ ?_).mono (fun c' h => h) le_rfl le_rfl
    · intro hf
      rw [hb] at hf
      rw [hs] at hf
      exact absurd hf (by simp)
    · intro _
      refine Sp.seq (T₁ := 2) (T₂ := 1) (S₂ := c.size + 1) (condPush_sp Z (fun r => r.buf 0) c₁)
        (fun c₂ ⟨r1, r2, r3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp; omega)
      refine (Sp.op _ c₂).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'
      have hb2 : c₂.reg.buf 0 = (c.stk Z).head? := by rw [r1, hb]
      have hstk : c₂.stk = c.stk := by
        rw [r2, hst, hb]
        have : (c.stk Z).head?.toList ++ (c.stk Z).tail = c.stk Z := by
          cases c.stk Z <;> simp
        simp only [Function.update_idem, Function.update_self, this]
        exact Function.update_eq_self _ _
      refine ⟨hstk, by simp [Reg.setFlag, Function.update_of_ne hfnz.symm], ?_, ?_⟩
      · show ((c₂.reg.setFlag 0 false).setFlag fnz _).flag fnz = _
        rw [Reg.setFlag_flag_same]
        show (c₂.reg.buf 0).isSome = _
        rw [hb2]
      · show c₂.size ≤ c.size
        have : c₂.size = c.size := by unfold SM.Cfg.size; rw [hstk]
        omega
  obtain ⟨x, l, hl⟩ | hl : (∃ x l, c.stk Z = x :: l) ∨ c.stk Z = [] := by
    cases h : c.stk Z <;> simp
  swap
  · refine Sp.seq (T₁ := 1) (T₂ := 6) (S₂ := c.size + 1) (popBuf_nil_sp Z c hl)
      (fun c₁ ⟨q2, q1, q3⟩ => key c₁ ?_ ?_ ?_) |>.mono (fun c' h => h) (by omega) (by simp)
    · rw [q1]; simp [Reg.setBuf, hl]
    · rw [q2]; simp [hl]
    · omega
  · refine Sp.seq (T₁ := 1) (T₂ := 6) (S₂ := c.size + 1) (popBuf_sp Z c x l hl)
      (fun c₁ ⟨q2, q1, q3⟩ => key c₁ ?_ ?_ ?_) |>.mono (fun c' h => h) (by omega) (by simp)
    · rw [q1]; simp [Reg.setBuf, hl]
    · rw [q2]; simp [hl]
    · omega

theorem stripLoop_sp (Z : Stk A) (fnz : Fin 8) (hfnz : fnz ≠ 0) (rest : List (Sym A))
    (hrest : isB0 rest.head? = false) : ∀ (k : ℕ) (c : MCfg A),
    c.stk Z = List.replicate k .b0 ++ rest → c.reg.flag 0 = true →
    Sp A (stripLoop Z fnz) c (fun c' => c'.stk = Function.update c.stk Z rest ∧
      c'.reg.flag 0 = false ∧ c'.reg.flag fnz = rest.head?.isSome ∧ c'.size ≤ c.size)
      (5 * k + 10) (c.size + 1) := by
  intro k
  induction k with
  | zero =>
    intro c hc hf
    simp only [List.replicate_zero, List.nil_append] at hc
    have hb := stripBody_stop_sp Z fnz hfnz c (by rw [hc]; exact hrest)
    have hl : ∀ c₁ : MCfg A, (c₁.stk = c.stk ∧ c₁.reg.flag 0 = false ∧
        c₁.reg.flag fnz = (c.stk Z).head?.isSome ∧ c₁.size ≤ c.size) →
        Sp A (stripLoop Z fnz) c₁ (fun c' => c'.stk = Function.update c.stk Z rest ∧
          c'.reg.flag 0 = false ∧ c'.reg.flag fnz = rest.head?.isSome ∧ c'.size ≤ c.size)
          1 (c.size + 1) := by
      rintro c₁ ⟨h1, h2, h3, h4⟩
      refine (Sp.whileF (cnd := fun r => r.flag 0) (body := stripBody Z fnz) (c := c₁)
        h2).mono (fun c' hc' => ?_) le_rfl (by omega)
      subst hc'
      refine ⟨?_, h2, ?_, h4⟩
      · rw [h1, ← hc]; exact (Function.update_eq_self _ _).symm
      · rw [h3, hc]
    refine (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h) (by omega)
      (by simp)
  | succ k ih =>
    intro c hc hf
    rw [List.replicate_succ, List.cons_append] at hc
    have hb := stripBody_zero_sp Z fnz c _ hc
    have hl : ∀ c₁ : MCfg A, (c₁.stk = Function.update c.stk Z (List.replicate k .b0 ++ rest) ∧
        c₁.reg.flag 0 = c.reg.flag 0 ∧ c₁.size + 1 = c.size) →
        Sp A (stripLoop Z fnz) c₁ (fun c' => c'.stk = Function.update c.stk Z rest ∧
          c'.reg.flag 0 = false ∧ c'.reg.flag fnz = rest.head?.isSome ∧ c'.size ≤ c.size)
          (5 * k + 10) (c.size + 1) := by
      rintro c₁ ⟨h1, h2, h3⟩
      have := ih c₁ (by rw [h1]; simp) (by rw [h2, hf])
      refine this.mono (fun c' ⟨q1, q2, q3, q4⟩ => ⟨?_, q2, q3, by omega⟩) le_rfl (by omega)
      rw [q1, h1, Function.update_idem]
    refine (Sp.whileT (cnd := fun r => r.flag 0) hf hb hl).mono (fun c' h => h) (by omega)
      (by simp only [max_le_iff]; omega)

end Compile

end IntegerFactorization.Model
