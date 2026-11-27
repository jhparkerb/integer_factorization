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

end Compile

end IntegerFactorization.Model
