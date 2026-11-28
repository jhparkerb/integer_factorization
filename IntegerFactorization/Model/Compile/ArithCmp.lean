import IntegerFactorization.Model.Compile.ArithPrep

/-!
# Comparisons: `lt` and `eq` from the difference `a - b` on `E`
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem pres_dropAll {fl bf} (hf : ¬ fl 0) (hb : ¬ bf 0) (src : Stk A) :
    Pres fl bf (dropAll src) :=
  ⟨fun r => rsame_setFlag hf r _, fun r x => rsame_setBuf hb r x, fun r => rsame_setFlag hf r _⟩

/-- Leave on flag `4` whether the integer on top of `E` is negative, and remove it. -/
def signStage : Code A :=
  .seq (moveThrough .E (.W 0) isTerm)
    (.seq (.pop (.W 0) fun r y => r.setBuf 0 y)
      (.seq (.op fun r => r.setFlag 4 (match r.buf 0 with | some .neg => true | _ => false))
        (dropAll (.W 0))))

theorem signStage_sp (v : ℤ) (rest : List (Sym A)) (c : MCfg A)
    (hcE : c.stk .E = encInt A v ++ rest) (hcW : c.stk (.W 0) = []) :
    Sp A signStage c (fun c' => c'.stk .E = rest ∧ c'.stk (.W 0) = [] ∧
      (∀ k, k ≠ .E → k ≠ .W 0 → c'.stk k = c.stk k) ∧ c'.reg.flag 4 = decide (v < 0) ∧
      c'.size + bitlen v + 1 = c.size) (10 * bitlen v + 25) c.size := by
  have hne : (Stk.E : Stk A) ≠ .W 0 := by simp
  have hys : ∀ x ∈ (Nat.bits v.natAbs).map (bitSym A), isTerm x = false := by
    intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.1 hx; simp
  have hE' : c.stk .E = (Nat.bits v.natAbs).map (bitSym A) ++ signSym v :: rest := by
    rw [hcE, encInt_eq]; simp
  have hlen : ((Nat.bits v.natAbs).map (bitSym A)).length = bitlen v := by
    simp [length_bits_natAbs]
  have h1 := moveThrough_sp .E (.W 0) hne isTerm _ hys (signSym v) (isTerm_signSym v) rest c hE'
  rw [hlen] at h1
  unfold signStage
  refine Sp.seq (T₁ := 6 * bitlen v + 9) (T₂ := 4 * bitlen v + 14) (S₂ := c.size) h1
    (fun c₁ ⟨q1, q2⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  obtain ⟨p1, p2, p3⟩ := pt_of_upd2 hne q1
  have hW1 : c₁.stk (.W 0) = signSym v :: ((Nat.bits v.natAbs).map (bitSym A)).reverse := by
    rw [p2, hcW]; simp
  refine Sp.seq (T₁ := 1) (T₂ := 4 * bitlen v + 12) (S₂ := c.size)
    (popBuf_sp (.W 0) c₁ _ _ hW1) (fun c₂ ⟨r1, r2, r3⟩ => ?_) |>.mono (fun c' h => h)
    (by omega) (by simp; omega)
  refine Sp.seq (T₁ := 1) (T₂ := 4 * bitlen v + 10) (S₂ := c.size) (Sp.op _ c₂)
    (fun c₃ hc₃ => ?_) |>.mono (fun c' h => h) (by omega) (by simp; omega)
  subst hc₃
  have hW2 : c₂.stk (.W 0) = ((Nat.bits v.natAbs).map (bitSym A)).reverse := by
    rw [r1]; simp
  have h4 := dropAll_sp (.W 0) _ (⟨c₂.reg.setFlag 4
      (match c₂.reg.buf 0 with | some .neg => true | _ => false), c₂.stk⟩ : MCfg A) hW2
  refine (h4.pres (fl := fun i => i ≠ 0) (bf := fun j => j ≠ 0)
    (pres_dropAll (by simp) (by simp) _)).mono (fun c' ⟨⟨s1, s2⟩, s3⟩ => ?_)
    (by simp only [List.length_reverse, List.length_map, length_bits_natAbs]; omega)
    (by show c₂.size ≤ c.size; omega)
  have hsz : c'.size + (((Nat.bits v.natAbs).map (bitSym A)).reverse).length = c₂.size := s2
  simp only [List.length_reverse, List.length_map, length_bits_natAbs] at hsz
  refine ⟨?_, ?_, fun k h1 h2 => ?_, ?_, by omega⟩
  · rw [s1, Function.update_of_ne hne]
    show c₂.stk .E = _
    rw [r1, Function.update_of_ne hne, p1]
  · rw [s1, Function.update_self]
  · rw [s1, Function.update_of_ne h2]
    show c₂.stk k = _
    rw [r1, Function.update_of_ne h2, p3 k h1 h2]
  · have := s3.1 4 (by decide)
    rw [this]
    show (c₂.reg.setFlag 4 _).flag 4 = _
    rw [Reg.setFlag_flag_same, r2]
    by_cases hv : v < 0 <;> simp [hv, signSym]

/-- Leave on flag `4` whether the integer on top of `E` is zero, and remove it. -/
def zeroStage : Code A :=
  .seq (.pop .E fun r y => r.setBuf 0 y)
    (.ite (fun r => match r.buf 0 with | some .pos => true | _ => false)
      (.op fun r => r.setFlag 4 true)
      (.seq (dropThrough .E isTerm) (.op fun r => r.setFlag 4 false)))

theorem zeroStage_sp (v : ℤ) (rest : List (Sym A)) (c : MCfg A)
    (hcE : c.stk .E = encInt A v ++ rest) :
    Sp A zeroStage c (fun c' => c'.stk = Function.update c.stk .E rest ∧
      c'.reg.flag 4 = decide (v = 0) ∧ c'.size + bitlen v + 1 = c.size)
      (4 * bitlen v + 16) c.size := by
  unfold zeroStage
  by_cases hv : v = 0
  · subst hv
    have hE' : c.stk .E = .pos :: rest := by rw [hcE, encInt_zero]; rfl
    refine Sp.seq (T₁ := 1) (T₂ := 2) (S₂ := c.size) (popBuf_sp .E c _ _ hE')
      (fun c₁ ⟨q1, q2, q3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
    refine (Sp.ite (T := 1) (S := c.size) (fun _ => ?_) (fun hf => ?_)).mono (fun c' h => h)
      (by simp [bitlen]) le_rfl
    · refine (opStage _ c₁).mono (fun c' ⟨a, b, d⟩ => ⟨?_, ?_, ?_⟩) le_rfl (by omega)
      · rw [a, q1]
      · rw [b]; simp [Reg.setFlag]
      · simp [bitlen]; omega
    · exfalso; rw [q2] at hf; simp [Reg.setBuf] at hf
  · obtain ⟨b, bs, henc, hlen⟩ := encInt_of_ne (A := A) v hv
    rw [henc] at hcE
    refine Sp.seq (T₁ := 1) (T₂ := 4 * bitlen v + 14) (S₂ := c.size)
      (popBuf_sp .E c _ _ hcE) (fun c₁ ⟨q1, q2, q3⟩ => ?_) |>.mono (fun c' h => h)
      (by omega) (by simp)
    refine (Sp.ite (T := 4 * bitlen v + 13) (S := c.size) (fun hf => ?_) (fun _ => ?_)).mono
      (fun c' h => h) (by omega) le_rfl
    · exfalso; rw [q2] at hf; cases b <;> simp [Reg.setBuf, bitSym] at hf
    · have hd := dropThrough_sp (A := A) .E isTerm (bs.map (bitSym A))
        (by intro x hx; obtain ⟨b', _, rfl⟩ := List.mem_map.1 hx; simp) (signSym v)
        (by simp) rest c₁ (by rw [q1]; simp)
      refine Sp.seq (T₁ := 4 * (bs.map (bitSym A)).length + 7) (T₂ := 1) (S₂ := c.size) hd
        (fun c₂ ⟨h2a, h2b⟩ => ?_) |>.mono (fun c' h => h) (by simp only [List.length_map]; omega)
        (by simp; omega)
      refine (opStage _ c₂).mono (fun c' ⟨a, b', d⟩ => ⟨?_, ?_, ?_⟩) le_rfl (by omega)
      · rw [a, h2a, q1, Function.update_idem]
      · rw [b']; simp [Reg.setFlag, hv]
      · simp only [List.length_map] at h2b; omega

/-- Push `1` if flag `4` is set, else `0`. -/
def pushBool : Code A :=
  .ite (fun r => r.flag 4) (.seq (.push .E fun _ => .pos) (.push .E fun _ => .b1))
    (.push .E fun _ => .pos)

theorem pushStage (k : Stk A) (x : Sym A) (c : MCfg A) :
    Sp A (.push k fun _ => x) c (fun c' => c'.stk = Function.update c.stk k (x :: c.stk k) ∧
      c'.reg = c.reg ∧ c'.size = c.size + 1) 1 (c.size + 1) :=
  (Sp.push k (fun _ => x) c).mono (fun c' hc' => by
    subst hc'; exact ⟨rfl, rfl, size_push c c.reg k x⟩) le_rfl le_rfl

theorem pushBool_sp (p : Bool) (c : MCfg A) (hp : c.reg.flag 4 = p) :
    Sp A pushBool c (fun c' => c'.stk = Function.update c.stk .E
      (encInt A (if p then 1 else 0) ++ c.stk .E) ∧ c'.size ≤ c.size + 2) 4 (c.size + 2) := by
  unfold pushBool
  refine (Sp.ite (T := 3) (S := c.size + 2) (fun ht => ?_) (fun hf => ?_)).mono
    (fun c' h => h) le_rfl le_rfl
  · have hp' : p = true := hp.symm.trans ht
    subst hp'
    have h2 : ∀ c₁ : MCfg A, (c₁.stk = Function.update c.stk .E (Sym.pos :: c.stk .E) ∧
        c₁.reg = c.reg ∧ c₁.size = c.size + 1) →
        Sp A (.push .E fun _ => (Sym.b1 : Sym A)) c₁
          (fun c' => c'.stk = Function.update c.stk .E
            (encInt A (if true then 1 else 0) ++ c.stk .E) ∧ c'.size ≤ c.size + 2) 1
            (c.size + 2) := by
      rintro c₁ ⟨a, b, d⟩
      refine (pushStage .E .b1 c₁).mono (fun c' ⟨a', b', d'⟩ => ⟨?_, by omega⟩) le_rfl
        (by omega)
      rw [a', a, Function.update_idem, Function.update_self]
      simp [encInt, bitSym]
    have h1 := Sp.seq (T₁ := 1) (T₂ := 1) (S₂ := c.size + 2) (pushStage .E .pos c) h2
    exact h1.mono (fun c' h => h) (by omega) (by simp)
  · have hp' : p = false := by rw [hp] at hf; simpa using hf
    subst hp'
    refine (pushStage .E .pos c).mono (fun c' ⟨a, b, d⟩ => ⟨?_, by omega⟩) (by omega) (by omega)
    rw [a]; simp [encInt]

/-- Replace `z` on top of `E` by `1` if `z < 0`, else `0`. -/
def ltFin : Code A := .seq signStage pushBool

theorem ltFin_sp (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (z : ℤ) (c : MCfg A)
    (h : RepE A ctx fr (z :: es) c) :
    Sp A ltFin c (RepE A ctx fr ((if z < 0 then 1 else 0) :: es))
      (10 * bitlen z + 25 + 4 + 1) (c.size + 2) := by
  have hE : c.stk .E = encInt A z ++ (es.map (encInt A)).flatten := by rw [h.2.2.1]; simp
  have h1 := signStage_sp z ((es.map (encInt A)).flatten) c hE (h.stk_W 0)
  have h2 : ∀ c₁ : MCfg A, (c₁.stk .E = (es.map (encInt A)).flatten ∧ c₁.stk (.W 0) = [] ∧
      (∀ k, k ≠ .E → k ≠ .W 0 → c₁.stk k = c.stk k) ∧ c₁.reg.flag 4 = decide (z < 0) ∧
      c₁.size + bitlen z + 1 = c.size) →
      Sp A pushBool c₁ (RepE A ctx fr ((if z < 0 then 1 else 0) :: es)) 4 (c₁.size + 2) := by
    rintro c₁ ⟨q1, q2, q3, q4, q5⟩
    refine (pushBool_sp (decide (z < 0)) c₁ q4).mono (fun c₂ ⟨r1, r2⟩ => ?_) le_rfl le_rfl
    have hk : ∀ k, k ≠ .E → c₂.stk k = c.stk k := fun k hk => by
      rw [r1, Function.update_of_ne hk]
      by_cases h0 : k = .W 0
      · subst h0; rw [q2, h.stk_W 0]
      · exact q3 k hk h0
    refine h.ofCore (fun k hk' => hk k (fun e => by subst e; simp [Wk] at hk')) ?_ ?_
    · rw [r1, Function.update_self, q1]
      by_cases hz : z < 0 <;> simp [hz, encInt]
    · intro i
      rw [hk _ (by simp)]; exact h.stk_W i
  have hh := Sp.seqB (T₁ := 10 * bitlen z + 25) (T₂ := 4) (e₁ := 0) (d := 0) (e := 2) (E := 2)
    h1 (by omega) (fun c' h => by have := h.2.2.2.2; omega) h2 (by omega) (by omega)
  exact hh.mono (fun c' h => h) (by omega) (by omega)

/-- Replace `z` on top of `E` by `1` if `z = 0`, else `0`. -/
def eqFin : Code A := .seq zeroStage pushBool

theorem eqFin_sp (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (z : ℤ) (c : MCfg A)
    (h : RepE A ctx fr (z :: es) c) :
    Sp A eqFin c (RepE A ctx fr ((if z = 0 then 1 else 0) :: es))
      (4 * bitlen z + 16 + 4 + 1) (c.size + 2) := by
  have hE : c.stk .E = encInt A z ++ (es.map (encInt A)).flatten := by rw [h.2.2.1]; simp
  have h1 := zeroStage_sp z ((es.map (encInt A)).flatten) c hE
  have h2 : ∀ c₁ : MCfg A, (c₁.stk = Function.update c.stk .E ((es.map (encInt A)).flatten) ∧
      c₁.reg.flag 4 = decide (z = 0) ∧ c₁.size + bitlen z + 1 = c.size) →
      Sp A pushBool c₁ (RepE A ctx fr ((if z = 0 then 1 else 0) :: es)) 4 (c₁.size + 2) := by
    rintro c₁ ⟨q1, q4, q5⟩
    refine (pushBool_sp (decide (z = 0)) c₁ q4).mono (fun c₂ ⟨r1, r2⟩ => ?_) le_rfl le_rfl
    have hk : ∀ k, k ≠ .E → c₂.stk k = c.stk k := fun k hk => by
      rw [r1, Function.update_of_ne hk, q1, Function.update_of_ne hk]
    refine h.ofCore (fun k hk' => hk k (fun e => by subst e; simp [Wk] at hk')) ?_ ?_
    · rw [r1, Function.update_self, q1]
      by_cases hz : z = 0 <;> simp [hz, encInt]
    · intro i
      rw [hk _ (by simp)]; exact h.stk_W i
  have hh := Sp.seqB (T₁ := 4 * bitlen z + 16) (T₂ := 4) (e₁ := 0) (d := 0) (e := 2) (E := 2)
    h1 (by omega) (fun c' h => by have := h.2.2; omega) h2 (by omega) (by omega)
  exact hh.mono (fun c' h => h) (by omega) (by omega)

end Compile

end IntegerFactorization.Model
