import IntegerFactorization.Model.Compile.ArithMul

/-!
# Multiplication: the result list and the assembly

The product leaves the loop as `digs n vf ++ bits hf` on the result stack, with possibly
leading zeros; `final_list` identifies it with `bits P ++ zeros`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem digs_len : ∀ n v : ℕ, (digs n v).length = n
  | 0, _ => rfl
  | n + 1, v => by simp [digs, digs_len n]

theorem digs_pad : ∀ (n v : ℕ), v < 2 ^ n →
    digs n v = Nat.bits v ++ List.replicate (n - v.size) false
  | 0, v, hv => by
    have : v = 0 := by simpa using hv
    subst this; simp [digs]
  | n + 1, v, hv => by
    have ih := digs_pad n (v / 2) (by rw [pow_succ] at hv; omega)
    by_cases h0 : v = 0
    · subst h0
      simp [digs] at ih ⊢
      rw [ih, List.replicate_succ]
    · have hs := size_half v
      simp only [h0, ↓reduceIte] at hs
      rw [digs, ih, bits_eq_cons v h0, hs]
      simp

theorem bits_digs : ∀ (n vf hf : ℕ), vf < 2 ^ n → hf ≠ 0 →
    Nat.bits (vf + 2 ^ n * hf) = digs n vf ++ Nat.bits hf
  | 0, vf, hf, hv, hh => by
    have : vf = 0 := by simpa using hv
    subst this; simp [digs]
  | n + 1, vf, hf, hv, hh => by
    have hP : vf + 2 ^ (n + 1) * hf ≠ 0 := by
      have : 0 < 2 ^ (n + 1) * hf := Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero hh)
      omega
    have e0 : 2 ^ (n + 1) * hf = 2 * (2 ^ n * hf) := by ring
    have e1 : (vf + 2 ^ (n + 1) * hf) % 2 = vf % 2 := by rw [e0]; omega
    have e2 : (vf + 2 ^ (n + 1) * hf) / 2 = vf / 2 + 2 ^ n * hf := by rw [e0]; omega
    rw [bits_eq_cons _ hP, e1, e2, bits_digs n (vf / 2) hf (by rw [pow_succ] at hv; omega) hh]
    rfl

theorem final_list (n vf hf : ℕ) (hv : vf < 2 ^ n) :
    ∃ r, digs n vf ++ Nat.bits hf = Nat.bits (vf + 2 ^ n * hf) ++ List.replicate r false := by
  by_cases hh : hf = 0
  · subst hh
    exact ⟨n - vf.size, by simp [digs_pad n vf hv]⟩
  · exact ⟨0, by rw [bits_digs n vf hf hv hh]; simp⟩

theorem bits_reverse_head (P : ℕ) (hP : P ≠ 0) : (Nat.bits P).reverse.head? = some true := by
  induction P using Nat.strong_induction_on with
  | _ P ih =>
    rw [bits_eq_cons P hP]
    by_cases h2 : P / 2 = 0
    · have : P = 1 := by
        have := Nat.pos_of_ne_zero hP
        omega
      subst this
      simp
    · have := ih (P / 2) (by omega) h2
      obtain ⟨l, hl⟩ : ∃ l, (Nat.bits (P / 2)).reverse = true :: l := by
        cases h : (Nat.bits (P / 2)).reverse with
        | nil => rw [h] at this; simp at this
        | cons x l => rw [h] at this; simp at this; exact ⟨l, by rw [this]⟩
      simp [hl]

/-! ### After the loop -/

/-- If the result is zero, replace the tentative sign on `E` by `pos`. -/
def condFix : Code A :=
  .ite (fun r => r.flag 6) (.op id) (.seq (.pop .E fun r _ => r) (.push .E fun _ => .pos))

theorem condFix_sp (c : MCfg A) (sg : Sym A) (rest : List (Sym A))
    (hE : c.stk .E = sg :: rest) :
    Sp A condFix c (fun c' => c'.stk .E = (if c.reg.flag 6 then sg else .pos) :: rest ∧
      (∀ k, k ≠ .E → c'.stk k = c.stk k) ∧ c'.size ≤ c.size) 5 c.size := by
  unfold condFix
  refine (Sp.ite (T := 4) (S := c.size) ?_ ?_).mono (fun c' h => h) (by omega) le_rfl
  · intro hf
    refine (Sp.op id c).mono (fun c' hc' => ?_) (by omega) (by omega)
    subst hc'
    exact ⟨by simp [hf, hE], fun _ _ => rfl, le_rfl⟩
  · intro hf
    have hf' : c.reg.flag 6 = false := by simpa using hf
    have h1 := size_pop c c.reg .E sg rest hE
    refine Sp.seq (T₁ := 1) (T₂ := 2) (S₂ := c.size) (Sp.pop .E (fun r _ => r) c)
      (fun c₁ hc₁ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
    have hs1 : c₁.size + 1 = c.size := by
      have : c₁.size = (⟨c.reg, Function.update c.stk .E rest⟩ : MCfg A).size := by
        rw [hc₁]; simp [hE]
      omega
    have hst : c₁.stk = Function.update c.stk .E rest := by rw [hc₁]; simp [hE]
    refine (Sp.push' .E (fun _ => .pos) c₁ c.size (by omega)).mono
      (fun c' hc' => ?_) (by omega) le_rfl
    subst hc'
    have h2 := size_push c₁ c₁.reg .E Sym.pos
    refine ⟨?_, fun k hk => ?_, ?_⟩
    · simp [hf', hst]
    · simp [Function.update_of_ne hk, hst]
    · show Cfg.size ⟨c₁.reg, _⟩ ≤ _
      omega

/-- Normalise the sign and put the magnitude on `E`. -/
def signMove : Code A := .seq condFix (moveAll .inp .E)

theorem signMove_sp (P : ℕ) (c : MCfg A) (sg : Sym A) (rest : List (Sym A))
    (hE : c.stk .E = sg :: rest) (hin : c.stk .inp = (bitsL A P).reverse)
    (hf6 : c.reg.flag 6 = decide (P ≠ 0)) :
    Sp A signMove c (fun c' => c'.stk .E = bitsL A P ++ (if P = 0 then Sym.pos else sg) :: rest ∧
      c'.stk .inp = [] ∧ (∀ k, k ≠ .E → k ≠ .inp → c'.stk k = c.stk k) ∧ c'.size ≤ c.size)
      (5 * P.size + 14) c.size := by
  have hl := length_bitsL (A := A) P
  unfold signMove
  refine Sp.seq (T₁ := 5) (T₂ := 5 * P.size + 8) (S₂ := c.size) (condFix_sp c sg rest hE)
    (fun c₁ ⟨q1, q2, q3⟩ => ?_) |>.mono (fun c' h => h) (by omega) (by omega)
  have hin1 : c₁.stk .inp = (bitsL A P).reverse := by rw [q2 _ (by simp), hin]
  refine (moveAll_pt (fl := fun _ => False) (bf := fun _ => False) (by simp) (by simp) .inp .E
    (by simp) _ c₁ hin1).mono (fun c' ⟨u1, u2, u3, u4, u5⟩ => ?_) (by simp [hl]) (by omega)
  refine ⟨?_, u1, fun k a b => ?_, by omega⟩
  · rw [u2, q1, List.reverse_reverse]
    have : (if c.reg.flag 6 = true then sg else Sym.pos) = if P = 0 then Sym.pos else sg := by
      rw [hf6]; by_cases hP : P = 0 <;> simp [hP]
    rw [this]
  · rw [u3 k b a, q2 k a]

/-- Move the high part onto the result stack and strip its leading zeros. -/
def stripPrep : Code A :=
  .seq (moveAll (.W 0) .inp) (.seq (.op fun r => r.setFlag 0 true) (stripLoop .inp 6))

theorem stripPrep_sp (n vf hf : ℕ) (hv : vf < 2 ^ n) (c : MCfg A)
    (hW0 : c.stk (.W 0) = bitsL A hf) (hin : c.stk .inp = (digsL A n vf).reverse) :
    Sp A stripPrep c (fun c' => c'.stk .inp = (bitsL A (vf + 2 ^ n * hf)).reverse ∧
      c'.stk (.W 0) = [] ∧ c'.reg.flag 6 = decide (vf + 2 ^ n * hf ≠ 0) ∧
      (∀ k, k ≠ .W 0 → k ≠ .inp → c'.stk k = c.stk k) ∧ c'.size ≤ c.size)
      (10 * hf.size + 5 * n + 30) (c.size + 1) := by
  obtain ⟨r, hr⟩ := final_list n vf hf hv
  have hL : digsL A n vf ++ bitsL A hf = bitsL A (vf + 2 ^ n * hf) ++ List.replicate r .b0 := by
    have := congrArg (List.map (bitSym A)) hr
    simpa [digsL, bitsL, List.map_append, bitSym] using this
  have hlen : (digsL A n vf).length = n := by simp [digsL, digs_len]
  have hlh := length_bitsL (A := A) hf
  have hlP := length_bitsL (A := A) (vf + 2 ^ n * hf)
  have hcount : n + hf.size = (vf + 2 ^ n * hf).size + r := by
    have := congrArg List.length hL
    simp only [List.length_append, hlen, hlh, hlP, List.length_replicate] at this
    exact this
  unfold stripPrep
  refine Sp.seqA (T₁ := 5 * hf.size + 8) (T₂ := 5 * n + 5 * hf.size + 21) (e := 1) (d := 0)
    (moveAll_pt (fl := fun _ => False) (bf := fun _ => False) (by simp) (by simp) (.W 0) .inp
      (by simp) _ c hW0 |>.mono (fun c' h => h) (by simp [hlh]) le_rfl)
    (fun c' hc' => by have := hc'.2.2.2.1; omega) (fun c₁ ⟨q1, q2, q3, q4, q5⟩ => ?_)
    |>.mono (fun c' h => h) (by omega) (by simp only [max_le_iff]; omega)
  have hin1 : c₁.stk .inp = (List.replicate r .b0 ++ (bitsL A (vf + 2 ^ n * hf)).reverse) := by
    rw [q2, hin, ← List.reverse_append, hL, List.reverse_append, List.reverse_replicate]
  have hP0 : isB0 (A := A) (bitsL A (vf + 2 ^ n * hf)).reverse.head? = false := by
    by_cases hP : vf + 2 ^ n * hf = 0
    · rw [hP]; simp [bitsL_zero, isB0]
    · have := bits_reverse_head _ hP
      rw [bitsL, ← List.map_reverse, List.head?_map, this]
      simp [isB0, bitSym]
  have hs := stripLoop_sp (.inp : Stk A) 6 (by decide) _ hP0 r
    (⟨c₁.reg.setFlag 0 true, c₁.stk⟩ : MCfg A) hin1 (by simp)
  refine (Sp.op_seq _ hs (by omega)).mono (fun c' ⟨v1, v2, v3, v4⟩ => ?_) (by omega) le_rfl
  refine ⟨?_, ?_, ?_, fun k k0 k1 => ?_, ?_⟩
  · rw [v1]; simp
  · rw [v1, Function.update_of_ne (by simp)]; exact q1
  · rw [v3]
    by_cases hP : vf + 2 ^ n * hf = 0
    · rw [hP]; simp [bitsL_zero]
    · have := bits_reverse_head _ hP
      rw [bitsL, ← List.map_reverse, List.head?_map, this]
      simp only [Option.map_some, Option.isSome_some]
      simp only [ne_eq, hP, not_false_eq_true, decide_true]
  · rw [v1, Function.update_of_ne k1]; rw [q3 k k0 k1]
  · have e : (⟨c₁.reg.setFlag 0 true, c₁.stk⟩ : MCfg A).size = c₁.size := rfl
    omega

end Compile

end IntegerFactorization.Model
