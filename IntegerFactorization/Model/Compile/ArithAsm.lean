import IntegerFactorization.Model.Compile.ArithStage
import IntegerFactorization.Model.Compile.GetPass2

/-!
# Assembling the arithmetic subroutines

`Sp.seqA` composes stages whose space bound is stated relative to their own start
configuration. `finishCode` writes a result magnitude from `W 0` back onto `E`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- Sequential composition when the space bound of the second stage is relative to the
configuration it starts from: `Q₁` must bound the growth `d` of the first stage. -/
theorem Sp.seqA {a b : Code A} {c : MCfg A} {Q₁ Q₂ : MCfg A → Prop} {T₁ T₂ S₁ e d : ℕ}
    (h₁ : Sp A a c Q₁ T₁ S₁) (hd : ∀ c', Q₁ c' → c'.size ≤ c.size + d)
    (h₂ : ∀ c', Q₁ c' → Sp A b c' Q₂ T₂ (c'.size + e)) :
    Sp A (.seq a b) c Q₂ (T₁ + T₂ + 1) (max S₁ (c.size + d + e)) := by
  intro procs ω pos
  obtain ⟨c₁, t₁, s₁, hr₁, hq₁, ht₁, hs₁⟩ := h₁ procs ω pos
  obtain ⟨c₂, t₂, s₂, hr₂, hq₂, ht₂, hs₂⟩ := h₂ c₁ hq₁ procs ω pos
  have := hd c₁ hq₁
  exact ⟨c₂, t₁ + t₂ + 1, max s₁ s₂, Run.seq hr₁ hr₂, hq₂, by omega,
    max_le_max hs₁ (by omega)⟩

/-- Write the sign (flag 4) onto `E`, then the magnitude on `W 0` above it. -/
def finishCode : Code A :=
  .seq (.push .E fun r => if r.flag 4 then .neg else .pos) (moveAll (.W 0) .E)

theorem finish_sp (z : ℤ) (c : MCfg A) (rest : List (Sym A)) (hE : c.stk .E = rest)
    (hW : c.stk (.W 0) = (bitsL A z.natAbs).reverse) (hs : decide (z < 0) = c.reg.flag 4) :
    Sp A finishCode c (fun c' => c'.stk .E = encInt A z ++ rest ∧ c'.stk (.W 0) = [] ∧
      (∀ k, k ≠ .E → k ≠ .W 0 → c'.stk k = c.stk k) ∧ c'.size = c.size + 1)
      (5 * bitlen z + 10) (c.size + 1) := by
  have hne : (Stk.W 0 : Stk A) ≠ .E := by simp
  have hlen : ((bitsL A z.natAbs).reverse).length = bitlen z := by
    simp [bitsL, length_bits_natAbs]
  unfold finishCode
  refine Sp.seq (T₁ := 1) (T₂ := 5 * bitlen z + 8) (S₂ := c.size + 1) (Sp.push .E _ c)
    (fun c₁ hc₁ => ?_) |>.mono (fun c' h => h) (by omega) (by simp)
  subst hc₁
  have h1 := moveAll_sp (.W 0) .E hne _ (⟨c.reg, Function.update c.stk .E
    ((if c.reg.flag 4 then Sym.neg else Sym.pos) :: c.stk .E)⟩ : MCfg A) (by
      simpa [Function.update_of_ne hne] using hW)
  rw [hlen] at h1
  refine h1.mono (fun c' ⟨q1, q2⟩ => ?_) (by omega) (by simp [size_push])
  obtain ⟨t1, t2, t3⟩ := pt_of_upd2 hne q1
  have hsz := size_push c c.reg .E ((if c.reg.flag 4 then Sym.neg else Sym.pos))
  refine ⟨?_, t1, fun k h1 h2 => ?_, by omega⟩
  · rw [t2]
    show ((bitsL A z.natAbs).reverse.reverse ++ (Function.update c.stk .E _) .E) = _
    rw [Function.update_self, List.reverse_reverse, hE, encInt_eq]
    have : signSym (A := A) z = if c.reg.flag 4 then Sym.neg else Sym.pos := by
      unfold signSym
      rw [← hs]
      by_cases hz : z < 0 <;> simp [hz]
    rw [this]; simp [bitsL]
  · rw [t3 k h2 h1]
    show Function.update c.stk .E _ k = _
    rw [Function.update_of_ne h1]

theorem digs_len (n v : ℕ) : (digs n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [digs, ih]

theorem size_add_le (X Y : ℕ) : (X + Y).size ≤ max X.size Y.size + 1 := by
  rw [Nat.size_le]
  have hX : X < 2 ^ max X.size Y.size :=
    lt_of_lt_of_le (Nat.lt_size_self X) (Nat.pow_le_pow_right (by norm_num) (le_max_left _ _))
  have hY : Y < 2 ^ max X.size Y.size :=
    lt_of_lt_of_le (Nat.lt_size_self Y) (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  rw [pow_succ]; omega

end Compile

end IntegerFactorization.Model
