import IntegerFactorization.Model.Compile.DivModStage

/-!
# Division with remainder on the evaluation stack: assembly

`exists_divMod`: `div` and `mod` replace the two top entries `b`, `a` of the evaluation stack by
`a / b`, `a % b` (`Int.ediv`/`Int.emod`) in time `O(divCost)` and `O(|a| + |b|)` extra space.
`prepCode` unpacks the magnitudes, the case `b = 0` (`zero_sp`) and the case `b ≠ 0`
(`main_sp`, restoring long division) are told apart by looking at `W 1`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-- Peeking at `W 1` after unpacking: flag `7` says whether `b ≠ 0`. -/
theorem tail_sp (op : BinOp) (hop : op = .div ∨ op = .mod) (ctx : List (Sym A)) (fr : Frame)
    (es : List ℤ) (a b : ℤ) (c c₁ : MCfg A) (h : RepE A ctx fr (b :: a :: es) c)
    (hI : CoreIn ((es.map (encInt A)).flatten) a.natAbs b.natAbs (decide (a < 0))
      (xor (decide (b < 0)) false) c₁) (hfr : Fr c c₁) :
    Sp A (.seq (peekNZ (.W 1) 7) (.ite (fun r => r.flag 7) (mainCode op) (zeroCode op))) c₁
      (RepE A ctx fr (op.eval a b :: es))
      (10 + (400 * ((a.natAbs.size - b.natAbs.size + 1) * (b.natAbs.size + 3) + a.natAbs.size +
        b.natAbs.size + 4) + 200 * (a.natAbs.size + 2)) + 1 + 1)
      (c₁.size + (12 * (a.natAbs.size + b.natAbs.size + 4) + 1)) := by
  obtain ⟨hE, hW0, hW1, hW2, hW3, hf1, hf2⟩ := hI
  have hpk := peekNZ_sp (.W 1) 7 c₁
  refine (Sp.seqB (T₁ := 10) (T₂ := 400 * ((a.natAbs.size - b.natAbs.size + 1) *
    (b.natAbs.size + 3) + a.natAbs.size + b.natAbs.size + 4) + 200 * (a.natAbs.size + 2) + 1)
    (e₁ := 1) (d := 0) (e := 12 * (a.natAbs.size + b.natAbs.size + 4))
    (E := 12 * (a.natAbs.size + b.natAbs.size + 4) + 1) hpk (by omega)
    (fun c' ⟨_, _, _, hs⟩ => by omega) (fun c₂ ⟨q1, q2, q3, q4⟩ => ?_) (by omega) (by omega)).mono
    (fun c' h => h) (by omega) (by omega)
  have hcI : ∀ (X Y : ℕ) (fa fb : Bool), c₁.stk .E = (es.map (encInt A)).flatten →
      c₁.stk (.W 0) = [] → c₁.stk (.W 1) = bitsL A Y → c₁.stk (.W 2) = bitsL A X →
      c₁.stk (.W 3) = [] → c₁.reg.flag 1 = fa → c₁.reg.flag 2 = fb →
      CoreIn ((es.map (encInt A)).flatten) X Y fa fb c₂ := by
    intro X Y fa fb e0 e1 e2 e3 e4 e5 e6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [q1]; exact e0
    · rw [q1]; exact e1
    · rw [q1]; exact e2
    · rw [q1]; exact e3
    · rw [q1]; exact e4
    · rw [q3 1 (by decide)]; exact e5
    · rw [q3 2 (by decide)]; exact e6
  have hfr2 : Fr c c₂ := fun k hk => by rw [q1]; exact hfr k hk
  have hrep : ∀ z : ℤ, z = op.eval a b → ∀ c₃ : MCfg A,
      CoreOut ((es.map (encInt A)).flatten) z c₂ c₃ (12 * (a.natAbs.size + b.natAbs.size + 4)) →
      RepE A ctx fr (op.eval a b :: es) c₃ := by
    intro z hz c₃ ⟨o1, o2, o3, o4⟩
    exact h.ofCore (hfr2.trans o3) (by rw [o1, hz]; simp) o2
  by_cases hb : b = 0
  · subst hb
    have hY : (0 : ℤ).natAbs = 0 := rfl
    have hf7 : c₂.reg.flag 7 = false := by
      rw [q2]; simp [hW1, hY, bitsL_zero]
    refine (Sp.ite (T := 200 * (a.natAbs.size + 2)) (S := c₂.size + 12 * (a.natAbs.size +
      (0 : ℤ).natAbs.size + 4)) (fun ht => absurd ht (by simp [hf7])) (fun _ => ?_)).mono
      (fun c' h => h) (by omega) (by omega)
    have hX : decide (a < 0) = true → a.natAbs ≠ 0 := by
      intro hh; have := of_decide_eq_true hh; omega
    have hf2' : c₁.reg.flag 2 = false := by simpa using hf2
    refine (zero_sp op hop _ (decide (a < 0)) a.natAbs hX c₂
      (hcI a.natAbs 0 (decide (a < 0)) false hE hW0 (by rw [hW1, hY]) hW2 hW3 hf1 hf2')).mono
      (fun c₃ ho => ?_) le_rfl (by omega)
    exact hrep _ (eval_zero op hop a).symm c₃ (ho.mono (by omega))
  · have hY : b.natAbs ≠ 0 := by omega
    have hf7 : c₂.reg.flag 7 = true := by
      rw [q2]; simp [hW1, isSome_head_bitsL, hY]
    refine (Sp.ite (T := 400 * ((a.natAbs.size - b.natAbs.size + 1) * (b.natAbs.size + 3) +
      a.natAbs.size + b.natAbs.size + 4)) (S := c₂.size + 12 * (a.natAbs.size +
      b.natAbs.size + 4)) (fun _ => ?_) (fun hf => absurd hf (by simp [hf7]))).mono
      (fun c' h => h) (by omega) (by omega)
    have hf2' : c₁.reg.flag 2 = decide (b < 0) := by simpa using hf2
    refine (main_sp op hop _ (decide (a < 0)) (decide (b < 0)) a.natAbs b.natAbs hY c₂
      (hcI a.natAbs b.natAbs (decide (a < 0)) (decide (b < 0)) hE hW0 hW1 hW2 hW3 hf1
        hf2')).mono (fun c₃ ho => ?_) le_rfl le_rfl
    exact hrep _ (eval_eq_fixZ op hop a b hb).symm c₃ ho

/-- **Schoolbook arithmetic, division.** -/
theorem exists_divMod (op : BinOp) (hop : op = .div ∨ op = .mod) :
    ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (a b : ℤ) (c : MCfg A),
      RepE A ctx fr (b :: a :: es) c →
      Sp A code c (RepE A ctx fr (op.eval a b :: es))
        (C * op.cost (bitlen a) (bitlen b)) (c.size + C * (bitlen a + bitlen b + 1)) := by
  refine ⟨divModCode op, 6000, fun ctx fr es a b c h => ?_⟩
  have hcost : op.cost (bitlen a) (bitlen b) = divCost a.natAbs.size b.natAbs.size := by
    rcases hop with rfl | rfl <;> rfl
  have hpure := cost_le_divCost a.natAbs.size b.natAbs.size
  rw [hcost]
  have hE : c.stk .E = encInt A b ++ (encInt A a ++ (es.map (encInt A)).flatten) := by
    rw [h.2.2.1]; simp
  have hp := prep_sp (A := A) false a b ((es.map (encInt A)).flatten) c hE h.stk_W
  unfold divModCode
  have hbl : bitlen a = a.natAbs.size := rfl
  have hbl' : bitlen b = b.natAbs.size := rfl
  rw [hbl, hbl'] at hp ⊢
  refine (Sp.seqB (T₁ := 11 * a.natAbs.size + 11 * b.natAbs.size + 60)
    (T₂ := 10 + (400 * ((a.natAbs.size - b.natAbs.size + 1) * (b.natAbs.size + 3) +
      a.natAbs.size + b.natAbs.size + 4) + 200 * (a.natAbs.size + 2)) + 1 + 1)
    (e₁ := 0) (d := 0) (e := 12 * (a.natAbs.size + b.natAbs.size + 4) + 1)
    (E := 12 * (a.natAbs.size + b.natAbs.size + 4) + 1) hp (by omega)
    (fun c' hc' => by have := hc'.2.2; omega)
    (fun c₁ ⟨hI, hfr, hsz⟩ => ?_) (by omega) (by omega)).mono (fun c' h => h) ?_ ?_
  · exact tail_sp op hop ctx fr es a b c c₁ h hI hfr |>.mono (fun c' h => h) le_rfl
      (by omega)
  · omega
  · omega

end Compile

end IntegerFactorization.Model
