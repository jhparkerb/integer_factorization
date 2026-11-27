import IntegerFactorization.Model.Compile.SpKit
import IntegerFactorization.Model.Compile.PassKit

/-!
# Kit for the arithmetic subroutines

* `RSame`/`Pres`: code that does not touch some register fields, and the transport of a
  specification of `Sp` to include "these register fields are unchanged".
* `Fr`: a run that only touches `E` and the work stacks.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

/-! ### Register fields left alone -/

/-- `r'` agrees with `r` on the flags in `fl`, the buffers in `bf`, `q` and `rd`. -/
def RSame (fl : Fin 8 → Prop) (bf : Fin 2 → Prop) (r r' : Reg A) : Prop :=
  (∀ i, fl i → r'.flag i = r.flag i) ∧ (∀ j, bf j → r'.buf j = r.buf j) ∧ r'.q = r.q ∧
    r'.rd = r.rd

theorem RSame.refl (fl bf) (r : Reg A) : RSame fl bf r r :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

theorem RSame.trans {fl bf} {r₁ r₂ r₃ : Reg A} (h₁ : RSame fl bf r₁ r₂) (h₂ : RSame fl bf r₂ r₃) :
    RSame fl bf r₁ r₃ :=
  ⟨fun i hi => (h₂.1 i hi).trans (h₁.1 i hi), fun j hj => (h₂.2.1 j hj).trans (h₁.2.1 j hj),
    h₂.2.2.1.trans h₁.2.2.1, h₂.2.2.2.trans h₁.2.2.2⟩

/-- The code only changes register fields outside `fl`/`bf`, and has no coins and no calls. -/
def Pres (fl : Fin 8 → Prop) (bf : Fin 2 → Prop) : Code A → Prop
  | .op f => ∀ r, RSame fl bf r (f r)
  | .push _ _ => True
  | .pop _ f => ∀ r x, RSame fl bf r (f r x)
  | .coin _ => False
  | .seq a b => Pres fl bf a ∧ Pres fl bf b
  | .ite _ a b => Pres fl bf a ∧ Pres fl bf b
  | .while _ b => Pres fl bf b
  | .call _ => False

theorem run_pres {fl bf} {procs : List (Code A)} {ω : ℕ → Bool} {s : Code A} {c c' : MCfg A}
    {pos pos' t sp : ℕ} (h : Run procs ω s c pos c' pos' t sp) (hs : Pres fl bf s) :
    RSame fl bf c.reg c'.reg := by
  induction h with
  | op f c pos => exact hs c.reg
  | push k f c pos => exact RSame.refl _ _ _
  | pop k f c pos => exact hs _ _
  | coin f c pos => exact hs.elim
  | seq _ _ ih1 ih2 => exact (ih1 hs.1).trans (ih2 hs.2)
  | iteT _ _ ih => exact ih hs.1
  | iteF _ _ ih => exact ih hs.2
  | whileF _ => exact RSame.refl _ _ _
  | whileT _ _ _ ih1 ih2 => exact (ih1 hs).trans (ih2 hs)
  | call _ _ => exact hs.elim

theorem Sp.pres {fl bf} {code : Code A} {c : MCfg A} {Q : MCfg A → Prop} {T S : ℕ}
    (h : Sp A code c Q T S) (hp : Pres fl bf code) :
    Sp A code c (fun c' => Q c' ∧ RSame fl bf c.reg c'.reg) T S := by
  intro procs ω pos
  obtain ⟨c', t, s, hr, hq, ht, hs⟩ := h procs ω pos
  exact ⟨c', t, s, hr, ⟨hq, run_pres hr hp⟩, ht, hs⟩

/-! ### Frames: only `E` and the work stacks change -/

/-- The stacks that arithmetic may touch. -/
def Wk : Stk A → Bool
  | .E => true
  | .W _ => true
  | _ => false

/-- The configurations agree outside `E` and the work stacks. -/
def Fr (c c' : MCfg A) : Prop := ∀ k, Wk k = false → c'.stk k = c.stk k

theorem Fr.refl (c : MCfg A) : Fr c c := fun _ _ => rfl

theorem Fr.trans {c₁ c₂ c₃ : MCfg A} (h₁ : Fr c₁ c₂) (h₂ : Fr c₂ c₃) : Fr c₁ c₃ :=
  fun k hk => (h₂ k hk).trans (h₁ k hk)

theorem fr_of_update {c c' : MCfg A} {a b : Stk A} {la lb : List (Sym A)}
    (hc : c'.stk = Function.update (Function.update c.stk a la) b lb) (ha : Wk a = true)
    (hb : Wk b = true) : Fr c c' := by
  intro k hk
  have h1 : k ≠ a := fun h => by subst h; simp [ha] at hk
  have h2 : k ≠ b := fun h => by subst h; simp [hb] at hk
  rw [hc, Function.update_of_ne h2, Function.update_of_ne h1]

end Compile

end IntegerFactorization.Model
