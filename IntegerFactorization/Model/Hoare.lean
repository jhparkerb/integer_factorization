import Mathlib.Algebra.Order.Star.Int
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import IntegerFactorization.Model.Prog

/-!
# Program logic for the frame-local RAM (T0.3, generic lemmas)

* `exec_mono`: more fuel does not change a finished run.
* Frame algebra: `getSc`/`getAr` after `setSc`/`setAr`, lengths, and a size bound.
* `Spec procs s P Q T S`: from any frame satisfying `P`, every coin-free run of `s` halts
  without reading coins, ends in a frame satisfying `Q`, within time `T` and space `S`.
* Rules for `skip`, `assign`, `set`, `seq`, `ite`, `while` (counted invariant) and `for` loops.
* Cost of expressions: `costE ≤ (#nodes) ((W+1)² + size)` when all intermediate values have at
  most `W` bits.
-/

namespace IntegerFactorization.Model

/-! ### Fuel monotonicity -/

theorem exec_mono (procs : List Stmt) (ω : ℕ → Bool) :
    ∀ (f : ℕ) {f' : ℕ} {s : Stmt} {fr : Frame} {pos : ℕ} {o : Outcome},
      exec procs ω f s fr pos = some o → f ≤ f' → exec procs ω f' s fr pos = some o := by
  intro f
  induction f with
  | zero => intro f' s fr pos o h; simp [exec] at h
  | succ f ih =>
    intro f' s fr pos o h hf
    obtain ⟨f'', rfl⟩ : ∃ g, f' = g + 1 := ⟨f' - 1, by omega⟩
    have hf' : f ≤ f'' := by omega
    cases s with
    | seq s t =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨o₁, h₁, o₂, h₂, h₃⟩ := h
      exact ⟨o₁, ih h₁ hf', o₂, ih h₂ hf', h₃⟩
    | ite c s t =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨o₁, h₁, h₃⟩ := h
      exact ⟨o₁, ih h₁ hf', h₃⟩
    | «while» c body =>
      simp only [exec] at h ⊢
      split_ifs at h ⊢ with hc
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
        obtain ⟨o₁, h₁, o₂, h₂, h₃⟩ := h
        exact ⟨o₁, ih h₁ hf', o₂, ih h₂ hf', h₃⟩
      · exact h
    | call p args arrArgs rets arrRets =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at h ⊢
      obtain ⟨o₁, h₁, h₃⟩ := h
      exact ⟨o₁, ih h₁ hf', h₃⟩
    | _ => simpa [exec] using h

/-! ### Frame algebra -/

theorem getD_setPad {α : Type} (l : List α) (i : ℕ) (a d : α) (j : ℕ) :
    ((setPad l i a d)[j]?).getD d = if j = i then a else (l[j]?).getD d := by
  unfold setPad
  split_ifs with h1 h2 h2
  · subst h2; simp [h1]
  · simp [Ne.symm h2]
  · subst h2
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_append, List.length_replicate]
    rw [show j - (l.length + (j - l.length)) = 0 by omega]; simp
  · rcases Nat.lt_or_ge j l.length with h3 | h3
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left h3]
    · rw [List.getElem?_eq_none (l := l) h3]
      rcases Nat.lt_or_ge j i with h4 | h4
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right h3]
        simp [List.getElem?_replicate]; split_ifs <;> rfl
      · rw [List.getElem?_eq_none (by simp; omega)]

theorem length_setPad {α : Type} (l : List α) (i : ℕ) (a d : α) :
    (setPad l i a d).length = max l.length (i + 1) := by
  unfold setPad
  split_ifs with h
  · simp; omega
  · simp; omega

theorem setPad_of_lt {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (a d : α) :
    setPad l i a d = l.set i a := by simp [setPad, h]

namespace Frame

@[simp] theorem getSc_setSc (fr : Frame) (x : ℕ) (v : ℤ) (y : ℕ) :
    (fr.setSc x v).getSc y = if y = x then v else fr.getSc y := by
  simp [getSc, setSc, getD_setPad]

@[simp] theorem getAr_setSc (fr : Frame) (x : ℕ) (v : ℤ) (a : ℕ) :
    (fr.setSc x v).getAr a = fr.getAr a := rfl

@[simp] theorem getSc_setAr (fr : Frame) (a : ℕ) (l : List ℤ) (y : ℕ) :
    (fr.setAr a l).getSc y = fr.getSc y := rfl

@[simp] theorem getAr_setAr (fr : Frame) (a : ℕ) (l : List ℤ) (b : ℕ) :
    (fr.setAr a l).getAr b = if b = a then l else fr.getAr b := by
  simp [getAr, setAr, getD_setPad]

@[simp] theorem sc_length_setSc (fr : Frame) {x : ℕ} (h : x < fr.sc.length) (v : ℤ) :
    (fr.setSc x v).sc.length = fr.sc.length := by
  simp [setSc, length_setPad]; omega

@[simp] theorem ar_setSc (fr : Frame) (x : ℕ) (v : ℤ) : (fr.setSc x v).ar = fr.ar := rfl
@[simp] theorem sc_setAr (fr : Frame) (a : ℕ) (l : List ℤ) : (fr.setAr a l).sc = fr.sc := rfl

theorem listSize_le (l : List ℤ) (W : ℕ) (h : ∀ z ∈ l, bitlen z ≤ W) :
    listSize l ≤ l.length * (W + 1) + 1 := by
  unfold listSize
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := h a (by simp)
    have := ih (fun z hz => h z (by simp [hz]))
    nlinarith

theorem length_le_listSize (l : List ℤ) : l.length + 1 ≤ listSize l := by
  unfold listSize
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem listSize_getAr_le (fr : Frame) (a : ℕ) : listSize (fr.getAr a) ≤ fr.size := by
  unfold getAr size
  by_cases h : a < fr.ar.length
  · rw [List.getD_eq_getElem _ _ h]
    have : listSize fr.ar[a] ≤ (fr.ar.map listSize).sum := by
      have hm : listSize fr.ar[a] ∈ fr.ar.map listSize :=
          List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩
      exact List.le_sum_of_mem hm
    omega
  · rw [List.getD_eq_default _ _ (by omega)]
    simp [listSize]
    have : 1 ≤ listSize fr.sc := by have := length_le_listSize fr.sc; omega
    unfold listSize at this; omega

/-- All values of a frame have at most `W` bits. -/
def Bits (W : ℕ) (fr : Frame) : Prop :=
  (∀ z ∈ fr.sc, bitlen z ≤ W) ∧ ∀ l ∈ fr.ar, ∀ z ∈ l, bitlen z ≤ W

theorem sum_listSize_le (L : List (List ℤ)) (W : ℕ) (h : ∀ l ∈ L, ∀ z ∈ l, bitlen z ≤ W) :
    (L.map listSize).sum ≤ (L.map List.length).sum * (W + 1) + L.length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := listSize_le a W (h a (by simp))
    have := ih (fun l' hl' => h l' (by simp [hl']))
    nlinarith

theorem size_le_of_bits {W : ℕ} {fr : Frame} (h : Bits W fr) :
    fr.size ≤ (fr.sc.length + (fr.ar.map List.length).sum + fr.ar.length + 1) * (W + 1) := by
  unfold size
  have h1 := listSize_le fr.sc W h.1
  have h2 := sum_listSize_le fr.ar W h.2
  nlinarith

end Frame

theorem bitlen_le_of_abs_lt {z : ℤ} {W : ℕ} (h : |z| < 2 ^ W) : bitlen z ≤ W := by
  unfold bitlen
  rw [Nat.size_le]
  have : (z.natAbs : ℤ) < 2 ^ W := by rw [Int.natCast_natAbs]; exact h
  exact_mod_cast this

/-! ### Expression costs -/

/-- Number of nodes. -/
def Expr.nodes : Expr → ℕ
  | .const _ | .var _ | .len _ => 1
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .eq a b =>
      a.nodes + b.nodes + 1
  | .get _ i => i.nodes + 1

/-- Every intermediate value of `e` (including `e` itself) has at most `W` bits. -/
def Expr.Fits (fr : Frame) (W : ℕ) : Expr → Prop
  | .const z => bitlen z ≤ W
  | .var x => bitlen (fr.getSc x) ≤ W
  | .len _ => True
  | .get _ i => i.Fits fr W
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .eq a b =>
      a.Fits fr W ∧ b.Fits fr W ∧ bitlen (evalE fr a) ≤ W ∧ bitlen (evalE fr b) ≤ W

theorem costE_le (fr : Frame) (W : ℕ) :
    ∀ e : Expr, e.Fits fr W → costE fr e ≤ e.nodes * ((W + 1) ^ 2 + fr.size)
  | .const z, h => by simp only [costE, Expr.nodes, Expr.Fits] at *; nlinarith
  | .var x, h => by simp only [costE, Expr.nodes, Expr.Fits] at *; nlinarith
  | .len a, _ => by
      simp only [costE, Expr.nodes]
      have := Frame.length_le_listSize (fr.getAr a)
      have := Frame.listSize_getAr_le fr a
      nlinarith
  | .get a i, h => by
      simp only [costE, Expr.nodes, Expr.Fits] at *
      have := costE_le fr W i h
      have := Frame.listSize_getAr_le fr a
      nlinarith
  | .add a b, h | .sub a b, h | .lt a b, h | .eq a b, h => by
      simp only [costE, Expr.nodes, Expr.Fits] at *
      obtain ⟨h1, h2, h3, h4⟩ := h
      have ha := costE_le fr W a h1
      have hb := costE_le fr W b h2
      have : max (bitlen (evalE fr a)) (bitlen (evalE fr b)) ≤ W := max_le h3 h4
      nlinarith
  | .mul a b, h => by
      simp only [costE, Expr.nodes, Expr.Fits] at *
      obtain ⟨h1, h2, h3, h4⟩ := h
      have ha := costE_le fr W a h1
      have hb := costE_le fr W b h2
      have : (bitlen (evalE fr a) + 1) * (bitlen (evalE fr b) + 1) ≤ (W + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      nlinarith
  | .div a b, h | .mod a b, h => by
      simp only [costE, Expr.nodes, Expr.Fits] at *
      obtain ⟨h1, h2, h3, h4⟩ := h
      have ha := costE_le fr W a h1
      have hb := costE_le fr W b h2
      have := divCost_le_mulCost (bitlen (evalE fr a)) (bitlen (evalE fr b))
      have : (bitlen (evalE fr a) + 1) * (bitlen (evalE fr b) + 1) ≤ (W + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      nlinarith

/-! ### Specifications -/

/-- A finished run of `s` from `fr`. -/
def Runs (procs : List Stmt) (ω : ℕ → Bool) (s : Stmt) (fr : Frame) (pos : ℕ) (o : Outcome) :
    Prop := ∃ f, exec procs ω f s fr pos = some o

/-- Total-correctness specification with time bound `T` and space bound `S`; the statement reads
no coins. -/
def Spec (procs : List Stmt) (s : Stmt) (P Q : Frame → Prop) (T S : ℕ) : Prop :=
  ∀ ω pos fr, P fr → ∃ o, Runs procs ω s fr pos o ∧ o.pos = pos ∧ Q o.fr ∧ o.time ≤ T ∧ o.space ≤ S

variable {procs : List Stmt}

theorem Spec.mono {s : Stmt} {P Q P' Q' : Frame → Prop} {T S T' S' : ℕ}
    (h : Spec procs s P Q T S) (hP : ∀ fr, P' fr → P fr) (hQ : ∀ fr, Q fr → Q' fr)
    (hT : T ≤ T') (hS : S ≤ S') : Spec procs s P' Q' T' S' := by
  intro ω pos fr hfr
  obtain ⟨o, h1, h2, h3, h4, h5⟩ := h ω pos fr (hP fr hfr)
  exact ⟨o, h1, h2, hQ _ h3, h4.trans hT, h5.trans hS⟩

theorem Spec.of_forall {α : Type*} {s : Stmt} {P : α → Frame → Prop} {Q : Frame → Prop}
    {T S : ℕ} (h : ∀ a, Spec procs s (P a) Q T S) : Spec procs s (fun fr => ∃ a, P a fr) Q T S := by
  intro ω pos fr ⟨a, ha⟩; exact h a ω pos fr ha

theorem Spec.pure_pre {s : Stmt} {P Q : Frame → Prop} {T S : ℕ} {φ : Prop}
    (hφ : ∀ fr, P fr → φ) (h : φ → Spec procs s P Q T S) : Spec procs s P Q T S := by
  intro ω pos fr hfr; exact h (hφ fr hfr) ω pos fr hfr

theorem Spec.of_eq {s : Stmt} {R Q : Frame → Prop} {T S : ℕ}
    (h : ∀ fr0, R fr0 → Spec procs s (fun fr => fr = fr0) Q T S) : Spec procs s R Q T S := by
  intro ω pos fr hfr; exact h fr hfr ω pos fr rfl

theorem spec_skip {P : Frame → Prop} {S : ℕ} (h : ∀ fr, P fr → fr.size ≤ S) :
    Spec procs .skip P P (S + 1) S := by
  intro ω pos fr hfr
  refine ⟨⟨fr, pos, fr.size + 1, fr.size⟩, ⟨1, by simp [exec]⟩, rfl, hfr, ?_, h fr hfr⟩
  have := h fr hfr; simp; omega

theorem spec_assign {x : ℕ} {e : Expr} {P Q : Frame → Prop} {T S : ℕ}
    (h : ∀ fr, P fr → Q (fr.setSc x (evalE fr e)) ∧ fr.size + 1 + costE fr e ≤ T ∧
      fr.size ≤ S ∧ (fr.setSc x (evalE fr e)).size ≤ S) :
    Spec procs (.assign x e) P Q T S := by
  intro ω pos fr hfr
  obtain ⟨h1, h2, h3, h4⟩ := h fr hfr
  exact ⟨_, ⟨1, by simp [exec]; rfl⟩, rfl, h1, h2, max_le h3 h4⟩

theorem spec_set {arr : ℕ} {i e : Expr} {P Q : Frame → Prop} {T S : ℕ}
    (h : ∀ fr, P fr →
      Q (fr.setAr arr (setPad (fr.getAr arr) (evalE fr i).toNat (evalE fr e) 0)) ∧
      fr.size + 1 + costE fr i + costE fr e + Frame.listSize (fr.getAr arr) +
        ((evalE fr i).toNat + 1 - (fr.getAr arr).length) ≤ T ∧
      fr.size ≤ S ∧
      (fr.setAr arr (setPad (fr.getAr arr) (evalE fr i).toNat (evalE fr e) 0)).size ≤ S) :
    Spec procs (.set arr i e) P Q T S := by
  intro ω pos fr hfr
  obtain ⟨h1, h2, h3, h4⟩ := h fr hfr
  exact ⟨_, ⟨1, by simp [exec]; rfl⟩, rfl, h1, h2, max_le h3 h4⟩

theorem spec_seq {s t : Stmt} {P R Q : Frame → Prop} {T₁ T₂ S₁ S₂ : ℕ}
    (h₁ : Spec procs s P R T₁ S₁) (h₂ : Spec procs t R Q T₂ S₂) :
    Spec procs (.seq s t) P Q (T₁ + T₂) (max S₁ S₂) := by
  intro ω pos fr hfr
  obtain ⟨o₁, ⟨f₁, e₁⟩, p₁, q₁, t₁, s₁⟩ := h₁ ω pos fr hfr
  obtain ⟨o₂, ⟨f₂, e₂⟩, p₂, q₂, t₂, s₂⟩ := h₂ ω o₁.pos o₁.fr q₁
  refine ⟨⟨o₂.fr, o₂.pos, o₁.time + o₂.time, max o₁.space o₂.space⟩,
    ⟨max f₁ f₂ + 1, ?_⟩, by simp [p₂, p₁], q₂, by simp; omega, by simp; omega⟩
  simp only [exec, Option.bind_eq_bind]
  rw [exec_mono procs ω f₁ e₁ (le_max_left _ _)]
  simp only [Option.bind_some]
  rw [exec_mono procs ω f₂ e₂ (le_max_right _ _)]
  rfl

theorem spec_ite {c : Expr} {s t : Stmt} {P Q : Frame → Prop} {Tc Tb S : ℕ}
    (hc : ∀ fr, P fr → fr.size + 1 + costE fr c ≤ Tc ∧ fr.size ≤ S)
    (hs : Spec procs s (fun fr => P fr ∧ evalE fr c ≠ 0) Q Tb S)
    (ht : Spec procs t (fun fr => P fr ∧ evalE fr c = 0) Q Tb S) :
    Spec procs (.ite c s t) P Q (Tc + Tb) S := by
  intro ω pos fr hfr
  obtain ⟨hc1, hc2⟩ := hc fr hfr
  by_cases h : evalE fr c ≠ 0
  · obtain ⟨o, ⟨f, e⟩, p, q, t₁, s₁⟩ := hs ω pos fr ⟨hfr, h⟩
    refine ⟨⟨o.fr, o.pos, fr.size + 1 + costE fr c + o.time, max fr.size o.space⟩, ⟨f + 1, ?_⟩,
      p, q, ?_, ?_⟩
    · simp only [exec, Option.bind_eq_bind, ite_eq_left h, e, Option.bind_some]; rfl
    · simp only; omega
    · simp only; omega
  · obtain ⟨o, ⟨f, e⟩, p, q, t₁, s₁⟩ := ht ω pos fr ⟨hfr, not_not.1 h⟩
    refine ⟨⟨o.fr, o.pos, fr.size + 1 + costE fr c + o.time, max fr.size o.space⟩, ⟨f + 1, ?_⟩,
      p, q, ?_, ?_⟩
    · simp only [exec, Option.bind_eq_bind, ite_eq_right h, e, Option.bind_some]; rfl
    · simp only; omega
    · simp only; omega

theorem spec_push {arr : ℕ} {e : Expr} {P Q : Frame → Prop} {T S : ℕ}
    (h : ∀ fr, P fr → Q (fr.setAr arr (fr.getAr arr ++ [evalE fr e])) ∧
      fr.size + 1 + costE fr e ≤ T ∧ fr.size ≤ S ∧
      (fr.setAr arr (fr.getAr arr ++ [evalE fr e])).size ≤ S) :
    Spec procs (.push arr e) P Q T S := by
  intro ω pos fr hfr
  obtain ⟨h1, h2, h3, h4⟩ := h fr hfr
  exact ⟨_, ⟨1, by simp [exec]; rfl⟩, rfl, h1, h2, max_le h3 h4⟩

theorem spec_clear {arr : ℕ} {P Q : Frame → Prop} {T S : ℕ}
    (h : ∀ fr, P fr → Q (fr.setAr arr []) ∧ fr.size + 1 ≤ T ∧ fr.size ≤ S ∧
      (fr.setAr arr []).size ≤ S) :
    Spec procs (.clear arr) P Q T S := by
  intro ω pos fr hfr
  obtain ⟨h1, h2, h3, h4⟩ := h fr hfr
  exact ⟨_, ⟨1, by simp [exec]; rfl⟩, rfl, h1, h2, max_le h3 h4⟩

/-- The callee frame of a `call`. -/
def calleeFrame (fr : Frame) (args arrArgs : List ℕ) : Frame :=
  ⟨args.map fr.getSc, arrArgs.map fr.getAr⟩

/-- The caller frame after a `call` returning from callee frame `o`. -/
def retFrame (fr o : Frame) (rets arrRets : List ℕ) : Frame :=
  (List.range arrRets.length).foldl (fun f i => f.setAr (arrRets.getD i 0) (o.getAr i))
    ((List.range rets.length).foldl (fun f i => f.setSc (rets.getD i 0) (o.getSc i)) fr)

theorem spec_call {p : ℕ} {args arrArgs rets arrRets : List ℕ} {P Q : Frame → Prop}
    {Qc : Frame → Frame → Prop} {Tc Sc T S : ℕ}
    (hcallee : ∀ fr, P fr → Spec procs (procs.getD p .skip)
      (fun c => c = calleeFrame fr args arrArgs) (Qc fr) Tc Sc)
    (hpost : ∀ fr o, P fr → Qc fr o → Q (retFrame fr o rets arrRets) ∧
      fr.size + 1 + (calleeFrame fr args arrArgs).size + o.size + Tc ≤ T ∧
      fr.size + Sc ≤ S ∧ (retFrame fr o rets arrRets).size ≤ S) :
    Spec procs (.call p args arrArgs rets arrRets) P Q T S := by
  intro ω pos fr hfr
  obtain ⟨o, ⟨f, e⟩, hp, hq, ht, hs⟩ := hcallee fr hfr ω pos _ rfl
  obtain ⟨h1, h2, h3, h4⟩ := hpost fr o.fr hfr hq
  refine ⟨⟨retFrame fr o.fr rets arrRets, o.pos,
    fr.size + 1 + (calleeFrame fr args arrArgs).size + o.fr.size + o.time,
    max (fr.size + o.space) (retFrame fr o.fr rets arrRets).size⟩, ⟨f + 1, ?_⟩, hp, h1,
    by simp only; omega, by simp only; omega⟩
  simp only [exec, Option.bind_eq_bind]
  have : exec procs ω f (procs.getD p .skip) ⟨List.map fr.getSc args, List.map fr.getAr arrArgs⟩ pos
      = some o := e
  rw [this]
  rfl

/-- `while` with a counted invariant: `I k` means "at most `k` more iterations". -/
theorem spec_while {c : Expr} {body : Stmt} (I : ℕ → Frame → Prop) (Q : Frame → Prop)
    {Tb Tc S : ℕ}
    (hstop : ∀ fr, I 0 fr → evalE fr c = 0)
    (hexit : ∀ k fr, I k fr → evalE fr c = 0 → Q fr)
    (hbody : ∀ k, Spec procs body (fun fr => I (k + 1) fr ∧ evalE fr c ≠ 0) (I k) Tb S)
    (hcost : ∀ k fr, I k fr → fr.size + 1 + costE fr c ≤ Tc ∧ fr.size ≤ S) :
    ∀ k, Spec procs (.while c body) (I k) Q (k * (Tc + Tb) + Tc) S := by
  intro k
  induction k with
  | zero =>
    intro ω pos fr hfr
    have h0 := hstop fr hfr
    obtain ⟨hc1, hc2⟩ := hcost 0 fr hfr
    refine ⟨⟨fr, pos, fr.size + 1 + costE fr c, fr.size⟩, ⟨1, ?_⟩, rfl, hexit 0 fr hfr h0,
      by simp; omega, by simpa using hc2⟩
    simp [exec, h0]
  | succ k ih =>
    intro ω pos fr hfr
    obtain ⟨hc1, hc2⟩ := hcost _ fr hfr
    by_cases h : evalE fr c = 0
    · refine ⟨⟨fr, pos, fr.size + 1 + costE fr c, fr.size⟩, ⟨1, ?_⟩, rfl, hexit _ fr hfr h,
        by simp; nlinarith, by simpa using hc2⟩
      simp [exec, h]
    · obtain ⟨o₁, ⟨f₁, e₁⟩, p₁, q₁, t₁, s₁⟩ := hbody k ω pos fr ⟨hfr, h⟩
      obtain ⟨o₂, ⟨f₂, e₂⟩, p₂, q₂, t₂, s₂⟩ := ih ω o₁.pos o₁.fr q₁
      refine ⟨⟨o₂.fr, o₂.pos, fr.size + 1 + costE fr c + o₁.time + o₂.time,
        max fr.size (max o₁.space o₂.space)⟩, ⟨max f₁ f₂ + 1, ?_⟩, by simp [p₂, p₁], q₂,
        by simp; nlinarith, by simp; omega⟩
      simp only [exec, ite_eq_left h, Option.bind_eq_bind]
      rw [exec_mono procs ω f₁ e₁ (le_max_left _ _)]
      simp only [Option.bind_some]
      rw [exec_mono procs ω f₂ e₂ (le_max_right _ _)]
      rfl

/-- `for v := lo; v < hi; v := v + 1 do body`. -/
def forS (v : ℕ) (lo hi : Expr) (body : Stmt) : Stmt :=
  .seq (.assign v lo) (.while (.lt (.var v) hi) (.seq body (.assign v (.add (.var v) (.const 1)))))

/-- `for` loops with an invariant indexed by the counter value. -/
theorem spec_for {v : ℕ} {lo hi : Expr} {body : Stmt} {P Q : Frame → Prop} (L H : ℕ)
    (I : ℕ → Frame → Prop) {Ti Tc Tb Tinc S : ℕ} (hLH : L ≤ H)
    (hinit : ∀ fr, P fr → evalE fr lo = L ∧ I L (fr.setSc v L) ∧ fr.size + 1 + costE fr lo ≤ Ti ∧
      fr.size ≤ S ∧ (fr.setSc v L).size ≤ S)
    (hI : ∀ t fr, I t fr → fr.getSc v = t ∧ evalE fr hi = H ∧
      fr.size + 1 + costE fr (.lt (.var v) hi) ≤ Tc ∧ fr.size ≤ S)
    (hbody : ∀ t, L ≤ t → t < H → Spec procs body (I t) (fun fr => fr.getSc v = t ∧
      I (t + 1) (fr.setSc v ((t : ℤ) + 1)) ∧
      fr.size + 1 + costE fr (.add (.var v) (.const 1)) ≤ Tinc ∧ fr.size ≤ S ∧
      (fr.setSc v ((t : ℤ) + 1)).size ≤ S) Tb S)
    (hpost : ∀ fr, I H fr → Q fr) :
    Spec procs (forS v lo hi body) P Q (Ti + ((H - L) * (Tc + (Tb + Tinc)) + Tc)) S := by
  have hw := spec_while (procs := procs) (c := .lt (.var v) hi)
    (body := .seq body (.assign v (.add (.var v) (.const 1))))
    (fun k fr => k ≤ H - L ∧ I (H - k) fr) Q (Tb := Tb + Tinc) (Tc := Tc) (S := S)
    (by
      rintro fr ⟨-, h⟩
      obtain ⟨h1, h2, -⟩ := hI _ fr h
      simp [evalE, h1, h2])
    (by
      rintro k fr ⟨hk, h⟩ hc
      obtain ⟨h1, h2, -⟩ := hI _ fr h
      simp only [evalE, h1, h2] at hc
      have : H - k = H := by
        by_contra hne
        have : ((H - k : ℕ) : ℤ) < H := by exact_mod_cast (by omega : H - k < H)
        simp [this] at hc
      rw [this] at h; exact hpost fr h)
    (by
      intro k
      obtain ⟨t, ht⟩ : ∃ t, t = H - (k + 1) := ⟨_, rfl⟩
      have hb := hbody t
      intro ω pos fr ⟨⟨hk, hfr⟩, hc⟩
      rw [← ht] at hfr
      obtain ⟨h1, h2, -⟩ := hI _ fr hfr
      have hlt : t < H := by omega
      have hseq := spec_seq (procs := procs) (hb (by omega) hlt)
        (spec_assign (procs := procs) (x := v) (e := .add (.var v) (.const 1))
          (P := fun fr => fr.getSc v = t ∧ I (t + 1) (fr.setSc v ((t : ℤ) + 1)) ∧
            fr.size + 1 + costE fr (.add (.var v) (.const 1)) ≤ Tinc ∧ fr.size ≤ S ∧
            (fr.setSc v ((t : ℤ) + 1)).size ≤ S)
          (Q := fun fr => k ≤ H - L ∧ I (H - k) fr) (T := Tinc) (S := S) (by
            intro fr ⟨g1, g2, g3, g4, g5⟩
            have ev : evalE fr (.add (.var v) (.const 1)) = (t : ℤ) + 1 := by
              simp [evalE, g1]
            rw [ev]
            have e2 : t + 1 = H - k := by omega
            refine ⟨⟨by omega, ?_⟩, g3, g4, g5⟩
            rw [← e2]; exact g2))
      obtain ⟨o, h1, h2, h3, h4, h5⟩ := hseq ω pos fr hfr
      exact ⟨o, h1, h2, h3, h4, le_trans h5 (by simp)⟩)
    (by rintro k fr ⟨-, h⟩; obtain ⟨-, -, h3, h4⟩ := hI _ fr h; exact ⟨h3, h4⟩)
  have hinit' := spec_assign (procs := procs) (x := v) (e := lo) (P := P)
    (Q := fun fr => H - L ≤ H - L ∧ I (H - (H - L)) fr) (T := Ti) (S := S) (by
      intro fr hfr
      obtain ⟨h1, h2, h3, h4, h5⟩ := hinit fr hfr
      rw [h1, show H - (H - L) = L by omega]
      exact ⟨⟨le_rfl, h2⟩, h3, h4, h5⟩)
  have := spec_seq hinit' (hw (H - L))
  simpa [forS] using this

/-! ### Generic bounds on expression values -/

/-- All leaves of `e` (constants, scalars, array entries, lengths) are at most `Z` in absolute
value. -/
def Expr.LeafB (fr : Frame) (Z : ℕ) : Expr → Prop
  | .const z => |z| ≤ Z
  | .var x => |fr.getSc x| ≤ Z
  | .len a => (fr.getAr a).length ≤ Z
  | .get a i => i.LeafB fr Z ∧ ∀ v ∈ fr.getAr a, |v| ≤ Z
  | .add a b | .sub a b | .mul a b | .div a b | .mod a b | .lt a b | .eq a b =>
      a.LeafB fr Z ∧ b.LeafB fr Z

theorem abs_emod_le (a b : ℤ) : |a % b| ≤ |a| + |b| := by
  by_cases hb : b = 0
  · subst hb; simp
  · have h1 := Int.emod_nonneg a hb
    have h2 := Int.emod_lt a hb
    rw [abs_of_nonneg h1, Int.abs_eq_natAbs b]; linarith [abs_nonneg a]

theorem abs_evalE_le (fr : Frame) {Z : ℕ} (hZ : 1 ≤ Z) :
    ∀ e : Expr, e.LeafB fr Z → |evalE fr e| ≤ ((Z : ℤ) + 1) ^ e.nodes := by
  have hZ' : (1 : ℤ) ≤ Z := by exact_mod_cast hZ
  have key : ∀ (a b : ℕ), ((Z : ℤ) + 1) ^ a + ((Z : ℤ) + 1) ^ b ≤ ((Z : ℤ) + 1) ^ (a + b + 1) := by
    intro a b
    have ha : ((Z : ℤ) + 1) ^ a ≤ ((Z : ℤ) + 1) ^ (a + b) := pow_le_pow_right₀ (by omega) (by omega)
    have hb : ((Z : ℤ) + 1) ^ b ≤ ((Z : ℤ) + 1) ^ (a + b) := pow_le_pow_right₀ (by omega) (by omega)
    have hp : (0 : ℤ) ≤ ((Z : ℤ) + 1) ^ (a + b) := by positivity
    rw [pow_succ]; nlinarith [mul_nonneg hp (by omega : (0 : ℤ) ≤ (Z : ℤ) - 1)]
  intro e
  induction e with
  | const z => intro h; simp only [Expr.LeafB, evalE, Expr.nodes] at *; linarith
  | var x => intro h; simp only [Expr.LeafB, evalE, Expr.nodes] at *; linarith
  | len a =>
    intro h; simp only [Expr.LeafB, evalE, Expr.nodes] at *
    rw [abs_of_nonneg (by positivity)]; linarith
  | get a i ih =>
    intro h; simp only [Expr.LeafB, evalE, Expr.nodes] at *
    have : |(fr.getAr a).getD (evalE fr i).toNat 0| ≤ Z := by
      rw [List.getD_eq_getElem?_getD]
      cases hx : (fr.getAr a)[(evalE fr i).toNat]? with
      | none => simp
      | some v => simp only [Option.getD_some]; exact h.2 v (List.mem_of_getElem? hx)
    have : (1 : ℤ) ≤ ((Z : ℤ) + 1) ^ i.nodes := one_le_pow₀ (by omega)
    rw [pow_succ]; nlinarith
  | add a b iha ihb | sub a b iha ihb =>
    intro h; simp only [Expr.LeafB, evalE, Expr.nodes] at *
    have := iha h.1; have := ihb h.2
    first
      | exact (abs_add_le _ _).trans (by linarith [key a.nodes b.nodes])
      | exact (abs_sub _ _).trans (by linarith [key a.nodes b.nodes])
  | mul a b iha ihb =>
    intro h; simp only [Expr.LeafB, evalE, Expr.nodes] at *
    rw [abs_mul]
    have h1 := iha h.1; have h2 := ihb h.2
    calc |evalE fr a| * |evalE fr b| ≤ ((Z : ℤ) + 1) ^ a.nodes * ((Z : ℤ) + 1) ^ b.nodes :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = ((Z : ℤ) + 1) ^ (a.nodes + b.nodes) := by rw [pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by omega)
  | div a b iha ihb =>
    intro h; simp only [Expr.LeafB, evalE, Expr.nodes] at *
    have h1 := iha h.1
    calc |evalE fr a / evalE fr b| ≤ |evalE fr a| := Int.abs_ediv_le_abs _ _
      _ ≤ _ := h1.trans (pow_le_pow_right₀ (by omega) (by omega))
  | mod a b iha ihb =>
    intro h; simp only [Expr.LeafB, evalE, Expr.nodes] at *
    have := iha h.1; have := ihb h.2
    exact (abs_emod_le _ _).trans (by linarith [key a.nodes b.nodes])
  | lt a b _ _ | eq a b _ _ =>
    intro h; simp only [evalE, Expr.nodes]
    have : (1 : ℤ) ≤ ((Z : ℤ) + 1) ^ (a.nodes + b.nodes + 1) := one_le_pow₀ (by omega)
    split_ifs <;> simp <;> linarith

/-- The word size used for expressions with at most `64` nodes and leaves bounded by `Z`. -/
def wordW (Z : ℕ) : ℕ := Nat.size ((Z + 1) ^ 64)

theorem bitlen_le_wordW {Z : ℕ} {z : ℤ} {k : ℕ} (hk : k ≤ 64) (hZ : 1 ≤ Z)
    (h : |z| ≤ ((Z : ℤ) + 1) ^ k) : bitlen z ≤ wordW Z := by
  unfold wordW
  apply bitlen_le_of_abs_lt
  have h1 : ((Z : ℤ) + 1) ^ k ≤ ((Z : ℤ) + 1) ^ 64 := pow_le_pow_right₀ (by omega) hk
  have h2 : (((Z + 1) ^ 64 : ℕ) : ℤ) < 2 ^ Nat.size ((Z + 1) ^ 64) := by
    exact_mod_cast Nat.lt_size_self _
  push_cast at h2
  linarith

theorem fits_of_leafB (fr : Frame) {Z : ℕ} (hZ : 1 ≤ Z) :
    ∀ e : Expr, e.LeafB fr Z → e.nodes ≤ 64 → e.Fits fr (wordW Z) := by
  intro e
  induction e with
  | const z => intro h hn; simp only [Expr.LeafB, Expr.Fits] at *
               exact bitlen_le_wordW (k := 1) (by omega) hZ (by simp; linarith)
  | var x => intro h hn; simp only [Expr.LeafB, Expr.Fits] at *
             exact bitlen_le_wordW (k := 1) (by omega) hZ (by simp; linarith)
  | len a => intro _ _; trivial
  | get a i ih =>
    intro h hn; simp only [Expr.LeafB, Expr.Fits, Expr.nodes] at *; exact ih h.1 (by omega)
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb
  | lt a b iha ihb | eq a b iha ihb =>
    intro h hn
    simp only [Expr.LeafB, Expr.Fits, Expr.nodes] at *
    exact ⟨iha h.1 (by omega), ihb h.2 (by omega),
      bitlen_le_wordW (by omega) hZ (abs_evalE_le fr hZ a h.1),
      bitlen_le_wordW (by omega) hZ (abs_evalE_le fr hZ b h.2)⟩

/-- Cost of an expression with at most `64` nodes and bounded leaves. -/
theorem costE_le_of_leafB (fr : Frame) {Z : ℕ} (hZ : 1 ≤ Z) (e : Expr) (h : e.LeafB fr Z)
    (hn : e.nodes ≤ 64) : costE fr e ≤ 64 * ((wordW Z + 1) ^ 2 + fr.size) :=
  (costE_le fr _ e (fits_of_leafB fr hZ e h hn)).trans (Nat.mul_le_mul_right _ hn)

end IntegerFactorization.Model
