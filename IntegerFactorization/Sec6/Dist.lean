import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Finitely supported distributions as weighted lists (abstract algorithms of §§4–6)

The abstract (non-`Prog`) versions of `DescentTree` (Definition 4.5) and of the outer phase of
`SingleSplit` (Definition 6.1) are written as probabilistic programs in the monad `Dist`: a
distribution is a finite list of weighted outcomes. Only expectations and probabilities are ever
used, so no quotient by permutation/merging of atoms is needed, and finiteness of the support is
built in (Mathlib's `PMF` is being retired in favour of `Measure`, and its supports need not be
finite).

* `Dist.expect d φ = ∑ wᵢ φ(xᵢ)`, `Dist.prob d P = expect d 1_P`;
* `Dist.Valid d`: nonnegative weights of total mass `1`;
* `Dist.uniform s` (uniform on a nonempty finset), `Dist.bernoulli p`.
-/

namespace IntegerFactorization

universe u v

/-- A finitely supported distribution, as a list of weighted atoms. -/
structure Dist (α : Type u) : Type u where
  atoms : List (ℝ × α)

namespace Dist

variable {α : Type u} {β : Type u}

/-- The point mass. -/
def pure (a : α) : Dist α := ⟨[(1, a)]⟩

/-- Sequencing: draw `a ∼ d`, then `f a`. -/
def bind (d : Dist α) (f : α → Dist β) : Dist β :=
  ⟨d.atoms.flatMap fun x => (f x.2).atoms.map fun y => (x.1 * y.1, y.2)⟩

instance : Monad Dist where
  pure := pure
  bind := bind

@[simp] theorem pure_eq (a : α) : (Pure.pure a : Dist α) = pure a := rfl
@[simp] theorem bind_eq (d : Dist α) (f : α → Dist β) : d >>= f = bind d f := rfl

/-- `E_d[φ]`. -/
def expect (d : Dist α) (φ : α → ℝ) : ℝ := (d.atoms.map fun x => x.1 * φ x.2).sum

open Classical in
/-- `Pr_d[P]`. -/
noncomputable def prob (d : Dist α) (P : α → Prop) : ℝ := d.expect fun a => if P a then 1 else 0

/-- Total mass. -/
def mass (d : Dist α) : ℝ := d.expect fun _ => 1

/-- `a` is an atom of `d` (possibly of weight `0`). -/
def Supp (d : Dist α) (a : α) : Prop := ∃ w, (w, a) ∈ d.atoms

/-- A probability distribution: nonnegative weights, total mass `1`. -/
def Valid (d : Dist α) : Prop := (∀ x ∈ d.atoms, 0 ≤ x.1) ∧ d.mass = 1

/-- Uniform distribution on a finset (a probability distribution iff `s` is nonempty). -/
noncomputable def uniform (s : Finset α) : Dist α :=
  ⟨s.toList.map fun a => (((s.card : ℝ))⁻¹, a)⟩

/-- Bernoulli: `true` with probability `p`. -/
def bernoulli (p : ℝ) : Dist Bool := ⟨[(p, true), (1 - p, false)]⟩

/-- Image distribution. -/
def map (f : α → β) (d : Dist α) : Dist β := ⟨d.atoms.map fun x => (x.1, f x.2)⟩

/-! ### Expectation calculus -/

@[simp] theorem expect_pure (a : α) (φ : α → ℝ) : (pure a).expect φ = φ a := by
  simp [expect, pure]

theorem expect_bind (d : Dist α) (f : α → Dist β) (φ : β → ℝ) :
    (bind d f).expect φ = d.expect fun a => (f a).expect φ := by
  obtain ⟨l⟩ := d
  simp only [bind, expect]
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_map]
    rw [ih]
    congr 1
    rw [← List.sum_map_mul_left]
    congr 1
    apply List.map_congr_left
    intro y _
    simp [mul_assoc]

@[simp] theorem expect_map (f : α → β) (d : Dist α) (φ : β → ℝ) :
    (map f d).expect φ = d.expect (φ ∘ f) := by
  simp [map, expect, Function.comp_def]

theorem expect_add (d : Dist α) (φ ψ : α → ℝ) :
    d.expect (fun a => φ a + ψ a) = d.expect φ + d.expect ψ := by
  simp only [expect, mul_add, List.sum_map_add]

theorem expect_const_mul (d : Dist α) (c : ℝ) (φ : α → ℝ) :
    d.expect (fun a => c * φ a) = c * d.expect φ := by
  simp only [expect]
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro x _; ring

theorem expect_congr {d : Dist α} {φ ψ : α → ℝ} (h : ∀ a, d.Supp a → φ a = ψ a) :
    d.expect φ = d.expect ψ := by
  simp only [expect]
  congr 1
  apply List.map_congr_left
  intro x hx
  rw [h x.2 ⟨x.1, hx⟩]

theorem expect_mono {d : Dist α} (hd : ∀ x ∈ d.atoms, 0 ≤ x.1) {φ ψ : α → ℝ}
    (h : ∀ a, d.Supp a → φ a ≤ ψ a) : d.expect φ ≤ d.expect ψ := by
  simp only [expect]
  apply List.sum_le_sum
  intro x hx
  exact mul_le_mul_of_nonneg_left (h x.2 ⟨x.1, hx⟩) (hd x hx)

theorem expect_nonneg {d : Dist α} (hd : ∀ x ∈ d.atoms, 0 ≤ x.1) {φ : α → ℝ}
    (h : ∀ a, d.Supp a → 0 ≤ φ a) : 0 ≤ d.expect φ := by
  have := expect_mono hd (φ := fun _ => 0) h
  simpa [expect] using this

theorem expect_le_mass {d : Dist α} (hd : d.Valid) {φ : α → ℝ} {c : ℝ}
    (h : ∀ a, d.Supp a → φ a ≤ c) : d.expect φ ≤ c := by
  have := expect_mono hd.1 (ψ := fun _ => c) h
  have hm := hd.2
  unfold mass at hm
  calc d.expect φ ≤ d.expect (fun _ => c * 1) := by simpa using this
    _ = c := by rw [expect_const_mul, hm, mul_one]

theorem le_expect_of_mass {d : Dist α} (hd : d.Valid) {φ : α → ℝ} {c : ℝ}
    (h : ∀ a, d.Supp a → c ≤ φ a) : c ≤ d.expect φ := by
  have := expect_mono hd.1 (φ := fun _ => c * 1) (by simpa using h)
  have hm := hd.2
  unfold mass at hm
  rwa [expect_const_mul, hm, mul_one] at this

/-! ### Validity -/

theorem valid_pure (a : α) : (pure a).Valid := by
  refine ⟨?_, ?_⟩
  · simp [pure]
  · simp [mass]

theorem supp_bind {d : Dist α} {f : α → Dist β} {b : β} (h : (bind d f).Supp b) :
    ∃ a, d.Supp a ∧ (f a).Supp b := by
  obtain ⟨w, hw⟩ := h
  simp only [bind, List.mem_flatMap, List.mem_map] at hw
  obtain ⟨x, hx, y, hy, hxy⟩ := hw
  refine ⟨x.2, ⟨x.1, hx⟩, y.1, ?_⟩
  have : y.2 = b := (Prod.ext_iff.1 hxy).2
  rw [← this]; exact hy

theorem valid_bind {d : Dist α} {f : α → Dist β} (hd : d.Valid)
    (hf : ∀ a, d.Supp a → (f a).Valid) : (bind d f).Valid := by
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [bind, List.mem_flatMap, List.mem_map] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact mul_nonneg (hd.1 x hx) ((hf x.2 ⟨x.1, hx⟩).1 y hy)
  · unfold mass
    rw [expect_bind]
    have : d.expect (fun a => (f a).expect fun _ => 1) = d.expect fun _ => 1 :=
      expect_congr fun a ha => (hf a ha).2
    rw [this]; exact hd.2

theorem valid_uniform {s : Finset α} (hs : s.Nonempty) : (uniform s).Valid := by
  refine ⟨?_, ?_⟩
  · simp only [uniform, List.mem_map]
    rintro _ ⟨a, _, rfl⟩
    positivity
  · simp only [mass, expect, uniform, List.map_map, Function.comp_def, mul_one, List.map_const',
      List.sum_replicate, Finset.length_toList, nsmul_eq_mul]
    have : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
    field_simp

theorem expect_uniform (s : Finset α) (φ : α → ℝ) :
    (uniform s).expect φ = (∑ a ∈ s, φ a) / s.card := by
  simp only [expect, uniform, List.map_map, Function.comp_def]
  rw [List.sum_map_mul_left, div_eq_inv_mul, Finset.sum_map_toList]

theorem valid_bernoulli {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) : (bernoulli p).Valid := by
  refine ⟨?_, ?_⟩
  · simp only [bernoulli, List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl) <;> simp <;> linarith
  · simp [mass, expect, bernoulli]

theorem valid_map (f : α → β) {d : Dist α} (hd : d.Valid) : (map f d).Valid := by
  refine ⟨?_, ?_⟩
  · simp only [map, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩; exact hd.1 x hx
  · unfold mass; rw [expect_map]; exact hd.2

theorem valid_bind_all {d : Dist α} {f : α → Dist β} (hd : d.Valid) (hf : ∀ a, (f a).Valid) :
    (bind d f).Valid := valid_bind hd fun a _ => hf a

theorem valid_ite {c : Prop} [Decidable c] {a b : Dist α} (ha : c → a.Valid) (hb : ¬ c → b.Valid) :
    (if c then a else b).Valid := by
  split_ifs with h
  · exact ha h
  · exact hb h

/-! ### Properties of all atoms -/

/-- Every atom of `d` satisfies `Q`. -/
def All (d : Dist α) (Q : α → Prop) : Prop := ∀ x ∈ d.atoms, Q x.2

theorem all_pure {a : α} {Q : α → Prop} (h : Q a) : (pure a).All Q := by
  simp [All, pure, h]

theorem all_bind {d : Dist α} {f : α → Dist β} {Q : β → Prop} (h : ∀ a, (f a).All Q) :
    (bind d f).All Q := by
  intro z hz
  simp only [bind, List.mem_flatMap, List.mem_map] at hz
  obtain ⟨x, _, y, hy, rfl⟩ := hz
  exact h x.2 y hy

theorem all_map {d : Dist α} {f : α → β} {Q : β → Prop} (h : ∀ a, Q (f a)) :
    (map f d).All Q := by
  intro z hz
  simp only [map, List.mem_map] at hz
  obtain ⟨x, _, rfl⟩ := hz
  exact h x.2

theorem all_ite {c : Prop} [Decidable c] {a b : Dist α} {Q : α → Prop} (ha : c → a.All Q)
    (hb : ¬ c → b.All Q) : (if c then a else b).All Q := by
  split_ifs with h
  · exact ha h
  · exact hb h

/-! ### Probabilities -/

theorem prob_nonneg {d : Dist α} (hd : ∀ x ∈ d.atoms, 0 ≤ x.1) (P : α → Prop) :
    0 ≤ d.prob P := by
  classical
  unfold prob
  exact expect_nonneg hd fun a _ => by split_ifs <;> norm_num

theorem prob_le_one {d : Dist α} (hd : d.Valid) (P : α → Prop) : d.prob P ≤ 1 := by
  classical
  unfold prob
  exact expect_le_mass hd fun a _ => by split_ifs <;> norm_num

theorem prob_mono {d : Dist α} (hd : ∀ x ∈ d.atoms, 0 ≤ x.1) {P Q : α → Prop}
    (h : ∀ a, d.Supp a → P a → Q a) : d.prob P ≤ d.prob Q := by
  classical
  unfold prob
  apply expect_mono hd
  intro a ha
  by_cases hP : P a
  · simp [hP, h a ha hP]
  · simp only [hP, ite_false]; split_ifs <;> norm_num

theorem expect_one_sub {d : Dist α} (hd : d.Valid) (φ : α → ℝ) :
    d.expect (fun a => 1 - φ a) = 1 - d.expect φ := by
  have hm : d.expect (fun _ => (1 : ℝ)) = 1 := hd.2
  calc d.expect (fun a => 1 - φ a) = d.expect (fun a => 1 + (-1) * φ a) := by
        congr 1; funext a; ring
    _ = 1 - d.expect φ := by rw [expect_add, expect_const_mul, hm]; ring

end Dist

end IntegerFactorization
