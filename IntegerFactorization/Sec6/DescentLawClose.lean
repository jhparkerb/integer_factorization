import IntegerFactorization.Sec6.DescentLawCap

/-!
# Closeness of the capped descent law (program-semantics work, Sec. 6)

`Prob.Close` combinators for the capped draws (`Dist.timeout`), the trial loops, `bindD` and
`seqList`, and the recursion bounding the distance between `algNodeCap`/`descentTreeCap` and
`algNode`/`descentTree`.
-/

namespace IntegerFactorization

open Real Polynomial

/-! ### `Dist.timeout` -/

theorem Dist.expect_timeout {α : Type} (τ : ℝ) (d : Dist α) (φ : Option α → ℝ) :
    (Dist.timeout τ d).expect φ = τ * φ none + (1 - τ) * d.expect fun a => φ (some a) := by
  simp only [Dist.expect, Dist.timeout, List.map_cons, List.sum_cons, List.map_map,
    Function.comp_def, ← List.sum_map_mul_left]
  congr 1
  congr 1
  apply List.map_congr_left
  intro x _
  ring

theorem Dist.valid_timeout {α : Type} {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {d : Dist α}
    (hd : d.Valid) : (Dist.timeout τ d).Valid := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Dist.timeout, List.mem_cons, List.mem_map] at hx
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact h0
    · exact mul_nonneg (by linarith) (hd.1 y hy)
  · have := Dist.expect_timeout τ d (fun _ => 1)
    unfold Dist.mass
    rw [this]
    have hm : d.expect (fun _ => (1 : ℝ)) = 1 := hd.2
    rw [hm]; ring

end IntegerFactorization

namespace IntegerFactorization.Prob

open IntegerFactorization

theorem close_refl {α : Type} (d : Dist α) : Close d d 0 := fun ψ _ => by simp

theorem close_mono {α : Type} {d d' : Dist α} {ε ε' : ℝ} (h : Close d d' ε) (hε : ε ≤ ε') :
    Close d d' ε' := fun ψ hψ => (h ψ hψ).trans hε

theorem close_nonneg {α : Type} {d d' : Dist α} {ε : ℝ} (h : Close d d' ε) : 0 ≤ ε :=
  (abs_nonneg _).trans (h (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩)

theorem close_map {α β : Type} {d d' : Dist α} {ε : ℝ} (h : Close d d' ε) (f : α → β) :
    Close (d.map f) (d'.map f) ε := fun ψ hψ => by
  rw [Dist.expect_map, Dist.expect_map]
  exact h (ψ ∘ f) fun a => hψ (f a)

/-- `close_bind` with the continuations compared on the support of the *second* law only. -/
theorem close_bind_supp {α β : Type} {d d' : Dist α} {f g : α → Dist β} {ε δ : ℝ}
    (hd : d.Valid) (hd' : d'.Valid) (hfg : ∀ a, (f a).Valid ∧ (g a).Valid)
    (he : Close d d' ε) (hc : ∀ a, d'.Supp a → Close (f a) (g a) δ) :
    Close (d.bind f) (d'.bind g) (ε + δ) := by
  intro ψ hψ
  rw [Dist.expect_bind, Dist.expect_bind]
  have hF : ∀ a, 0 ≤ (f a).expect ψ ∧ (f a).expect ψ ≤ 1 := fun a =>
    ⟨Dist.expect_nonneg (hfg a).1.1 fun b _ => (hψ b).1,
      Dist.expect_le_mass (hfg a).1 fun b _ => (hψ b).2⟩
  have h1 := he (fun a => (f a).expect ψ) hF
  have hm : ∀ c : ℝ, d'.expect (fun _ => c) = c := fun c => by
    have h := Dist.expect_const_mul d' c (fun _ => (1 : ℝ))
    have hm1 : d'.expect (fun _ => (1 : ℝ)) = 1 := hd'.2
    simp only [mul_one] at h
    rw [h, hm1, mul_one]
  have hsub : d'.expect (fun a => (f a).expect ψ - (g a).expect ψ) =
      d'.expect (fun a => (f a).expect ψ) - d'.expect (fun a => (g a).expect ψ) := by
    have h : (fun a => (f a).expect ψ - (g a).expect ψ) =
        fun a => (f a).expect ψ + (-1) * (g a).expect ψ := by
      funext a; ring
    rw [h, Dist.expect_add, Dist.expect_const_mul]
    ring
  have h2 : |d'.expect (fun a => (f a).expect ψ) - d'.expect (fun a => (g a).expect ψ)| ≤ δ := by
    rw [← hsub, abs_le]
    have hb : ∀ a, d'.Supp a → |(f a).expect ψ - (g a).expect ψ| ≤ δ :=
      fun a ha => hc a ha ψ hψ
    constructor
    · have h := Dist.expect_mono hd'.1 (φ := fun _ => -δ)
        (ψ := fun a => (f a).expect ψ - (g a).expect ψ) fun a ha => (abs_le.1 (hb a ha)).1
      rw [hm] at h
      exact h
    · have h := Dist.expect_mono hd'.1 (ψ := fun _ => δ)
        (φ := fun a => (f a).expect ψ - (g a).expect ψ) fun a ha => (abs_le.1 (hb a ha)).2
      rw [hm] at h
      exact h
  calc |d.expect (fun a => (f a).expect ψ) - d'.expect (fun a => (g a).expect ψ)|
      = |(d.expect (fun a => (f a).expect ψ) - d'.expect (fun a => (f a).expect ψ)) +
        (d'.expect (fun a => (f a).expect ψ) - d'.expect (fun a => (g a).expect ψ))| := by
        congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

/-- A capped draw followed by a continuation that agrees with the exact one off the timeout:
the distance is the timeout probability. -/
theorem close_timeout_bind {α β : Type} {d : Dist α} (hd : d.Valid) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) {F' : Option α → Dist β} {F : α → Dist β} (hF' : ∀ o, (F' o).Valid)
    (hF : ∀ a, (F a).Valid) (hsome : ∀ a, F' (some a) = F a) :
    Close ((Dist.timeout τ d).bind F') (d.bind F) τ := by
  intro ψ hψ
  rw [Dist.expect_bind, Dist.expect_bind, Dist.expect_timeout]
  have hb : ∀ (e : Dist β), e.Valid → 0 ≤ e.expect ψ ∧ e.expect ψ ≤ 1 := fun e he =>
    ⟨Dist.expect_nonneg he.1 fun b _ => (hψ b).1, Dist.expect_le_mass he fun b _ => (hψ b).2⟩
  simp only [hsome]
  have hE : 0 ≤ d.expect (fun a => (F a).expect ψ) ∧ d.expect (fun a => (F a).expect ψ) ≤ 1 :=
    ⟨Dist.expect_nonneg hd.1 fun a _ => (hb _ (hF a)).1,
      Dist.expect_le_mass hd fun a _ => (hb _ (hF a)).2⟩
  have hN := hb _ (hF' none)
  rw [abs_le]
  constructor <;> nlinarith only [hE, hN, h0, h1]

/-- As `close_timeout_bind`, against the image law `d.map G`. -/
theorem close_timeout_map {α β : Type} {d : Dist α} (hd : d.Valid) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) {F' : Option α → Dist β} {G : α → β} (hF' : ∀ o, (F' o).Valid)
    (hsome : ∀ a, F' (some a) = Dist.pure (G a)) :
    Close ((Dist.timeout τ d).bind F') (d.map G) τ := by
  intro ψ hψ
  rw [Dist.expect_bind, Dist.expect_map, Dist.expect_timeout]
  have hb : ∀ (e : Dist β), e.Valid → 0 ≤ e.expect ψ ∧ e.expect ψ ≤ 1 := fun e he =>
    ⟨Dist.expect_nonneg he.1 fun b _ => (hψ b).1, Dist.expect_le_mass he fun b _ => (hψ b).2⟩
  simp only [hsome, Dist.expect_pure, Function.comp_def]
  have hE : 0 ≤ d.expect (fun a => ψ (G a)) ∧ d.expect (fun a => ψ (G a)) ≤ 1 :=
    ⟨Dist.expect_nonneg hd.1 fun a _ => (hψ _).1, Dist.expect_le_mass hd fun a _ => (hψ _).2⟩
  have hN := hb _ (hF' none)
  rw [abs_le]
  constructor <;> nlinarith only [hE, hN, h0, h1]

end IntegerFactorization.Prob
