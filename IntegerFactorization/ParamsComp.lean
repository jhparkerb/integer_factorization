import Mathlib.Analysis.SpecialFunctions.Log.Base
import IntegerFactorization.Params
import IntegerFactorization.Model.Prog
import IntegerFactorization.ParamsComp.Progs
import IntegerFactorization.ParamsComp.Transfer

/-!
# Lemma 2.8, computability part (PDF pp. 12–13) — item L2.8(0)

The parameters used by the algorithm are those produced by a fixed family of programs
(`ParamProgs`). The functions `ln̂`, `Y_j`, `y_{k,ℓ}`, `E_q` are evaluated on demand, as in the
paper. `ParamProgs.toParams pp N` is the parameter record they define. L2.8(0) says that some
family computes a record satisfying `Params.Spec` within `(ln N)^{O(1)}` time and space.
-/

namespace IntegerFactorization

open Model Real

/-- Programs computing the data fields of `Params` (Definition 2.7).
* `scalars`: `[N] ↦ [L̂₁ num, den, L̂₂ num, den, Λ̂_{1/3} …, Λ̂_{2/3} …, Υ̂ …, L̂₁^{1/4} …, κ̂₀ …,
  B, G, Mpre, K_ξ, W_cut, S_skew, M_bins, M_wed, H₀, K₀, E_gcd, K_ch]`;
* `lnh`: `[N, num, den] ↦ [num', den']`;
* `Yf`: `[N, j] ↦ [Y_j]`; `yg`: `[N, k, ℓ] ↦ [y_{k,ℓ}]`; `Ef`: `[N, q] ↦ [E_q]`. -/
structure ParamProgs where
  scalars : Prog
  lnh : Prog
  Yf : Prog
  yg : Prog
  Ef : Prog
  /-- `Tf`: `[N, q, κflag] ↦ [T]` with `κflag = 0` for `κ = 2.75` and `1` for `κ = 2`; `T` in the
  window `Spec.Ttry_win`. -/
  Tf : Prog

namespace ParamProgs

/-- Deterministic evaluation (all-`false` coins; the programs use no coins). -/
noncomputable def eval (p : Prog) (x : List ℤ) : List ℤ :=
  match p.run x (fun _ => false) with
  | some r => r.out
  | none => []

/-- Decode a rational from two integers. -/
def rat (l : List ℤ) (i : ℕ) : ℚ := (l.getD i 0 : ℚ) / (l.getD (i + 1) 1 : ℚ)

/-- The parameter record defined by the programs. -/
noncomputable def toParams (pp : ParamProgs) (N : ℕ) : Params :=
  let s := eval pp.scalars [(N : ℤ)]
  let nat := fun i => (s.getD i 0).toNat
  { N := N
    L1h := rat s 0, L2h := rat s 2, Λ13h := rat s 4, Λ23h := rat s 6, Υh := rat s 8
    L1qh := rat s 10, κ0h := rat s 12
    lnh := fun x => rat (eval pp.lnh [(N : ℤ), x.num, x.den]) 0
    B := nat 14, G := nat 15, Mpre := nat 16, Kξ := nat 17, Wcut := nat 18
    Yfun := fun j => ((eval pp.Yf [(N : ℤ), j]).getD 0 0).toNat
    ygrid := fun k ℓ => ((eval pp.yg [(N : ℤ), k, ℓ]).getD 0 0).toNat
    Efun := fun q => ((eval pp.Ef [(N : ℤ), q]).getD 0 0).toNat
    Sskew := nat 19, Mbins := nat 20, Mwed := nat 21, H0 := nat 22, K0 := nat 23
    Egcd := nat 24, Kch := nat 25
    Mcf := nat 26
    Tfun := fun q κ => ((eval pp.Tf [(N : ℤ), q, if κ = 2.75 then 0 else 1]).getD 0 0).toNat }

/-- The programs are correct (`Spec`) and run deterministically in `(log₂ N)^K` time and space
on all inputs used by the algorithm. -/
def Good (pp : ParamProgs) (K : ℝ) : Prop :=
  ∀ N : ℕ, Nalg < N →
    let P := pp.toParams N
    let T : List ℤ → ℝ := fun _ => (logb 2 N) ^ K
    P.Spec ∧
    pp.scalars.Computes (· = [(N : ℤ)]) (eval pp.scalars) T T ∧
    pp.lnh.Computes (fun x => ∃ q : ℚ, 2 ≤ q ∧ q ≤ (N : ℚ) ^ 2 ∧ q.num ≤ (N : ℤ) ^ 2 ∧
      q.den ≤ N ^ 2 ∧ x = [(N : ℤ), q.num, q.den]) (eval pp.lnh) T T ∧
    pp.Yf.Computes (fun x => ∃ j : ℕ, 1 ≤ j ∧ j < P.J ∧ x = [(N : ℤ), j]) (eval pp.Yf) T T ∧
    pp.yg.Computes (fun x => ∃ k ℓ : ℕ, 2 ≤ k ∧ k ≤ P.J ∧ ℓ ≤ P.Lgrid ∧ x = [(N : ℤ), k, ℓ])
      (eval pp.yg) T T ∧
    pp.Ef.Computes (fun x => ∃ q : ℕ, P.B < q ∧ q ≤ P.Q0 ∧ x = [(N : ℤ), q]) (eval pp.Ef) T T ∧
    pp.Tf.Computes (fun x => ∃ q : ℕ, ∃ f : ℤ, P.B < q ∧ q ≤ P.Q0 ∧ (f = 0 ∨ f = 1) ∧
      x = [(N : ℤ), q, f]) (eval pp.Tf) T T

end ParamProgs

section assemble

open ParamsComp

theorem Model.Prog.Computes.mono_TS {p : Prog} {dom : List ℤ → Prop} {f : List ℤ → List ℤ}
    {T S T' S' : List ℤ → ℝ} (h : p.Computes dom f T S) (hT : ∀ x, dom x → T x ≤ T' x)
    (hS : ∀ x, dom x → S x ≤ S' x) : p.Computes dom f T' S' := by
  intro x hx ω
  obtain ⟨r, h1, h2, h3, h4⟩ := h x hx ω
  exact ⟨r, h1, h2, h3.trans (hT x hx), h4.trans (hS x hx)⟩

theorem Model.Prog.Computes.dom_congr {p : Prog} {dom dom' : List ℤ → Prop} {f : List ℤ → List ℤ}
    {T S : List ℤ → ℝ} (h : p.Computes dom f T S) (hd : ∀ x, dom' x → dom x) :
    p.Computes dom' f T S := fun x hx ω => h x (hd x hx) ω

theorem ParamProgs.toParams_eq (pp : ParamProgs) (N : ℕ) (I : Params) (hN : I.N = N)
    (hs : ParamProgs.eval pp.scalars [(N : ℤ)] = scalarList I) :
    pp.toParams N = { I with
      lnh := (pp.toParams N).lnh
      Yfun := (pp.toParams N).Yfun
      ygrid := (pp.toParams N).ygrid
      Efun := (pp.toParams N).Efun
      Tfun := (pp.toParams N).Tfun } := by
  unfold ParamProgs.toParams
  simp only [hs]
  subst hN
  cases I
  simp [scalarList, ParamProgs.rat, Rat.num_div_den]

end assemble

/-- **L2.8(0)** All algorithmic quantities of Definition 2.7 are computable in `(ln N)^{O(1)}`
time and space. -/
theorem lemma_2_8_0 : ∃ (pp : ParamProgs) (K : ℝ), pp.Good K := by
  obtain ⟨p1, K1, h1⟩ := ParamsComp.exists_scalars
  obtain ⟨p2, K2, h2⟩ := ParamsComp.exists_lnh
  obtain ⟨p3, K3, h3⟩ := ParamsComp.exists_Yf
  obtain ⟨p4, K4, h4⟩ := ParamsComp.exists_yg
  obtain ⟨p5, K5, h5⟩ := ParamsComp.exists_Ef
  obtain ⟨p6, K6, h6⟩ := ParamsComp.exists_Tf
  let pp : ParamProgs := { scalars := p1, lnh := p2, Yf := p3, yg := p4, Ef := p5, Tf := p6 }
  let Km : ℝ := max K1 (max K2 (max K3 (max K4 (max K5 K6))))
  refine ⟨pp, Km, ?_⟩
  intro N hN
  obtain ⟨c1, e1⟩ := h1 N hN
  obtain ⟨c2, e2⟩ := h2 N hN
  obtain ⟨c3, e3⟩ := h3 N hN
  obtain ⟨c4, e4⟩ := h4 N hN
  obtain ⟨c5, e5⟩ := h5 N hN
  obtain ⟨c6, e6⟩ := h6 N hN
  have hspec := ParamsComp.idealParams_spec N hN
  have hlog : (1 : ℝ) ≤ logb 2 N := by
    have h2N : (2 : ℝ) ≤ N := by
      have : 2 ≤ N := by
        have : 2 ^ 10000 ≤ N := hN.le
        exact le_trans (Nat.one_lt_two_pow (by norm_num : 10000 ≠ 0)) this
      exact_mod_cast this
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2N
    simpa using this
  have hmono : ∀ K, K ≤ Km → (logb 2 (N : ℝ)) ^ K ≤ (logb 2 (N : ℝ)) ^ Km :=
    fun K hK => Real.rpow_le_rpow_of_exponent_le hlog hK
  set I := ParamsComp.idealParams N with hI
  have hP := ParamProgs.toParams_eq pp N I rfl e1
  set Q := pp.toParams N with hQdef
  have hl : ∀ x, ParamsComp.LnDom N x → Q.lnh x = I.lnh x := by
    rintro x ⟨a, b, c, d⟩
    exact e2 x a b c d
  have hQ0N : I.Q0 ≤ N := Nat.findGreatest_le _
  have hBN : I.B ≤ N := ParamsComp.idealParams_B_le N hN
  have hN2 : 2 ≤ N := by
    have : 2 ^ 10000 ≤ N := hN.le
    exact le_trans (Nat.one_lt_two_pow (by norm_num : 10000 ≠ 0)) this
  have hdomN : ∀ m : ℕ, m ≤ N → ParamsComp.LnDom N (max 2 (m : ℚ)) := by
    intro m hm
    have hk : max 2 (m : ℚ) = ((max 2 m : ℕ) : ℚ) := by push_cast; rfl
    have hkN : max 2 m ≤ N := max_le hN2 hm
    have hkN2 : max 2 m ≤ N ^ 2 := hkN.trans (Nat.le_self_pow (by norm_num) N)
    rw [hk]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact_mod_cast le_max_left 2 m
    · exact_mod_cast hkN2
    · rw [Rat.num_natCast]; exact_mod_cast hkN2
    · rw [Rat.den_natCast]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hlQ := hl _ (hdomN I.Q0 hQ0N)
  have hlB := hl _ (hdomN I.B hBN)
  have hD := ParamsComp.transfer_derived I Q.lnh Q.Yfun Q.ygrid Q.Efun Q.Tfun hlQ hlB
  rw [← hP] at hD
  obtain ⟨hQ0, hB, -, hJ, hLg⟩ := hD
  have hY : ∀ j, 1 ≤ j → j < I.J → Q.Yfun j = I.Yfun j := fun j h1 h2 => e3 j h1 h2
  have hg : ∀ k ℓ, 2 ≤ k → k ≤ I.J → ℓ ≤ I.Lgrid → Q.ygrid k ℓ = I.ygrid k ℓ :=
    fun k ℓ h1 h2 h3 => e4 k ℓ h1 h2 h3
  have hE : ∀ q, I.B < q → q ≤ I.Q0 → Q.Efun q = I.Efun q := fun q h1 h2 => e5 q h1 h2
  have hT6 : ∀ q κ, I.B < q → q ≤ I.Q0 → (κ = 2 ∨ κ = 2.75) → Q.Tfun q κ = I.Tfun q κ := by
    intro q κ h1 h2 hκ
    have hf : (if κ = 2.75 then (0 : ℤ) else 1) = 0 ∨ (if κ = 2.75 then (0 : ℤ) else 1) = 1 := by
      by_cases h : κ = 2.75 <;> simp [h]
    have := e6 q h1 h2 _ hf
    have hκ' : (if (if κ = 2.75 then (0 : ℤ) else 1) = 0 then (2.75 : ℝ) else 2) = κ := by
      rcases hκ with rfl | rfl
      · have : ¬ ((2 : ℝ) = 2.75) := by norm_num
        simp [this]
      · simp
    rw [hκ'] at this
    exact this
  have hS : Q.Spec := by
    rw [hP]
    exact ParamsComp.spec_transfer I hspec _ _ _ _ _ hl hlQ hlB hY hg hE hT6
  have hT : ∀ K, K ≤ Km → ∀ x : List ℤ, ParamsComp.TB N K x ≤ (logb 2 (N : ℝ)) ^ Km :=
    fun K hK x => hmono K hK
  have hK1 : K1 ≤ Km := le_max_left _ _
  have hK2 : K2 ≤ Km := (le_max_left _ _).trans (le_max_right _ _)
  have hK3 : K3 ≤ Km :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hK4 : K4 ≤ Km :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hK5 : K5 ≤ Km :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hK6 : K6 ≤ Km :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  dsimp only
  refine ⟨hS, c1.mono_TS (fun x _ => hT K1 hK1 x) (fun x _ => hT K1 hK1 x),
    c2.mono_TS (fun x _ => hT K2 hK2 x) (fun x _ => hT K2 hK2 x), ?_, ?_, ?_, ?_⟩
  · refine (c3.mono_TS (fun x _ => hT K3 hK3 x) (fun x _ => hT K3 hK3 x)).dom_congr ?_
    rintro x ⟨j, h1, h2, rfl⟩
    exact ⟨j, h1, hJ ▸ h2, rfl⟩
  · refine (c4.mono_TS (fun x _ => hT K4 hK4 x) (fun x _ => hT K4 hK4 x)).dom_congr ?_
    rintro x ⟨k, ℓ, h1, h2, h3, rfl⟩
    exact ⟨k, ℓ, h1, hJ ▸ h2, hLg ▸ h3, rfl⟩
  · refine (c5.mono_TS (fun x _ => hT K5 hK5 x) (fun x _ => hT K5 hK5 x)).dom_congr ?_
    rintro x ⟨q, h1, h2, rfl⟩
    exact ⟨q, hB ▸ h1, hQ0 ▸ h2, rfl⟩
  · refine (c6.mono_TS (fun x _ => hT K6 hK6 x) (fun x _ => hT K6 hK6 x)).dom_congr ?_
    rintro x ⟨q, f, h1, h2, hf, rfl⟩
    exact ⟨q, f, hB ▸ h1, hQ0 ▸ h2, hf, rfl⟩

end IntegerFactorization
