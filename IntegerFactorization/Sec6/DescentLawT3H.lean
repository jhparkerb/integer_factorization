import IntegerFactorization.Sec6.DescentLawTrialBase

/-!
# Helpers for the tiers `pT3 … pT8` of the trial body (program-semantics work, Sec. 6)

The shared hypotheses `TCtx`, the invariant transport `TB.pres`, and the deterministic procedure
calls (`factorPos`, `aalg` modes 0 and 1, the `aalg` input builder, the `Δ′_t` loop).
-/

namespace IntegerFactorization

open Model Real Polynomial
open scoped ENNReal

section T3H

variable (pp : ParamProgs)

/-- The hypotheses shared by the tiers `pT3 … pT8` (those of `stage_T3` that the tiers use,
with `P = n.C.P`). -/
structure TCtx (n : NC) (w : ℤ × ℤ) : Prop where
  hE : NodeEnv pp n.C.P
  hF : ∀ m, 2 ≤ m → m < n.C.P.N → FactorLawAt pp m
  hpp : n.C.P = pp.toParams n.C.P.N
  hQ : QOK n.C.P n.q n.rq
  hw : w ∈ n.C.P.latBox n.q n.rq
  hg1 : Int.gcd w.1 w.2 = 1

variable {pp}

/-- A trial frame stays a trial frame under a `Pres` that avoids the pinned registers. -/
theorem TB.pres {n : NC} {cp : Caps} {k0 : ℤ} {w : ℤ × ℤ} {f f' : Frame} {ss as : List ℕ}
    (hf : TB n cp k0 w f) (hp : Pres ss as f f')
    (hss : ∀ y ∈ keySc ++ [FP.RN.a, FP.RN.b, FP.RN.g], y ∉ ss) (has : ∀ x ∈ arrs, x ∉ as) :
    TB n cp k0 w f' := by
  obtain ⟨⟨hJ, hk⟩, hres, ha, hb⟩ := hf
  obtain ⟨hJ', hr', hk'⟩ := LoopInv.of_pres hJ hres hp
    (fun y hy => hss y (List.mem_append_left _ hy)) has
    (by rw [hp.1 _ (hss FP.RN.g (by simp))]; exact hJ.2.2.2.2.2.2.1)
  exact ⟨⟨hJ', by rw [hk', hk]⟩, hr',
    by rw [hp.1 _ (hss _ (by simp))]; exact ha, by rw [hp.1 _ (hss _ (by simp))]; exact hb⟩

/-- **`factorPos` is deterministic** (from `FactorLawAt`). -/
theorem det_factorPos (fr : Frame) (m o : ℕ)
    (hF : 2 ≤ fr.getSc m → FactorLawAt pp (fr.getSc m).toNat) :
    DetE (PR pp) (FP.callA FP.Idx.factorPos [m] o) fr
      (fr.setAr o (if 2 ≤ fr.getSc m then FP.facWord (fr.getSc m).toNat else [])) := by
  sorry

/-- **`bern` as a `LawEx`** (`bernP_lawSpec` with finite space). -/
theorem lawEx_bernCall (fr : Frame) (a b c o : ℕ) (hden : 1 ≤ fr.getSc b)
    (hcap : 0 ≤ fr.getSc c) :
    LawEx (PR pp) (.call FP.Idx.bern [a, b, c] [] [] [o]) fr (fun o' => o'.fr)
      ((bernOut (fr.getSc a) (fr.getSc b) (fr.getSc c).toNat).map fun l => fr.setAr o l) := by
  sorry

/-- The input of the `aalg` leaf is built by `clear aIn`, nine pushes and `appendA aIn H`. -/
theorem det_aIn {n : NC} {w : ℤ × ℤ} (mode : ℤ) (f : Frame) (hL : n.Load f)
    (ha : f.getSc FP.RN.a = w.1) (hb : f.getSc FP.RN.b = w.2)
    (hr : f.getSc FP.RN.r = n.H.length) :
    ∃ f1, DetRun (PR pp) [.clear FP.RN.aIn, .push FP.RN.aIn (FP.C mode),
      .push FP.RN.aIn (FP.V FP.RN.N), .push FP.RN.aIn (FP.V FP.RN.g0),
      .push FP.RN.aIn (FP.V FP.RN.g1), .push FP.RN.aIn (FP.V FP.RN.q),
      .push FP.RN.aIn (FP.V FP.RN.rq), .push FP.RN.aIn (FP.V FP.RN.a),
      .push FP.RN.aIn (FP.V FP.RN.b), .push FP.RN.aIn (FP.V FP.RN.r),
      FP.appendA FP.RN.aIn FP.RN.H FP.RN.i] f f1 ∧
      f1.getAr FP.RN.aIn = FP.aalgIn mode n.C.P.N n.C.g₀ n.C.g₁ n.q n.rq w n.H ∧
      Pres [FP.RN.i] [FP.RN.aIn] f f1 := by
  sorry

/-- **Leaf `aalg`, mode 0.** -/
theorem det_aalg0 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) (f : Frame)
    (hin : f.getAr FP.RN.aIn = FP.aalgIn 0 n.C.P.N n.C.g₀ n.C.g₁ n.q n.rq w n.H) :
    DetE (PR pp) (FP.callB (LIx pp).aalg FP.RN.aIn FP.RN.tmp) f
      (f.setAr FP.RN.tmp [if ∀ t : Fin (DescCtx.ancData n.q n.rq n.H).r,
          1 ≤ (DescCtx.ancData n.q n.rq n.H).Δ t w ∧
          (DescCtx.ancData n.q n.rq n.H).Δ t w ≤ n.C.P.sqrtHalf ∧
          ((DescCtx.ancData n.q n.rq n.H).astar t).1 * n.C.P.Efun n.q ≤
            n.C.P.Mwed * (DescCtx.ancData n.q n.rq n.H).Δ t w then 1 else 0]) := by
  sorry

/-- **Leaf `aalg`, mode 1.** -/
theorem det_aalg1 {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) (f : Frame)
    (hin : f.getAr FP.RN.aIn = FP.aalgIn 1 n.C.P.N n.C.g₀ n.C.g₁ n.q n.rq w n.H ++
      FP.facsWord (DescCtx.ancData n.q n.rq n.H) w) :
    DetE (PR pp) (FP.callB (LIx pp).aalg FP.RN.aIn FP.RN.tmp) f
      (f.setAr FP.RN.tmp [if (∀ t : Fin (DescCtx.ancData n.q n.rq n.H).r,
          1 ≤ (DescCtx.ancData n.q n.rq n.H).Δ t w ∧
          (DescCtx.ancData n.q n.rq n.H).Δ t w ≤ n.C.P.sqrtHalf) ∧
          w ∈ n.C.P.Aalg n.C.g₀ n.C.g₁ (DescCtx.ancData n.q n.rq n.H) then 1 else 0]) := by
  sorry

/-- The loop of `pT4`: the `Δ′_t` and their factorizations. -/
def facsLoopS : Stmt :=
  let h (o : Expr) : Expr := FP.ix FP.RN.H (.add (.mul (FP.C 4) (FP.V FP.RN.t)) o)
  forS FP.RN.t (FP.C 0) (FP.V FP.RN.r) (FP.seqs [
      FP.assignAbs FP.RN.dl (.sub (.mul (h (FP.C 1)) (FP.V FP.RN.a))
        (.mul (h (FP.C 0)) (FP.V FP.RN.b))),
      .assign FP.RN.dp (FP.V FP.RN.dl),
      FP.when (FP.andE (FP.neE (FP.V FP.RN.dp) (FP.C 0)) (.lt (FP.C 1) (FP.V FP.RN.q)))
        (.while (.eq (.mod (FP.V FP.RN.dp) (FP.V FP.RN.q)) (FP.C 0))
          (.assign FP.RN.dp (.div (FP.V FP.RN.dp) (FP.V FP.RN.q)))),
      FP.callA FP.Idx.factorPos [FP.RN.dp] FP.RN.tmp, .push FP.RN.facs (.len FP.RN.tmp),
      FP.appendA FP.RN.facs FP.RN.tmp FP.RN.i])

/-- **The `Δ′_t` loop.** With `1 ≤ Δ_t ≤ ⌊½√N⌋` (so `Δ′_t < N`) it builds `facsWord`. -/
theorem det_facsLoop {n : NC} {w : ℤ × ℤ} (hc : TCtx pp n w) (f : Frame) (hL : n.Load f)
    (ha : f.getSc FP.RN.a = w.1) (hb : f.getSc FP.RN.b = w.2)
    (hr : f.getSc FP.RN.r = n.H.length) (hfacs : f.getAr FP.RN.facs = [])
    (hR : ∀ t : Fin (DescCtx.ancData n.q n.rq n.H).r,
      1 ≤ (DescCtx.ancData n.q n.rq n.H).Δ t w ∧
        (DescCtx.ancData n.q n.rq n.H).Δ t w ≤ n.C.P.sqrtHalf) :
    ∃ f1, DetE (PR pp) facsLoopS f f1 ∧
      f1.getAr FP.RN.facs = FP.facsWord (DescCtx.ancData n.q n.rq n.H) w ∧
      Pres [FP.RN.t, FP.RN.dl, FP.RN.dp, FP.RN.i] [FP.RN.facs, FP.RN.tmp] f f1 := by
  sorry

end T3H

end IntegerFactorization
