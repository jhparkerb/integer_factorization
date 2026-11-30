import IntegerFactorization.Sec6.Lemma52Newton

/-!
# Lemma 5.2 over `Comp` (PDF p. 43 statement, pp. 43–44 proof)

`Primitives.detB_sqrtC`: on a form field satisfying the hypotheses of Lemma 5.2, the algorithm
`prim.sqrtC` (Sec6/Lemma52Comp.lean) reads no coins and returns, on every coin sequence, the
value `HenselSqrt.sqrtV f̃ Γ̃(X) B_bit` of the proof (Sec5/Lemma52Alg.lean), in time
`≤ K d³ B_bit² + K` and space `≤ K' d² B_bit + K'` for the explicit constants
`K = 500000 (C+1)³`, `K' = 5000 (C+1)²` (`C` the constant of §2.1). The statement is
`lemma_5_2_alg` (`sqrtChargeC`, Sec6/Finisher.lean, is `prim.sqrtC`: `sqrtChargeC_eq`).
The time is the paper's count
(p. 44): the stated `O(d³ B_bit²)` of computing `Γ̃(X)` in `ℤ[X]/(f̃_ι)`, plus the §2.1 arithmetic
of the other steps, which is `O(C³ d³ + C d² B_bit²)` (the Newton loop and the final test are
geometric sums over `k = 0, …, K`).
-/

namespace IntegerFactorization

open Polynomial FlPoly ZPoly HenselSqrt
open scoped _root_.IntegerFactorization.Comp

namespace HenselSqrt

theorem liftZ_eq_rep (P : (ZMod 3)[X]) : liftZ P = toPolyR ℤ (rep 3 P) := by
  rw [rep, toPolyR_normV]
  ext j
  rw [coeff_toPolyR, Int.cast_id, liftZ, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hj : j < P.natDegree + 1
  · rw [if_pos (Finset.mem_range.2 hj), List.getD_eq_getElem _ _ (by simpa using hj)]; simp
  · rw [if_neg (by simpa using hj), List.getD_eq_default _ _ (by simpa using hj)]

theorem red3_rep (P : (ZMod 3)[X]) : Red3 1 (rep 3 P) := fun a ha => by
  have := (good_rep P).1 a ha
  simpa using this

end HenselSqrt

namespace FormField

variable (F : FormField)

theorem toPolyR_flist_one : toPolyR ℤ (F.flist ++ [1]) = F.ftil := by
  rw [ZPoly.toPolyR_append_single, Int.cast_one, map_one, one_mul]
  have h := monic_eq_fz F.ftil_monic
  rw [F.natDegree_ftil] at h
  rw [flist, List.length_map, List.length_range]
  conv_rhs => rw [h]
  ring

theorem toPolyR_Γlist {m : ℕ} (ab : Fin m → ℤ × ℤ) :
    toPolyR ℤ (F.Γlist ab) = F.Γpoly ab %ₘ F.ftil := by
  refine toPolyR_range_coeff _ ?_
  have := degree_modByMonic_lt (F.Γpoly ab) F.ftil_monic
  rwa [degree_eq_natDegree F.ftil_monic.ne_zero, F.natDegree_ftil] at this

end FormField

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-! ### Reading no coins -/

section NoCoins

variable (p : ℕ) [Fact p.Prime]

theorem noCoins_modPC (a : ℤ) : (prim.modPC p a).NoCoins :=
  noCoins_bind (DetCost.noCoins_run _) fun _ => noCoins_pure _

theorem noCoins_mulModC (x y : ℤ) : (prim.mulModC p x y).NoCoins :=
  noCoins_bind (DetCost.noCoins_run _) fun _ => prim.noCoins_modPC p _

theorem noCoins_addModC (x y : ℤ) : (prim.addModC p x y).NoCoins :=
  noCoins_bind (DetCost.noCoins_run _) fun _ => prim.noCoins_modPC p _

theorem noCoins_flSmulRawC (c : ℤ) (b : List ℤ) : (prim.flSmulRawC p c b).NoCoins :=
  noCoins_flMapC (prim.noCoins_mulModC p c) b

theorem noCoins_flAddRawC (a b : List ℤ) : (prim.flAddRawC p a b).NoCoins :=
  noCoins_flZipC (prim.noCoins_addModC p) a b

theorem noCoins_flSubRawC (a b : List ℤ) : (prim.flSubRawC p a b).NoCoins :=
  noCoins_bind (noCoins_flMapC (fun _ => prim.noCoins_modPC p _) b) fun _ =>
    prim.noCoins_flAddRawC p _ _

theorem noCoins_flMulC (a b : List ℤ) : (prim.flMulC p a b).NoCoins :=
  noCoins_bind (noCoins_iterate (fun _ _ => noCoins_bind (prim.noCoins_flSmulRawC p _ _)
    fun _ => prim.noCoins_flAddRawC p _ _) _ _) fun _ => noCoins_pure _

theorem noCoins_flInvC (c : ℤ) : (prim.flInvC p c).NoCoins :=
  noCoins_bind (DetCost.noCoins_run _) fun _ => prim.noCoins_modPC p _

theorem noCoins_flRemC (a b : List ℤ) : (prim.flRemC p a b).NoCoins := by
  refine noCoins_bind (noCoins_bind (prim.noCoins_flInvC p _) fun _ => noCoins_bind
    (noCoins_iterate (fun _ _ => ?_) _ _) fun _ => noCoins_bind (noCoins_pure _)
      fun _ => noCoins_pure _) fun _ => noCoins_pure _
  unfold flDivPass
  exact noCoins_ite (noCoins_bind (prim.noCoins_mulModC p _ _) fun _ => noCoins_bind
    (prim.noCoins_flSmulRawC p _ _) fun _ => noCoins_bind (prim.noCoins_flSubRawC p _ _)
      fun _ => noCoins_bind (noCoins_pure _) fun _ => noCoins_pure _)
    (noCoins_bind (noCoins_pure _) fun _ => noCoins_pure _)

theorem noCoins_flPowModC (b : List ℤ) (n : ℕ) (g : List ℤ) :
    (prim.flPowModC p b n g).NoCoins := by
  refine noCoins_bind (prim.noCoins_flRemC p _ _) fun _ => noCoins_bind
    (prim.noCoins_flRemC p _ _) fun _ => noCoins_iterate (fun m h => ?_) _ _
  unfold flPowPass
  exact noCoins_ite (noCoins_pure _) (noCoins_bind (prim.noCoins_flMulC p _ _) fun _ =>
    noCoins_bind (prim.noCoins_flRemC p _ _) fun _ => noCoins_ite (noCoins_pure _)
      (noCoins_bind (prim.noCoins_flMulC p _ _) fun _ => prim.noCoins_flRemC p _ _))

end NoCoins

theorem noCoins_powSqC (x : ℤ) (e : ℕ) : (prim.powSqC x e).NoCoins :=
  noCoins_iterate (fun _ _ => by
    unfold powSqPass
    exact noCoins_ite (noCoins_pure _) (noCoins_bind (DetCost.noCoins_run _) fun _ =>
      noCoins_ite (noCoins_pure _) (DetCost.noCoins_run _))) _ _

theorem noCoins_bbitC (d M N m : ℕ) : (prim.bbitC d M N m).NoCoins := by
  unfold bbitC
  refine noCoins_bind (DetCost.noCoins_run _) fun _ => noCoins_bind (DetCost.noCoins_run _)
    fun _ => noCoins_bind (DetCost.noCoins_run _) fun _ => noCoins_bind (DetCost.noCoins_run _)
    fun _ => noCoins_bind (DetCost.noCoins_run _) fun _ => noCoins_bind (prim.noCoins_powSqC _ _)
    fun _ => noCoins_bind (noCoins_ite (noCoins_pure _) (noCoins_bind (DetCost.noCoins_run _)
      fun _ => prim.noCoins_powSqC _ _)) fun _ => noCoins_bind (DetCost.noCoins_run _)
    fun _ => noCoins_bind (DetCost.noCoins_run _) fun _ => noCoins_bind (prim.noCoins_powSqC _ _)
    fun _ => noCoins_bind (DetCost.noCoins_run _) fun _ => noCoins_bind (DetCost.noCoins_run _)
    fun _ => noCoins_bind (prim.noCoins_subC _ _) fun _ => noCoins_pure _

theorem noCoins_initC (fl Γl : List ℤ) (d : ℕ) : (prim.initC fl Γl d).NoCoins := by
  unfold initC
  have hr : ∀ l : List ℤ, (prim.flRedC 3 l).NoCoins := fun l => (prim.detVal_flRedC l).noCoins
  refine noCoins_bind (hr _) fun _ => noCoins_bind (hr _) fun _ => noCoins_bind
    (noCoins_iterate (fun _ _ => DetCost.noCoins_run _) _ _) fun _ => noCoins_bind
    (prim.noCoins_subC _ _) fun _ => noCoins_bind (DetCost.noCoins_run _) fun _ => noCoins_bind
    (prim.noCoins_flPowModC 3 _ _ _) fun _ => noCoins_ite ?_ (noCoins_pure _)
  exact noCoins_bind (DetCost.noCoins_run _) fun _ => noCoins_bind (DetCost.noCoins_run _)
    fun _ => noCoins_bind (prim.noCoins_flPowModC 3 _ _ _) fun _ => noCoins_bind
    (prim.noCoins_flMulC 3 _ _) fun _ => noCoins_bind (prim.noCoins_subC _ _) fun _ =>
    noCoins_bind (prim.noCoins_flPowModC 3 _ _ _) fun _ => noCoins_pure _

theorem noCoins_kC (B : ℕ) : (prim.kC B).NoCoins :=
  noCoins_iterate (fun _ _ => by
    unfold kPass
    exact noCoins_ite (noCoins_pure _) (noCoins_bind (DetCost.noCoins_run _) fun _ =>
      noCoins_pure _)) _ _

theorem noCoins_chainC (K : ℕ) (fl Γl : List ℤ) : (prim.chainC K fl Γl).NoCoins :=
  noCoins_bind (prim.noCoins_zRedC _ _) fun _ => noCoins_bind (prim.noCoins_zRedC _ _) fun _ =>
    noCoins_iterate (fun _ _ => noCoins_bind (prim.noCoins_zRedC _ _) fun _ => noCoins_bind
      (prim.noCoins_zRedC _ _) fun _ => noCoins_pure _) _ _

theorem noCoins_newtonC (tbl : List (List ℤ × List ℤ)) (K : ℕ) (s0 : List ℤ × List ℤ) :
    (prim.newtonC tbl K s0).NoCoins :=
  noCoins_iterate (fun _ _ => noCoins_bind (prim.noCoins_zMulC _ _ _) fun _ => noCoins_bind
    (prim.noCoins_zLinC _ _ _ _) fun _ => noCoins_bind (prim.noCoins_zMulC _ _ _) fun _ =>
    noCoins_bind (prim.noCoins_zRemC _ _ _) fun _ => noCoins_bind (prim.noCoins_zMulC _ _ _)
    fun _ => noCoins_bind (prim.noCoins_zLinC _ _ _ _) fun _ => noCoins_bind
    (prim.noCoins_zMulC _ _ _) fun _ => noCoins_bind (prim.noCoins_zLinC _ _ _ _) fun _ =>
    noCoins_bind (prim.noCoins_zRemC _ _ _) fun _ => noCoins_pure _) _ _

theorem noCoins_finalC (N B : ℕ) (fl Γl βK : List ℤ) : (prim.finalC N B fl Γl βK).NoCoins :=
  noCoins_bind (prim.noCoins_balListC _ _) fun _ => noCoins_bind (prim.noCoins_zMulZC _ _)
    fun _ => noCoins_bind (prim.noCoins_zRemZC _ _) fun _ => noCoins_pure _

/-- **The algorithm of Lemma 5.2 reads no coins** (it is deterministic, PDF p. 43). -/
theorem noCoins_sqrtC [StatedStepCosts prim.C] (F : FormField) (N M m : ℕ) (ab : Fin m → ℤ × ℤ) :
    (prim.sqrtC F N M m ab).NoCoins := by
  unfold sqrtC
  refine noCoins_bind (noCoins_charge _ _ _) fun _ => noCoins_bind (prim.noCoins_bbitC _ _ _ _)
    fun _ => noCoins_bind (prim.noCoins_initC _ _ _) fun o => ?_
  rcases o with _ | s0
  · exact noCoins_pure _
  · exact noCoins_bind (prim.noCoins_kC _) fun _ => noCoins_bind (prim.noCoins_chainC _ _ _)
      fun _ => noCoins_bind (prim.noCoins_newtonC _ _ _) fun _ => prim.noCoins_finalC _ _ _ _ _

/-! ### The value on every input (no hypotheses) -/

theorem _root_.IntegerFactorization.Comp.DetVal.of_noCoins {α : Type} {c : Comp α} {v : α}
    (h : c.NoCoins) (hout : ∀ ω, c.out ω = some v) : c.DetVal v := by
  have h0 := hout (fun _ => false)
  simp only [Comp.out, Option.map_eq_some_iff] at h0
  obtain ⟨⟨x, k⟩, hx, rfl⟩ := h0
  exact ⟨k, fun ω => by rw [h ω (fun _ => false), hx]⟩

theorem detVal_iterate_foldl {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (g : γ → σ → σ)
    (h : ∀ x s, (step x s).DetVal (g x s)) :
    ∀ (xs : List γ) (s : σ), (Comp.iterate step xs s).DetVal (xs.foldl (fun s x => g x s) s)
  | [], s => Comp.detVal_pure s
  | x :: xs, s => Comp.detVal_iterate_cons (h x s) (detVal_iterate_foldl g h xs (g x s))

theorem detVal_mod3C (n : ℕ) (a : ℤ) : (prim.mod3C n a).DetVal (a % 3 ^ n) :=
  (DetCost.detVal_run _).bind (Comp.detVal_pure _)

theorem detVal_zRedC (n : ℕ) (l : List ℤ) : (prim.zRedC n l).DetVal (l.map (· % 3 ^ n)) :=
  detVal_flMapC (prim.detVal_mod3C n) l

theorem detVal_subMulMod3C (n : ℕ) (t a c : ℤ) :
    (prim.subMulMod3C n t a c).DetVal (subMulV n t a c) := by
  unfold subMulMod3C subMulV
  exact (DetCost.detVal_run _).bind ((prim.detVal_subC _ _).bind (prim.detVal_mod3C n _))

theorem detVal_mulMod3C (n : ℕ) (x y : ℤ) : (prim.mulMod3C n x y).DetVal (mulV n x y) := by
  unfold mulMod3C mulV
  exact (DetCost.detVal_run _).bind (prim.detVal_mod3C n _)

theorem detVal_addMod3C (n : ℕ) (x y : ℤ) : (prim.addMod3C n x y).DetVal (addV n x y) := by
  unfold addMod3C addV
  exact (DetCost.detVal_run _).bind (prim.detVal_mod3C n _)

theorem detVal_zLinC (n : ℕ) (t : ℤ) (a b : List ℤ) : (prim.zLinC n t a b).DetVal (linV n t a b) :=
  detVal_flZipC (prim.detVal_subMulMod3C n t) _ _

theorem detVal_zMulC (n : ℕ) (a b : List ℤ) : (prim.zMulC n a b).DetVal (polyMulV n a b) :=
  detVal_iterate_foldl (fun x r => mulPassV n b x r) (fun x r =>
    (detVal_flMapC (prim.detVal_mulMod3C n x) b).bind
      (detVal_flZipC (prim.detVal_addMod3C n) _ _)) _ _

theorem detVal_zRemC (n : ℕ) (fl a : List ℤ) : (prim.zRemC n fl a).DetVal (remV n fl a) :=
  detVal_iterate_foldl (fun x r => remPassV n fl x r) (fun x r => by
    unfold zRemPass remPassV
    split_ifs
    · exact detVal_flZipC (prim.detVal_subMulMod3C n _) _ _
    · exact Comp.detVal_pure _) _ _

theorem detVal_newtonC (tbl : List (List ℤ × List ℤ)) (K : ℕ) (s0 : List ℤ × List ℤ) :
    (prim.newtonC tbl K s0).DetVal ((List.range K).foldl (fun s k => newtonPassV tbl k s) s0) :=
  detVal_iterate_foldl (fun k s => newtonPassV tbl k s) (fun k s => by
    unfold newtonPassC
    apply (prim.detVal_zMulC _ _ _).bind; apply (prim.detVal_zLinC _ _ _ _).bind
    apply (prim.detVal_zMulC _ _ _).bind; apply (prim.detVal_zRemC _ _ _).bind
    apply (prim.detVal_zMulC _ _ _).bind; apply (prim.detVal_zLinC _ _ _ _).bind
    apply (prim.detVal_zMulC _ _ _).bind; apply (prim.detVal_zLinC _ _ _ _).bind
    apply (prim.detVal_zRemC _ _ _).bind
    exact Comp.detVal_pure _) _ _

/-- One pass of the chain, as a value. -/
def chainPassV (k : ℕ) (tbl : List (List ℤ × List ℤ)) : List (List ℤ × List ℤ) :=
  ((tbl.headD ([], [])).1.map (· % 3 ^ 2 ^ k), (tbl.headD ([], [])).2.map (· % 3 ^ 2 ^ k)) :: tbl

/-- The value of `chainC`. -/
def chainV (K : ℕ) (fl Γl : List ℤ) : List (List ℤ × List ℤ) :=
  (List.range K).reverse.foldl (fun tbl k => chainPassV k tbl)
    [(fl.map (· % 3 ^ 2 ^ K), Γl.map (· % 3 ^ 2 ^ K))]

theorem detVal_chainC (K : ℕ) (fl Γl : List ℤ) : (prim.chainC K fl Γl).DetVal (chainV K fl Γl) := by
  unfold chainC chainV
  apply (prim.detVal_zRedC _ _).bind; apply (prim.detVal_zRedC _ _).bind
  exact detVal_iterate_foldl (fun k tbl => chainPassV k tbl) (fun k tbl => by
    unfold chainPass chainPassV
    apply (prim.detVal_zRedC _ _).bind; apply (prim.detVal_zRedC _ _).bind
    exact Comp.detVal_pure _) _ _

theorem detVal_finalC (N B : ℕ) (fl Γl βK : List ℤ) :
    (prim.finalC N B fl Γl βK).DetVal (finalV N B fl Γl βK) := by
  have hb : (prim.balListC N βK).DetVal (βK.map (balZ N)) :=
    detVal_flMapC (fun a => by
      unfold balStepC balZ
      split_ifs
      · exact prim.detVal_subC _ _
      · exact Comp.detVal_pure _) βK
  have hm : ∀ a b, (prim.zMulZC a b).DetVal (mulZV a b) := fun a b =>
    detVal_iterate_foldl (fun x r => mulZPassV b x r) (fun x r =>
      (detVal_flMapC (fun y => DetCost.detVal_run _) b).bind
        (detVal_flZipC (fun u v => DetCost.detVal_run _) _ _)) _ _
  have hr : ∀ fl a, (prim.zRemZC fl a).DetVal (remZV fl a) := fun fl a =>
    detVal_iterate_foldl (fun x r => remZPassV fl x r) (fun x r => by
      unfold zRemZPass remZPassV
      split_ifs
      · exact detVal_flZipC (fun u v => (DetCost.detVal_run _).bind (prim.detVal_subC _ _)) _ _
      · exact Comp.detVal_pure _) _ _
  unfold finalC finalV
  apply hb.bind; apply (hm _ _).bind; apply (hr _ _).bind
  exact Comp.detVal_pure _

/-- The value of square-and-multiply. -/
def powSqV (x : ℤ) (m : ℕ) (acc : ℤ) : ℤ :=
  if m = 0 then acc else if m % 2 = 0 then acc * acc else acc * acc * x

theorem detVal_powSqC (x : ℤ) (e : ℕ) :
    (prim.powSqC x e).DetVal ((powExps e (e + 1)).foldl (fun acc m => powSqV x m acc) 1) :=
  detVal_iterate_foldl (fun m acc => powSqV x m acc) (fun m acc => by
    unfold powSqPass powSqV
    by_cases h0 : m = 0
    · simp only [h0, ↓reduceIte]; exact Comp.detVal_pure _
    · simp only [h0, ↓reduceIte]
      apply (DetCost.detVal_run _).bind
      by_cases h2 : m % 2 = 0
      · simp only [h2, ↓reduceIte]; exact Comp.detVal_pure _
      · simp only [h2, ↓reduceIte]; exact DetCost.detVal_run _) _ _

/-- The value of `bbitC`. -/
noncomputable def bbitV (d M N m : ℕ) : ℕ :=
  ((powExps (4 * (d : ℤ) * d * d).toNat ((4 * (d : ℤ) * d * d).toNat + 1)).foldl
      (fun acc k => powSqV (2 * d * M) k acc) 1 *
    (if m = 0 then 1 else (powExps m (m + 1)).foldl (fun acc k => powSqV (2 * N) k acc) 1) *
    (powExps ((d : ℤ) * m).toNat (((d : ℤ) * m).toNat + 1)).foldl
      (fun acc k => powSqV (2 * M) k acc) 1 - 1).natAbs.size

theorem detVal_bbitC (d M N m : ℕ) : (prim.bbitC d M N m).DetVal (bbitV d M N m) := by
  unfold bbitC bbitV
  have hB : (if m = 0 then Comp.pure 1 else
      (prim.mul 2 N).run >>=ᶜ fun N2 => prim.powSqC N2 m).DetVal
      (if m = 0 then 1 else (powExps m (m + 1)).foldl (fun acc k => powSqV (2 * N) k acc) 1) := by
    by_cases hm : m = 0
    · simp only [hm, ↓reduceIte]; exact Comp.detVal_pure _
    · simp only [hm, ↓reduceIte]; exact (DetCost.detVal_run _).bind (prim.detVal_powSqC _ _)
  apply (DetCost.detVal_run _).bind; apply (DetCost.detVal_run _).bind
  apply (DetCost.detVal_run _).bind; apply (DetCost.detVal_run _).bind
  apply (DetCost.detVal_run _).bind; apply (prim.detVal_powSqC _ _).bind
  apply hB.bind; apply (DetCost.detVal_run _).bind; apply (DetCost.detVal_run _).bind
  apply (prim.detVal_powSqC _ _).bind; apply (DetCost.detVal_run _).bind
  apply (DetCost.detVal_run _).bind; apply (prim.detVal_subC _ _).bind
  exact Comp.detVal_pure _

theorem detVal_initC (fl Γl : List ℤ) (d : ℕ) : (prim.initC fl Γl d).DetVal (initV fl Γl d) := by
  set h := (toPolyR ℤ (fl ++ [1])).map (Int.castRingHom (ZMod 3)) with hh
  set α := (toPolyR ℤ Γl).map (Int.castRingHom (ZMod 3)) with hα
  have hq : ((3 : ℤ) ^ d) = ((3 ^ d : ℕ) : ℤ) := by push_cast; rfl
  have h3d : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have he1 : (((3 : ℤ) ^ d - 1) / 2).toNat = (3 ^ d - 1) / 2 := by rw [hq]; omega
  have he2 : (((3 : ℤ) ^ d + 1) / 4).toNat = (3 ^ d + 1) / 4 := by rw [hq]; omega
  have he3 : ((3 : ℤ) ^ d - 2).toNat = 3 ^ d - 2 := by rw [hq]; omega
  have r1 : (prim.flRedC 3 (fl ++ [1])).DetVal (rep 3 h) := prim.detVal_flRedC _
  have r2 : (prim.flRedC 3 Γl).DetVal (rep 3 α) := prim.detVal_flRedC _
  have r3 : (prim.powC 3 d).DetVal (3 ^ d) :=
    Comp.DetVal.of_noCoins (noCoins_iterate (fun _ _ => DetCost.noCoins_run _) _ _)
      (prim.out_powC 3 d)
  have hV : initV fl Γl d = if α ^ ((3 ^ d - 1) / 2) % h = 1 then
      some (rep 3 (α ^ ((3 ^ d + 1) / 4) % h),
        rep 3 ((2 * (α ^ ((3 ^ d + 1) / 4) % h)) ^ (3 ^ d - 2) % h)) else none := rfl
  rw [hV]
  unfold initC
  apply r1.bind; apply r2.bind; apply r3.bind; apply (prim.detVal_subC _ _).bind
  apply (DetCost.detVal_run _).bind
  apply (prim.detVal_flPowModC (p := 3) α _ h).bind
  simp only [he1]
  by_cases hT : α ^ ((3 ^ d - 1) / 2) % h = 1
  · rw [if_pos hT, if_pos (by rw [hT, rep_one])]
    apply (DetCost.detVal_run _).bind; apply (DetCost.detVal_run _).bind
    apply (prim.detVal_flPowModC (p := 3) α _ h).bind
    simp only [he2]
    have hm := prim.detVal_flMulC (p := 3) 2 (α ^ ((3 ^ d + 1) / 4) % h)
    rw [rep_two] at hm
    apply hm.bind; apply (prim.detVal_subC _ _).bind
    apply (prim.detVal_flPowModC (p := 3) _ _ h).bind
    simp only [he3]
    exact Comp.detVal_pure _
  · rw [if_neg hT, if_neg (by rw [← rep_one (p := 3)]; exact fun e => hT (rep_inj e))]
    exact Comp.detVal_pure _

/-- **The value of `sqrtC` on every input** (a function of the inputs only). -/
noncomputable def sqrtCV (F : FormField) (N M m : ℕ) (ab : Fin m → ℤ × ℤ) : Option ℤ[X] :=
  match initV F.flist (F.Γlist ab) F.d with
  | none => none
  | some s0 => finalV (2 ^ Kf (bbitV F.d M N m)) (bbitV F.d M N m) F.flist (F.Γlist ab)
      ((List.range (Kf (bbitV F.d M N m))).foldl (fun s k => newtonPassV
        (chainV (Kf (bbitV F.d M N m)) F.flist (F.Γlist ab)) k s) s0).1

/-- **`sqrtC` reads no coins and returns `sqrtCV`** on every input. -/
theorem detVal_sqrtC [StatedStepCosts prim.C] (F : FormField) (N M m : ℕ) (ab : Fin m → ℤ × ℤ) :
    (prim.sqrtC F N M m ab).DetVal (sqrtCV F N M m ab) := by
  unfold sqrtC sqrtCV
  apply (show (Comp.charge
    (StatedStepCosts.gammaTilde (C := prim.C) F.d (FormField.Bbit F.d M N m)).time
    (StatedStepCosts.gammaTilde (C := prim.C) F.d (FormField.Bbit F.d M N m)).space
      (F.Γlist ab)).DetVal (F.Γlist ab) from ⟨_, fun _ => rfl⟩).bind
  apply (prim.detVal_bbitC _ _ _ _).bind
  apply (prim.detVal_initC _ _ _).bind
  generalize initV F.flist (F.Γlist ab) F.d = o
  rcases o with _ | s0
  · exact Comp.detVal_pure _
  · have hk : (prim.kC (bbitV F.d M N m)).DetVal ((3 : ℤ) ^ 2 ^ Kf (bbitV F.d M N m),
        Kf (bbitV F.d M N m)) :=
      Comp.DetVal.of_noCoins (prim.noCoins_kC _) (prim.detB_kC _).out
    apply hk.bind; apply (prim.detVal_chainC _ _ _).bind; apply (prim.detVal_newtonC _ _ _).bind
    exact prim.detVal_finalC _ _ _ _ _

/-- The constant of the time bound: `500000 (C+1)³`. -/
def sqrtTimeConst : ℕ := 500000 * (prim.C + 1) ^ 3

/-- The constant of the space bound: `5000 (C+1)²`. -/
def sqrtSpaceConst : ℕ := 5000 * (prim.C + 1) ^ 2

/-- The hypotheses on the pairs, as in `FormField.sqrtV_spec` without coprimality. -/
theorem pairs_N {N m : ℕ} {ab : Fin m → ℤ × ℤ}
    (hab : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N) :
    m = 0 ∨ 1 ≤ N := by
  rcases Nat.eq_zero_or_pos m with h | h
  · exact Or.inl h
  · right; have := hab ⟨0, h⟩; omega

theorem prod3_le {a b c a' b' c' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') :
    a * b * c ≤ a' * b' * c' := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

/-- **The time count of Lemma 5.2** (PDF p. 44): the step costs sum to `O(d³ B²)`. -/
theorem sqrt_time_numeric (C d B K : ℕ) (hC : 1 ≤ C) (hd : 1 ≤ d) (hB : 3 ≤ B)
    (h2K : 2 ^ K ≤ 2 * B + 4) :
    C * d ^ 3 * B ^ 2 + (60 * (C * (B + 1) ^ 2) + (2 * ((d + 1) * (C * (3 * B + 2) ^ 2)) +
      700 * ((d + 1) ^ 3 * (16 * C ^ 3)) + (8 * (C * (B + 2) ^ 2) +
        (2 * (d * (C * (3 * B + 2) ^ 2)) + 11 * (d * (C * 4 ^ K)) +
          (11008 * (C * (d ^ 2 * 4 ^ K)) + 300 * (d ^ 2 * (C * (B + 2) ^ 2))))))) ≤
      500000 * (C + 1) ^ 3 * d ^ 3 * B ^ 2 + 500000 * (C + 1) ^ 3 := by
  set X := (C + 1) ^ 3 * d ^ 3 * B ^ 2 with hX
  have hC3 : C ≤ (C + 1) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (C + 1))
  have hd3 : d ≤ d ^ 3 := Nat.le_self_pow (by norm_num) d
  have hd23 : d ^ 2 ≤ d ^ 3 := Nat.pow_le_pow_right hd (by norm_num)
  have h1d : 1 ≤ d ^ 3 := Nat.one_le_pow _ _ hd
  have h4K : 4 ^ K ≤ 16 * B ^ 2 := by
    rw [show (4 : ℕ) ^ K = (2 ^ K) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    calc (2 ^ K) ^ 2 ≤ (4 * B) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 16 * B ^ 2 := by ring
  have hB1 : (B + 1) ^ 2 ≤ 4 * B ^ 2 := by nlinarith
  have hB2 : (B + 2) ^ 2 ≤ 9 * B ^ 2 := by nlinarith
  have hB3' : (3 * B + 2) ^ 2 ≤ 25 * B ^ 2 := by nlinarith
  have a1 : C * d ^ 3 * B ^ 2 ≤ X := prod3_le hC3 le_rfl le_rfl
  have a2 : C * (B + 1) ^ 2 ≤ 4 * X := by
    calc C * (B + 1) ^ 2 = C * 1 * (B + 1) ^ 2 := by ring
      _ ≤ (C + 1) ^ 3 * d ^ 3 * (4 * B ^ 2) := prod3_le hC3 h1d hB1
      _ = 4 * X := by ring
  have a3 : (d + 1) * (C * (3 * B + 2) ^ 2) ≤ 50 * X := by
    calc (d + 1) * (C * (3 * B + 2) ^ 2) = C * (d + 1) * (3 * B + 2) ^ 2 := by ring
      _ ≤ (C + 1) ^ 3 * (2 * d ^ 3) * (25 * B ^ 2) := prod3_le hC3 (by omega) hB3'
      _ = 50 * X := by ring
  have a4 : (d + 1) ^ 3 * (16 * C ^ 3) ≤ 128 * X := by
    have e1 : (d + 1) ^ 3 ≤ 8 * d ^ 3 := by
      calc (d + 1) ^ 3 ≤ (2 * d) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        _ = 8 * d ^ 3 := by ring
    have e2 : C ^ 3 ≤ (C + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have e3 : 1 ≤ B ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc (d + 1) ^ 3 * (16 * C ^ 3) = 16 * (C ^ 3 * (d + 1) ^ 3 * 1) := by ring
      _ ≤ 16 * ((C + 1) ^ 3 * (8 * d ^ 3) * B ^ 2) := Nat.mul_le_mul_left _ (prod3_le e2 e1 e3)
      _ = 128 * X := by ring
  have a5 : C * (B + 2) ^ 2 ≤ 9 * X := by
    calc C * (B + 2) ^ 2 = C * 1 * (B + 2) ^ 2 := by ring
      _ ≤ (C + 1) ^ 3 * d ^ 3 * (9 * B ^ 2) := prod3_le hC3 h1d hB2
      _ = 9 * X := by ring
  have a6 : d * (C * (3 * B + 2) ^ 2) ≤ 25 * X := by
    calc d * (C * (3 * B + 2) ^ 2) = C * d * (3 * B + 2) ^ 2 := by ring
      _ ≤ (C + 1) ^ 3 * d ^ 3 * (25 * B ^ 2) := prod3_le hC3 hd3 hB3'
      _ = 25 * X := by ring
  have a7 : d * (C * 4 ^ K) ≤ 16 * X := by
    calc d * (C * 4 ^ K) = C * d * 4 ^ K := by ring
      _ ≤ (C + 1) ^ 3 * d ^ 3 * (16 * B ^ 2) := prod3_le hC3 hd3 h4K
      _ = 16 * X := by ring
  have a8 : C * (d ^ 2 * 4 ^ K) ≤ 16 * X := by
    calc C * (d ^ 2 * 4 ^ K) = C * d ^ 2 * 4 ^ K := by ring
      _ ≤ (C + 1) ^ 3 * d ^ 3 * (16 * B ^ 2) := prod3_le hC3 hd23 h4K
      _ = 16 * X := by ring
  have a9 : d ^ 2 * (C * (B + 2) ^ 2) ≤ 9 * X := by
    calc d ^ 2 * (C * (B + 2) ^ 2) = C * d ^ 2 * (B + 2) ^ 2 := by ring
      _ ≤ (C + 1) ^ 3 * d ^ 3 * (9 * B ^ 2) := prod3_le hC3 hd23 hB2
      _ = 9 * X := by ring
  have e : 500000 * (C + 1) ^ 3 * d ^ 3 * B ^ 2 = 500000 * X := by ring
  rw [e]
  generalize C * d ^ 3 * B ^ 2 = t1 at *
  generalize C * (B + 1) ^ 2 = t2 at *
  generalize (d + 1) * (C * (3 * B + 2) ^ 2) = t3 at *
  generalize (d + 1) ^ 3 * (16 * C ^ 3) = t4 at *
  generalize C * (B + 2) ^ 2 = t5 at *
  generalize d * (C * (3 * B + 2) ^ 2) = t6 at *
  generalize d * (C * 4 ^ K) = t7 at *
  generalize C * (d ^ 2 * 4 ^ K) = t8 at *
  generalize d ^ 2 * t5 = t9 at *
  clear * - a1 a2 a3 a4 a5 a6 a7 a8 a9
  omega

open Classical in
/-- **Lemma 5.2 as a computation** (PDF p. 43): on a form field `F` (`F.Hyp`), `M ≥ 1`,
`|c_i| ≤ 2M`, and pairs `(a_ν, b_ν) ∈ [1, N]²`, `prim.sqrtC` returns on every coin sequence the
value `sqrtV f̃ Γ̃(X) B_bit` of the algorithm of the proof (pp. 43–44), in time
`≤ sqrtTimeConst · d³ B_bit² + sqrtTimeConst` and space
`≤ sqrtSpaceConst · d² B_bit + sqrtSpaceConst`. -/
theorem detB_sqrtC [StatedStepCosts prim.C] (F : FormField) (hF : F.Hyp) (N M : ℕ) (hM : 1 ≤ M)
    (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) (m : ℕ) (ab : Fin m → ℤ × ℤ)
    (hab : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N) :
    DetB (prim.sqrtC F N M m ab) (sqrtV F.ftil (F.Γpoly ab) (FormField.Bbit F.d M N m))
      (prim.sqrtTimeConst * F.d ^ 3 * FormField.Bbit F.d M N m ^ 2 + prim.sqrtTimeConst)
      (prim.sqrtSpaceConst * F.d ^ 2 * FormField.Bbit F.d M N m + prim.sqrtSpaceConst) := by
  -- the data
  have hN := pairs_N hab
  set d := F.d with hd
  set B := FormField.Bbit d M N m with hBdef
  set f := F.ftil with hfdef
  set Γ := F.Γpoly ab with hΓdef
  set fl := F.flist with hfl
  set Γl := F.Γlist ab with hΓl
  set Q := Qv d M N m with hQdef
  have hd3 : 3 ≤ d := hF.2.2.2.1
  have hfm : f.Monic := F.ftil_monic
  have hfd : f.natDegree = d := F.natDegree_ftil
  have hBQ : B = Nat.clog 2 Q := Bbit_eq_clog (by omega) hM hN
  have hQ1 : 1 ≤ Q := Qv_pos (by omega) hM hN
  have hQB : Q ≤ 2 ^ B := hBQ ▸ le_two_pow_clog Q
  obtain ⟨hX2, -, hdX, -⟩ := X_ge (d := d) (by omega) hM
  have hAQ := A_le_Qv (N := N) (m := m) hN (by omega : 1 ≤ d) hM
  have hXQ : 2 * d * M ≤ Q := (Nat.le_self_pow (by positivity) _).trans hAQ
  have hB3 : 3 ≤ B := by
    by_contra h
    have : 2 ^ B ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 6 ≤ 2 * d * M := by nlinarith
    omega
  have hflen : fl.length = d := by simp [hfl, FormField.flist, hd]
  have hΓlen : Γl.length = d := by simp [hΓl, FormField.Γlist, hd]
  set H := (2 * M) ^ d with hH
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have hHQ : H ≤ Q := H_le_Qv hN (by omega) hM
  have hfH : ∀ c ∈ fl, c.natAbs ≤ H := by
    intro c hc'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc'
    exact F.cb_ftil hM hc i
  have hΓQ : ∀ c ∈ Γl, c.natAbs ≤ Q ^ 3 := by
    intro c hc'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc'
    exact F.cb_Γrem hF hM hc ab hab hN i
  set E0 := 3 * B + 2 with hE0
  have hE0p : 1 ≤ E0 := by omega
  have hQ3 : Q ^ 3 < 2 ^ E0 := by
    calc Q ^ 3 ≤ (2 ^ B) ^ 3 := Nat.pow_le_pow_left hQB 3
      _ = 2 ^ (3 * B) := by rw [← pow_mul, mul_comm]
      _ < 2 ^ E0 := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hQE0 : Q < 2 ^ E0 := lt_of_le_of_lt (Nat.le_self_pow (by norm_num) Q) hQ3
  have hflF : ∀ c ∈ fl, Fits E0 c := fun c h => fits_of_le hQE0 ((hfH c h).trans hHQ)
  have hΓF : ∀ c ∈ Γl, Fits E0 c := fun c h => fits_of_le hQ3 (hΓQ c h)
  -- steps 1–3
  have c1 : DetB (Comp.charge
      (StatedStepCosts.gammaTilde (C := prim.C) F.d (FormField.Bbit F.d M N m)).time
      (StatedStepCosts.gammaTilde (C := prim.C) F.d (FormField.Bbit F.d M N m)).space Γl) Γl
      (prim.C * d ^ 3 * B ^ 2) (prim.C * d ^ 2 * B) :=
    (detB_charge _ _ Γl).mono
      (StatedStepCosts.gammaTilde (C := prim.C) F.d (FormField.Bbit F.d M N m)).time_le
      (StatedStepCosts.gammaTilde (C := prim.C) F.d (FormField.Bbit F.d M N m)).space_le
  have c2 := prim.detB_bbitC (d := d) (M := M) (N := N) (m := m) (by omega) hM hN
  have c3 := prim.detB_initC (fl := fl) (Γl := Γl) (d := d) (A := E0) (by omega) hflen hΓlen
    (by omega) (fun a ha => ilg_le_of_fits hE0p (hflF a ha))
    (fun a ha => ilg_le_of_fits hE0p (hΓF a ha))
  -- the values of the initialization
  set h0f := h0 f with hh0f
  set α0 := Γ.map (Int.castRingHom (ZMod 3)) % h0f with hα0
  have hh : (toPolyR ℤ (fl ++ [1])).map (Int.castRingHom (ZMod 3)) = h0f := by
    rw [hfl, F.toPolyR_flist_one]
  have hα : (toPolyR ℤ Γl).map (Int.castRingHom (ZMod 3)) = α0 := by
    rw [hΓl, F.toPolyR_Γlist, map_modByMonic _ hfm, modByMonic_eq_mod _ (hfm.map _)]
  have hV0 : sqrtV f Γ B = if α0 ^ ((3 ^ d - 1) / 2) % h0f = 1 then
      (let β0 := α0 ^ ((3 ^ d + 1) / 4) % h0f
       let γ0 := (2 * β0) ^ (3 ^ d - 2) % h0f
       let s := newtonLoop f (red f (2 ^ Kf B) Γ) (liftZ β0, liftZ γ0) (Kf B)
       let βh := coeffBal (2 ^ Kf B) s.1
       if (βh ^ 2 - Γ) %ₘ f = 0 ∧ ∀ j, |βh.coeff j| ≤ 2 ^ B then some βh else none)
      else none := by
    unfold sqrtV; rw [hfd]; rfl
  have hI : initV fl Γl d = if α0 ^ ((3 ^ d - 1) / 2) % h0f = 1 then
      some (rep 3 (α0 ^ ((3 ^ d + 1) / 4) % h0f),
        rep 3 ((2 * (α0 ^ ((3 ^ d + 1) / 4) % h0f)) ^ (3 ^ d - 2) % h0f)) else none := by
    unfold initV; rw [hh, hα]
  -- bits of the values held across the whole run
  have bΓ := bits_list_fits hΓF
  rw [hΓlen] at bΓ
  have bB : Sized.bits B ≤ B + 1 := by
    show B.size + 1 ≤ B + 1
    have := Nat.size_le.2 (Nat.lt_two_pow_self (n := B)); omega
  -- the units of the count
  have hC1 := prim.one_le_C
  have huT : prim.uT 3 = 16 * prim.C ^ 3 := by unfold uT kap; rw [lg_three]; ring
  have huS : prim.uS 3 = 4 * prim.C ^ 2 := by unfold uS kap; rw [lg_three]; ring
  have htime := sqrt_time_numeric prim.C d B (Kf B) hC1 (by omega) hB3 (two_pow_Kf_le B)
  set Y := (prim.C + 1) ^ 2 * d ^ 2 * B with hY
  have hC2 : 1 ≤ (prim.C + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hd2 : 1 ≤ d ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hdd2 : d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
  have hCC2 : prim.C ≤ (prim.C + 1) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) _)
  have yB : B ≤ Y := by
    calc B = 1 * 1 * B := by ring
      _ ≤ Y := prod3_le hC2 hd2 le_rfl
  have ydB : d * B ≤ Y := by
    calc d * B = 1 * d * B := by ring
      _ ≤ Y := prod3_le hC2 hdd2 le_rfl
  have yCB : prim.C * B ≤ Y := by
    calc prim.C * B = prim.C * 1 * B := by ring
      _ ≤ Y := prod3_le hCC2 hd2 le_rfl
  have yCdB : prim.C * d ^ 2 * B ≤ Y := prod3_le hCC2 le_rfl le_rfl
  have yC2d : prim.C ^ 2 * d ≤ Y := by
    calc prim.C ^ 2 * d = prim.C ^ 2 * d * 1 := by ring
      _ ≤ Y := prod3_le (Nat.pow_le_pow_left (by omega) 2) hdd2 (by omega)
  have hdB1 : d ≤ d * B := Nat.le_mul_of_pos_right _ (by omega)
  have hCB1 : prim.C ≤ prim.C * B := Nat.le_mul_of_pos_right _ (by omega)
  have hC2d : prim.C ^ 2 ≤ prim.C ^ 2 * d := Nat.le_mul_of_pos_right _ (by omega)
  have hl52S : prim.sqrtSpaceConst * d ^ 2 * B + prim.sqrtSpaceConst = 5000 * Y +
      prim.sqrtSpaceConst := by
    unfold sqrtSpaceConst; ring
  have hl52S1 : 5000 ≤ prim.sqrtSpaceConst := by
    unfold sqrtSpaceConst; have := Nat.one_le_pow 2 (prim.C + 1) (by omega); omega
  -- the space of the steps up to the test
  have sp1 : Sized.bits Γl ≤ 6 * Y + 1 := by
    have e : d * (E0 + 1) = 3 * (d * B) + 3 * d := by rw [hE0]; ring
    omega
  have sp2 : 40 * (B + 2) + 4 * (prim.C * (B + 1)) ≤ 128 * Y := by
    have e : prim.C * (B + 1) = prim.C * B + prim.C := by ring
    omega
  have sp3 : Sized.bits B ≤ 2 * Y := by omega
  have sp4 : 100 * ((d + 1) * prim.uS 3) + prim.C * E0 ≤ 805 * Y := by
    have e1 : (d + 1) * prim.uS 3 = 4 * (prim.C ^ 2 * d) + 4 * prim.C ^ 2 := by rw [huS]; ring
    have e2 : prim.C * E0 = 3 * (prim.C * B) + 2 * prim.C := by rw [hE0]; ring
    omega
  by_cases hT : α0 ^ ((3 ^ d - 1) / 2) % h0f = 1
  · rw [if_pos hT] at hI hV0
    rw [hV0]
    set β0 := α0 ^ ((3 ^ d + 1) / 4) % h0f with hβ0
    set γ0 := (2 * β0) ^ (3 ^ d - 2) % h0f with hγ0
    set K := Kf B with hK
    have hh00 : h0f ≠ 0 := (hfm.map _).ne_zero
    have hlh : (rep 3 h0f).length = d + 1 := by
      rw [length_rep hh00, hh0f, h0, hfm.natDegree_map, hfd]
    have hlβ : (rep 3 β0).length ≤ d := by
      have : (rep 3 β0).length < (rep 3 h0f).length := length_rep_mod_lt _ hh00
      omega
    have hlγ : (rep 3 γ0).length ≤ d := by
      have : (rep 3 γ0).length < (rep 3 h0f).length := length_rep_mod_lt _ hh00
      omega
    have c4 := prim.detB_kC B
    have h3K : Fits E0 ((3 : ℤ) ^ 2 ^ K) := by
      unfold Fits; rw [Int.natAbs_pow]
      simp only [Int.reduceAbs]
      exact lt_of_le_of_lt (three_pow_Kf_le B) (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have c5 := prim.detB_chainC (K := K) hflen hΓlen hE0p h3K hflF hΓF
    obtain ⟨c6, hv6, hr6, hl6, hr6', hl6'⟩ := prim.detB_newtonC (Γ := Γ) hfm (by omega) K
      (s0 := (rep 3 β0, rep 3 γ0)) (red3_rep β0) (red3_rep γ0) (by rw [hfd]; exact hlβ)
      (by rw [hfd]; exact hlγ)
    simp only [hfd] at c6 hv6 hr6 hl6 hr6' hl6'
    set sK := newtonV (tblV fl Γl K) K (rep 3 β0, rep 3 γ0) with hsK
    have hdB : d ≤ 2 ^ B := (hdX.trans hXQ).trans hQB
    have hHB : (1 + H) ^ (2 * d) ≤ 2 ^ B := (one_add_H_pow_le hN (by omega) hM).trans hQB
    have c7 := prim.detB_finalC (Γl := Γl) (N := 2 ^ K) (B := B) (d := d) (H := H) (by omega)
      hflen hr6 hl6 (three_pow_Kf_le B) hdB hH1 hfH hHB
    have hfin := finalV_eq (f := f) (Γ := Γ) hfm (2 ^ K) B sK.1
    simp only [hfd] at hfin
    have hs1 : toPolyR ℤ sK.1 = (newtonLoop f (red f (2 ^ K) Γ) (liftZ β0, liftZ γ0) K).1 := by
      rw [liftZ_eq_rep, liftZ_eq_rep, ← hv6]
      rfl
    rw [hs1] at hfin
    have key : ∃ T S, DetB (prim.sqrtC F N M m ab)
        (if (coeffBal (2 ^ K) (newtonLoop f (red f (2 ^ K) Γ) (liftZ β0,
            liftZ γ0) K).1 ^ 2 - Γ) %ₘ f
            = 0 ∧ ∀ j, |(coeffBal (2 ^ K)
              (newtonLoop f (red f (2 ^ K) Γ) (liftZ β0, liftZ γ0) K).1).coeff j| ≤ 2 ^ B
          then some (coeffBal (2 ^ K) (newtonLoop f (red f (2 ^ K) Γ) (liftZ β0, liftZ γ0) K).1)
          else none) T S ∧
        T ≤ prim.sqrtTimeConst * d ^ 3 * B ^ 2 + prim.sqrtTimeConst ∧
        S ≤ prim.sqrtSpaceConst * d ^ 2 * B + prim.sqrtSpaceConst := by
      apply Exists.intro; apply Exists.intro
      refine ⟨?hd, ?hT, ?hS⟩
      case hd =>
        unfold sqrtC
        apply c1.bind; apply c2.bind; apply (c3.of_eq hI).bind
        apply c4.bind; apply c5.bind; apply c6.bind
        exact c7.of_eq hfin
      case hT =>
        rw [← hBdef, huT]
        exact le_trans (le_of_eq rfl) (le_trans htime (le_of_eq (by unfold sqrtTimeConst; ring)))
      case hS =>
        rw [← hBdef, hl52S]
        -- the remaining held values and steps
        have hP : 2 ^ K ≤ 2 * B + 4 := two_pow_Kf_le B
        have hKB : K ≤ B + 2 := Kf_le B
        have hdP : d * 2 ^ K ≤ 2 * (d * B) + 4 * d := by
          have := Nat.mul_le_mul_left d hP; linarith
        have hCP : prim.C * 2 ^ K ≤ 2 * (prim.C * B) + 4 * prim.C := by
          have := Nat.mul_le_mul_left prim.C hP; linarith
        have hdK : d * K ≤ d * B + 2 * d := by
          have := Nat.mul_le_mul_left d hKB; linarith
        have hdB3 : 3 * d ≤ d * B := by
          have := Nat.mul_le_mul_left d hB3; linarith
        have hCB3 : 3 * prim.C ≤ prim.C * B := by
          have := Nat.mul_le_mul_left prim.C hB3; linarith
        have sp5 : Sized.bits (some (rep 3 β0, rep 3 γ0)) ≤ 16 * Y + 1 := by
          change 1 + (Sized.bits (rep 3 β0) + Sized.bits (rep 3 γ0)) ≤ _
          have h1 := prim.bits_rep_le β0 hlβ
          have h2 := prim.bits_rep_le γ0 hlγ
          have e : (d + 1) * prim.uS 3 = 4 * (prim.C ^ 2 * d) + 4 * prim.C ^ 2 := by
            rw [huS]; ring
          omega
        have sp6 : 10 * (B + 3) + 2 * (prim.C * (B + 2)) ≤ 46 * Y := by
          have e : prim.C * (B + 2) = prim.C * B + 2 * prim.C := by ring
          omega
        have sp7 : Sized.bits ((3 : ℤ) ^ 2 ^ K, K) ≤ 9 * Y := by
          change Sized.bits ((3 : ℤ) ^ 2 ^ K) + Sized.bits K ≤ _
          have h1 := bits_le_of_fits (fits_three_pow K)
          have h2 : Sized.bits K ≤ K + 1 := by
            show K.size + 1 ≤ K + 1
            have := Nat.size_le.2 (Nat.lt_two_pow_self (n := K)); omega
          have e : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
          omega
        have sp8 : (d + 1) * (E0 + 1) + prim.C * E0 + 2 * (E0 + 1) + 2 * (d * (E0 + 1) + 1) +
            prim.chainS d K ≤ 141 * Y + 35 := by
          unfold chainS
          have e1 : (d + 1) * (E0 + 1) = 3 * (d * B) + 3 * d + 3 * B + 3 := by rw [hE0]; ring
          have e2 : prim.C * E0 = 3 * (prim.C * B) + 2 * prim.C := by rw [hE0]; ring
          have e3 : d * (E0 + 1) = 3 * (d * B) + 3 * d := by rw [hE0]; ring
          omega
        have sp9 : Sized.bits (tblV fl Γl K) ≤ 58 * Y + 7 := by
          have h := bits_tbl hflen hΓlen (K + 1) 0
          rw [tblV, List.range_eq_range']
          have e1 : d * 2 ^ (0 + (K + 1)) = 2 * (d * 2 ^ K) := by ring
          have e2 : (2 * d + 2) * (K + 1) = 2 * (d * K) + 2 * d + 2 * K + 2 := by ring
          simp only [pow_zero, mul_one] at h
          omega
        have sp10 : prim.newtonS d K ≤ 2000 * Y + 22 := by
          unfold newtonS zW Ek
          have e1 : d * (2 ^ (K + 3) + 2 + 1) = 8 * (d * 2 ^ K) + 3 * d := by ring
          have e2 : (prim.C + 8) * (2 ^ (K + 3) + 2) =
              8 * (prim.C * 2 ^ K) + 2 * prim.C + 64 * 2 ^ K + 16 := by ring
          have e3 : 2 ^ (K + 3) = 8 * 2 ^ K := by ring
          rw [e1, e2, e3]
          generalize 2 ^ K = P at *
          generalize d * P = dP at *
          generalize prim.C * P = CP at *
          clear * - hP hdP hCP hdB3 hCB3 yB ydB yCB hB3 hCB1 hdB1
          omega
        have sp11 : Sized.bits (newtonV (tblV ((List.range d).map f.coeff)
            ((List.range d).map (Γ %ₘ f).coeff) K) K (rep 3 β0, rep 3 γ0)) ≤ 14 * Y + 2 := by
          change Sized.bits _ + Sized.bits _ ≤ _
          have h1 := bits_red3 (fits_three_pow K) hr6
          have h2 := bits_red3 (fits_three_pow K) hr6'
          have m1 := Nat.mul_le_mul_right (2 ^ (K + 1) + 1) hl6
          have m2 := Nat.mul_le_mul_right (2 ^ (K + 1) + 1) hl6'
          have e : d * (2 ^ (K + 1) + 1) = 2 * (d * 2 ^ K) + d := by ring
          rw [e] at m1 m2
          generalize Sized.bits (newtonV (tblV ((List.range d).map f.coeff)
            ((List.range d).map (Γ %ₘ f).coeff) K) K (rep 3 β0, rep 3 γ0)).1 = x1 at *
          generalize Sized.bits (newtonV (tblV ((List.range d).map f.coeff)
            ((List.range d).map (Γ %ₘ f).coeff) K) K (rep 3 β0, rep 3 γ0)).2 = x2 at *
          generalize (newtonV (tblV ((List.range d).map f.coeff)
            ((List.range d).map (Γ %ₘ f).coeff) K) K (rep 3 β0, rep 3 γ0)).1.length *
              (2 ^ (K + 1) + 1) = z1 at *
          generalize (newtonV (tblV ((List.range d).map f.coeff)
            ((List.range d).map (Γ %ₘ f).coeff) K) K (rep 3 β0, rep 3 γ0)).2.length *
              (2 ^ (K + 1) + 1) = z2 at *
          clear * - h1 h2 m1 m2 hdP hdB3 ydB
          omega
        have sp12 : 10 * (d * (6 * B + 10)) + 5 * (6 * B + 10) + 10 + prim.C * (6 * B + 9) ≤
            255 * Y + 10 := by
          have e1 : d * (6 * B + 10) = 6 * (d * B) + 10 * d := by ring
          have e2 : prim.C * (6 * B + 9) = 6 * (prim.C * B) + 9 * prim.C := by ring
          omega
        generalize Sized.bits Γl = g1 at *
        generalize Sized.bits B = g2 at *
        generalize Sized.bits (some (rep 3 β0, rep 3 γ0)) = g3 at *
        generalize Sized.bits ((3 : ℤ) ^ 2 ^ K, K) = g4 at *
        generalize Sized.bits (tblV fl Γl K) = g5 at *
        clear * - sp1 sp2 sp3 sp4 sp5 sp6 sp7 sp8 sp9 sp10 sp11 sp12 yCdB hl52S1
        omega
    obtain ⟨T, S, hd', hT', hS'⟩ := key
    exact hd'.mono hT' hS'
  · rw [if_neg hT] at hI hV0
    rw [hV0]
    have bo : Sized.bits (none : Option (List ℤ × List ℤ)) = 1 := rfl
    have key : ∃ T S, DetB (prim.sqrtC F N M m ab) none T S ∧
        T ≤ prim.sqrtTimeConst * d ^ 3 * B ^ 2 + prim.sqrtTimeConst ∧
        S ≤ prim.sqrtSpaceConst * d ^ 2 * B + prim.sqrtSpaceConst := by
      apply Exists.intro; apply Exists.intro
      refine ⟨?hd, ?hT, ?hS⟩
      case hd =>
        unfold sqrtC
        apply c1.bind; apply c2.bind; apply (c3.of_eq hI).bind
        exact detB_pure _
      case hT =>
        rw [← hBdef, huT]
        refine le_trans ?_ (le_trans htime (le_of_eq (by unfold sqrtTimeConst; ring)))
        rw [hE0]
        clear c1
        generalize prim.C * d ^ 3 * B ^ 2 = t1 at *
        omega
      case hS =>
        rw [← hBdef, hl52S]
        simp only [add_zero, bo]
        generalize Sized.bits Γl = g at *
        generalize Sized.bits B = b at *
        clear * - sp1 sp2 sp3 sp4 yCdB hl52S1
        omega
    obtain ⟨T, S, hd', hT', hS'⟩ := key
    exact hd'.mono hT' hS'

end Primitives

namespace Primitives

/-! ### The value as a function of the inputs is the algorithm's (no primitives needed) -/

theorem powSqV_fold (x : ℤ) (n : ℕ) : ∀ (k : ℕ) (acc : ℤ), acc = x ^ (n / 2 ^ k) →
    (powExps n k).foldl (fun acc m => powSqV x m acc) acc = x ^ n
  | 0, acc, h => by simp only [pow_zero, Nat.div_one] at h; simp [powExps, h]
  | k + 1, acc, h => by
    rw [powExps_succ, List.foldl_cons]
    apply powSqV_fold x n k
    have hm : n / 2 ^ (k + 1) = n / 2 ^ k / 2 := by rw [Nat.div_div_eq_div_mul, pow_succ]
    rw [h, hm]
    unfold powSqV
    set m := n / 2 ^ k
    split_ifs with h0 h2
    · rw [h0]
    · rw [← pow_add]; congr 1; omega
    · rw [← pow_add, ← pow_succ]; congr 1; omega

theorem powSqV_eq (x : ℤ) (e : ℕ) :
    (powExps e (e + 1)).foldl (fun acc m => powSqV x m acc) 1 = x ^ e := by
  have h0 : e / 2 ^ (e + 1) = 0 := Nat.div_eq_of_lt ((Nat.lt_two_pow_self).trans
    (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  exact powSqV_fold x e (e + 1) 1 (by rw [h0, pow_zero])

theorem bbitV_eq {d M N m : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) (hN : m = 0 ∨ 1 ≤ N) :
    bbitV d M N m = FormField.Bbit d M N m := by
  unfold bbitV
  simp only [powSqV_eq]
  rw [Bbit_eq_clog hd hM hN, ← size_pred_eq_clog (Qv_pos hd hM hN)]
  have he3 : (4 * (d : ℤ) * d * d).toNat = 4 * d ^ 3 := by
    rw [show (4 * (d : ℤ) * d * d) = ((4 * d ^ 3 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hdm : ((d : ℤ) * m).toNat = d * m := by
    rw [show ((d : ℤ) * m) = ((d * m : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  have hB : (if m = 0 then (1 : ℤ) else (2 * (N : ℤ)) ^ m) = (2 * (N : ℤ)) ^ m := by
    split_ifs with h
    · rw [h, pow_zero]
    · rfl
  rw [hB, he3, hdm]
  have hQ : (2 * (d : ℤ) * M) ^ (4 * d ^ 3) * (2 * (N : ℤ)) ^ m * (2 * (M : ℤ)) ^ (d * m) =
      ((Qv d M N m : ℕ) : ℤ) := by rw [Qv]; push_cast; ring
  rw [hQ]
  have := Qv_pos hd hM hN
  congr 1; omega

theorem chainV_eq (K : ℕ) (fl Γl : List ℤ) : chainV K fl Γl = tblV fl Γl K := by
  have key : ∀ j, j ≤ K → (List.range j).reverse.foldl (fun tbl k => chainPassV k tbl)
      ((List.range' j (K + 1 - j)).map (tblE fl Γl)) = tblV fl Γl K := by
    intro j
    induction j with
    | zero => intro _; simp [tblV, List.range_eq_range']
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.foldl_cons]
      have e : chainPassV j ((List.range' (j + 1) (K + 1 - (j + 1))).map (tblE fl Γl)) =
          (List.range' j (K + 1 - j)).map (tblE fl Γl) := by
        have hK : K + 1 - (j + 1) = (K - (j + 1)) + 1 := by omega
        have hK' : K + 1 - j = (K - (j + 1)) + 1 + 1 := by omega
        rw [hK, hK']
        simp only [List.range'_succ, List.map_cons, chainPassV, List.headD_cons, tblE,
          map_emod_succ]
      rw [e]
      exact ih (by omega)
  have := key K le_rfl
  simpa [chainV, List.range'_one, tblE] using this

/-- The Newton fold keeps the invariant of `detB_newtonC` (pure). -/
theorem newton_fold {f Γ : ℤ[X]} (hf : f.Monic) {K : ℕ} (tbl : List (List ℤ × List ℤ))
    (htbl : tbl = tblV ((List.range f.natDegree).map f.coeff)
      ((List.range f.natDegree).map (Γ %ₘ f).coeff) K) {s0 : List ℤ × List ℤ}
    (h1 : Red3 1 s0.1) (h2 : Red3 1 s0.2) (hl1 : s0.1.length ≤ f.natDegree)
    (hl2 : s0.2.length ≤ f.natDegree) : ∀ k, k ≤ K →
    Red3 (2 ^ k) ((List.range k).foldl (fun s k => newtonPassV tbl k s) s0).1 ∧
      ((List.range k).foldl (fun s k => newtonPassV tbl k s) s0).1.length ≤ f.natDegree ∧
      Red3 (2 ^ k) ((List.range k).foldl (fun s k => newtonPassV tbl k s) s0).2 ∧
      ((List.range k).foldl (fun s k => newtonPassV tbl k s) s0).2.length ≤ f.natDegree ∧
      (toPolyR ℤ ((List.range k).foldl (fun s k => newtonPassV tbl k s) s0).1,
        toPolyR ℤ ((List.range k).foldl (fun s k => newtonPassV tbl k s) s0).2) =
        newtonLoop f (red f (2 ^ K) Γ) (toPolyR ℤ s0.1, toPolyR ℤ s0.2) k
  | 0, _ => ⟨by simpa using h1, hl1, by simpa using h2, hl2, by simp [newtonLoop]⟩
  | k + 1, hk => by
    obtain ⟨r1, l1, r2, l2, hv⟩ := newton_fold hf tbl htbl h1 h2 hl1 hl2 k (by omega)
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range k).foldl (fun s k => newtonPassV tbl k s) s0 = s at *
    subst htbl
    obtain ⟨sv, sr1, sr2, sl1, sl2⟩ := newtonPassV_spec (Γ := Γ) (K := K) hf (by omega) r1 r2 l1 l2
    refine ⟨sr1, sl1, sr2, sl2, ?_⟩
    rw [sv, hv]; rfl

/-- **On the inputs of Lemma 5.2, the value `sqrtCV` of `sqrtC` is the algorithm's `sqrtV`**
(PDF pp. 43–44). -/
theorem sqrtCV_eq (F : FormField) (hF : F.Hyp) (N M : ℕ) (hM : 1 ≤ M) (m : ℕ)
    (ab : Fin m → ℤ × ℤ) (hN : m = 0 ∨ 1 ≤ N) :
    sqrtCV F N M m ab = HenselSqrt.sqrtV F.ftil (F.Γpoly ab) (FormField.Bbit F.d M N m) := by
  have hd3 : 3 ≤ F.d := hF.2.2.2.1
  have hfm : F.ftil.Monic := F.ftil_monic
  have hfd : F.ftil.natDegree = F.d := F.natDegree_ftil
  have hB := bbitV_eq (d := F.d) (by omega) hM hN
  set B := FormField.Bbit F.d M N m
  set h0f := h0 F.ftil with hh0f
  set α0 := (F.Γpoly ab).map (Int.castRingHom (ZMod 3)) % h0f with hα0
  have hh : (toPolyR ℤ (F.flist ++ [1])).map (Int.castRingHom (ZMod 3)) = h0f := by
    rw [F.toPolyR_flist_one]
  have hα : (toPolyR ℤ (F.Γlist ab)).map (Int.castRingHom (ZMod 3)) = α0 := by
    rw [F.toPolyR_Γlist, map_modByMonic _ hfm, modByMonic_eq_mod _ (hfm.map _)]
  have hI : initV F.flist (F.Γlist ab) F.d = if α0 ^ ((3 ^ F.d - 1) / 2) % h0f = 1 then
      some (rep 3 (α0 ^ ((3 ^ F.d + 1) / 4) % h0f),
        rep 3 ((2 * (α0 ^ ((3 ^ F.d + 1) / 4) % h0f)) ^ (3 ^ F.d - 2) % h0f)) else none := by
    unfold initV; rw [hh, hα]
  unfold sqrtCV sqrtV
  rw [hI, hB, hfd]
  simp only
  by_cases hT : α0 ^ ((3 ^ F.d - 1) / 2) % h0f = 1
  · rw [if_pos hT, if_pos hT]
    simp only
    set β0 := α0 ^ ((3 ^ F.d + 1) / 4) % h0f
    set γ0 := (2 * β0) ^ (3 ^ F.d - 2) % h0f
    have hh00 : h0f ≠ 0 := (hfm.map _).ne_zero
    have hlh : (rep 3 h0f).length = F.d + 1 := by
      rw [length_rep hh00, hh0f, h0, hfm.natDegree_map, hfd]
    have hlβ : (rep 3 β0).length ≤ F.ftil.natDegree := by
      have : (rep 3 β0).length < (rep 3 h0f).length := length_rep_mod_lt _ hh00
      omega
    have hlγ : (rep 3 γ0).length ≤ F.ftil.natDegree := by
      have : (rep 3 γ0).length < (rep 3 h0f).length := length_rep_mod_lt _ hh00
      omega
    rw [chainV_eq]
    set tbl := tblV F.flist (F.Γlist ab) (Kf B) with htbl
    have htbl' : tbl = tblV ((List.range F.ftil.natDegree).map F.ftil.coeff)
        ((List.range F.ftil.natDegree).map (F.Γpoly ab %ₘ F.ftil).coeff) (Kf B) := by
      rw [htbl, hfd]; rfl
    obtain ⟨-, -, -, -, hv⟩ := newton_fold (Γ := F.Γpoly ab) (K := Kf B) hfm tbl htbl'
      (s0 := (rep 3 β0, rep 3 γ0)) (red3_rep β0) (red3_rep γ0) hlβ hlγ (Kf B) le_rfl
    have hfin := finalV_eq (f := F.ftil) (Γ := F.Γpoly ab) hfm (2 ^ Kf B) B
      ((List.range (Kf B)).foldl (fun s k => newtonPassV tbl k s) (rep 3 β0, rep 3 γ0)).1
    rw [hfd] at hfin
    have hs1 : toPolyR ℤ ((List.range (Kf B)).foldl (fun s k => newtonPassV tbl k s)
        (rep 3 β0, rep 3 γ0)).1 =
        (newtonLoop F.ftil (red F.ftil (2 ^ Kf B) (F.Γpoly ab)) (liftZ β0, liftZ γ0) (Kf B)).1 := by
      rw [liftZ_eq_rep, liftZ_eq_rep, ← hv]
    rw [hs1] at hfin
    exact hfin
  · rw [if_neg hT, if_neg hT]

end Primitives

open NumberField in
/-- **Lemma 5.2** (deterministic 3-adic Newton–Hensel algebraic square root), PDF p. 43: "There is
a deterministic algorithm running in `O(d³ B_bit²)` bit operations and `O(d² B_bit)` space that
decides whether `Γ̃ ∈ (K_ι^×)²` and, if so, outputs `β̂(X) = ∑_{j=0}^{d−1} b̂_j X^j ∈ ℤ[X]` with
`|b̂_j| ≤ 2^{B_bit}` and `β̂(θ_ι)² = Γ̃` in `ℤ[θ_ι]`."

The algorithm is `prim.sqrtC` (Sec6/Lemma52Comp.lean), the proof's algorithm (pp. 43–44) built
from the §2.1 primitives and the one step whose cost the paper states (`Γ̃(X)` in `ℤ[X]/(f̃_ι)`,
p. 44). For a form field `F` satisfying the hypotheses, `M ≥ 1`, `|c_i| ≤ 2M`, `f̃ mod 3`
irreducible, and primitive pairs `(a_ν, b_ν) ∈ [1, N]²`: the computation reads no coins and returns
`v = sqrtV f̃ Γ̃(X) B_bit` with one fixed cost (`DetVal`); on every coin sequence its time is
`≤ K d³ B_bit² + K` with `K = prim.sqrtTimeConst = 500000 (C+1)³` and its space `≤ K' d² B_bit + K'`
with
`K' = prim.sqrtSpaceConst = 5000 (C+1)²` (`C` the constant of §2.1); `v = none` (`NOT_SQUARE`)
exactly when
`Γ̃` is not a square in `K`, and when it is, `v = some β` with `deg β < d`, `|β_j| ≤ 2^{B_bit}` and
`β(θ)² = Γ̃`. -/
theorem lemma_5_2_alg (prim : Primitives) [StatedStepCosts prim.C] (F : FormField) (hF : F.Hyp)
    (N M : ℕ)
    (hM : 1 ≤ M)
    (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ))
    (hirr : Irreducible (F.ftil.map (Int.castRingHom (ZMod 3)))) (m : ℕ) (ab : Fin m → ℤ × ℤ)
    (hab : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N ∧
      Int.gcd (ab ν).1 (ab ν).2 = 1) :
    let B := FormField.Bbit F.d M N m
    let v := HenselSqrt.sqrtV F.ftil (F.Γpoly ab) B
    (prim.sqrtC F N M m ab).DetVal v ∧
      (∀ ω, (prim.sqrtC F N M m ab).time ω ≤
          (prim.sqrtTimeConst * F.d ^ 3 * B ^ 2 + prim.sqrtTimeConst : ℕ) ∧
        (prim.sqrtC F N M m ab).space ω ≤
            (prim.sqrtSpaceConst * F.d ^ 2 * B + prim.sqrtSpaceConst : ℕ)) ∧
      (v = none ↔ ¬ ∃ y : F.K, y ^ 2 = F.Γtil ab) ∧
      ((∃ y : F.K, y ^ 2 = F.Γtil ab) →
        ∃ β : ℤ[X], v = some β ∧ β.degree < F.d ∧ (∀ j, |β.coeff j| ≤ 2 ^ B) ∧
          ((Polynomial.aeval F.θ β : 𝓞 F.K) : F.K) ^ 2 = F.Γtil ab) := by
  intro B v
  have hab' : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N :=
    fun ν => ⟨(hab ν).1, (hab ν).2.1, (hab ν).2.2.1, (hab ν).2.2.2.1⟩
  have hdb := prim.detB_sqrtC F hF N M hM hc m ab hab'
  have hdv := (prim.detVal_sqrtC F N M m ab).congr
    (Primitives.sqrtCV_eq F hF N M hM m ab (Primitives.pairs_N hab'))
  obtain ⟨s1, s2⟩ := F.sqrtV_spec hF N M hM hc hirr m ab hab
  exact ⟨hdv, fun ω => ⟨hdb.time ω, hdb.space ω⟩, s1, s2⟩

end IntegerFactorization
