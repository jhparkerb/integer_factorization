module

public import IntegerFactorization.Sec6.Lemma52Comp

@[expose] public section

/-!
# Lemma 5.2: the residues mod `3^{2^k}`, the Newton loop and the final test (PDF pp. 43–44)

Values and costs (`Comp.DetB`) of steps 5–7 of `Primitives.sqrtC` (Sec6/Lemma52Comp.lean):

* `detB_chainC`: the table of `(f̃ mod 3^{2^k}, (Γ̃ mod f̃) mod 3^{2^k})`, `k = 0, …, K` (`tblV`);
  the reductions after the first cost `O(d · 4^K)` in total (geometric).
* the Newton loop (`detB_newtonC`): its value is `newtonLoop` (PDF p. 43) on the integer
  polynomials, and pass `k` costs `O(d² 4^k)`, so the loop `O(d² 4^K)`.
* `detB_finalC`: the final test.
-/

namespace IntegerFactorization

open Polynomial FlPoly ZPoly
open scoped _root_.IntegerFactorization.Comp

namespace Comp

/-- The overwrite loop over `x, …, x+n−1` (`x + n ≤ Kmax`) with deterministic passes, a per-pass
time `T y`, and an invariant `I y` before the pass on `y < Kmax`. -/
theorem DetB.iterate_range_lt {σ : Type} [Sized σ] {step : ℕ → σ → Comp σ} (g : ℕ → σ → σ)
    (I : ℕ → σ → Prop) (T : ℕ → ℕ) (S Kmax : ℕ)
    (h : ∀ y s, y < Kmax → I y s → I (y + 1) (g y s) ∧
      ∃ sp, DetB (step y s) (g y s) (T y) sp ∧ Sized.bits s + sp ≤ S) :
    ∀ (n x : ℕ) (s : σ), x + n ≤ Kmax → I x s →
      I (x + n) ((List.range' x n).foldl (fun s y => g y s) s) ∧
      DetB (Comp.iterate step (List.range' x n) s) ((List.range' x n).foldl (fun s y => g y s) s)
        ((List.range' x n).map T).sum S
  | 0, x, s, _, hs => ⟨by simpa using hs, (detB_pure s).mono (by simp) (Nat.zero_le _)⟩
  | n + 1, x, s, hn, hs => by
    obtain ⟨hI, sp, hd, hS⟩ := h x s (by omega) hs
    obtain ⟨ih1, ih2⟩ := DetB.iterate_range_lt g I T S Kmax h n (x + 1) (g x s) (by omega) hI
    rw [List.range'_succ]
    refine ⟨by simpa [show x + (n + 1) = x + 1 + n by omega] using ih1, ?_⟩
    simpa using DetB.iterate_cons' hd hS ih2

end Comp

namespace HenselSqrt

/-- Table entry `k`: `(fl mod 3^{2^k}, Γl mod 3^{2^k})`, coefficientwise. -/
def tblE (fl Γl : List ℤ) (k : ℕ) : List ℤ × List ℤ :=
  (fl.map (· % 3 ^ 2 ^ k), Γl.map (· % 3 ^ 2 ^ k))

/-- The table, entries `k = 0, …, K`. -/
def tblV (fl Γl : List ℤ) (K : ℕ) : List (List ℤ × List ℤ) := (List.range (K + 1)).map (tblE fl Γl)

theorem emod_emod_pow (a : ℤ) (k : ℕ) : a % 3 ^ 2 ^ (k + 1) % 3 ^ 2 ^ k = a % 3 ^ 2 ^ k :=
  Int.emod_emod_of_dvd a (pow_dvd_pow 3 (Nat.pow_le_pow_right two_pos (Nat.le_succ k)))

theorem map_emod_succ (l : List ℤ) (k : ℕ) :
    (l.map (· % 3 ^ 2 ^ (k + 1))).map (· % 3 ^ 2 ^ k) = l.map (· % 3 ^ 2 ^ k) := by
  rw [List.map_map]; congr 1; funext a; exact emod_emod_pow a k

theorem red3_map_emod (l : List ℤ) (n : ℕ) : Red3 n (l.map (· % 3 ^ n)) := fun a ha => by
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha; exact emod_three_pow n x

theorem bits_red3 {n E : ℕ} (hE : Fits E ((3 : ℤ) ^ n)) {l : List ℤ} (hl : Red3 n l) :
    Sized.bits l ≤ l.length * (E + 1) + 1 :=
  bits_list_fits fun a ha => fits_of_le hE (by
    have := red3_natAbs hl ha
    rw [Int.natAbs_pow]; simpa using this.le)

theorem bits_tblE {fl Γl : List ℤ} {d : ℕ} (hfl : fl.length = d) (hΓ : Γl.length = d) (k : ℕ) :
    Sized.bits (tblE fl Γl k) ≤ 4 * (d * 2 ^ k) + 2 * d + 2 := by
  change Sized.bits (fl.map (· % 3 ^ 2 ^ k)) + Sized.bits (Γl.map (· % 3 ^ 2 ^ k)) ≤ _
  have h1 := bits_red3 (fits_three_pow k) (red3_map_emod fl (2 ^ k))
  have h2 := bits_red3 (fits_three_pow k) (red3_map_emod Γl (2 ^ k))
  simp only [List.length_map, hfl, hΓ] at h1 h2
  have e : d * (2 ^ (k + 1) + 1) = 2 * (d * 2 ^ k) + d := by ring
  omega

theorem bits_cons {α : Type} [Sized α] (x : α) (l : List α) :
    Sized.bits (x :: l) = Sized.bits x + Sized.bits l := by
  show ((x :: l).map Sized.bits).sum + 1 = Sized.bits x + ((l.map Sized.bits).sum + 1)
  simp; ring

/-- The bits of table entries `a, …, a + n − 1` (geometric). -/
theorem bits_tbl {fl Γl : List ℤ} {d : ℕ} (hfl : fl.length = d) (hΓ : Γl.length = d) :
    ∀ n a, Sized.bits ((List.range' a n).map (tblE fl Γl)) + 4 * (d * 2 ^ a) ≤
      4 * (d * 2 ^ (a + n)) + (2 * d + 2) * n + 1
  | 0, a => by simp [Sized.bits]; omega
  | n + 1, a => by
    rw [List.range'_succ, List.map_cons, bits_cons]
    have ih := bits_tbl hfl hΓ n (a + 1)
    have h1 := bits_tblE hfl hΓ a
    rw [show a + 1 + n = a + (n + 1) by ring] at ih
    have e : d * 2 ^ (a + 1) = 2 * (d * 2 ^ a) := by ring
    have e2 : (2 * d + 2) * (n + 1) = (2 * d + 2) * n + 2 * d + 2 := by ring
    omega

/-! ### Residues as lists -/

theorem toPolyR_range_coeff (P : ℤ[X]) {n : ℕ} (hP : P.degree < n) :
    toPolyR ℤ ((List.range n).map P.coeff) = P := by
  ext j
  rw [coeff_toPolyR, Int.cast_id]
  by_cases hj : j < n
  · rw [List.getD_eq_getElem _ _ (by simpa using hj)]; simp
  · rw [List.getD_eq_default _ _ (by simpa using hj)]
    exact (coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hP (by exact_mod_cast (not_lt.1 hj)))).symm

/-- A monic `f` of degree `d` is `X^d + (its lower coefficients)`. -/
theorem monic_eq_fz {f : ℤ[X]} (hf : f.Monic) :
    f = X ^ f.natDegree + toPolyR ℤ ((List.range f.natDegree).map f.coeff) := by
  ext j
  rw [coeff_add, coeff_X_pow, coeff_toPolyR, Int.cast_id]
  rcases lt_trichotomy j f.natDegree with hj | rfl | hj
  · rw [ite_eq_right (by omega), List.getD_eq_getElem _ _ (by simpa using hj)]; simp
  · rw [ite_eq_left rfl, List.getD_eq_default _ _ (by simp), hf.coeff_natDegree]; simp
  · rw [ite_eq_right (by omega), List.getD_eq_default _ _ (by simp; omega),
      coeff_eq_zero_of_natDegree_lt hj]; simp

theorem cast_emod_pow {n m : ℕ} (h : n ≤ m) (a : ℤ) :
    ((a % 3 ^ m : ℤ) : ZMod (3 ^ n)) = (a : ZMod (3 ^ n)) := by
  rw [ZMod.intCast_eq_intCast_iff']
  push_cast
  exact Int.emod_emod_of_dvd a (pow_dvd_pow 3 h)

theorem zp_map_emod {n m : ℕ} (h : n ≤ m) (l : List ℤ) : zp n (l.map (· % 3 ^ m)) = zp n l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, zp_cons, cast_emod_pow h, ih]

theorem zp_eq_map (n : ℕ) (l : List ℤ) :
    zp n l = (toPolyR ℤ l).map (Int.castRingHom (ZMod (3 ^ n))) := by
  unfold zp; exact_mod_cast toPolyR_map (3 ^ n) l

/-- `red f N P` read mod `3ⁿ` (`n ≤ N`) is `P mod f` read mod `3ⁿ`. -/
theorem map_red {f : ℤ[X]} {n N : ℕ} (h : n ≤ N) (P : ℤ[X]) :
    (red f N P).map (Int.castRingHom (ZMod (3 ^ n))) =
      (P %ₘ f).map (Int.castRingHom (ZMod (3 ^ n))) := by
  ext j
  simp only [coeff_map, red, coeffMod, coeff_mapCoeff, eq_intCast]
  exact cast_emod_pow h _

/-- **A stored residue is `red`**: a list with entries in `[0, 3ⁿ)` and at most `deg f` entries
whose image in `(ℤ/3ⁿ)[X]` is `P mod f` there reads as `red f n P` (both are the representative
with coefficients in `[0, 3ⁿ)`, PDF p. 43 "mod `(3^{2^k}, f̃_ι)`"). -/
theorem toPolyR_eq_red {f : ℤ[X]} (hf : f.Monic) {n : ℕ} {r : List ℤ} (hr : Red3 n r)
    {P : ℤ[X]}
    (h : zp n r =
      P.map (Int.castRingHom (ZMod (3 ^ n))) %ₘ f.map (Int.castRingHom (ZMod (3 ^ n)))) :
    toPolyR ℤ r = red f n P := by
  ext j
  have h1 : (zp n r).coeff j = _ := congrArg (fun Q => Q.coeff j) h
  rw [← map_modByMonic _ hf, coeff_map, zp, coeff_toPolyR, eq_intCast] at h1
  rw [coeff_toPolyR, Int.cast_id]
  have ha : 0 ≤ r.getD j 0 ∧ r.getD j 0 < 3 ^ n := by
    by_cases hj : j < r.length
    · rw [List.getD_eq_getElem _ _ hj]; exact hr _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; exact ⟨le_rfl, by positivity⟩
  have hb := coeffMod_bound n (P %ₘ f) j
  rw [red]
  have h2 : ((r.getD j 0 : ℤ) : ZMod (3 ^ n)) =
      (((coeffMod n (P %ₘ f)).coeff j : ℤ) : ZMod (3 ^ n)) := by
    rw [h1]; simp only [coeffMod, coeff_mapCoeff]; exact (cast_emod_pow le_rfl _).symm
  rw [ZMod.intCast_eq_intCast_iff'] at h2
  push_cast at h2
  rwa [Int.emod_eq_of_lt ha.1 ha.2, Int.emod_eq_of_lt hb.1 hb.2] at h2

theorem red3_remV {n : ℕ} {fl : List ℤ} (hfl : Red3 n fl) :
    ∀ {a : List ℤ}, Red3 n a → Red3 n (remV n fl a)
  | [], _ => by simp [remV, Red3]
  | x :: a, ha => by
    have e : remV n fl (x :: a) = remPassV n fl x (remV n fl a) := foldl_reverse_cons _ _ _ _
    rw [e]
    exact Primitives.red3_remPassV hfl (red3_remV hfl fun y hy => ha y (by simp [hy]))
      (ha x (by simp))

/-- **One Newton pass on stored residues** (PDF p. 43), as values: the lists of `newtonPassC`. -/
def newtonPassV (tbl : List (List ℤ × List ℤ)) (k : ℕ) (s : List ℤ × List ℤ) :
    List ℤ × List ℤ :=
  let t1 := polyMulV (2 ^ k) s.1 s.2
  let t2 := linV (2 ^ k) 2 [2] t1
  let t3 := polyMulV (2 ^ k) s.2 t2
  let γ' := remV (2 ^ k) (tbl.getD k ([], [])).1 t3
  let u1 := polyMulV (2 ^ (k + 1)) s.1 s.1
  let u2 := linV (2 ^ (k + 1)) 1 (tbl.getD (k + 1) ([], [])).2 u1
  let u3 := polyMulV (2 ^ (k + 1)) u2 γ'
  let u4 := linV (2 ^ (k + 1)) (-1) s.1 u3
  (remV (2 ^ (k + 1)) (tbl.getD (k + 1) ([], [])).1 u4, γ')

theorem tblV_getD {fl Γl : List ℤ} {K k : ℕ} (hk : k ≤ K) :
    (tblV fl Γl K).getD k ([], []) = tblE fl Γl k := by
  rw [tblV, List.getD_eq_getElem _ _ (by simp; omega)]; simp

theorem fz_tblE {f : ℤ[X]} (hf : f.Monic) {n m : ℕ} (h : n ≤ m) :
    fz n (((List.range f.natDegree).map f.coeff).map (· % 3 ^ m)) =
      f.map (Int.castRingHom (ZMod (3 ^ n))) := by
  unfold fz
  rw [zp_map_emod h, zp_eq_map]
  conv_rhs => rw [monic_eq_fz hf]
  simp

/-- **The Newton pass on stored residues computes `newtonStep`** (PDF p. 43), keeping the
residues reduced and of `≤ d` entries. -/
theorem newtonPassV_spec {f Γ : ℤ[X]} (hf : f.Monic) {K k : ℕ} (hk : k < K) {β γ : List ℤ}
    (hβ : Red3 (2 ^ k) β) (hγ : Red3 (2 ^ k) γ) :
    let v := newtonPassV (tblV ((List.range f.natDegree).map f.coeff)
      ((List.range f.natDegree).map (Γ %ₘ f).coeff) K) k (β, γ)
    (toPolyR ℤ v.1, toPolyR ℤ v.2) =
        newtonStep f (red f (2 ^ K) Γ) k (toPolyR ℤ β, toPolyR ℤ γ) ∧
      Red3 (2 ^ (k + 1)) v.1 ∧ Red3 (2 ^ (k + 1)) v.2 ∧ v.1.length ≤ f.natDegree ∧
      v.2.length ≤ f.natDegree := by
  intro v
  set d := f.natDegree with hd
  set fl := (List.range d).map f.coeff with hfl
  set Γl := (List.range d).map (Γ %ₘ f).coeff with hΓl
  set n := 2 ^ k with hn
  set n' := 2 ^ (k + 1) with hn'
  have hnn : n ≤ n' := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hβ' : Red3 n' β := red3_mono hnn hβ
  have hγ' : Red3 n' γ := red3_mono hnn hγ
  have hk1 : (tblV fl Γl K).getD k ([], []) = tblE fl Γl k := tblV_getD hk.le
  have hk2 : (tblV fl Γl K).getD (k + 1) ([], []) = tblE fl Γl (k + 1) := tblV_getD hk
  -- the stored `f̃` and `Γ_K` read mod `3ⁿ`, `3^{n'}`
  have hfz : fz n (fl.map (· % 3 ^ n)) = f.map (Int.castRingHom (ZMod (3 ^ n))) :=
    fz_tblE hf le_rfl
  have hfz' : fz n' (fl.map (· % 3 ^ n')) = f.map (Int.castRingHom (ZMod (3 ^ n'))) :=
    fz_tblE hf le_rfl
  have hΓdeg : (Γ %ₘ f).degree < d := by
    have := degree_modByMonic_lt Γ hf
    rwa [degree_eq_natDegree hf.ne_zero] at this
  have hΓz : zp n' (Γl.map (· % 3 ^ n')) =
      (red f (2 ^ K) Γ).map (Int.castRingHom (ZMod (3 ^ n'))) := by
    rw [zp_map_emod le_rfl, zp_eq_map, toPolyR_range_coeff _ hΓdeg,
      map_red (Nat.pow_le_pow_right (by norm_num) (by omega))]
  have hfred : Red3 n (fl.map (· % 3 ^ n)) := red3_map_emod fl n
  have hfred' : Red3 n' (fl.map (· % 3 ^ n')) := red3_map_emod fl n'
  have hΓred : Red3 n' (Γl.map (· % 3 ^ n')) := red3_map_emod Γl n'
  have hflen : (fl.map (· % 3 ^ n)).length = d := by simp [hfl]
  have hflen' : (fl.map (· % 3 ^ n')).length = d := by simp [hfl]
  have h2red : Red3 n [2] := by
    intro a ha; simp at ha; subst ha
    refine ⟨by norm_num, ?_⟩
    calc (2 : ℤ) < 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hn1
  -- the `γ` half
  obtain ⟨t1z, t1r, t1l⟩ := polyMulV_spec n γ hγ β
  have t2 := linV_spec n 2 h2red t1r
  obtain ⟨t3z, t3r, t3l⟩ := polyMulV_spec n (linV n 2 [2] (polyMulV n β γ)) t2.2.1 γ
  set γ1 := remV n (fl.map (· % 3 ^ n)) (polyMulV n γ (linV n 2 [2] (polyMulV n β γ))) with hγ1
  have hγ1r : Red3 n γ1 := red3_remV hfred t3r
  have hγ1l : γ1.length ≤ d := (remV_spec n _ _).1.trans hflen.le
  have hγ1z : zp n γ1 = ((toPolyR ℤ γ * (2 - 2 * toPolyR ℤ β * toPolyR ℤ γ)).map
      (Int.castRingHom (ZMod (3 ^ n)))) %ₘ f.map (Int.castRingHom (ZMod (3 ^ n))) := by
    rw [hγ1, remV_eq_modByMonic, hfz, t3z, t2.1, t1z]
    simp [zp_eq_map]
    rw [show (C (2 : ZMod (3 ^ n))) = 2 from map_ofNat C 2, ← mul_assoc]
  have hγ1v : toPolyR ℤ γ1 = red f n (toPolyR ℤ γ * (2 - 2 * toPolyR ℤ β * toPolyR ℤ γ)) :=
    toPolyR_eq_red hf hγ1r hγ1z
  -- the `β` half
  obtain ⟨u1z, u1r, u1l⟩ := polyMulV_spec n' β hβ' β
  have u2 := linV_spec n' 1 hΓred u1r
  obtain ⟨u3z, u3r, u3l⟩ := polyMulV_spec n' γ1 (red3_mono hnn hγ1r)
    (linV n' 1 (Γl.map (· % 3 ^ n')) (polyMulV n' β β))
  have u4 := linV_spec n' (-1) hβ' u3r
  set β1 := remV n' (fl.map (· % 3 ^ n')) (linV n' (-1) β
    (polyMulV n' (linV n' 1 (Γl.map (· % 3 ^ n')) (polyMulV n' β β)) γ1)) with hβ1
  have hβ1r : Red3 n' β1 := red3_remV hfred' u4.2.1
  have hβ1l : β1.length ≤ d := (remV_spec n' _ _).1.trans hflen'.le
  have hβ1z : zp n' β1 = ((toPolyR ℤ β + (red f (2 ^ K) Γ - toPolyR ℤ β ^ 2) * toPolyR ℤ γ1).map
      (Int.castRingHom (ZMod (3 ^ n')))) %ₘ f.map (Int.castRingHom (ZMod (3 ^ n'))) := by
    rw [hβ1, remV_eq_modByMonic, hfz', u4.1, u3z, u2.1, u1z, hΓz]
    simp [zp_eq_map]
    rw [← sq]
  have hβ1v : toPolyR ℤ β1 =
      red f n' (toPolyR ℤ β + (red f (2 ^ K) Γ - toPolyR ℤ β ^ 2) * toPolyR ℤ γ1) :=
    toPolyR_eq_red hf hβ1r hβ1z
  have hv : v = (β1, γ1) := by
    simp only [v, newtonPassV, tblV_getD hk.le, tblV_getD hk, tblE]
    rfl
  rw [hv]
  refine ⟨?_, hβ1r, red3_mono hnn hγ1r, hβ1l, hγ1l⟩
  simp only [newtonStep, hβ1v, hγ1v]
  rfl

/-! ### The final test -/

/-- The value of `finalC`. -/
noncomputable def finalV (N B : ℕ) (fl Γl βK : List ℤ) : Option ℤ[X] :=
  if pad (remZV fl (mulZV (βK.map (balZ N)) (βK.map (balZ N)))) Γl.length = Γl ∧
      ∀ a ∈ βK.map (balZ N), |a| ≤ 2 ^ B then some (toPolyR ℤ (βK.map (balZ N))) else none

theorem pad_eq_iff {r l : List ℤ} (hr : r.length ≤ l.length) :
    pad r l.length = l ↔ toPolyR ℤ r = toPolyR ℤ l := by
  constructor
  · intro h; rw [← h, toPolyR_pad]
  · intro h
    have hlen : (pad r l.length).length = l.length := by rw [length_pad]; omega
    refine List.ext_getElem hlen fun j h1 h2 => ?_
    have e2 := congrArg (fun P => P.coeff j) (show toPolyR ℤ (pad r l.length) = toPolyR ℤ l by
      rw [toPolyR_pad]; exact h)
    simp only [coeff_toPolyR, Int.cast_id] at e2
    rwa [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e2

theorem forall_abs_iff (l : List ℤ) (b : ℤ) (hb : 0 ≤ b) :
    (∀ a ∈ l, |a| ≤ b) ↔ ∀ j, |(toPolyR ℤ l).coeff j| ≤ b := by
  constructor
  · intro h j
    rw [coeff_toPolyR, Int.cast_id]
    by_cases hj : j < l.length
    · rw [List.getD_eq_getElem _ _ hj]; exact h _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; simpa using hb
  · intro h a ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    have := h j
    rwa [coeff_toPolyR, Int.cast_id, List.getD_eq_getElem _ _ hj] at this

open Classical in
/-- **The final test is the paper's** (PDF p. 44): on the stored `f̃` and `Γ̃ mod f̃`, `finalV` is
"`β̂` if `β̂² ≡ Γ̃ (mod f̃)` and `|b̂_j| ≤ 2^B`, else `NOT_SQUARE`", `β̂` the balanced
representative. -/
theorem finalV_eq {f Γ : ℤ[X]} (hf : f.Monic) (N B : ℕ) (βK : List ℤ) :
    finalV N B ((List.range f.natDegree).map f.coeff)
        ((List.range f.natDegree).map (Γ %ₘ f).coeff) βK =
      if (coeffBal N (toPolyR ℤ βK) ^ 2 - Γ) %ₘ f = 0 ∧
          ∀ j, |(coeffBal N (toPolyR ℤ βK)).coeff j| ≤ 2 ^ B
        then some (coeffBal N (toPolyR ℤ βK)) else none := by
  set d := f.natDegree
  set fl := (List.range d).map f.coeff with hfl
  set Γl := (List.range d).map (Γ %ₘ f).coeff with hΓl
  have hfZ : fZ fl = f := by
    unfold fZ; rw [show fl.length = d by simp [hfl]]; exact (monic_eq_fz hf).symm
  have hΓdeg : (Γ %ₘ f).degree < d := by
    have := degree_modByMonic_lt Γ hf
    rwa [degree_eq_natDegree hf.ne_zero] at this
  have hΓv : toPolyR ℤ Γl = Γ %ₘ f := toPolyR_range_coeff _ hΓdeg
  set βh := βK.map (balZ N)
  have hβh : toPolyR ℤ βh = coeffBal N (toPolyR ℤ βK) := tz_map_balZ N βK
  have hr : toPolyR ℤ (remZV fl (mulZV βh βh)) = (toPolyR ℤ βh) ^ 2 %ₘ f := by
    rw [remZV_eq_modByMonic, hfZ, (mulZV_spec βh βh).1, sq]
  have hrl : (remZV fl (mulZV βh βh)).length ≤ Γl.length := by
    have := (remZV_spec fl (mulZV βh βh)).1
    simp [hfl, hΓl] at this ⊢; exact this
  unfold finalV
  rw [← hβh]
  congr 1
  apply propext
  rw [pad_eq_iff hrl, hr, hΓv, forall_abs_iff _ _ (by positivity), sub_modByMonic, sub_eq_zero]

end HenselSqrt

open HenselSqrt

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-- The hypotheses on the pairs, as in `FormField.sqrtV_spec` without coprimality. -/
theorem pairs_N {N m : ℕ} {ab : Fin m → ℤ × ℤ}
    (hab : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N) :
    m = 0 ∨ 1 ≤ N := by
  rcases Nat.eq_zero_or_pos m with h | h
  · exact Or.inl h
  · right; have := hab ⟨0, h⟩; omega

theorem prod3_le {a b c a' b' c' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') :
    a * b * c ≤ a' * b' * c' := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

/-! ### The table of residues -/

theorem detB_chainPass {fl Γl : List ℤ} {d K : ℕ} (hfl : fl.length = d) (hΓ : Γl.length = d)
    {j : ℕ} (hj : j < K) :
    DetB (prim.chainPass (pow3Table K) j ((List.range' (j + 1) (K - j)).map (tblE fl Γl)))
      ((List.range' j (K + 1 - j)).map (tblE fl Γl)) (2 * (d * (prim.C * (2 ^ (j + 2)) ^ 2)))
      ((d + 1) * (2 ^ (j + 2) + 1) + (prim.C * 2 ^ (j + 2) + 2 * (2 ^ (j + 2) + 1)) +
        (d * (2 ^ (j + 1) + 1) + 1)) := by
  have hK : K - j = (K - (j + 1)) + 1 := by omega
  have hK' : K + 1 - j = (K - (j + 1)) + 1 + 1 := by omega
  rw [hK, List.range'_succ, List.map_cons, hK', List.range'_succ, List.range'_succ,
    List.map_cons, List.map_cons]
  have hE : 1 ≤ 2 ^ (j + 2) := Nat.one_le_two_pow
  have h3 : Fits (2 ^ (j + 2)) ((3 : ℤ) ^ 2 ^ j) :=
    fits_mono (Nat.pow_le_pow_right (by norm_num) (by omega)) (fits_three_pow j)
  have hfit : ∀ l : List ℤ, ∀ a ∈ l.map (· % 3 ^ 2 ^ (j + 1)), Fits (2 ^ (j + 2)) a :=
    fun l a ha => fits_of_le (fits_three_pow (j + 1)) (by
      have := red3_natAbs (red3_map_emod l (2 ^ (j + 1))) ha
      rw [Int.natAbs_pow]; simpa using this.le)
  have r1 := prim.detB_zRedC (2 ^ j) hE h3 _ (hfit fl)
  have r2 := prim.detB_zRedC (2 ^ j) hE h3 _ (hfit Γl)
  rw [map_emod_succ] at r1 r2
  simp only [List.length_map, hfl, hΓ] at r1 r2
  have hb := bits_red3 (fits_three_pow j) (red3_map_emod fl (2 ^ j))
  simp only [List.length_map, hfl] at hb
  unfold chainPass
  simp only [List.headD_cons, getD_pow3Table (show j ≤ K by omega)]
  refine (r1.bind (r2.bind (detB_pure ((fl.map (· % 3 ^ 2 ^ j), Γl.map (· % 3 ^ 2 ^ j)) ::
    tblE fl Γl (j + 1) :: (List.range' (j + 1 + 1) (K - (j + 1))).map (tblE fl Γl))))).mono
    (by ring_nf; omega) ?_
  simp only [add_zero]
  have hbg := bits_red3 (fits_three_pow j) (red3_map_emod Γl (2 ^ j))
  simp only [List.length_map, hΓ] at hbg
  have hle : d * (2 ^ (j + 1) + 1) + 1 ≤ (d + 1) * (2 ^ (j + 2) + 1) := by
    have : 2 ^ (j + 1) ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.mul_le_mul_left d this
    nlinarith
  refine max_le (by omega) ?_
  generalize Sized.bits (fl.map (· % 3 ^ 2 ^ j)) = x at *
  generalize Sized.bits (Γl.map (· % 3 ^ 2 ^ j)) = y at *
  omega

/-- The space of the chain loop. -/
def chainS (d K : ℕ) : ℕ :=
  11 * (d * 2 ^ K) + 2 * (d * K) + 2 * K + 2 * d + 6 * 2 ^ K + 2 * (prim.C * 2 ^ K) + 5

theorem detB_chain_loop {fl Γl : List ℤ} {d K : ℕ} (hfl : fl.length = d) (hΓ : Γl.length = d) :
    ∀ j, j ≤ K → DetB (Comp.iterate (prim.chainPass (pow3Table K)) (List.range j).reverse
      ((List.range' j (K + 1 - j)).map (tblE fl Γl))) (tblV fl Γl K)
      (((List.range j).reverse.map fun i => 2 * (d * (prim.C * (2 ^ (i + 2)) ^ 2))).sum)
      (prim.chainS d K)
  | 0, _ => by
    simp only [List.range_zero, List.reverse_nil, List.map_nil, List.sum_nil, Nat.sub_zero]
    rw [tblV, List.range_eq_range']
    exact (detB_pure _).mono le_rfl (Nat.zero_le _)
  | j + 1, hj => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, List.sum_cons]
    have hp := prim.detB_chainPass hfl hΓ (K := K) (j := j) (by omega)
    rw [show K + 1 - (j + 1) = K - j by omega]
    refine DetB.iterate_cons' hp ?_ (detB_chain_loop hfl hΓ j (by omega))
    have hb := bits_tbl hfl hΓ (K - j) (j + 1)
    rw [show j + 1 + (K - j) = K + 1 by omega] at hb
    have h1 : 2 ^ (j + 2) ≤ 2 * 2 ^ K := by
      rw [show (2 : ℕ) ^ (j + 2) = 2 * 2 ^ (j + 1) by ring]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : 2 ^ (j + 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 := Nat.mul_le_mul_left d h1
    have h4 := Nat.mul_le_mul_left d h2
    have h5 := Nat.mul_le_mul_left prim.C h1
    have h6 : d * (K - j) ≤ d * K := Nat.mul_le_mul_left d (by omega)
    have e1 : (d + 1) * (2 ^ (j + 2) + 1) = d * 2 ^ (j + 2) + d + 2 ^ (j + 2) + 1 := by ring
    have e2 : d * (2 ^ (j + 1) + 1) = d * 2 ^ (j + 1) + d := by ring
    have e3 : (2 * d + 2) * (K - j) = 2 * (d * (K - j)) + 2 * (K - j) := by ring
    have e4 : d * 2 ^ (K + 1) = 2 * (d * 2 ^ K) := by ring
    have e5 : d * (2 * 2 ^ K) = 2 * (d * 2 ^ K) := by ring
    have e6 : prim.C * (2 * 2 ^ K) = 2 * (prim.C * 2 ^ K) := by ring
    unfold chainS
    generalize Sized.bits ((List.range' (j + 1) (K - j)).map (tblE fl Γl)) = b at *
    omega

theorem sum_chainT (d K C : ℕ) :
    ((List.range K).reverse.map fun i => 2 * (d * (C * (2 ^ (i + 2)) ^ 2))).sum ≤
      11 * (d * (C * 4 ^ K)) := by
  rw [List.map_reverse, List.sum_reverse]
  have e : ∀ i, 2 * (d * (C * (2 ^ (i + 2)) ^ 2)) = 8 * (d * C) * 4 ^ (i + 1) := fun i => by
    rw [← pow_mul, show (i + 2) * 2 = 2 * (i + 1) + 2 by ring, pow_add, pow_mul]; ring
  simp only [e]
  rw [List.sum_map_mul_left]
  have h := sum_range_four_pow K K
  rw [min_self, ← List.range_eq_range'] at h
  have h2 : ((List.range K).map fun y => if y < K then 4 ^ (y + 1) else 0) =
      (List.range K).map fun y => 4 ^ (y + 1) :=
    List.map_congr_left fun y hy => ite_eq_left (List.mem_range.1 hy)
  rw [h2] at h
  generalize ((List.range K).map fun y => 4 ^ (y + 1)).sum = S at *
  have h4 := Nat.mul_le_mul_left (d * C) h
  have e1 : d * C * (3 * S + 4) = 3 * (d * C * S) + 4 * (d * C) := by ring
  have e2 : d * C * (4 * 4 ^ K) = 4 * (d * (C * 4 ^ K)) := by ring
  have e3 : 8 * (d * C) * S = 8 * (d * C * S) := by ring
  omega

/-- **The table of residues** (step 5 of `sqrtC`; paper silent on computing `mod (3^{2^k}, f̃)`):
`fl`, `Γl` of `d` entries of `≤ E₀` bits reduced mod `3^{2^K}`, then each entry from the next. -/
theorem detB_chainC {fl Γl : List ℤ} {d K E0 : ℕ} (hfl : fl.length = d) (hΓ : Γl.length = d)
    (hE0 : 1 ≤ E0) (h3 : Fits E0 ((3 : ℤ) ^ 2 ^ K)) (hf : ∀ a ∈ fl, Fits E0 a)
    (hg : ∀ a ∈ Γl, Fits E0 a) :
    DetB (prim.chainC (pow3Table K) K fl Γl) (tblV fl Γl K)
      (2 * (d * (prim.C * E0 ^ 2)) + 11 * (d * (prim.C * 4 ^ K)))
      ((d + 1) * (E0 + 1) + prim.C * E0 + 2 * (E0 + 1) + 2 * (d * (E0 + 1) + 1) +
        prim.chainS d K) := by
  have r1 := prim.detB_zRedC (2 ^ K) hE0 h3 fl hf
  have r2 := prim.detB_zRedC (2 ^ K) hE0 h3 Γl hg
  simp only [hfl, hΓ] at r1 r2
  have hl := prim.detB_chain_loop hfl hΓ (K := K) K le_rfl
  simp only [Nat.add_sub_cancel_left, List.range'_one, List.map_cons, List.map_nil] at hl
  have hb1 := bits_list_fits (E := E0) (l := fl.map (· % 3 ^ 2 ^ K)) fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha; exact fits_mod h3 x
  have hb2 := bits_list_fits (E := E0) (l := Γl.map (· % 3 ^ 2 ^ K)) fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha; exact fits_mod h3 x
  simp only [List.length_map, hfl, hΓ] at hb1 hb2
  unfold chainC
  rw [getD_pow3Table le_rfl]
  refine (r1.bind (r2.bind hl)).mono (by
    have := sum_chainT d K prim.C
    omega) ?_
  refine max_le (by omega) ?_
  generalize Sized.bits (fl.map (· % 3 ^ 2 ^ K)) = x at *
  generalize Sized.bits (Γl.map (· % 3 ^ 2 ^ K)) = y at *
  omega

/-! ### The Newton loop -/

/-- The bit bound of pass `k`: `2^{k+3} + 2` (so that `4 · 9^{2^{k+1}} ≤ 2^E`). -/
def Ek (k : ℕ) : ℕ := 2 ^ (k + 3) + 2

theorem zok_Ek (k : ℕ) {n : ℕ} (hn : n ≤ 2 ^ (k + 1)) : ZOK n (Ek k) := by
  unfold ZOK Ek
  have h1 : (9 : ℕ) ^ n ≤ 9 ^ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) hn
  have h2 : (9 : ℕ) ^ 2 ^ (k + 1) = 3 ^ 2 ^ (k + 2) := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul, pow_succ 2 (k + 1), mul_comm]
  have h3 : (3 : ℕ) ^ 2 ^ (k + 2) < 2 ^ 2 ^ (k + 3) := by
    have := fits_three_pow (k + 2)
    unfold Fits at this
    rw [Int.natAbs_pow] at this
    simpa using this
  have h4 : (2 : ℕ) ^ (2 ^ (k + 3) + 2) = 4 * 2 ^ 2 ^ (k + 3) := by rw [pow_add]; ring
  omega

/-- **One Newton pass**: `≤ 43 d²` steps of time `U = zU E_k`. -/
theorem detB_newtonPassC {fl Γl : List ℤ} {d K k : ℕ} (hk : k < K) (hd1 : 1 ≤ d)
    (hfl : fl.length = d) (hΓ : Γl.length = d) {β γ : List ℤ} (hβ : Red3 (2 ^ k) β)
    (hγ : Red3 (2 ^ k) γ) (hβl : β.length ≤ d) (hγl : γ.length ≤ d) :
    DetB (prim.newtonPassC (pow3Table K) (tblV fl Γl K) k (β, γ))
      (newtonPassV (tblV fl Γl K) k (β, γ))
      (43 * (d ^ 2 * prim.zU (Ek k)))
      (40 * (d * (Ek k + 1)) + 4 * (Ek k + 1) + 20 + prim.zW (Ek k)) := by
  set E := Ek k with hEdef
  set n := 2 ^ k with hn
  set n' := 2 ^ (k + 1) with hn'
  have hnn : n ≤ n' := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hz : ZOK n E := zok_Ek k hnn
  have hz' : ZOK n' E := zok_Ek k le_rfl
  have hβ' : Red3 n' β := red3_mono hnn hβ
  have hfk : Red3 n (fl.map (· % 3 ^ n)) := red3_map_emod fl n
  have hfk' : Red3 n' (fl.map (· % 3 ^ n')) := red3_map_emod fl n'
  have hΓk' : Red3 n' (Γl.map (· % 3 ^ n')) := red3_map_emod Γl n'
  have h2red : Red3 n [2] := by
    intro a ha; simp at ha; subst ha
    refine ⟨by norm_num, ?_⟩
    calc (2 : ℤ) < 3 ^ 1 := by norm_num
      _ ≤ 3 ^ n := pow_le_pow_right₀ (by norm_num) hn1
  have h3n : ∀ m : ℕ, 1 ≤ m → (2 : ℤ).natAbs ≤ 3 ^ m := fun m hm => by
    have : 3 ≤ 3 ^ m := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    simp; omega
  -- the values
  obtain ⟨-, t1r, t1l⟩ := polyMulV_spec n γ hγ β
  obtain ⟨-, t2r, t2l⟩ := linV_spec n 2 h2red t1r
  obtain ⟨-, t3r, t3l⟩ := polyMulV_spec n (linV n 2 [2] (polyMulV n β γ)) t2r γ
  have g1r := red3_remV hfk t3r
  have g1l := (remV_spec n (fl.map (· % 3 ^ n)) (polyMulV n γ (linV n 2 [2] (polyMulV n β γ)))).1
  set γ1 := remV n (fl.map (· % 3 ^ n)) (polyMulV n γ (linV n 2 [2] (polyMulV n β γ))) with hγ1
  have g1r' : Red3 n' γ1 := red3_mono hnn g1r
  obtain ⟨-, u1r, u1l⟩ := polyMulV_spec n' β hβ' β
  obtain ⟨-, u2r, u2l⟩ := linV_spec n' 1 hΓk' u1r
  obtain ⟨-, u3r, u3l⟩ := polyMulV_spec n' γ1 g1r' (linV n' 1 (Γl.map (· % 3 ^ n'))
      (polyMulV n' β β))
  obtain ⟨-, u4r, u4l⟩ := linV_spec n' (-1) hβ' u3r
  have hfkl : (fl.map (· % 3 ^ n)).length = d := by simp [hfl]
  have hl4 : γ1.length ≤ d := g1l.trans (by simp [hfl])
  have hl7 : (polyMulV n' (linV n' 1 (Γl.map (· % 3 ^ n')) (polyMulV n' β β)) γ1).length ≤ 3 * d :=
      by
    have : (Γl.map (· % 3 ^ n')).length = d := by simp [hΓ]
    omega
  have hl8 : (linV n' (-1) β (polyMulV n' (linV n' 1 (Γl.map (· % 3 ^ n'))
      (polyMulV n' β β)) γ1)).length ≤ 3 * d := by omega
  have hfkl' : (fl.map (· % 3 ^ n')).length = d := by simp [hfl]
  have hΓkl' : (Γl.map (· % 3 ^ n')).length = d := by simp [hΓ]
  have h2l : [(2 : ℤ)].length = 1 := rfl
  -- the steps
  have s1 := prim.detB_zMulC hz hβ hγ (L := d) ⟨hβl, hγl⟩
  have s2 := prim.detB_zLinC hz (h3n n hn1) h2red t1r (L := 2 * d) ⟨by omega, by omega⟩
  have s3 := prim.detB_zMulC hz hγ t2r (L := 2 * d) ⟨by omega, by omega⟩
  have s4 := prim.detB_zRemC hz hfk t3r (L := 3 * d) (d := d) (by omega) hfkl.le
  have s5 := prim.detB_zMulC hz' hβ' hβ' (L := d) ⟨hβl, hβl⟩
  have h1p : ((1 : ℤ)).natAbs ≤ 3 ^ n' := by simp; exact Nat.one_le_pow _ _ (by norm_num)
  have h1m : ((-1 : ℤ)).natAbs ≤ 3 ^ n' := by simp; exact Nat.one_le_pow _ _ (by norm_num)
  have s6 := prim.detB_zLinC hz' h1p hΓk' u1r
    (L := 2 * d) ⟨by omega, by omega⟩
  have s7 := prim.detB_zMulC hz' u2r g1r' (L := 2 * d) ⟨by omega, by omega⟩
  have s8 := prim.detB_zLinC hz' h1m hβ' u3r
    (L := 3 * d) ⟨by omega, by omega⟩
  have s9 := prim.detB_zRemC hz' hfk' u4r (L := 3 * d) (d := d) (by omega) hfkl'.le
  -- bits of the held values (entries of `≤ E` bits)
  have hb : ∀ {m : ℕ} {l : List ℤ}, m ≤ n' → Red3 m l → Sized.bits l ≤ l.length * (E + 1) + 1 :=
    fun hm hl => bits_list_fits (red3_fits (zok_Ek k hm) hl)
  have b1 := hb hnn t1r
  have b2 := hb hnn t2r
  have b3 := hb hnn t3r
  have b4 := hb hnn g1r
  have b5 := hb le_rfl u1r
  have b6 := hb le_rfl u2r
  have b7 := hb le_rfl u3r
  have b8 := hb le_rfl u4r
  set β1 := remV n' (fl.map (· % 3 ^ n')) (linV n' (-1) β
    (polyMulV n' (linV n' 1 (Γl.map (· % 3 ^ n')) (polyMulV n' β β)) γ1)) with hβ1
  have b9 : Sized.bits β1 ≤ β1.length * (E + 1) + 1 := hb le_rfl (red3_remV hfk' u4r)
  have l9 : β1.length ≤ (fl.map (· % 3 ^ n')).length := (remV_spec n' _ _).1
  have hv : newtonPassV (tblV fl Γl K) k (β, γ) = (β1, γ1) := by
    simp only [newtonPassV, tblV_getD hk.le, tblV_getD hk, tblE]
    rfl
  rw [hv]
  have key : ∃ T S, DetB (prim.newtonPassC (pow3Table K) (tblV fl Γl K) k (β, γ)) (β1, γ1) T S ∧
      T ≤ 43 * (d ^ 2 * prim.zU E) ∧
      S ≤ 40 * (d * (E + 1)) + 4 * (E + 1) + 20 + prim.zW E := by
    apply Exists.intro; apply Exists.intro
    refine ⟨?hd, ?hT, ?hS⟩
    case hd =>
      unfold newtonPassC
      simp only [tblV_getD hk.le, tblV_getD hk, tblE, getD_pow3Table hk.le, getD_pow3Table hk]
      apply s1.bind; apply s2.bind; apply s3.bind; apply s4.bind; apply s5.bind
      apply s6.bind; apply s7.bind; apply s8.bind; apply s9.bind
      exact detB_pure _
    case hT =>
      have e1 : d * (3 * d * prim.zU E) = 3 * (d ^ 2 * prim.zU E) := by ring
      have e2 : 2 * d * (3 * (2 * d) * prim.zU E) = 12 * (d ^ 2 * prim.zU E) := by ring
      have e3 : 3 * d * (d * prim.zU E) = 3 * (d ^ 2 * prim.zU E) := by ring
      have e4 : 2 * d * prim.zU E = 2 * (d * prim.zU E) := by ring
      have e5 : 3 * d * prim.zU E = 3 * (d * prim.zU E) := by ring
      have e6 : d * prim.zU E ≤ d ^ 2 * prim.zU E :=
        Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) d)
      generalize d ^ 2 * prim.zU E = a at *
      generalize d * prim.zU E = b at *
      clear * - e1 e2 e3 e4 e5 e6
      omega
    case hS =>
      simp only [add_zero]
      rw [← hγ1]
      have f5 : ∀ L, L ≤ 3 * d → L * (E + 1) ≤ 3 * (d * (E + 1)) := fun L hL => by
        have := Nat.mul_le_mul_right (E + 1) hL; linarith
      have g1 := f5 _ (show (polyMulV n β γ).length ≤ 3 * d by omega)
      have g2 := f5 _ (show (linV n 2 [2] (polyMulV n β γ)).length ≤ 3 * d by omega)
      have g3 := f5 _ (show (polyMulV n γ (linV n 2 [2] (polyMulV n β γ))).length ≤ 3 * d by omega)
      have g4 := f5 _ (show γ1.length ≤ 3 * d by omega)
      have g7 := f5 _ hl7
      have g8 := f5 _ hl8
      have g5 := f5 _ (show (polyMulV n' β β).length ≤ 3 * d by omega)
      have g6 := f5 _ (show (linV n' 1 (Γl.map (· % 3 ^ n')) (polyMulV n' β β)).length ≤ 3 * d by
        omega)
      have g9 := f5 _ (show β1.length ≤ 3 * d by rw [hfkl'] at l9; omega)
      have f1 : (5 * d + 2) * (E + 1) = 5 * (d * (E + 1)) + 2 * (E + 1) := by ring
      have f2 : (2 * d + 1) * (E + 1) = 2 * (d * (E + 1)) + (E + 1) := by ring
      have f3 : (5 * (2 * d) + 2) * (E + 1) = 10 * (d * (E + 1)) + 2 * (E + 1) := by ring
      have f4 : (3 * d + 1) * (E + 1) = 3 * (d * (E + 1)) + (E + 1) := by ring
      have f6 : (2 * d + 1) * (E + 1) = 2 * (d * (E + 1)) + (E + 1) := by ring
      generalize d * (E + 1) = x at *
      clear * - f1 f2 f3 f4 f6 g1 g2 g3 g4 g5 g6 g7 g8 g9 b1 b2 b3 b4 b5 b6 b7 b8 b9
      omega
  obtain ⟨T, S, hd', hT, hS⟩ := key
  exact hd'.mono hT hS

theorem sum_four_pow : ∀ n : ℕ, 3 * ((List.range' 0 n).map fun y => 4 ^ (y + 1)).sum + 4 ≤ 4 * 4 ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := sum_four_pow n
    rw [List.range'_concat, List.map_append, List.sum_append]
    simp only [zero_add, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      one_mul, pow_succ 4 n]
    omega

theorem Ek_sq_le (k : ℕ) : Ek k ^ 2 ≤ 64 * 4 ^ (k + 1) := by
  unfold Ek
  have h1 : 2 ^ (k + 3) + 2 ≤ 2 ^ (k + 4) := by
    have : 2 ≤ 2 ^ (k + 3) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num)
      (show 1 ≤ k + 3 by omega))
    have e : 2 ^ (k + 4) = 2 * 2 ^ (k + 3) := by ring
    omega
  calc (2 ^ (k + 3) + 2) ^ 2 ≤ (2 ^ (k + 4)) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 64 * 4 ^ (k + 1) := by
      rw [← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring

theorem Ek_mono {k K : ℕ} (h : k ≤ K) : Ek k ≤ Ek K := by
  unfold Ek; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show k + 3 ≤ K + 3 by omega)
  omega

/-- The value of the Newton loop: the passes `k = 0, …, K−1` folded. -/
def newtonV (tbl : List (List ℤ × List ℤ)) (K : ℕ) (s0 : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (List.range' 0 K).foldl (fun s k => newtonPassV tbl k s) s0

/-- The space of the Newton loop. -/
def newtonS (d K : ℕ) : ℕ :=
  42 * (d * (Ek K + 1)) + 4 * (Ek K + 1) + 22 + prim.zW (Ek K)

/-- **The Newton loop** (PDF p. 43) on stored residues: its value reads as `newtonLoop` and stays
reduced mod `3^{2^K}` with `≤ d` entries; time `≤ 11008 C d² 4^K`. -/
theorem detB_newtonC {f Γ : ℤ[X]} (hf : f.Monic) (hd1 : 1 ≤ f.natDegree) (K : ℕ)
    {s0 : List ℤ × List ℤ} (h1 : Red3 1 s0.1) (h2 : Red3 1 s0.2)
    (hl1 : s0.1.length ≤ f.natDegree) (hl2 : s0.2.length ≤ f.natDegree) :
    let tbl := tblV ((List.range f.natDegree).map f.coeff)
      ((List.range f.natDegree).map (Γ %ₘ f).coeff) K
    DetB (prim.newtonC (pow3Table K) tbl K s0) (newtonV tbl K s0)
        (11008 * (prim.C * (f.natDegree ^ 2 * 4 ^ K))) (prim.newtonS f.natDegree K) ∧
      (toPolyR ℤ (newtonV tbl K s0).1, toPolyR ℤ (newtonV tbl K s0).2) =
        newtonLoop f (red f (2 ^ K) Γ) (toPolyR ℤ s0.1, toPolyR ℤ s0.2) K ∧
      Red3 (2 ^ K) (newtonV tbl K s0).1 ∧ (newtonV tbl K s0).1.length ≤ f.natDegree ∧
      Red3 (2 ^ K) (newtonV tbl K s0).2 ∧ (newtonV tbl K s0).2.length ≤ f.natDegree := by
  intro tbl
  set d := f.natDegree with hd
  have hfl : ((List.range d).map f.coeff).length = d := by simp
  have hΓ : ((List.range d).map (Γ %ₘ f).coeff).length = d := by simp
  have hit := DetB.iterate_range_lt (step := prim.newtonPassC (pow3Table K) tbl)
    (fun k s => newtonPassV tbl k s)
    (fun k s => Red3 (2 ^ k) s.1 ∧ Red3 (2 ^ k) s.2 ∧ s.1.length ≤ d ∧ s.2.length ≤ d ∧
      (toPolyR ℤ s.1, toPolyR ℤ s.2) = newtonLoop f (red f (2 ^ K) Γ)
        (toPolyR ℤ s0.1, toPolyR ℤ s0.2) k)
    (fun k => 43 * (d ^ 2 * prim.zU (Ek k))) (prim.newtonS d K) K
    (fun k s hk hs => by
      obtain ⟨hr1, hr2, hsl1, hsl2, hv⟩ := hs
      obtain ⟨sv, sr1, sr2, sl1, sl2⟩ := newtonPassV_spec (Γ := Γ) hf hk hr1 hr2
      refine ⟨⟨sr1, sr2, sl1, sl2, ?_⟩, _, prim.detB_newtonPassC hk hd1 hfl hΓ hr1 hr2 hsl1 hsl2,
        ?_⟩
      · rw [show newtonLoop f (red f (2 ^ K) Γ) (toPolyR ℤ s0.1, toPolyR ℤ s0.2) (k + 1) =
          newtonStep f (red f (2 ^ K) Γ) k
            (newtonLoop f (red f (2 ^ K) Γ) (toPolyR ℤ s0.1, toPolyR ℤ s0.2) k) from rfl, ← hv]
        exact sv
      · have hz := zok_Ek k (n := 2 ^ k) (Nat.pow_le_pow_right (by norm_num) (by omega))
        have b1 := bits_list_fits (red3_fits hz hr1)
        have b2 := bits_list_fits (red3_fits hz hr2)
        have hE := Ek_mono hk.le
        have m1 := Nat.mul_le_mul_left d (show Ek k + 1 ≤ Ek K + 1 by omega)
        have m2 := Nat.mul_le_mul_right (Ek k + 1) hsl1
        have m3 := Nat.mul_le_mul_right (Ek k + 1) hsl2
        have m4 : prim.zW (Ek k) ≤ prim.zW (Ek K) := Nat.mul_le_mul_left _ hE
        change Sized.bits s.1 + Sized.bits s.2 + _ ≤ _
        unfold newtonS
        generalize d * (Ek k + 1) = x at *
        generalize d * (Ek K + 1) = y at *
        omega)
    K 0 s0 (by omega) ⟨by simpa using h1, by simpa using h2, hl1, hl2, by simp [newtonLoop]⟩
  obtain ⟨⟨r1, r2, l1, l2, hv⟩, hd⟩ := hit
  simp only [newtonV]
  refine ⟨?_, by simpa using hv, by simpa using r1, by simpa using l1, by simpa using r2,
    by simpa using l2⟩
  unfold newtonC
  rw [List.range_eq_range']
  refine hd.mono ?_ le_rfl
  have hT : ∀ k ∈ List.range' 0 K, 43 * (d ^ 2 * prim.zU (Ek k)) ≤
      8256 * (prim.C * d ^ 2) * 4 ^ (k + 1) := fun k _ => by
    have := Ek_sq_le k
    unfold zU
    have h2 := Nat.mul_le_mul_left (43 * 3 * prim.C * d ^ 2) this
    calc 43 * (d ^ 2 * (3 * prim.C * Ek k ^ 2)) = 43 * 3 * prim.C * d ^ 2 * Ek k ^ 2 := by ring
      _ ≤ 43 * 3 * prim.C * d ^ 2 * (64 * 4 ^ (k + 1)) := h2
      _ = 8256 * (prim.C * d ^ 2) * 4 ^ (k + 1) := by ring
  refine (sum_map_le _ _ _ hT).trans ?_
  rw [List.sum_map_mul_left]
  have := sum_four_pow K
  generalize ((List.range' 0 K).map fun y => 4 ^ (y + 1)).sum = S at *
  have h4 := Nat.mul_le_mul_left (prim.C * d ^ 2) this
  have e1 : prim.C * d ^ 2 * (3 * S + 4) = 3 * (prim.C * d ^ 2 * S) + 4 * (prim.C * d ^ 2) := by
    ring
  have e2 : prim.C * d ^ 2 * (4 * 4 ^ K) = 4 * (prim.C * (d ^ 2 * 4 ^ K)) := by ring
  have e3 : 8256 * (prim.C * d ^ 2) * S = 8256 * (prim.C * d ^ 2 * S) := by ring
  omega

/-! ### The final test -/

theorem natAbs_balZ {N : ℕ} {a : ℤ} (ha : 0 ≤ a ∧ a < 3 ^ N) : (balZ N a).natAbs ≤ 3 ^ N := by
  have h3 : ((3 : ℤ) ^ N) = ((3 ^ N : ℕ) : ℤ) := by push_cast; rfl
  unfold balZ
  split_ifs <;> omega

/-- **The final test** (step 7): `β̂`, `β̂²`, its remainder by `f̃` over `ℤ`; time
`≤ 300 d² C (B+2)²`. -/
theorem detB_finalC {fl Γl βK : List ℤ} {N B d H : ℕ} (hd1 : 1 ≤ d) (hfl : fl.length = d)
    (hβ : Red3 N βK) (hβl : βK.length ≤ d) (hN : 3 ^ N ≤ 2 ^ (2 * B + 4)) (hdB : d ≤ 2 ^ B)
    (hH1 : 1 ≤ H) (hH : ∀ c ∈ fl, c.natAbs ≤ H) (hHB : (1 + H) ^ (2 * d) ≤ 2 ^ B) :
    DetB (prim.finalC (3 ^ N) B fl Γl βK) (finalV N B fl Γl βK)
      (300 * (d ^ 2 * (prim.C * (B + 2) ^ 2)))
      (10 * (d * (6 * B + 10)) + 5 * (6 * B + 10) + 10 + prim.C * (6 * B + 9)) := by
  set E := 6 * B + 9 with hE
  have hE1 : 1 ≤ E := by omega
  set A := 3 ^ N with hA
  have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (by norm_num)
  have hAE : A < 2 ^ E := lt_of_le_of_lt hN (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h3 : Fits E ((3 : ℤ) ^ N) := by
    unfold Fits; rw [Int.natAbs_pow]; simpa using hAE
  set βh := βK.map (balZ N) with hβh
  have hβhA : ∀ a ∈ βh, a.natAbs ≤ A := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha; exact natAbs_balZ (hβ x hx)
  have hβhl : βh.length ≤ d := by simp [hβh]; omega
  -- `d A² < 2^{5B+8}`
  have hA2 : A ^ 2 ≤ 2 ^ (4 * B + 8) := by
    calc A ^ 2 ≤ (2 ^ (2 * B + 4)) ^ 2 := Nat.pow_le_pow_left hN 2
      _ = 2 ^ (4 * B + 8) := by rw [← pow_mul]; ring_nf
  have hdA : d * A ^ 2 ≤ 2 ^ (5 * B + 8) := by
    calc d * A ^ 2 ≤ 2 ^ B * 2 ^ (4 * B + 8) := Nat.mul_le_mul hdB hA2
      _ = 2 ^ (5 * B + 8) := by rw [← pow_add]; ring_nf
  have hdAH : d * A ^ 2 * (1 + H) ^ (2 * d) ≤ 2 ^ (6 * B + 8) := by
    calc d * A ^ 2 * (1 + H) ^ (2 * d) ≤ 2 ^ (5 * B + 8) * 2 ^ B := Nat.mul_le_mul hdA hHB
      _ = 2 ^ (6 * B + 8) := by rw [← pow_add]; ring_nf
  have h68 : 2 ^ (6 * B + 8) < 2 ^ E := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hdA1 : 1 ≤ d * A ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  -- the steps
  have s1 := prim.detB_balListC N hE1 h3 hβ
  have s2 := prim.detB_zMulZC (a := βh) (b := βh) (L := d) (A := A) hE1 hd1
    (lt_of_le_of_lt hdA (Nat.pow_lt_pow_right (by norm_num) (show 5 * B + 8 < E by omega)))
    hβhA hβhA
    ⟨hβhl, hβhl⟩
  set sq := mulZV βh βh with hsq
  have hsqA : ∀ z ∈ sq, z.natAbs ≤ d * A ^ 2 := fun z hz =>
    (mulZV_bound hβhA hβhA z hz).trans (Nat.mul_le_mul_right _ hβhl)
  have hsql : sq.length ≤ 2 * d := by
    have : sq.length ≤ βh.length + βh.length := (mulZV_spec βh βh).2
    omega
  have s3 := prim.detB_zRemZC (fl := fl) (a := sq) (L := 2 * d) (d := d) (h := d * A ^ 2) (H := H)
    hE1 hdA1 (lt_of_le_of_lt hdAH h68) hsqA hH hsql hfl.le
  -- the remainder's entries
  set r := remZV fl sq with hr
  have hfZ : CB H (fZ fl) := by
    intro j
    unfold fZ
    rw [coeff_add, coeff_X_pow, coeff_toPolyR, Int.cast_id]
    by_cases hj : j < fl.length
    · rw [ite_eq_right (by omega),
      List.getD_eq_getElem _ _ hj]; simpa using hH _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; split_ifs <;> simp; omega
  have hfZd : (fZ fl).natDegree = d := by
    unfold fZ
    rw [natDegree_add_eq_left_of_degree_lt (by
      rw [degree_X_pow]; exact degree_toPolyR_lt fl), natDegree_X_pow, hfl]
  have hsqd : (toPolyR ℤ sq).natDegree < (fZ fl).natDegree + d := by
    rw [hfZd]
    by_cases hz : toPolyR ℤ sq = 0
    · rw [hz, natDegree_zero]; omega
    · rw [natDegree_lt_iff_degree_lt hz]
      exact lt_of_lt_of_le (degree_toPolyR_lt _) (by exact_mod_cast (by omega : sq.length ≤ d + d))
  have hrcb := cb_modByMonic (fZ_monic fl) hfZ d (cb_toPolyR hsqA) hsqd
  rw [← remZV_eq_modByMonic, ← hr] at hrcb
  have hHd : (1 + H) ^ d ≤ (1 + H) ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
  have hrA : ∀ z ∈ r, z.natAbs ≤ 2 ^ (6 * B + 8) := fun z hz =>
    (entries_of_cb hrcb z hz).trans ((Nat.mul_le_mul_left _ hHd).trans hdAH)
  have hrl : r.length ≤ d := by
    have : r.length ≤ fl.length := (remZV_spec fl sq).1
    omega
  -- bits of the held values
  have b1 := bits_list_fits (E := E) (l := βh) fun a ha => fits_of_le hAE (hβhA a ha)
  have b2 := bits_list_fits (E := E) (l := sq) fun a ha =>
    fits_of_le (lt_of_le_of_lt ((hsqA a ha).trans hdA)
      (Nat.pow_lt_pow_right (by norm_num) (show 5 * B + 8 < E by omega))) le_rfl
  have b3 := bits_list_fits (E := E) (l := r) fun a ha => fits_of_le h68 (hrA a ha)
  have key : ∃ T S, DetB (prim.finalC (3 ^ N) B fl Γl βK) (finalV N B fl Γl βK) T S ∧
      T ≤ 300 * (d ^ 2 * (prim.C * (B + 2) ^ 2)) ∧
      S ≤ 10 * (d * (6 * B + 10)) + 5 * (6 * B + 10) + 10 + prim.C * (6 * B + 9) := by
    apply Exists.intro; apply Exists.intro
    refine ⟨?hd, ?hT, ?hS⟩
    case hd =>
      unfold finalC finalV
      apply s1.bind; apply s2.bind; apply s3.bind
      exact detB_pure _
    case hT =>
      have hE2 : E ^ 2 ≤ 36 * (B + 2) ^ 2 := by
        calc E ^ 2 ≤ (6 * (B + 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          _ = 36 * (B + 2) ^ 2 := by ring
      have t1 := Nat.mul_le_mul_right (prim.C * E ^ 2) hβl
      have t2 : βK.length * (prim.C * E ^ 2) ≤ d ^ 2 * (prim.C * E ^ 2) :=
        t1.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) d))
      have e1 : d * (3 * d * (prim.C * E ^ 2)) = 3 * (d ^ 2 * (prim.C * E ^ 2)) := by ring
      have e2 : 2 * d * (d * (2 * (prim.C * E ^ 2))) = 4 * (d ^ 2 * (prim.C * E ^ 2)) := by ring
      have t3 : d ^ 2 * (prim.C * E ^ 2) ≤ 36 * (d ^ 2 * (prim.C * (B + 2) ^ 2)) := by
        have := Nat.mul_le_mul_left (d ^ 2 * prim.C) hE2
        calc d ^ 2 * (prim.C * E ^ 2) = d ^ 2 * prim.C * E ^ 2 := by ring
          _ ≤ d ^ 2 * prim.C * (36 * (B + 2) ^ 2) := this
          _ = 36 * (d ^ 2 * (prim.C * (B + 2) ^ 2)) := by ring
      generalize d ^ 2 * (prim.C * E ^ 2) = a at *
      generalize d ^ 2 * (prim.C * (B + 2) ^ 2) = b at *
      generalize βK.length * (prim.C * E ^ 2) = c at *
      clear * - t2 e1 e2 t3
      omega
    case hS =>
      simp only [add_zero]
      have f1 := Nat.mul_le_mul_right (E + 1) hβl
      have f2 := Nat.mul_le_mul_right (E + 1) hβhl
      have f3 := Nat.mul_le_mul_right (E + 1) hsql
      have f4 := Nat.mul_le_mul_right (E + 1) hrl
      have e1 : (5 * d + 2) * (E + 1) = 5 * (d * (E + 1)) + 2 * (E + 1) := by ring
      have e2 : (2 * d + 1) * (E + 1) = 2 * (d * (E + 1)) + (E + 1) := by ring
      have e3 : 2 * d * (E + 1) = 2 * (d * (E + 1)) := by ring
      have e4 : (βK.length + 1) * (E + 1) = βK.length * (E + 1) + (E + 1) := by ring
      have e5 : E + 1 = 6 * B + 10 := by omega
      rw [e5] at e1 e2 e3 e4 f1 f2 f3 f4 b1 b2 b3 ⊢
      rw [← hβh]
      rw [show prim.C * E = prim.C * (6 * B + 9) by rw [hE]]
      generalize d * (6 * B + 10) = x at *
      clear * - f1 f2 f3 f4 e1 e2 e3 e4 b1 b2 b3 hE
      omega
  obtain ⟨T, S, hd', hT, hS⟩ := key
  exact hd'.mono hT hS

end Primitives

/-! ### Step 1: `Γ̃(X) mod f̃` on a form field -/

namespace FormField

variable (F : FormField)

/-- The stored `f̃` (`flist`, its `d` lower coefficients) reads back as the monic `f̃`. -/
theorem fZ_flist : fZ F.flist = F.ftil := by
  have h := monic_eq_fz F.ftil_monic
  rw [F.natDegree_ftil] at h
  have hl : F.flist.length = F.d := by simp [flist]
  rw [fZ, hl]
  exact h.symm

/-- **The sequential schedule of p. 44 computes `Γ̃(X) mod f̃`**: `ZPoly.gamV` on the stored `f̃`
and the `m` pairs, each multiplied into `(c_d a_ν, b_ν)` by its pass, is the stored
`Γ̃(X) mod f̃` (`Γlist`). -/
theorem gamV_ofFn {m : ℕ} (ab : Fin m → ℤ × ℤ) :
    gamV F.flist ((List.ofFn ab).map fun uv => (F.cd * uv.1, uv.2)) = F.Γlist ab := by
  have hl : F.flist.length = F.d := by simp [flist]
  have hlen : (gamV F.flist ((List.ofFn ab).map fun uv => (F.cd * uv.1, uv.2))).length = F.d := by
    rw [length_gamV, hl]
  have hval : toPolyR ℤ (gamV F.flist ((List.ofFn ab).map fun uv => (F.cd * uv.1, uv.2)))
      = F.Γpoly ab %ₘ F.ftil := by
    rw [tz_gamV, F.fZ_flist, Γpoly, List.map_map, List.map_ofFn, List.prod_ofFn]
    rfl
  rw [Γlist, ← hval, range_map_coeff_eq hlen]

end FormField

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-- **The time count of the schedule for `Γ̃(X) mod f̃`** (PDF p. 44): with `E = 5 B_bit + 2` bits
per integer, index bits `h ≤ B_bit + 1`, `m s ≤ 4 B_bit` and `m ≤ B_bit`, the derivative, the
initial `f̃′² mod f̃` and the `m` updates together cost `≤ 100 C d³ B²_bit`. -/
theorem gam_time_numeric (C d B h s m : ℕ) (hd : 3 ≤ d) (hB : 3 ≤ B) (hh : h ≤ B + 1)
    (hms : m * s ≤ 4 * B) (hm : m ≤ B) :
    d * (C * (5 * B + 2) * h) + 7 * (d ^ 2 * (C * (5 * B + 2) ^ 2)) +
      m * (4 * (d * (C * (5 * B + 2) * s)) + (2 * d + 1) * (C * (5 * B + 2))) ≤
      100 * (C * d ^ 3 * B ^ 2) := by
  have hX1 : 9 * (C * d * B ^ 2) ≤ C * d ^ 3 * B ^ 2 := by
    have h9 : 9 * d ≤ d ^ 3 := by
      obtain ⟨k, hk⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
      rw [hk]; nlinarith [sq_nonneg k]
    calc 9 * (C * d * B ^ 2) = C * (9 * d) * B ^ 2 := by ring
      _ ≤ C * d ^ 3 * B ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h9)
  have hX2 : 3 * (C * d ^ 2 * B ^ 2) ≤ C * d ^ 3 * B ^ 2 := by
    have h3 : 3 * d ^ 2 ≤ d ^ 3 := by
      obtain ⟨k, hk⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
      rw [hk]; nlinarith [sq_nonneg k]
    calc 3 * (C * d ^ 2 * B ^ 2) = C * (3 * d ^ 2) * B ^ 2 := by ring
      _ ≤ C * d ^ 3 * B ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3)
  have p1 : d * (C * (5 * B + 2) * h) ≤ 12 * (C * d * B ^ 2) := by
    calc d * (C * (5 * B + 2) * h) ≤ d * (C * (6 * B) * (2 * B)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega))
      _ = 12 * (C * d * B ^ 2) := by ring
  have p2 : 7 * (d ^ 2 * (C * (5 * B + 2) ^ 2)) ≤ 252 * (C * d ^ 2 * B ^ 2) := by
    calc 7 * (d ^ 2 * (C * (5 * B + 2) ^ 2)) ≤ 7 * (d ^ 2 * (C * (6 * B) ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
            (Nat.pow_le_pow_left (by omega) 2)))
      _ = 252 * (C * d ^ 2 * B ^ 2) := by ring
  have p3 : m * (4 * (d * (C * (5 * B + 2) * s)) + (2 * d + 1) * (C * (5 * B + 2))) ≤
      114 * (C * d * B ^ 2) := by
    have e : m * (4 * (d * (C * (5 * B + 2) * s)) + (2 * d + 1) * (C * (5 * B + 2))) =
        4 * (d * (C * (5 * B + 2))) * (m * s) + (2 * d + 1) * (C * (5 * B + 2)) * m := by ring
    rw [e]
    have q1 : 4 * (d * (C * (5 * B + 2))) * (m * s) ≤ 96 * (C * d * B ^ 2) := by
      calc 4 * (d * (C * (5 * B + 2))) * (m * s) ≤ 4 * (d * (C * (6 * B))) * (4 * B) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
              (Nat.mul_le_mul_left _ (by omega)))) hms
        _ = 96 * (C * d * B ^ 2) := by ring
    have q2 : (2 * d + 1) * (C * (5 * B + 2)) * m ≤ 18 * (C * d * B ^ 2) := by
      calc (2 * d + 1) * (C * (5 * B + 2)) * m ≤ 3 * d * (C * (6 * B)) * B :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (by omega))) hm
        _ = 18 * (C * d * B ^ 2) := by ring
    omega
  omega

set_option maxHeartbeats 600000 in
/-- **`Γ̃(X) mod f̃` of Lemma 5.2** (PDF p. 44: "compute `Γ̃(X)` sequentially in `ℤ[X]/(f̃_ι)`"):
on a form field `F` (`F.Hyp`), `M ≥ 1`, `|c_i| ≤ 2M` and pairs `(a_ν, b_ν) ∈ [1, N]²`, the
schedule `gamC` on the stored `c_d`, the stored `f̃` and the pairs `(a_ν, b_ν)` returns the
stored `Γ̃(X) mod f̃` (`Γlist`) in time `≤ 100 C d³ B²_bit` and space
`≈ 40 d B_bit + 5 C B_bit`. Each pass forms its own `c_d a_ν` by a charged `mul`.

Every pass is charged the same cost (`DetB.iterate_mem`, uniform in the pass index). That is
enough: the uniform charge comes to `100 C d³ B²_bit`, far inside `detB_sqrtC`'s
`sqrtTimeConst · d³ B²_bit + sqrtTimeConst`. Charging pass `k` at the size the partial remainder
actually has would be about half as much (measured: 0.556 against 1.111 of the removed field's own
`C d³ B²_bit`), and would only matter if that field's bound had to be met exactly.

Every integer the schedule handles fits in `E = 5 B_bit + 2` bits: the coefficients of `f̃′² mod f̃`
are at most `Q²` and each of the `m` updates multiplies the bound by `2V(1+V) ≤ W³`, where
`Q = (2dM)^{4d³} W^{M_fac}` (`HenselSqrt.Qv`, `HenselSqrt.W_pow_le_Qv`).

The paper prices this step at time `O(d³ B²_bit)` and space `O(d² B_bit)`; the space here is
`Θ(d B_bit)`, inside the paper's bound but not of the form `C d² B_bit` for the one constant
`C ≥ 1` of §2.1 — `docs/DEVIATIONS.md` (gamma-space) records this, and both counts are absorbed
by the bounds of `detB_sqrtC`. -/
theorem detB_gamListC (F : FormField) (hF : F.Hyp) (N M : ℕ) (hM : 1 ≤ M)
    (hc : ∀ i ≤ F.d, |F.c i| ≤ 2 * (M : ℤ)) (m : ℕ) (ab : Fin m → ℤ × ℤ)
    (hab : ∀ ν, 1 ≤ (ab ν).1 ∧ (ab ν).1 ≤ N ∧ 1 ≤ (ab ν).2 ∧ (ab ν).2 ≤ N) :
    DetB (prim.gamC F.cd F.flist (List.ofFn ab)) (F.Γlist ab)
      (100 * (prim.C * F.d ^ 3 * FormField.Bbit F.d M N m ^ 2))
      ((8 * F.d + 3) * (5 * FormField.Bbit F.d M N m + 3) + 7 +
        prim.C * (5 * FormField.Bbit F.d M N m + 2)) := by
  have hN := pairs_N hab
  set d := F.d with hd
  set B := FormField.Bbit d M N m with hBdef
  set Q := Qv d M N m with hQdef
  have hd3 : 3 ≤ d := hF.2.2.2.1
  have hBQ : B = Nat.clog 2 Q := Bbit_eq_clog (by omega) hM hN
  have hQ1 : 1 ≤ Q := Qv_pos (by omega) hM hN
  have hQB : Q ≤ 2 ^ B := hBQ ▸ le_two_pow_clog Q
  have hQ3 : Q ≤ Q ^ 3 := Nat.le_self_pow (by norm_num) Q
  obtain ⟨hX2, hXM, hdX, -⟩ := X_ge (d := d) (by omega) hM
  have hAQ := A_le_Qv (N := N) (m := m) hN (by omega : 1 ≤ d) hM
  have hXQ : 2 * d * M ≤ Q := (Nat.le_self_pow (by positivity) _).trans hAQ
  have hB3 : 3 ≤ B := by
    by_contra h
    have : 2 ^ B ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 6 ≤ 2 * d * M := by nlinarith
    omega
  -- the coefficients of `f̃`
  set H := (2 * M) ^ d with hH
  have hH1 : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  have h8M : 8 * M ^ 2 ≤ H := by
    have hMM : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hM (by norm_num)
    calc 8 * M ^ 2 ≤ (2 * M) ^ 3 := by nlinarith
      _ ≤ H := Nat.pow_le_pow_right (by omega) hd3
  have h2HQ : 2 * H ≤ Q := by
    refine le_trans ?_ hAQ
    rw [hH]
    calc 2 * (2 * M) ^ d ≤ 2 * d * M * (2 * d * M) ^ d :=
          Nat.mul_le_mul hX2 (Nat.pow_le_pow_left hXM d)
      _ = (2 * d * M) ^ (d + 1) := by rw [pow_succ]; ring
      _ ≤ (2 * d * M) ^ (4 * d ^ 3) := Nat.pow_le_pow_right (by omega) (by
            obtain ⟨k, hk⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
            rw [hk]; nlinarith [sq_nonneg k])
  have hflen : F.flist.length = d := by simp [FormField.flist, hd]
  have hfH : ∀ c ∈ F.flist, c.natAbs ≤ H := by
    intro c hc'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc'
    exact F.cb_ftil hM hc i
  -- the bound on the pairs, and the growth of one update
  set Nq := if m = 0 then 0 else N with hNq
  set V := H * (2 * M * Nq + 1) with hVdef
  have hHV : H ≤ V := by rw [hVdef]; exact Nat.le_mul_of_pos_right H (by omega)
  have hV1 : 1 ≤ V := le_trans hH1 hHV
  have hWQ : (2 * N * H) ^ m ≤ Q := W_pow_le_Qv (by omega) hM
  have hGW : 1 ≤ m → 2 * V * (1 + V) ≤ (2 * N * H) ^ 3 := fun hm1 => by
    have hN1 : 1 ≤ N := by
      rcases hN with h | h
      · omega
      · exact h
    have hNq' : Nq = N := by rw [hNq, ite_eq_right (by omega)]
    rw [hVdef, hNq']
    exact growth_le_cube hM hN1 h8M
  have hWQ3 : 1 ≤ m → (2 * N * H) ^ 3 ≤ Q ^ 3 := fun hm1 =>
    Nat.pow_le_pow_left (le_trans (Nat.le_self_pow (by omega) _) hWQ) 3
  have hGmQ : (2 * V * (1 + V)) ^ m ≤ Q ^ 3 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · rw [pow_zero]; exact Nat.one_le_pow 3 Q hQ1
    · calc (2 * V * (1 + V)) ^ m ≤ ((2 * N * H) ^ 3) ^ m := Nat.pow_le_pow_left (hGW hm1) m
        _ = ((2 * N * H) ^ m) ^ 3 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 m]
        _ ≤ Q ^ 3 := Nat.pow_le_pow_left hWQ 3
  have h2VG : 2 * V ≤ 2 * V * (1 + V) := Nat.le_mul_of_pos_right _ (by omega)
  have h2VQ : 2 * V ≤ Q ^ 3 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · have hVH : V = H := by rw [hVdef, hNq, ite_eq_left rfl]; ring
      rw [hVH]
      exact le_trans h2HQ hQ3
    · exact le_trans h2VG (le_trans (hGW hm1) (hWQ3 hm1))
  have hmB : m ≤ B := by
    rcases Nat.eq_zero_or_pos m with rfl | hm1
    · omega
    · have hN1 : 1 ≤ N := by
        rcases hN with h | h
        · omega
        · exact h
      have h2W : 2 ≤ 2 * N * H := by nlinarith
      have h2 : (2 : ℕ) ^ m ≤ 2 ^ B :=
        le_trans (le_trans (Nat.pow_le_pow_left h2W m) hWQ) hQB
      exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  -- the bit budget
  set E := 5 * B + 2 with hE
  set A1 := d * (H + 1) with hA1
  have hcube : d ^ 3 * (1 + H) ^ 2 ≤ Q := by
    rw [hH, hQdef]; exact d_cube_one_add_H_sq_le hN (by omega) hM
  have hA1Q : 2 * A1 ≤ Q := by
    refine le_trans ?_ hcube
    have h2d : 2 * d ≤ d ^ 3 := by
      obtain ⟨k, hk⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
      rw [hk]; nlinarith [sq_nonneg k]
    rw [hA1]
    calc 2 * (d * (H + 1)) = 2 * d * (H + 1) := by ring
      _ ≤ d ^ 3 * (1 + H) ^ 2 := Nat.mul_le_mul h2d (by nlinarith [sq_nonneg H])
  set h := Nat.size (2 * A1) with hhdef
  set s := Nat.size (2 * V) with hsdef
  have hh1 : 1 ≤ h := Nat.size_pos.2 (by rw [hA1]; nlinarith)
  have hs1 : 1 ≤ s := Nat.size_pos.2 (by omega)
  have hhB : h ≤ B + 1 := Nat.size_le.2 (lt_of_le_of_lt (le_trans hA1Q hQB)
    (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have hsB : s ≤ 3 * B + 1 := Nat.size_le.2 (by
    refine lt_of_le_of_lt (le_trans h2VQ (Nat.pow_le_pow_left hQB 3)) ?_
    rw [← pow_mul, Nat.mul_comm]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hms : m * s ≤ 4 * B := by
    obtain ⟨s', hs'⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    have h2sV : 2 ^ s' ≤ 2 * V := Nat.lt_size.1 (show s' < s by omega)
    have hpow : (2 : ℕ) ^ (s' * m) ≤ 2 ^ (3 * B) := by
      calc (2 : ℕ) ^ (s' * m) = (2 ^ s') ^ m := by rw [pow_mul]
        _ ≤ (2 * V) ^ m := Nat.pow_le_pow_left h2sV m
        _ ≤ (2 * V * (1 + V)) ^ m := Nat.pow_le_pow_left h2VG m
        _ ≤ Q ^ 3 := hGmQ
        _ ≤ (2 ^ B) ^ 3 := Nat.pow_le_pow_left hQB 3
        _ = 2 ^ (3 * B) := by rw [← pow_mul, Nat.mul_comm]
    have h1 : s' * m ≤ 3 * B := (Nat.pow_le_pow_iff_right (by norm_num)).1 hpow
    have h2 : m * s = s' * m + m := by rw [hs']; ring
    omega
  have hHh : 2 * (d * (H + 1)) < 2 ^ h := by rw [hhdef, hA1]; exact Nat.lt_size_self _
  have hVs : 2 * V < 2 ^ s := by rw [hsdef]; exact Nat.lt_size_self _
  clear_value d B Q H Nq V E A1 h s
  -- the stored leading coefficient and the pairs
  have hcd2M : F.cd.natAbs ≤ 2 * M := by
    have h := hc d le_rfl
    rw [hd, ← Int.natCast_natAbs] at h
    show (F.c F.d).natAbs ≤ 2 * M
    omega
  have h2MH : 2 * M ≤ H := by
    rw [hH]
    calc 2 * M = (2 * M) ^ 1 := by ring
      _ ≤ (2 * M) ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  have hcdV : F.cd.natAbs ≤ V := le_trans hcd2M (le_trans h2MH hHV)
  have hablen : (List.ofFn ab).length = m := by simp
  have hab' : ∀ uv ∈ List.ofFn ab, uv.1.natAbs ≤ V ∧ uv.2.natAbs ≤ V ∧
      (F.cd * uv.1).natAbs ≤ V := by
    intro uv huv
    simp only [List.mem_ofFn] at huv
    obtain ⟨ν, rfl⟩ := huv
    have hm1 : 1 ≤ m := ν.pos
    have hNq' : Nq = N := by rw [hNq, ite_eq_right (by omega)]
    obtain ⟨h1, h2, h3, h4⟩ := hab ν
    have ha : (ab ν).1.natAbs ≤ N := by omega
    have hb : (ab ν).2.natAbs ≤ N := by omega
    have hNV : N ≤ V := by
      rw [hVdef, hNq']
      calc N ≤ 2 * M * N := Nat.le_mul_of_pos_left N (by omega)
        _ ≤ 2 * M * N + 1 := Nat.le_succ _
        _ ≤ H * (2 * M * N + 1) := Nat.le_mul_of_pos_left _ (by omega)
    refine ⟨le_trans ha hNV, le_trans hb hNV, ?_⟩
    rw [Int.natAbs_mul, hVdef, hNq']
    calc F.cd.natAbs * (ab ν).1.natAbs ≤ 2 * M * N := Nat.mul_le_mul hcd2M ha
      _ ≤ 2 * M * N + 1 := Nat.le_succ _
      _ ≤ H * (2 * M * N + 1) := Nat.le_mul_of_pos_left _ (by omega)
  -- the bit bound for every integer handled
  have hAE : d * (d * (H + 1)) ^ 2 * (1 + H) ^ (2 * d) *
      (2 * V * (1 + V)) ^ (List.ofFn ab).length < 2 ^ E := by
    rw [hablen]
    have hpowQ : (1 + H) ^ (2 * d) ≤ Q := by
      rw [hH, hQdef]; exact one_add_H_pow_le hN (by omega) hM
    have hAQ2 : d * (d * (H + 1)) ^ 2 * (1 + H) ^ (2 * d) ≤ Q ^ 2 := by
      have e : d * (d * (H + 1)) ^ 2 * (1 + H) ^ (2 * d)
          = d ^ 3 * (1 + H) ^ 2 * (1 + H) ^ (2 * d) := by ring
      rw [e, sq (a := Q)]
      exact Nat.mul_le_mul hcube hpowQ
    calc d * (d * (H + 1)) ^ 2 * (1 + H) ^ (2 * d) * (2 * V * (1 + V)) ^ m ≤ Q ^ 2 * Q ^ 3 :=
          Nat.mul_le_mul hAQ2 hGmQ
      _ = Q ^ 5 := by ring
      _ ≤ (2 ^ B) ^ 5 := Nat.pow_le_pow_left hQB 5
      _ = 2 ^ (5 * B) := by rw [← pow_mul, Nat.mul_comm]
      _ < 2 ^ E := Nat.pow_lt_pow_right (by norm_num) (by omega)
  -- the schedule
  have key := prim.detB_gamC (d := d) (h := h) (s := s) (E := E) (H := H) (V := V)
    (by omega) hh1 (by omega) hs1 (by omega) hH1 hHV hHh hVs hfH hflen hcdV hab' hAE
  rw [hablen] at key
  refine (key.of_eq (F.gamV_ofFn ab)).mono ?_ (le_of_eq (by rw [hE]))
  refine le_trans (le_of_eq ?_) (gam_time_numeric prim.C d B h s m hd3 hB3 hhB hms hmB)
  rw [hE]

end Primitives

end IntegerFactorization
