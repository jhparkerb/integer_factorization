module

public import IntegerFactorization.Sec6.ZPolyInt
public import IntegerFactorization.Sec5.Lemma52Bounds
import IntegerFactorization.AuditAttr

@[expose] public section

/-!
# `Γ̃(X)` in `ℤ[X]/(f̃_ι)`, computed sequentially (PDF p. 44)

The first step of the algorithm of Lemma 5.2 (PDF p. 44, proof): "compute `Γ̃(X)` sequentially in
`ℤ[X]/(f̃_ι)` … Each linear-factor update multiplies `O(d)` coefficients of `O(B_bit)` bits by
`O(ln N + d ln M)`-bit integers, taking total time `O(d³B²_bit)` and space `O(d²B_bit)`", for
`Γ̃(X) = f̃′(X)² ∏_ν (c_d a_ν − b_ν X)` (`FormField.Γpoly`).

The computation is the paper's: `f̃′` from the stored coefficients of `f̃` (`derivC`), `f̃′² mod f̃`
(`zMulZC`, `zRemZC` of `Sec6/ZPolyInt.lean`, the same arithmetic the final test of the lemma
uses), then one update per pair `(a_ν, b_ν)` (`gamPassC`): the product `c_d a_ν` from the stored
leading coefficient `c_d`, the product by the two-term `c_d a_ν − b_ν X` (`linMulC`), and one
reduction by the monic `f̃` (`redStepC`). The result is the list of `d` coefficients of
`Γ̃(X) mod f̃` (`FormField.Γlist`). Nothing an arithmetic primitive receives is formed outside a
charge: `c_d a_ν` is charged in the pass that uses it, and the pairs themselves are the lemma's
input.

The count is the paper's as well, and needs both deviations of `docs/DEVIATIONS.md`: the `O(d)`
products of an `O(B_bit)`-bit coefficient by an `O(ln N + d ln M)`-bit integer are charged
`DetPrimitives.mul`'s unbalanced bound (t) — `Primitives.detB_mul_unbal` — and the `O(d)` long
additions and subtractions per update, which the paper's count leaves unpriced, are charged
`DetPrimitives.add`'s linear bound (u) — `Primitives.detB_add_lin`, `Primitives.detB_subC_lin`.
Every integer the schedule handles is below `2^E` for `E = 5 B_bit + 2` (`Q⁵ ≤ 2^{5B_bit}`,
`Primitives.detB_gamListC`), so one bit bound serves the whole computation and every pass is
charged the same `Primitives.gamPassC` cost — the uniform `DetB.iterate_mem` suffices, and no
index-dependent pass charge is needed.

What is proved is `Primitives.detB_gamC`, instantiated in `Primitives.detB_gamListC`: time
`≤ 100 C d³ B²_bit` and space `≤ (8d+3)(5 B_bit + 3) + 7 + C (5 B_bit + 2)`, against the
`O(d³B²_bit)` and `O(d²B_bit)` the paper states for this step. The space is the honest cost of
holding `d` coefficients of `O(B_bit)` bits plus the two working lists; it is inside the paper's
asymptotic class — `Θ(d B_bit)`, below `O(d² B_bit)` — but above the single-constant reading
`C · d² · B_bit` of `O(d²B_bit)` at `C = 1, d = 3` (`docs/DEVIATIONS.md` (gamma-space)). Both sit
far inside
the bounds of `Primitives.detB_sqrtC`, which do not change.
-/

namespace IntegerFactorization

open Polynomial FlPoly ZPoly
open scoped _root_.IntegerFactorization.Comp

namespace ZPoly

local notation "tz" => toPolyR ℤ

/-! ### Lists paired entrywise -/

theorem length_zipV (g : ℤ → ℤ → ℤ) : ∀ a b : List ℤ,
    (zipV g a b).length = max a.length b.length
  | [], b => by simp [zipV]
  | _ :: a, [] => by simp [zipV]
  | _ :: a, _ :: b => by
    simp only [zipV, List.length_cons, length_zipV g a b]
    omega

theorem getD_zipV (g : ℤ → ℤ → ℤ) : ∀ (a b : List ℤ), a.length = b.length →
    ∀ j, j < a.length → (zipV g a b).getD j 0 = g (a.getD j 0) (b.getD j 0)
  | [], [], _, j, hj => by simp at hj
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | x :: a, y :: b, h, 0, _ => by simp [zipV]
  | x :: a, y :: b, h, j + 1, hj => by
    simp only [zipV, List.getD_cons_succ]
    exact getD_zipV g a b (by simpa using h) j (by simpa using hj)

theorem tz_cons_zero (l : List ℤ) : tz (0 :: l) = X * tz l := by simp

/-! ### The monic `X^{|fl|} + fl` -/

theorem degree_fZ (fl : List ℤ) : (fZ fl).degree = fl.length := by
  rw [fZ, degree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_toPolyR_lt fl),
    degree_X_pow]

theorem coeff_fZ (fl : List ℤ) (i : ℕ) :
    (fZ fl).coeff i = fl.getD i 0 + (if i = fl.length then 1 else 0) := by
  rw [fZ, coeff_add, coeff_X_pow, coeff_toPolyR, Int.cast_id, add_comm]

theorem getD_map_range {f : ℕ → ℤ} {n j : ℕ} (hj : j < n) :
    (((List.range n).map f).getD j 0) = f j := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj)]
  simp

/-- **`P %ₘ f` may replace `P` in a product**: the one fact the sequential schedule of p. 44
needs (each update reduces by `f̃` before the next). -/
theorem mul_modByMonic_left {f : ℤ[X]} (hf : f.Monic) (a b : ℤ[X]) :
    ((a %ₘ f) * b) %ₘ f = (a * b) %ₘ f := by
  refine modByMonic_eq_of_dvd_sub hf ⟨-((a /ₘ f) * b), ?_⟩
  have e : a %ₘ f + f * (a /ₘ f) = a := modByMonic_add_div a f
  have e2 : a %ₘ f - a = -(f * (a /ₘ f)) := by linear_combination e
  calc (a %ₘ f) * b - a * b = (a %ₘ f - a) * b := by ring
    _ = f * -((a /ₘ f) * b) := by rw [e2]; ring

/-! ### The values of the steps -/

/-- The value of `linMulC`: `(u − v X) · r` as a list, `u r + X ((−v) r)`. -/
def linMulV (u v : ℤ) (r : List ℤ) : List ℤ :=
  zipV (· + ·) (r.map (u * ·)) (0 :: r.map ((-v) * ·))

/-- The value of `redStepC`: one reduction of `p` by the monic `X^{|fl|} + fl`. -/
def redStepV (fl p : List ℤ) : List ℤ :=
  zipV (fun s c => s - p.getLastD 0 * c) p.dropLast fl

/-- The value of `gamPassC`: one linear-factor update of `Γ̃` in `ℤ[X]/(X^{|fl|} + fl)`. -/
def gamPassV (fl : List ℤ) (uv : ℤ × ℤ) (r : List ℤ) : List ℤ :=
  redStepV fl (linMulV uv.1 uv.2 r)

/-- The `j`-th coefficient of the monic `X^{|fl|} + fl`, read off the stored list and the known
leading `1`: uncharged (`docs/costs.md` §A). -/
def coeffsFZ (fl : List ℤ) : List ℤ :=
  (List.range fl.length).map (fun j => if j + 1 = fl.length then 1 else fl.getD (j + 1) 0)

/-- The value of `derivC`: the `|fl|` coefficients of the derivative of the monic
`X^{|fl|} + fl`. -/
def derivV (fl : List ℤ) : List ℤ :=
  zipV (· * ·) ((List.range fl.length).map (fun j : ℕ => ((j : ℤ) + 1))) (coeffsFZ fl)

/-- The value of `gamC`: `f̃′² mod f̃`, then one update per pair. -/
def gamV (fl : List ℤ) (ab : List (ℤ × ℤ)) : List ℤ :=
  ab.foldl (fun r uv => gamPassV fl uv r)
    (pad (remZV fl (mulZV (derivV fl) (derivV fl))) fl.length)

theorem length_linMulV (u v : ℤ) (r : List ℤ) : (linMulV u v r).length = r.length + 1 := by
  simp only [linMulV, length_zipV, List.length_map, List.length_cons]
  omega

theorem length_redStepV (fl p : List ℤ) (h : fl.length + 1 = p.length) :
    (redStepV fl p).length = fl.length := by
  simp only [redStepV, length_zipV, List.length_dropLast]
  omega

theorem length_gamPassV (fl : List ℤ) (uv : ℤ × ℤ) {r : List ℤ} (h : r.length = fl.length) :
    (gamPassV fl uv r).length = fl.length :=
  length_redStepV fl _ (by rw [length_linMulV, h])

theorem length_coeffsFZ (fl : List ℤ) : (coeffsFZ fl).length = fl.length := by
  simp [coeffsFZ]

theorem length_derivV (fl : List ℤ) : (derivV fl).length = fl.length := by
  simp [derivV, length_zipV, length_coeffsFZ]

theorem tz_linMulV (u v : ℤ) (r : List ℤ) :
    tz (linMulV u v r) = (C u - C v * X) * tz r := by
  rw [linMulV, tz_zipV_add, tz_cons_zero, tz_map_mul, tz_map_mul, map_neg]
  ring

theorem tz_redStepV {fl p : List ℤ} (h : fl.length + 1 = p.length) :
    tz (redStepV fl p) = tz p - C (p.getLastD 0) * fZ fl := by
  obtain ⟨q, y, rfl⟩ : ∃ q y, p = q ++ [y] := by
    rcases p.eq_nil_or_concat with rfl | ⟨q, y, rfl⟩
    · simp at h
    · exact ⟨q, y, by simp⟩
  have hlen : q.length = fl.length := by simp at h; omega
  have hy : (q ++ [y]).getLastD 0 = y := by simp
  have hd : (q ++ [y]).dropLast = q := by simp
  rw [redStepV, hy, hd, tz_zipV_sub _ _ _ (by omega), toPolyR_int_append_single, fZ, hlen]
  ring

theorem tz_gamPassV {fl r : List ℤ} (uv : ℤ × ℤ) (h : r.length = fl.length) :
    tz (gamPassV fl uv r) = ((C uv.1 - C uv.2 * X) * tz r) %ₘ fZ fl := by
  have hl : fl.length + 1 = (linMulV uv.1 uv.2 r).length := by rw [length_linMulV, h]
  have hdeg : (tz (gamPassV fl uv r)).degree < (fZ fl).degree := by
    rw [degree_fZ]
    exact lt_of_lt_of_le (degree_toPolyR_lt _) (by rw [length_gamPassV fl uv h])
  have hk : tz (gamPassV fl uv r) = (C uv.1 - C uv.2 * X) * tz r -
      C ((linMulV uv.1 uv.2 r).getLastD 0) * fZ fl := by
    rw [gamPassV, tz_redStepV hl, tz_linMulV]
  rw [show (C uv.1 - C uv.2 * X) * tz r = tz (gamPassV fl uv r) +
      C ((linMulV uv.1 uv.2 r).getLastD 0) * fZ fl by rw [hk]; ring,
    add_modByMonic, mul_self_modByMonic (fZ_monic fl), add_zero,
    (modByMonic_eq_self_iff (fZ_monic fl)).2 hdeg]

theorem tz_derivV (fl : List ℤ) : tz (derivV fl) = derivative (fZ fl) := by
  ext j
  rw [coeff_toPolyR, Int.cast_id, coeff_derivative]
  by_cases hj : j < fl.length
  · rw [derivV, getD_zipV _ _ _ (by simp [length_coeffsFZ]) j (by simpa using hj),
      getD_map_range hj, coeffsFZ, getD_map_range hj, coeff_fZ]
    split_ifs with h
    · rw [List.getD_eq_default _ _ (by omega)]; ring
    · ring
  · rw [List.getD_eq_default _ _ (by rw [length_derivV]; omega), coeff_fZ,
      List.getD_eq_default _ _ (by omega)]
    split_ifs
    · exfalso; omega
    · simp

/-! ### The value of the loop -/

theorem length_gamV_foldl (fl : List ℤ) :
    ∀ (ab : List (ℤ × ℤ)) (r : List ℤ), r.length = fl.length →
      (ab.foldl (fun r uv => gamPassV fl uv r) r).length = fl.length
  | [], r, hr => hr
  | uv :: ab, r, hr => by
    rw [List.foldl_cons]
    exact length_gamV_foldl fl ab _ (length_gamPassV fl uv hr)

theorem tz_gamV_foldl (fl : List ℤ) :
    ∀ (ab : List (ℤ × ℤ)) (r : List ℤ), r.length = fl.length →
      tz (ab.foldl (fun r uv => gamPassV fl uv r) r) =
        (tz r * (ab.map (fun uv => C uv.1 - C uv.2 * X)).prod) %ₘ fZ fl
  | [], r, hr => by
    simp only [List.foldl_nil, List.map_nil, List.prod_nil, mul_one]
    exact ((modByMonic_eq_self_iff (fZ_monic fl)).2 (by
      rw [degree_fZ]; exact lt_of_lt_of_le (degree_toPolyR_lt _) (by rw [hr]))).symm
  | uv :: ab, r, hr => by
    rw [List.foldl_cons, tz_gamV_foldl fl ab _ (length_gamPassV fl uv hr), tz_gamPassV uv hr,
      List.map_cons, List.prod_cons, mul_modByMonic_left (fZ_monic fl)]
    congr 1
    ring

theorem length_gamV (fl : List ℤ) (ab : List (ℤ × ℤ)) : (gamV fl ab).length = fl.length :=
  length_gamV_foldl fl ab _ (by
    rw [length_pad]
    exact max_eq_right (remZV_spec fl _).1)

theorem tz_gamV (fl : List ℤ) (ab : List (ℤ × ℤ)) :
    tz (gamV fl ab) =
      (derivative (fZ fl) ^ 2 * (ab.map (fun uv => C uv.1 - C uv.2 * X)).prod) %ₘ fZ fl := by
  have hr0 : (pad (remZV fl (mulZV (derivV fl) (derivV fl))) fl.length).length = fl.length := by
    rw [length_pad]; exact max_eq_right (remZV_spec fl _).1
  rw [gamV, tz_gamV_foldl fl ab _ hr0, toPolyR_pad, remZV_eq_modByMonic,
    (mulZV_spec _ _).1, tz_derivV, ← sq, mul_modByMonic_left (fZ_monic fl)]

/-- A list of `n` entries is the list of the `n` lower coefficients of the polynomial it
reads as. -/
theorem range_map_coeff_eq {l : List ℤ} {n : ℕ} (h : l.length = n) :
    (List.range n).map (tz l).coeff = l := by
  refine List.ext_getElem (by simp [h]) fun j h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range, coeff_toPolyR, Int.cast_id,
    List.getD_eq_getElem _ _ h2]

/-! ### The sizes the steps handle -/

theorem natAbs_map_mul {u : ℤ} {r : List ℤ} {A V : ℕ} (hu : u.natAbs ≤ V)
    (hr : ∀ y ∈ r, y.natAbs ≤ A) : ∀ z ∈ r.map (u * ·), z.natAbs ≤ V * A := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hu (hr y hy)

/-- The product by `u − v X` doubles the coefficient bound and multiplies it by `V`. -/
theorem natAbs_linMulV {u v : ℤ} {r : List ℤ} {A V : ℕ} (hu : u.natAbs ≤ V) (hv : v.natAbs ≤ V)
    (hr : ∀ y ∈ r, y.natAbs ≤ A) : ∀ z ∈ linMulV u v r, z.natAbs ≤ 2 * (V * A) := by
  have h1 := natAbs_map_mul hu hr
  have h2 : ∀ z ∈ (0 : ℤ) :: r.map ((-v) * ·), z.natAbs ≤ V * A := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · simp
    · exact natAbs_map_mul (by rwa [Int.natAbs_neg]) hr z hz
  unfold linMulV
  exact mem_zipV (fun x hx y hy => by
      have h3 := Int.natAbs_add_le x y
      have h4 := h1 x hx
      have h5 := h2 y hy
      omega)
    (fun x hx => (h1 x hx).trans (by omega)) (fun y hy => (h2 y hy).trans (by omega))

/-- One reduction by the monic `X^{|fl|} + fl` multiplies the coefficient bound by `1 + V`. -/
theorem natAbs_redStepV {fl p : List ℤ} {A V : ℕ} (hA : 1 ≤ A) (hfl : ∀ c ∈ fl, c.natAbs ≤ V)
    (hp : ∀ y ∈ p, y.natAbs ≤ A) : ∀ z ∈ redStepV fl p, z.natAbs ≤ A * (1 + V) := by
  have ht : (p.getLastD 0).natAbs ≤ A := by
    rcases p.eq_nil_or_concat with rfl | ⟨q, y, rfl⟩
    · simp
    · rw [show (q.concat y).getLastD 0 = y by simp]
      exact hp y (by simp)
  unfold redStepV
  refine mem_zipV (fun x hx c hc => ?_) (fun x hx => ?_) (fun c hc => ?_)
  · have h1 : ((p.getLastD 0) * c).natAbs ≤ A * V := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul ht (hfl c hc)
    have h2 := Int.natAbs_sub_le x ((p.getLastD 0) * c)
    have h3 := hp x (List.mem_of_mem_dropLast hx)
    have h4 : A * (1 + V) = A + A * V := by ring
    omega
  · have := hp x (List.mem_of_mem_dropLast hx); nlinarith
  · have := hfl c hc; nlinarith

/-- **One linear-factor update multiplies the coefficient bound by `2 V (1 + V)`.** -/
theorem natAbs_gamPassV {fl r : List ℤ} {uv : ℤ × ℤ} {A V : ℕ} (hA : 1 ≤ A) (hV : 1 ≤ V)
    (hu : uv.1.natAbs ≤ V) (hv : uv.2.natAbs ≤ V) (hfl : ∀ c ∈ fl, c.natAbs ≤ V)
    (hr : ∀ y ∈ r, y.natAbs ≤ A) :
    ∀ z ∈ gamPassV fl uv r, z.natAbs ≤ A * (2 * V * (1 + V)) := by
  intro z hz
  have h := natAbs_redStepV (A := 2 * (V * A)) (by nlinarith) hfl
    (natAbs_linMulV hu hv hr) z hz
  calc z.natAbs ≤ 2 * (V * A) * (1 + V) := h
    _ = A * (2 * V * (1 + V)) := by ring

theorem natAbs_pad {l : List ℤ} {A k : ℕ} (hl : ∀ y ∈ l, y.natAbs ≤ A) :
    ∀ y ∈ pad l k, y.natAbs ≤ A := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact hl y hy
  · rw [List.eq_of_mem_replicate hy]; simp

theorem natAbs_coeffsFZ {fl : List ℤ} {V : ℕ} (hfl : ∀ c ∈ fl, c.natAbs ≤ V) :
    ∀ y ∈ coeffsFZ fl, y.natAbs ≤ V + 1 := by
  intro y hy
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 hy
  have h1 : (fl.getD (j + 1) 0).natAbs ≤ V := by
    by_cases hj : j + 1 < fl.length
    · rw [List.getD_eq_getElem _ _ hj]; exact hfl _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  split_ifs
  · simp
  · omega

theorem natAbs_derivV {fl : List ℤ} {V : ℕ} (hfl : ∀ c ∈ fl, c.natAbs ≤ V) :
    ∀ y ∈ derivV fl, y.natAbs ≤ fl.length * (V + 1) := by
  have h1 : ∀ x ∈ (List.range fl.length).map (fun j : ℕ => ((j : ℤ) + 1)),
      x.natAbs ≤ fl.length := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
    have : j < fl.length := List.mem_range.1 hj
    omega
  have h2 := natAbs_coeffsFZ hfl
  unfold derivV
  refine mem_zipV (fun x hx c hc => ?_) (fun x hx => ?_) (fun c hc => ?_)
  · rw [Int.natAbs_mul]; exact Nat.mul_le_mul (h1 x hx) (h2 c hc)
  · have := h1 x hx; nlinarith
  · have := h2 c hc
    have : 1 ≤ fl.length := by
      rcases Nat.eq_zero_or_pos fl.length with h | h
      · rw [List.eq_nil_of_length_eq_zero h] at hc; simp [coeffsFZ] at hc
      · exact h
    nlinarith

end ZPoly

namespace HenselSqrt

/-- **Entries of the schoolbook product over `ℤ`** (also used by the final test,
`Primitives.detB_finalC`). -/
theorem mulZV_bound {A : ℕ} {b : List ℤ} (hb : ∀ y ∈ b, y.natAbs ≤ A) :
    ∀ {a : List ℤ}, (∀ x ∈ a, x.natAbs ≤ A) → ∀ z ∈ mulZV a b, z.natAbs ≤ a.length * A ^ 2
  | [], _ => by simp [mulZV]
  | x :: a, ha => by
    have e : mulZV (x :: a) b = mulZPassV b x (mulZV a b) := foldl_reverse_cons _ _ _ _
    rw [e]
    have hx : x.natAbs ≤ A := ha x (by simp)
    have hxb : ∀ u ∈ b.map (x * ·), u.natAbs ≤ A ^ 2 := by
      intro u hu
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
      rw [Int.natAbs_mul, sq]
      exact Nat.mul_le_mul hx (hb y hy)
    have hr0 : ∀ v ∈ (0 : ℤ) :: mulZV a b, v.natAbs ≤ a.length * A ^ 2 := by
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · simp
      · exact mulZV_bound hb (fun y hy => ha y (by simp [hy])) v hv
    simp only [List.length_cons]
    unfold mulZPassV
    exact mem_zipV (fun u hu v hv => by
        have h1 := Int.natAbs_add_le u v
        have h2 := hxb u hu
        have h3 := hr0 v hv
        rw [add_mul, one_mul]; omega)
      (fun u hu => (hxb u hu).trans (by rw [add_mul, one_mul]; omega))
      (fun v hv => (hr0 v hv).trans (by rw [add_mul, one_mul]; omega))

theorem cb_toPolyR {h : ℕ} {l : List ℤ} (hl : ∀ a ∈ l, a.natAbs ≤ h) : CB h (toPolyR ℤ l) := by
  intro j
  rw [coeff_toPolyR, Int.cast_id]
  by_cases hj : j < l.length
  · rw [List.getD_eq_getElem _ _ hj]; exact hl _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by omega)]; simp

theorem entries_of_cb {h : ℕ} {l : List ℤ} (hl : CB h (toPolyR ℤ l)) : ∀ a ∈ l, a.natAbs ≤ h := by
  intro a ha
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have := hl j
  rwa [coeff_toPolyR, Int.cast_id, List.getD_eq_getElem _ _ hj] at this

end HenselSqrt

open HenselSqrt

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-! ### The steps of the schedule -/

/-- **The product by the linear factor `u − v X`** (`u = c_d a_ν`, `v = b_ν`): the `|r|` products
`u y`, the `|r|` products `(−v) y`, and the `|r| + 1` long additions of `u r + X ((−v) r)`. -/
noncomputable def linMulC (u v : ℤ) (r : List ℤ) : Comp (List ℤ) :=
  flMapC (fun y => (prim.mul u y).run) r >>=ᶜ fun p =>
  flMapC (fun y => (prim.mul (-v) y).run) r >>=ᶜ fun q =>
  flZipC (fun x y => (prim.add x y).run) p (0 :: q)

/-- **One reduction by the monic `X^{|fl|} + fl`** of a list of `|fl| + 1` entries: `|fl|` steps
`s − t c` (`subMulC`) on the top entry `t`. -/
@[glue_allow List.dropLast rMove, glue_allow List.getLastD rMove]
noncomputable def redStepC (fl p : List ℤ) : Comp (List ℤ) :=
  flZipC (prim.subMulC (p.getLastD 0)) p.dropLast fl

/-- **One linear-factor update of `Γ̃` in `ℤ[X]/(X^{|fl|} + fl)`** (PDF p. 44): the product
`u = c_d a_ν` of the pair's first entry by the stored leading coefficient `c_d`, then the product
by `u − b_ν X` and the reduction. -/
noncomputable def gamPassC (cd : ℤ) (fl : List ℤ) (uv : ℤ × ℤ) (r : List ℤ) : Comp (List ℤ) :=
  (prim.mul cd uv.1).run >>=ᶜ fun u => prim.linMulC u uv.2 r >>=ᶜ prim.redStepC fl

/-- **`f̃′` from the stored `f̃`**: the `|fl|` products `(j + 1) · f̃_{j+1}` (the coefficients of
`f̃` are read off the stored list and the known leading `1`, uncharged, `docs/costs.md` §A). -/
@[glue_allow List.range rCount, glue_allow List.length rCount, glue_allow List.map rMove,
  glue_allow HAdd.hAdd@Int rIndex, glue_allow ZPoly.coeffsFZ rMove]
noncomputable def derivC (fl : List ℤ) : Comp (List ℤ) :=
  flZipC (fun k c => (prim.mul k c).run)
    ((List.range fl.length).map (fun j : ℕ => ((j : ℤ) + 1))) (ZPoly.coeffsFZ fl)

/-- **`Γ̃(X) mod f̃` computed sequentially** (PDF p. 44): `f̃′`, then `f̃′² mod f̃` by the product
and remainder of the final test (`zMulZC`, `zRemZC`), then one `gamPassC` per pair. -/
@[glue_allow ZPoly.pad rMove, glue_allow List.length rCount]
noncomputable def gamC (cd : ℤ) (fl : List ℤ) (ab : List (ℤ × ℤ)) : Comp (List ℤ) :=
  prim.derivC fl >>=ᶜ fun dl => prim.zMulZC dl dl >>=ᶜ fun sq =>
  prim.zRemZC fl sq >>=ᶜ fun r0 =>
  Comp.iterate (prim.gamPassC cd fl) ab (pad r0 fl.length)

/-! ### Costs -/

/-- **The product by `u − v X`**: `2|r|` unbalanced products (`E`-bit by `s`-bit) and `|r| + 1`
linear additions. -/
theorem detB_linMulC {u v : ℤ} {r : List ℤ} {d s E A V : ℕ} (hs : 1 ≤ s) (hsE : s ≤ E)
    (hV1 : 1 ≤ V) (hA1 : 1 ≤ A) (hVs : 2 * V < 2 ^ s)
    (hAE : A * (2 * V * (1 + V)) < 2 ^ E)
    (hu : u.natAbs ≤ V) (hv : v.natAbs ≤ V) (hr : ∀ y ∈ r, y.natAbs ≤ A) (hrd : r.length ≤ d) :
    DetB (prim.linMulC u v r) (linMulV u v r)
      (2 * (d * (prim.C * E * s)) + (d + 1) * (prim.C * E))
      ((3 * d + 2) * (E + 1) + 3 + prim.C * E) := by
  have hE : 1 ≤ E := le_trans hs hsE
  have hVs' : V < 2 ^ s := by omega
  have hVA : V * A ≤ A * (2 * V * (1 + V)) := by
    calc V * A = A * V := by ring
      _ ≤ A * (2 * V * (1 + V)) := Nat.mul_le_mul_left _ (by nlinarith)
  have hAA : A ≤ A * (2 * V * (1 + V)) := Nat.le_mul_of_pos_right _ (by nlinarith)
  have hvV : (-v).natAbs ≤ V := by rwa [Int.natAbs_neg]
  have hfu : Fits s u := fits_of_le hVs' hu
  have hfv : Fits s (-v) := fits_of_le hVs' hvV
  have hmul : ∀ w : ℤ, w.natAbs ≤ V → Fits s w → ∀ y ∈ r,
      DetB (prim.mul w y).run (w * y) (prim.C * E * s) (prim.C * E) ∧ Fits E (w * y) :=
    fun w hwV hw y hy => by
      have hfy : Fits E y := fits_of_le hAE ((hr y hy).trans hAA)
      refine ⟨(prim.detB_mul_unbal hs hE hw hfy).mono (le_of_eq (by ring))
        (Nat.mul_le_mul_left _ (max_le hsE le_rfl)), fits_of_le hAE ?_⟩
      rw [Int.natAbs_mul]
      exact le_trans (Nat.mul_le_mul hwV (hr y hy)) hVA
  have h1 := detB_flMapC (E := E) (g := (u * ·)) r (hmul u hu hfu)
  have h2 := detB_flMapC (E := E) (g := ((-v) * ·)) r (hmul (-v) hvV hfv)
  have e1 : ∀ x ∈ r.map (u * ·), x.natAbs ≤ V * A := natAbs_map_mul hu hr
  have e2 : ∀ y ∈ (0 : ℤ) :: r.map ((-v) * ·), y.natAbs ≤ V * A := by
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · simp
    · exact natAbs_map_mul hvV hr y hy
  have h3 := detB_flZipC (n := d + 1) (E := E) (f := fun x y => (prim.add x y).run)
    (g := (· + ·)) (a := r.map (u * ·)) (b := (0 : ℤ) :: r.map ((-v) * ·))
    (fun x hx y hy => by
      have hfx : Fits E x := fits_of_le hAE ((e1 x hx).trans hVA)
      have hfy : Fits E y := fits_of_le hAE ((e2 y hy).trans hVA)
      refine ⟨prim.detB_add_lin hE hfx hfy, fits_of_le hAE ?_⟩
      have k1 := Int.natAbs_add_le x y
      have k2 := e1 x hx
      have k3 := e2 y hy
      nlinarith)
    ⟨by simp; omega, by simp; omega⟩
  have b1 := bits_list_fits (E := E) (l := r.map (u * ·))
    (fun x hx => fits_of_le hAE ((e1 x hx).trans hVA))
  have b2 := bits_list_fits (E := E) (l := r.map ((-v) * ·))
    (fun y hy => fits_of_le hAE ((e2 y (List.mem_cons_of_mem _ hy)).trans hVA))
  simp only [List.length_map] at b1 b2 h1 h2 h3
  have q1 : (r.length + 1) * (E + 1) = r.length * (E + 1) + (E + 1) := by ring
  have q3 : (d + 1 + 1) * (E + 1) = d * (E + 1) + 2 * (E + 1) := by ring
  have q4 : (3 * d + 2) * (E + 1) = 3 * (d * (E + 1)) + 2 * (E + 1) := by ring
  have q5 : r.length * (E + 1) ≤ d * (E + 1) := Nat.mul_le_mul_right _ hrd
  have q6 : r.length * (prim.C * E * s) ≤ d * (prim.C * E * s) :=
    Nat.mul_le_mul_right _ hrd
  have hin : max ((r.length + 1) * (E + 1) + prim.C * E)
      (Sized.bits (List.map (fun x => -v * x) r) +
        ((d + 1 + 1) * (E + 1) + 1 + prim.C * E)) ≤
      2 * (d * (E + 1)) + 2 * (E + 1) + 2 + prim.C * E := max_le (by omega) (by omega)
  unfold linMulC linMulV
  refine (h1.bind (h2.bind h3)).mono (by omega) (max_le (by omega) ?_)
  calc Sized.bits (List.map (fun x => u * x) r) +
        max ((r.length + 1) * (E + 1) + prim.C * E)
          (Sized.bits (List.map (fun x => -v * x) r) +
            ((d + 1 + 1) * (E + 1) + 1 + prim.C * E))
      ≤ (r.length * (E + 1) + 1) + (2 * (d * (E + 1)) + 2 * (E + 1) + 2 + prim.C * E) :=
        Nat.add_le_add b1 hin
    _ ≤ (3 * d + 2) * (E + 1) + 3 + prim.C * E := by omega

/-- **One reduction by the monic `X^{|fl|} + fl`**: `|fl|` steps of one unbalanced product
(`E`-bit by `s`-bit) and one linear subtraction. -/
theorem detB_redStepC {fl p : List ℤ} {d s E A V : ℕ} (hs : 1 ≤ s) (hsE : s ≤ E)
    (hV1 : 1 ≤ V) (hA1 : 1 ≤ A) (hVs : 2 * V < 2 ^ s) (hAE : A * (1 + V) < 2 ^ E)
    (hfl : ∀ c ∈ fl, c.natAbs ≤ V) (hp : ∀ y ∈ p, y.natAbs ≤ A) (hfld : fl.length ≤ d)
    (hpd : p.length ≤ d + 1) :
    DetB (prim.redStepC fl p) (redStepV fl p) (d * (prim.C * E * s + prim.C * E))
      ((d + 1) * (E + 1) + 1 + (E + 1 + prim.C * E)) := by
  have hE : 1 ≤ E := le_trans hs hsE
  have hAA : A ≤ A * (1 + V) := Nat.le_mul_of_pos_right _ (by omega)
  have ht : (p.getLastD 0).natAbs ≤ A := by
    rcases p.eq_nil_or_concat with rfl | ⟨q, y, rfl⟩
    · simp
    · rw [show (q.concat y).getLastD 0 = y by simp]
      exact hp y (by simp)
  have hft : Fits E (p.getLastD 0) := fits_of_le hAE (ht.trans hAA)
  have hAV : A * (1 + V) = A + A * V := by ring
  have hstep : ∀ x ∈ p.dropLast, ∀ c ∈ fl,
      DetB (prim.subMulC (p.getLastD 0) x c) (x - p.getLastD 0 * c)
        (prim.C * E * s + prim.C * E) (E + 1 + prim.C * E) ∧
      Fits E (x - p.getLastD 0 * c) := by
    intro x hx c hc
    have hxA : x.natAbs ≤ A := hp x (List.mem_of_mem_dropLast hx)
    have hcV : c.natAbs ≤ V := hfl c hc
    have htc : (p.getLastD 0 * c).natAbs ≤ A * V := by
      rw [Int.natAbs_mul]; exact Nat.mul_le_mul ht hcV
    refine ⟨prim.detB_subMulC_unbal hE hs hsE hft (fits_of_le hAE (hxA.trans hAA))
      (fits_of_le (show V < 2 ^ s by omega) hcV) (fits_of_le hAE (by omega)),
      fits_of_le hAE ?_⟩
    have := Int.natAbs_sub_le x (p.getLastD 0 * c)
    omega
  unfold redStepC redStepV
  exact detB_flZipC (n := d) (E := E) (f := prim.subMulC (p.getLastD 0))
    (g := fun x c => x - p.getLastD 0 * c) hstep
    ⟨by rw [List.length_dropLast]; omega, hfld⟩

/-- **One linear-factor update** (PDF p. 44): the product `c_d a_ν`, then `3|fl|` unbalanced
products and `2|fl| + 1` long additions and subtractions, charged linearly. -/
theorem detB_gamPassC {cd : ℤ} {fl r : List ℤ} {uv : ℤ × ℤ} {d s E A V : ℕ} (hs : 1 ≤ s)
    (hsE : s ≤ E) (hd1 : 1 ≤ d) (hV1 : 1 ≤ V) (hA1 : 1 ≤ A) (hVs : 2 * V < 2 ^ s)
    (hAE : A * (2 * V * (1 + V)) < 2 ^ E)
    (hcd : cd.natAbs ≤ V) (ha : uv.1.natAbs ≤ V) (hu : (cd * uv.1).natAbs ≤ V)
    (hv : uv.2.natAbs ≤ V) (hfl : ∀ c ∈ fl, c.natAbs ≤ V)
    (hr : ∀ y ∈ r, y.natAbs ≤ A) (hrd : r.length ≤ d) (hfld : fl.length ≤ d) :
    DetB (prim.gamPassC cd fl uv r) (gamPassV fl (cd * uv.1, uv.2) r)
      (4 * (d * (prim.C * E * s)) + (2 * d + 1) * (prim.C * E))
      ((3 * d + 3) * (E + 1) + 3 + prim.C * E) := by
  have hE : 1 ≤ E := le_trans hs hsE
  have hVs' : V < 2 ^ s := by omega
  have hVsE : V < 2 ^ E := lt_of_lt_of_le hVs' (Nat.pow_le_pow_right (by norm_num) hsE)
  have h0 := prim.detB_mul_unbal (E := E) (e := s) hE hs
    (fits_of_le hVsE hcd) (fits_of_le hVs' ha)
  rw [max_eq_left hsE] at h0
  have b0 : Sized.bits (cd * uv.1) ≤ E + 1 := bits_le_of_fits (fits_of_le hVsE hu)
  have h1 := prim.detB_linMulC (d := d) hs hsE hV1 hA1 hVs hAE hu hv hr hrd
  have h2 := prim.detB_redStepC (d := d) (A := 2 * (V * A)) hs hsE hV1 (by nlinarith) hVs
    (by rw [show 2 * (V * A) * (1 + V) = A * (2 * V * (1 + V)) by ring]; exact hAE)
    hfl (natAbs_linMulV hu hv hr) hfld (by rw [length_linMulV]; omega)
  have h2VA : 2 * (V * A) ≤ A * (2 * V * (1 + V)) := by
    calc 2 * (V * A) = A * (2 * V) := by ring
      _ ≤ A * (2 * V * (1 + V)) := Nat.mul_le_mul_left _ (by nlinarith)
  have b1 := bits_list_fits (E := E) (l := linMulV (cd * uv.1) uv.2 r) fun y hy =>
    fits_of_le hAE ((natAbs_linMulV hu hv hr y hy).trans h2VA)
  rw [length_linMulV] at b1
  have q1 : (r.length + 1) * (E + 1) = r.length * (E + 1) + (E + 1) := by ring
  have q2 : (d + 1) * (E + 1) = d * (E + 1) + (E + 1) := by ring
  have q3 : (3 * d + 2) * (E + 1) = 3 * (d * (E + 1)) + 2 * (E + 1) := by ring
  have q3' : (3 * d + 3) * (E + 1) = 3 * (d * (E + 1)) + 3 * (E + 1) := by ring
  have q4 : r.length * (E + 1) ≤ d * (E + 1) := Nat.mul_le_mul_right _ hrd
  have q5 : 1 * (E + 1) ≤ d * (E + 1) := Nat.mul_le_mul_right _ hd1
  have h12 : DetB (prim.linMulC (cd * uv.1) uv.2 r >>=ᶜ prim.redStepC fl)
      (gamPassV fl (cd * uv.1, uv.2) r)
      (3 * (d * (prim.C * E * s)) + (2 * d + 1) * (prim.C * E))
      ((3 * d + 2) * (E + 1) + 3 + prim.C * E) := by
    have qt12 : 2 * (d * (prim.C * E * s)) + (d + 1) * (prim.C * E) +
        d * (prim.C * E * s + prim.C * E) =
        3 * (d * (prim.C * E * s)) + (2 * d + 1) * (prim.C * E) := by ring
    exact (h1.bind h2).mono (le_of_eq qt12) (max_le (by omega) (by omega))
  have qt : prim.C * E * s + (3 * (d * (prim.C * E * s)) + (2 * d + 1) * (prim.C * E)) ≤
      4 * (d * (prim.C * E * s)) + (2 * d + 1) * (prim.C * E) := by
    have hle : prim.C * E * s ≤ d * (prim.C * E * s) := Nat.le_mul_of_pos_left _ hd1
    omega
  unfold gamPassC
  exact (h0.bind h12).mono qt (max_le (by omega) (by omega))

/-- **`f̃′` from the stored `f̃`**: `|fl|` unbalanced products of the index `j + 1` by a
coefficient of `f̃`, both of `≤ h` bits. -/
theorem detB_derivC {fl : List ℤ} {d h E H : ℕ} (hd1 : 1 ≤ d) (hh : 1 ≤ h) (hhE : h ≤ E)
    (hH1 : 1 ≤ H) (hHh : 2 * (d * (H + 1)) < 2 ^ h)
    (hfl : ∀ c ∈ fl, c.natAbs ≤ H) (hfld : fl.length = d) :
    DetB (prim.derivC fl) (derivV fl) (d * (prim.C * E * h))
      ((d + 1) * (E + 1) + 1 + prim.C * E) := by
  have hE : 1 ≤ E := le_trans hh hhE
  have hAh : d * (H + 1) < 2 ^ h := by omega
  have hAE : d * (H + 1) < 2 ^ E := lt_of_lt_of_le hAh (Nat.pow_le_pow_right (by norm_num) hhE)
  have hstep : ∀ k ∈ (List.range fl.length).map (fun j : ℕ => ((j : ℤ) + 1)),
      ∀ c ∈ ZPoly.coeffsFZ fl, DetB (prim.mul k c).run (k * c) (prim.C * E * h) (prim.C * E) ∧
        Fits E (k * c) := by
    intro k hk c hc
    have hkd : k.natAbs ≤ d := by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hk
      have : j < d := hfld ▸ List.mem_range.1 hj
      omega
    have hcH : c.natAbs ≤ H + 1 := natAbs_coeffsFZ hfl c hc
    have hfk : Fits E k := fits_of_le hAE (hkd.trans (Nat.le_mul_of_pos_right _ (by omega)))
    have hfc : Fits h c := fits_of_le hAh (hcH.trans (Nat.le_mul_of_pos_left _ (by omega)))
    refine ⟨(prim.detB_mul_unbal hE hh hfk hfc).mono le_rfl
      (Nat.mul_le_mul_left _ (max_le le_rfl hhE)), fits_of_le hAE ?_⟩
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hkd hcH
  unfold derivC derivV
  exact detB_flZipC (n := d) (E := E) hstep
    ⟨by simp [hfld], by rw [length_coeffsFZ, hfld]⟩

/-- **`Γ̃(X) mod f̃` computed sequentially** (PDF p. 44): `f̃′`, `f̃′² mod f̃` by the product and
remainder of the final test, then one `gamPassC` per pair. `H` bounds the coefficients of `f̃` and
`V` those and the pairs; `A = d (d (H+1))² (1+H)^{2d}` bounds the coefficients of `f̃′² mod f̃` and
`A (2 V (1 + V))^{|ab|}` every integer the schedule handles. -/
theorem detB_gamC {cd : ℤ} {fl : List ℤ} {ab : List (ℤ × ℤ)} {d h s E H V : ℕ} (hd1 : 1 ≤ d)
    (hh : 1 ≤ h) (hhE : h ≤ E) (hs : 1 ≤ s) (hsE : s ≤ E) (hH1 : 1 ≤ H) (hHV : H ≤ V)
    (hHh : 2 * (d * (H + 1)) < 2 ^ h) (hVs : 2 * V < 2 ^ s)
    (hfl : ∀ c ∈ fl, c.natAbs ≤ H) (hfld : fl.length = d) (hcd : cd.natAbs ≤ V)
    (hab : ∀ uv ∈ ab, uv.1.natAbs ≤ V ∧ uv.2.natAbs ≤ V ∧ (cd * uv.1).natAbs ≤ V)
    (hAE : d * (d * (H + 1)) ^ 2 * (1 + H) ^ (2 * d) * (2 * V * (1 + V)) ^ ab.length < 2 ^ E) :
    DetB (prim.gamC cd fl ab) (gamV fl (ab.map fun uv => (cd * uv.1, uv.2)))
      (d * (prim.C * E * h) + 7 * (d ^ 2 * (prim.C * E ^ 2)) +
        ab.length * (4 * (d * (prim.C * E * s)) + (2 * d + 1) * (prim.C * E)))
      ((8 * d + 3) * (E + 1) + 7 + prim.C * E) := by
  subst hfld
  have hE : 1 ≤ E := le_trans hs hsE
  have hV1 : 1 ≤ V := le_trans hH1 hHV
  set d := fl.length with hdlen
  set A1 := d * (H + 1) with hA1def
  set A := d * A1 ^ 2 * (1 + H) ^ (2 * d) with hAdef
  set G := 2 * V * (1 + V) with hGdef
  have hA11 : 1 ≤ A1 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hA1' : 1 ≤ A := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hG1 : 1 ≤ G := by rw [hGdef]; nlinarith
  have hGm : 1 ≤ G ^ ab.length := Nat.one_le_pow _ _ (by omega)
  have hAle : A ≤ A * G ^ ab.length := Nat.le_mul_of_pos_right _ (by omega)
  have hAE' : A < 2 ^ E := lt_of_le_of_lt hAle hAE
  have hdA1 : 1 ≤ d * A1 ^ 2 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hHpow : (1 + H) ^ d ≤ (1 + H) ^ (2 * d) := Nat.pow_le_pow_right (by omega) (by omega)
  -- step 1: `f̃′`
  have hdl := prim.detB_derivC (E := E) hd1 hh hhE hH1 hHh hfl rfl
  have hdlA : ∀ y ∈ derivV fl, y.natAbs ≤ A1 := natAbs_derivV hfl
  have hdll : (derivV fl).length = d := length_derivV fl
  -- step 2: `f̃′²`
  have hA1sq : d * A1 ^ 2 < 2 ^ E :=
    lt_of_le_of_lt (le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))) hAle) hAE
  have hsq := prim.detB_zMulZC (a := derivV fl) (b := derivV fl) (L := d) (A := A1) (E := E)
    hE hd1 hA1sq hdlA hdlA ⟨hdll.le, hdll.le⟩
  have hsqA : ∀ z ∈ mulZV (derivV fl) (derivV fl), z.natAbs ≤ d * A1 ^ 2 := fun z hz =>
    (mulZV_bound hdlA hdlA z hz).trans (by rw [hdll])
  have hsql : (mulZV (derivV fl) (derivV fl)).length ≤ 2 * d := by
    have := (mulZV_spec (derivV fl) (derivV fl)).2
    rw [hdll] at this
    omega
  -- step 3: the remainder by `f̃`
  have hrem := prim.detB_zRemZC (fl := fl) (a := mulZV (derivV fl) (derivV fl)) (L := 2 * d)
    (d := d) (h := d * A1 ^ 2) (H := H) (E := E) hE hdA1 hAE' hsqA hfl hsql le_rfl
  have hfZ : CB H (fZ fl) := by
    intro j
    rw [fZ, coeff_add, coeff_X_pow, coeff_toPolyR, Int.cast_id]
    by_cases hj : j < fl.length
    · rw [List.getD_eq_getElem _ _ hj]
      split_ifs
      · exfalso; omega
      · simpa using hfl _ (List.getElem_mem hj)
    · rw [List.getD_eq_default _ _ (by omega)]
      split_ifs
      · simpa using hH1
      · simp
  have hfZd : (fZ fl).natDegree = d := by
    rw [fZ, natDegree_add_eq_left_of_degree_lt (by
      rw [degree_X_pow]; exact degree_toPolyR_lt fl), natDegree_X_pow]
  have hsqd : (toPolyR ℤ (mulZV (derivV fl) (derivV fl))).natDegree < (fZ fl).natDegree + d := by
    rw [hfZd]
    by_cases hz : toPolyR ℤ (mulZV (derivV fl) (derivV fl)) = 0
    · rw [hz, natDegree_zero]; omega
    · rw [natDegree_lt_iff_degree_lt hz]
      exact lt_of_lt_of_le (degree_toPolyR_lt _) (by exact_mod_cast (by omega : _ ≤ d + d))
  have hrcb := cb_modByMonic (fZ_monic fl) hfZ d (cb_toPolyR hsqA) hsqd
  rw [← remZV_eq_modByMonic] at hrcb
  have hr0A : ∀ z ∈ pad (remZV fl (mulZV (derivV fl) (derivV fl))) d, z.natAbs ≤ A :=
    natAbs_pad fun z hz =>
      (entries_of_cb hrcb z hz).trans (Nat.mul_le_mul_left _ hHpow)
  have hr0l : (pad (remZV fl (mulZV (derivV fl) (derivV fl))) d).length = d := by
    rw [length_pad]
    exact max_eq_right (remZV_spec fl _).1
  -- the loop
  have hpow : ∀ k ≤ ab.length, A * G ^ k ≤ A * G ^ ab.length := fun k hk =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have hloop := DetB.iterate_mem (step := prim.gamPassC cd fl)
    (fun uv r => gamPassV fl (cd * uv.1, uv.2) r)
    (fun k r => (∀ y ∈ r, y.natAbs ≤ A * G ^ k) ∧ r.length = d) ab.length
    (4 * (d * (prim.C * E * s)) + (2 * d + 1) * (prim.C * E))
    (d * (E + 1) + 1 + ((3 * d + 3) * (E + 1) + 3 + prim.C * E))
    (fun uv => uv.1.natAbs ≤ V ∧ uv.2.natAbs ≤ V ∧ (cd * uv.1).natAbs ≤ V)
    (fun k uv r huv hk hI => by
      have hAk : 1 ≤ A * G ^ k := Nat.one_le_iff_ne_zero.2 (by positivity)
      have hAkE : A * G ^ k * G < 2 ^ E := by
        refine lt_of_le_of_lt (le_trans (le_of_eq (by rw [mul_assoc, ← pow_succ])) ?_) hAE
        exact hpow (k + 1) (by omega)
      refine ⟨⟨fun y hy => ?_, length_gamPassV fl (cd * uv.1, uv.2) hI.2⟩,
        (3 * d + 3) * (E + 1) + 3 + prim.C * E, ?_, ?_⟩
      · have := natAbs_gamPassV (uv := (cd * uv.1, uv.2)) hAk hV1 huv.2.2 huv.2.1
          (fun c hc => (hfl c hc).trans hHV) hI.1 y hy
        rw [← hGdef] at this
        calc y.natAbs ≤ A * G ^ k * G := this
          _ = A * G ^ (k + 1) := by rw [mul_assoc, ← pow_succ]
      · exact prim.detB_gamPassC (d := d) hs hsE hd1 hV1 hAk hVs hAkE hcd huv.1 huv.2.2 huv.2.1
          (fun c hc => (hfl c hc).trans hHV) hI.1 hI.2.le le_rfl
      · have hb := bits_list_fits (E := E) (l := r) fun y hy =>
          fits_of_le hAE ((hI.1 y hy).trans (hpow k (by omega)))
        rw [hI.2] at hb
        omega)
    ab 0 (pad (remZV fl (mulZV (derivV fl) (derivV fl))) d)
    (fun uv huv => hab uv huv) (by omega)
    ⟨fun y hy => by simpa using hr0A y hy, hr0l⟩
  -- bits of the values held across the steps
  set dl := derivV fl with hdldef
  set sq := mulZV dl dl with hsqdef
  set r0 := remZV fl sq with hr0def
  have bdl := bits_list_fits (E := E) (l := dl) fun y hy =>
    fits_of_le hAE' ((hdlA y hy).trans (by
      calc A1 ≤ d * A1 ^ 2 := by nlinarith
        _ ≤ A := Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))))
  have bsq := bits_list_fits (E := E) (l := sq) fun z hz =>
    fits_of_le hAE' ((hsqA z hz).trans
      (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))))
  have br0 := bits_list_fits (E := E) (l := r0) fun z hz =>
    fits_of_le hAE' (hr0A z (by rw [hr0def, pad]; exact List.mem_append_left _ hz))
  have br0l : r0.length * (E + 1) ≤ d * (E + 1) :=
    Nat.mul_le_mul_right _ (remZV_spec fl sq).1
  rw [hdll] at bdl
  -- the arithmetic of the sums
  have q5 : (8 * d + 3) * (E + 1) = 8 * (d * (E + 1)) + 3 * (E + 1) := by ring
  have q6 : sq.length * (E + 1) ≤ 2 * (d * (E + 1)) := by
    calc sq.length * (E + 1) ≤ (2 * d) * (E + 1) := Nat.mul_le_mul_right _ hsql
      _ = 2 * (d * (E + 1)) := by ring
  have q7 : 1 * (E + 1) ≤ d * (E + 1) := Nat.mul_le_mul_right _ hd1
  have q8 : (2 * d + 1) * (E + 1) = 2 * (d * (E + 1)) + (E + 1) := by ring
  have q9 : (5 * d + 2) * (E + 1) = 5 * (d * (E + 1)) + 2 * (E + 1) := by ring
  have q10 : (3 * d + 2) * (E + 1) = 3 * (d * (E + 1)) + 2 * (E + 1) := by ring
  have q11 : (d + 1) * (E + 1) = d * (E + 1) + (E + 1) := by ring
  have q12 : (3 * d + 3) * (E + 1) = 3 * (d * (E + 1)) + 3 * (E + 1) := by ring
  have x3 : max ((2 * d + 1) * (E + 1) + 2 + 2 * (E + 1) + prim.C * E)
      (Sized.bits r0 + (d * (E + 1) + 1 + ((3 * d + 3) * (E + 1) + 3 + prim.C * E))) ≤
      5 * (d * (E + 1)) + 3 * (E + 1) + 5 + prim.C * E := max_le (by omega) (by omega)
  have x2 : max ((5 * d + 2) * (E + 1) + 3 + prim.C * E)
      (Sized.bits sq + (5 * (d * (E + 1)) + 3 * (E + 1) + 5 + prim.C * E)) ≤
      7 * (d * (E + 1)) + 3 * (E + 1) + 6 + prim.C * E := max_le (by omega) (by omega)
  have x1 : max ((d + 1) * (E + 1) + 1 + prim.C * E)
      (Sized.bits dl + (7 * (d * (E + 1)) + 3 * (E + 1) + 6 + prim.C * E)) ≤
      (8 * d + 3) * (E + 1) + 7 + prim.C * E := max_le (by omega) (by omega)
  have qt : d * (prim.C * E * h) + (d * (3 * d * (prim.C * E ^ 2)) +
      (2 * d * (d * (2 * (prim.C * E ^ 2))) +
        ab.length * (4 * (d * (prim.C * E * s)) + (2 * d + 1) * (prim.C * E)))) =
      d * (prim.C * E * h) + 7 * (d ^ 2 * (prim.C * E ^ 2)) +
        ab.length * (4 * (d * (prim.C * E * s)) + (2 * d + 1) * (prim.C * E)) := by ring
  unfold gamC gamV
  rw [List.foldl_map]
  refine (hdl.bind (hsq.bind (hrem.bind hloop))).mono (le_of_eq qt) ?_
  exact le_trans (max_le_max (le_refl _) (Nat.add_le_add_left
    (le_trans (max_le_max (le_refl _) (Nat.add_le_add_left x3 _)) x2) _)) x1

end Primitives

end IntegerFactorization
