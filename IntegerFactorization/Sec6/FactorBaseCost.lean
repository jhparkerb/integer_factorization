module

public import IntegerFactorization.Sec6.SetupGateC
public import IntegerFactorization.Sec6.SetupNumC
public import IntegerFactorization.Sec6.SetupDrawsC

@[expose] public section

/-!
# The enumeration of Step 2 within its stated cost (PDF pp. 47–48)

Definition 6.1 Step 2 (PDF p. 45): "Enumerate all primes `p ≤ B` by trial division. For each
`ι ∈ {1, 2}` and each prime `p ≤ B` with `p ∤ c_{ι,d}`, enumerate all roots `s ∈ {0, …, p − 1}` of
`f̃_ι(s) ≡ 0 (mod p)` to build the degree-1 factor base `F_ι(B)`". Its cost, proof of
Theorem 1.1, Step 4 (PDF p. 48): "enumerating `F_ι(B)` uses `O(dB²(ln N)²)`"; Step 2 (PDF p. 47):
"Step 2 uses `O(dB ln N) + L_N(1/3, 4)` space" (the `L_N(1/3, 4)` is the character sampler's).

`enumC` (Sec6/PhaseSetupC.lean) performs the enumeration by §2.1 primitives; `detB_enumC` bounds
it in the paper's form. On operands below `2^L` (`B < 2^L`, `|c_{ι,i}| < 2^L`) every §2.1
operation in it acts on integers below `2^{2L}`, so it costs at most `t₀ = C (2L)²` time and
`s₀ = 2(2L + 1) + 2CL` space (`divmod` with its quotient and remainder held), and the
enumeration takes time `≤ 136 C d B² L²` and space `≤ 100 (C + 1) d B L` on every coin
sequence. The count: `≤ B` trial divisions for each of the `B + 1` candidates; for each of the
`≤ B + 1` primes and each side, one `divmod` for `p ∤ c_{ι,d}`, `4d` operations for `f̃_ι mod p`,
and `3d` operations of Horner for each of the `p ≤ B` residues. The space: the lists held (the
primes, `F₁(B)` while `F₂(B)` is built, the factor base built so far, the `d` reduced
coefficients), each `O(dB L)` bits since `f̃_ι` is monic of degree `d` and so has at most `d`
roots modulo each prime (`length_fbList_le`, Sec6/SetupNumC.lean), and one operation's workspace.
-/

namespace IntegerFactorization

open Phase
open scoped _root_.IntegerFactorization.Comp
open _root_.IntegerFactorization.Comp _root_.IntegerFactorization.LapCost Primitives

namespace PhaseC

variable (prim : Primitives)

/-- `divC` on a nonzero divisor is the §2.1 `divmod`. -/
theorem detB_divC_of_ne_zero {a b : ℤ} (hb : b ≠ 0) {E : ℕ} (hE : 1 ≤ E)
    (ha : a.natAbs < 2 ^ E) (hbE : b.natAbs < 2 ^ E) :
    DetB (prim.divC a b) (a / b, a % b) (prim.C * E ^ 2) (prim.C * E) := by
  unfold Primitives.divC
  rw [dite_eq_right hb]
  exact prim.detB_divmod hb hE ha hbE

theorem natAbs_lt_of_nonneg {x : ℤ} {M : ℕ} (h0 : 0 ≤ x) (h : x < M) : x.natAbs < M := by
  omega

/-! ### The trial divisions -/

/-- **`n` by trial division**, `n < 2^E`: `n` passes, each at most one `divmod`. -/
theorem detB_primeByTrialC {n E : ℕ} (hE : 1 ≤ E) (hn : n < 2 ^ E) :
    DetB (primeByTrialC prim n) (decide n.Prime) (n * (prim.C * E ^ 2))
      (1 + (2 * (E + 1) + prim.C * E)) := by
  have hnE : ((n : ℤ)).natAbs < 2 ^ E := natAbs_natCast_lt hn
  have hpass : ∀ m (b : Bool), m < n → DetB (primeByTrialPass prim n m b)
      (if 2 ≤ m then (b && decide ((n : ℤ) % (m : ℤ) ≠ 0)) else b) (prim.C * E ^ 2)
      (2 * (E + 1) + prim.C * E) := by
    intro m b hm
    unfold primeByTrialPass
    split_ifs with h2
    · have hm0 : ((m : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      have hmE : ((m : ℤ)).natAbs < 2 ^ E := natAbs_natCast_lt (by omega)
      have hb := bits_divmod_le hnE (show (0 : ℤ) < m by exact_mod_cast (show 0 < m by omega)) hmE
      exact (detB_divC_of_ne_zero prim hm0 hE hnE hmE).bind_le (detB_pure _) (by omega)
        (max_le (by omega) (by omega))
    · exact (detB_pure b).mono (Nat.zero_le _) (Nat.zero_le _)
  have h := (detB_iterate_mem (step := primeByTrialPass prim n)
    (fun m b => if 2 ≤ m then (b && decide ((n : ℤ) % (m : ℤ) ≠ 0)) else b)
    (fun m => m < n) (fun _ _ => True) n (prim.C * E ^ 2) (1 + (2 * (E + 1) + prim.C * E))
    (fun _ m b _ hm _ => ⟨trivial, _, hpass m b hm, le_rfl⟩)
    (List.range n) 0 (decide (2 ≤ n)) (by simp) (fun m hm => List.mem_range.1 hm) trivial).1
  rw [List.length_range] at h
  exact h.of_out (out_primeByTrialC prim n)

theorem length_primesB_le (P : Params) : (primesB (P := P)).length ≤ P.B + 1 := by
  rw [primesB_eq_filter]
  exact (List.length_filter_le _ _).trans (by simp)

theorem bits_primesB_le (P : Params) {L : ℕ} (hBL : P.B < 2 ^ L) :
    Sized.bits (primesB (P := P)) ≤ (P.B + 1) * (L + 1) + 1 := by
  refine (bits_list_le (b := L + 1) fun p hp => bits_nat_le ?_).trans ?_
  · have := (mem_primesB_iff.1 hp).1; omega
  · have := Nat.mul_le_mul_right (L + 1) (length_primesB_le P)
    omega

/-- **The primes `p ≤ B` by trial division**, for `B < 2^E`: `B + 1` candidates, each at most `B`
trial divisions; the list of the primes found so far is held. -/
theorem detB_primesUpToC (P : Params) {E : ℕ} (hE : 1 ≤ E) (hB : P.B < 2 ^ E) :
    DetB (primesUpToC prim P.B) (primesB (P := P)) ((P.B + 1) * (P.B * (prim.C * E ^ 2)))
      (P.B * (E + 1) + 1 + (1 + (2 * (E + 1) + prim.C * E))) := by
  have hpass : ∀ k n (acc : List ℕ), k < P.B + 1 → n ≤ P.B →
      (acc.length ≤ k ∧ ∀ x ∈ acc, x ≤ P.B) →
      ((if decide n.Prime = true then acc ++ [n] else acc).length ≤ k + 1 ∧
        ∀ x ∈ (if decide n.Prime = true then acc ++ [n] else acc), x ≤ P.B) ∧
      ∃ sp, DetB (primesUpToPass prim n acc)
        (if decide n.Prime = true then acc ++ [n] else acc) (P.B * (prim.C * E ^ 2)) sp ∧
        Sized.bits acc + sp ≤ P.B * (E + 1) + 1 + (1 + (2 * (E + 1) + prim.C * E)) := by
    intro k n acc hk hn hI
    refine ⟨?_, 1 + (2 * (E + 1) + prim.C * E), ?_, ?_⟩
    · split_ifs
      · refine ⟨by simp; omega, fun x hx => ?_⟩
        rcases List.mem_append.1 hx with hx | hx
        · exact hI.2 x hx
        · rw [List.mem_singleton.1 hx]; exact hn
      · exact ⟨by omega, hI.2⟩
    · refine (detB_primeByTrialC prim hE (by omega)).bind_le (detB_pure _)
        (by have := Nat.mul_le_mul_right (prim.C * E ^ 2) hn; omega) (max_le le_rfl ?_)
      show 1 + 0 ≤ _
      omega
    · have h1 := bits_list_le (b := E + 1) fun x hx => bits_nat_le (show x < 2 ^ E by
        have := hI.2 x hx; omega)
      have h2 := Nat.mul_le_mul_right (E + 1) (show acc.length ≤ P.B by omega)
      omega
  have h := (detB_iterate_mem (step := primesUpToPass prim)
    (fun n acc => if decide n.Prime = true then acc ++ [n] else acc)
    (fun n => n ≤ P.B) (fun k acc => acc.length ≤ k ∧ ∀ x ∈ acc, x ≤ P.B) (P.B + 1)
    (P.B * (prim.C * E ^ 2)) (P.B * (E + 1) + 1 + (1 + (2 * (E + 1) + prim.C * E)))
    (fun k n acc hk hn hI => hpass k n acc hk hn hI) (List.range (P.B + 1)) 0 []
    (by simp) (fun n hn => by have := List.mem_range.1 hn; omega) (by simp)).1
  rw [List.length_range] at h
  exact h.of_out (out_primesUpToC prim P)

/-! ### One side's factor base -/

section Side

variable (C : PolyCtx) (c : C.Vec) {L : ℕ}

/-- A list of pairs `(p, s)` taken in order from the factor base over the primes `ps`
(`p ≤ B < 2^L` prime, `|ps| ≤ m`) has at most `d m (2(L + 1)) + 1` bits. -/
theorem bits_sublist_fbList_le {B m : ℕ} {ps : List ℕ} {l : List (ℕ × ℕ)}
    (hl : l.Sublist (fbList (C.cd c) (C.ftil c) ps)) (hps : ∀ p ∈ ps, p.Prime ∧ p ≤ B)
    (hBL : B < 2 ^ L) (hm : ps.length ≤ m) :
    Sized.bits l ≤ C.d * m * (2 * (L + 1)) + 1 := by
  have hlen : l.length ≤ C.d * m := by
    refine hl.length_le.trans ?_
    have h := length_fbList_le (C.cd c) (C.ftil c) (ftil_monic C c) ps fun p hp => (hps p hp).1
    rw [ftil_natDegree] at h
    exact h.trans (Nat.mul_le_mul_left _ hm)
  refine (bits_list_le (b := 2 * (L + 1)) fun x hx => ?_).trans ?_
  · obtain ⟨hp, -, hs, -⟩ := mem_fbList.1 (hl.subset hx)
    have hpB := (hps _ hp).2
    have h1 := bits_nat_le (show x.1 < 2 ^ L by omega)
    have h2 := bits_nat_le (show x.2 < 2 ^ L by omega)
    show Sized.bits x.1 + Sized.bits x.2 ≤ _
    omega
  · have := Nat.mul_le_mul_right (2 * (L + 1)) hlen
    omega

theorem natAbs_cfN_lt (hc : ∀ i, (C.coeff c i).natAbs < 2 ^ L) (k : ℕ) :
    (cfN C c k).natAbs < 2 ^ L := by
  unfold cfN
  split
  · exact hc _
  · simp only [Int.natAbs_zero]; exact Nat.two_pow_pos L

variable {C c}

/-- **`f̃_ι mod p`** for `2 ≤ p < 2^L` and coefficients below `2^L`: `d` passes of two `mul` and two
`divmod` on integers below `2^{2L}`. -/
theorem detB_ftilModC (hc : ∀ i, (C.coeff c i).natAbs < 2 ^ L) (hL : 1 ≤ L) {p : ℕ}
    (hp : 2 ≤ p) (hpL : p < 2 ^ L) :
    DetB (ftilModC prim C c p) ((List.range C.d).reverse.map fun k => (C.ftil c).coeff k % p)
      (C.d * (4 * (prim.C * (2 * L) ^ 2)))
      (C.d * (L + 1) + 1 + (L + 1) + (3 * (2 * L + 1) + (2 * (2 * L + 1) + prim.C * (2 * L)))) := by
  set E := 2 * L with hEdef
  have hE : 1 ≤ E := by omega
  have hLE : 2 ^ L ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpz : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have hpE : p < 2 ^ E := by omega
  have hcd : (C.cd c).natAbs < 2 ^ L := hc _
  have hres : ∀ x : ℤ, 0 ≤ x → x < p → x.natAbs < 2 ^ L := fun x h0 h1 =>
    natAbs_lt_of_nonneg h0 (lt_of_lt_of_le h1 (by exact_mod_cast hpL.le))
  have hmod : ∀ x : ℤ, 0 ≤ x % (p : ℤ) ∧ x % (p : ℤ) < p := fun x =>
    ⟨Int.emod_nonneg x hpz.ne', Int.emod_lt_of_pos x hpz⟩
  set s₀ := 2 * (E + 1) + prim.C * E
  have hpass : ∀ k (st : List ℤ × ℤ), 0 ≤ st.2 → st.2 < p →
      DetB (ftilModPass prim C c p k st) (st.1 ++ [cfN C c k * st.2 % p], st.2 * C.cd c % p)
        (4 * (prim.C * E ^ 2)) (3 * (E + 1) + s₀) := by
    intro k st h0 h1
    have hs2 := hres _ h0 h1
    have ha : (cfN C c k * st.2).natAbs < 2 ^ E := by
      rw [hEdef, two_mul]; exact natAbs_mul_lt (natAbs_cfN_lt C c hc k) hs2
    have hw : (st.2 * C.cd c).natAbs < 2 ^ E := by
      rw [hEdef, two_mul]; exact natAbs_mul_lt hs2 hcd
    have b1 := bits_int_le ha
    have b2 := bits_int_le hw
    have b3 := bits_int_le (hres _ (hmod (cfN C c k * st.2)).1 (hmod (cfN C c k * st.2)).2)
    have b4 := bits_int_le (hres _ (hmod (st.2 * C.cd c)).1 (hmod (st.2 * C.cd c)).2)
    unfold ftilModPass
    exact (prim.detB_mul hE (lt_of_lt_of_le (natAbs_cfN_lt C c hc k) hLE)
      (lt_of_lt_of_le hs2 hLE)).bind_le
      ((prim.detB_modC _ (by omega) hE ha hpE).bind_le
        ((prim.detB_mul hE (lt_of_lt_of_le hs2 hLE) (lt_of_lt_of_le hcd hLE)).bind_le
          ((prim.detB_modC _ (by omega) hE hw hpE).bind_le (detB_pure _)
            (t := prim.C * E ^ 2) (s := s₀) (by omega) (max_le le_rfl (by omega)))
          (t := 2 * (prim.C * E ^ 2)) (s := (E + 1) + s₀) (by omega)
          (max_le (by omega) (by omega)))
        (t := 3 * (prim.C * E ^ 2)) (s := 2 * (E + 1) + s₀) (by omega)
        (max_le (by omega) (by omega)))
      (by omega) (max_le (by omega) (by omega))
  set S := C.d * (L + 1) + 1 + (L + 1) + (3 * (E + 1) + s₀)
  have hbits : ∀ (j : ℕ) (st : List ℤ × ℤ), j ≤ C.d →
      ((∀ a ∈ st.1, 0 ≤ a ∧ a < p) ∧ st.1.length ≤ j ∧ 0 ≤ st.2 ∧ st.2 < p) →
      Sized.bits st ≤ C.d * (L + 1) + 1 + (L + 1) := by
    intro j st hj hI
    have h1 := bits_list_le (b := L + 1) fun a ha =>
      bits_int_le (hres a (hI.1 a ha).1 (hI.1 a ha).2)
    have h2 := bits_int_le (hres _ hI.2.2.1 hI.2.2.2)
    have h3 := Nat.mul_le_mul_right (L + 1) (show st.1.length ≤ C.d by omega)
    show Sized.bits st.1 + Sized.bits st.2 ≤ _
    omega
  obtain ⟨hdet, hfin⟩ := detB_iterate_mem (step := ftilModPass prim C c p)
    (fun k st => (st.1 ++ [cfN C c k * st.2 % p], st.2 * C.cd c % p)) (fun _ => True)
    (fun j st => (∀ a ∈ st.1, 0 ≤ a ∧ a < p) ∧ st.1.length ≤ j ∧ 0 ≤ st.2 ∧ st.2 < p) C.d
    (4 * (prim.C * E ^ 2)) S (fun j k st hj _ hI => ⟨⟨fun a ha => by
      rcases List.mem_append.1 ha with ha | ha
      · exact hI.1 a ha
      · rw [List.mem_singleton.1 ha]; exact hmod _, by simp; omega, (hmod _).1, (hmod _).2⟩,
      _, hpass k st hI.2.2.1 hI.2.2.2, by have := hbits j st hj.le hI; omega⟩)
    ((List.range C.d).reverse) 0 ([], 1) (by simp) (fun _ _ => trivial)
    ⟨by simp, by simp, by norm_num, by show (1 : ℤ) < p; exact_mod_cast (show 1 < p by omega)⟩
  rw [List.length_reverse, List.length_range] at hdet hfin
  rw [zero_add] at hfin
  have hb := hbits C.d _ le_rfl hfin
  apply DetB.of_out _ (out_ftilModC prim C c hp)
  rotate_left
  unfold ftilModC
  refine hdet.bind_le (detB_pure _) (by omega) (max_le le_rfl ?_)
  have : Sized.bits ((List.range C.d).reverse.foldl
      (fun st k => (st.1 ++ [cfN C c k * st.2 % p], st.2 * C.cd c % p))
        (([] : List ℤ), (1 : ℤ))).1 ≤
      Sized.bits ((List.range C.d).reverse.foldl
      (fun st k => (st.1 ++ [cfN C c k * st.2 % p], st.2 * C.cd c % p)) (([] : List ℤ), (1 : ℤ))) :=
    Nat.le_add_right _ _
  omega

/-- **One Horner pass mod `p`** on residues: `mul`, `add` and `divmod` on integers below `p²`. -/
theorem detB_hornModPass {p : ℕ} (hp : 2 ≤ p) (hpL : p < 2 ^ L) {t a acc : ℤ}
    (ht0 : 0 ≤ t) (ht : t < p) (ha0 : 0 ≤ a) (ha : a < p) (hacc0 : 0 ≤ acc) (hacc : acc < p) :
    DetB (hornModPass prim p t a acc) ((acc * t + a) % p) (3 * (prim.C * (2 * L) ^ 2))
      (2 * (2 * L + 1) + (2 * (2 * L + 1) + prim.C * (2 * L))) := by
  set E := 2 * L with hEdef
  have hL : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; omega
    · exact h
  have hE : 1 ≤ E := by omega
  have hpp : p * p < 2 ^ E := by
    rw [hEdef, two_mul, pow_add]; exact Nat.mul_lt_mul'' hpL hpL
  have hpp' : ((p : ℤ) * p) < ((2 ^ E : ℕ) : ℤ) := by exact_mod_cast hpp
  have hpE : p < 2 ^ E := lt_of_le_of_lt (Nat.le_mul_of_pos_right p (by omega)) hpp
  have hpz : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have hlt : ∀ x : ℤ, 0 ≤ x → x < p → x.natAbs < 2 ^ E := fun x h0 h1 =>
    natAbs_lt_of_nonneg h0 (lt_of_lt_of_le h1 (by exact_mod_cast hpE.le))
  have hy0 : 0 ≤ acc * t := mul_nonneg hacc0 ht0
  have hy : acc * t + a < (p : ℤ) * p := by nlinarith
  have hyE : (acc * t).natAbs < 2 ^ E := natAbs_lt_of_nonneg hy0 (by linarith)
  have hsE : (acc * t + a).natAbs < 2 ^ E := natAbs_lt_of_nonneg (by linarith) (by linarith)
  have b1 := bits_int_le hyE
  have b2 := bits_int_le hsE
  unfold hornModPass
  exact (prim.detB_mul hE (hlt _ hacc0 hacc) (hlt _ ht0 ht)).bind_le
    ((prim.detB_add hE hyE (hlt _ ha0 ha)).bind_le
      (prim.detB_modC (acc * t + a) (by omega) hE hsE hpE) le_rfl le_rfl)
    (by omega) (max_le (by omega) (by omega))

/-- **`f̃_ι(s) mod p`** by Horner from the reduced coefficients: `d` passes. -/
theorem detB_ftilEvalModC {p : ℕ} (hp : 2 ≤ p) (hpL : p < 2 ^ L) {s : ℕ} (hs : s < p) :
    DetB (ftilEvalModC prim p ((List.range C.d).reverse.map fun k => (C.ftil c).coeff k % p) s)
      ((C.ftil c).eval (s : ℤ) % p) (C.d * (3 * (prim.C * (2 * L) ^ 2)))
      (L + 1 + (2 * (2 * L + 1) + (2 * (2 * L + 1) + prim.C * (2 * L)))) := by
  have hpz : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have hs0 : (0 : ℤ) ≤ (s : ℤ) := Int.natCast_nonneg s
  have hsp : (s : ℤ) < p := by exact_mod_cast hs
  have h := (detB_iterate_mem (step := hornModPass prim p s)
    (fun a acc => (acc * s + a) % p) (fun a => 0 ≤ a ∧ a < p) (fun _ acc => 0 ≤ acc ∧ acc < p)
    C.d (3 * (prim.C * (2 * L) ^ 2)) (L + 1 + (2 * (2 * L + 1) + (2 * (2 * L + 1) +
      prim.C * (2 * L))))
    (fun _ a acc _ ha hI => ⟨⟨Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩, _,
      detB_hornModPass prim hp hpL hs0 hsp ha.1 ha.2 hI.1 hI.2, by
        have := bits_int_le (natAbs_lt_of_nonneg hI.1 (lt_of_lt_of_le hI.2
          (by exact_mod_cast hpL.le) : acc < ((2 ^ L : ℕ) : ℤ)))
        omega⟩)
    ((List.range C.d).reverse.map fun k => (C.ftil c).coeff k % p) 0 1 (by simp)
    (fun a ha => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
      exact ⟨Int.emod_nonneg _ hpz.ne', Int.emod_lt_of_pos _ hpz⟩)
    ⟨by norm_num, by show (1 : ℤ) < p; exact_mod_cast (show 1 < p by omega)⟩).1
  rw [List.length_map, List.length_reverse, List.length_range] at h
  exact h.of_out (out_ftilEvalModC prim C c hp s)

/-- The factor base of side `ι` over the primes `ps` followed by the prime `p`. -/
theorem fbList_append_single (ps : List ℕ) (p : ℕ) :
    fbList (C.cd c) (C.ftil c) (ps ++ [p]) = fbList (C.cd c) (C.ftil c) ps ++
      if (p : ℤ) ∣ C.cd c then [] else
        ((List.range p).filter fun (s : ℕ) => (p : ℤ) ∣ (C.ftil c).eval (s : ℤ)).map
          fun s => (p, s) := by
  simp [fbList, List.flatMap_append]

/-- **One prime `p` of the factor base of side `ι`**, appended to the factor base over the primes
`ps₀` before it (`|ps₀| + 1 ≤ B + 1`): one `divmod` for `p ∤ c_{ι,d}`, `f̃_ι mod p`
(`detB_ftilModC`) and `p ≤ B` evaluations mod `p` (`detB_ftilEvalModC`). -/
theorem detB_fbPrimePass (hc : ∀ i, (C.coeff c i).natAbs < 2 ^ L) {B : ℕ} (hBL : B < 2 ^ L)
    {ps₀ : List ℕ} (hps₀ : ∀ q ∈ ps₀, q.Prime ∧ q ≤ B) (hlen : ps₀.length + 1 ≤ B + 1)
    {p : ℕ} (hp : p.Prime) (hpB : p ≤ B) :
    DetB (fbPrimePass prim C c p (fbList (C.cd c) (C.ftil c) ps₀))
      (fbList (C.cd c) (C.ftil c) (ps₀ ++ [p]))
      (prim.C * (2 * L) ^ 2 + (C.d * (4 * (prim.C * (2 * L) ^ 2)) +
        B * (C.d * (3 * (prim.C * (2 * L) ^ 2)))))
      (2 * (2 * L + 1) + ((C.d * (L + 1) + 1 + (L + 1) + (3 * (2 * L + 1) +
        (2 * (2 * L + 1) + prim.C * (2 * L)))) + (C.d * (L + 1) + 1 +
        (C.d * (B + 1) * (2 * (L + 1)) + 1 + (L + 1 + (2 * (2 * L + 1) +
        (2 * (2 * L + 1) + prim.C * (2 * L)))))))) := by
  set E := 2 * L with hEdef
  have hp2 := hp.two_le
  have hpL : p < 2 ^ L := by omega
  have hL : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; omega
    · exact h
  have hE : 1 ≤ E := by omega
  have hLE : 2 ^ L ≤ 2 ^ E := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpz : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
  have hcdE : (C.cd c).natAbs < 2 ^ E := lt_of_lt_of_le (hc _) hLE
  have hpE : ((p : ℕ) : ℤ).natAbs < 2 ^ E := natAbs_natCast_lt (by omega)
  have hp0 : ((p : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have bqr := bits_divmod_le hcdE hpz hpE
  set acc₀ := fbList (C.cd c) (C.ftil c) ps₀
  by_cases h0 : C.cd c % (p : ℤ) = 0
  · -- `p ∣ c_{ι,d}`: nothing is appended
    have e : fbList (C.cd c) (C.ftil c) (ps₀ ++ [p]) = acc₀ := by
      rw [fbList_append_single, ite_eq_left (Int.dvd_of_emod_eq_zero h0), List.append_nil]
    rw [e]
    unfold fbPrimePass
    refine (detB_divC_of_ne_zero prim hp0 hE hcdE hpE).bind_le (t₂ := 0) (s₂ := 0) ?_
      (by omega) (max_le (by omega) (by omega))
    dsimp only
    rw [ite_eq_left h0]
    exact detB_pure _
  have hcd : ¬ (p : ℤ) ∣ C.cd c := fun h => h0 (Int.emod_eq_zero_of_dvd h)
  set Pr : ℕ → Bool := fun s => decide ((p : ℤ) ∣ (C.ftil c).eval (s : ℤ))
  set a := (List.range C.d).reverse.map fun k => (C.ftil c).coeff k % p
  have ba : Sized.bits a ≤ C.d * (L + 1) + 1 := by
    have := bits_list_le (l := a) (b := L + 1) fun x hx => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      exact bits_int_le (natAbs_lt_of_nonneg (Int.emod_nonneg _ hpz.ne')
        (lt_of_lt_of_le (Int.emod_lt_of_pos _ hpz) (by exact_mod_cast hpL.le)))
    simp only [a, List.length_map, List.length_reverse, List.length_range] at this ⊢
    exact this
  have hps' : ∀ q ∈ ps₀ ++ [p], q.Prime ∧ q ≤ B := fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · exact hps₀ q hq
    · rw [List.mem_singleton.1 hq]; exact ⟨hp, hpB⟩
  have hlen' : (ps₀ ++ [p]).length ≤ B + 1 := by simp; omega
  -- the root loop
  set Sh := L + 1 + (2 * (E + 1) + (2 * (E + 1) + prim.C * E))
  have hinv : ∀ (y : ℕ) (acc : List (ℕ × ℕ)),
      acc = acc₀ ++ ((List.range y).filter Pr).map (fun s => (p, s)) →
      (if (C.ftil c).eval (y : ℤ) % p = 0 then acc ++ [(p, y)] else acc) =
        acc₀ ++ ((List.range (y + 1)).filter Pr).map (fun s => (p, s)) := by
    intro y acc hI
    rw [hI, List.range_succ, List.filter_append, List.map_append]
    by_cases hdv : (p : ℤ) ∣ (C.ftil c).eval (y : ℤ)
    · rw [ite_eq_left (Int.emod_eq_zero_of_dvd hdv)]
      simp [Pr, hdv]
    · rw [ite_eq_right (fun h => hdv (Int.dvd_of_emod_eq_zero h))]
      simp [Pr, hdv]
  have hstep : ∀ (y : ℕ) (acc : List (ℕ × ℕ)), y < p →
      DetB (fbRootPass prim p a y acc)
        (if (C.ftil c).eval (y : ℤ) % p = 0 then acc ++ [(p, y)] else acc)
        (C.d * (3 * (prim.C * E ^ 2))) Sh := by
    intro y acc hy
    unfold fbRootPass
    have hev := detB_ftilEvalModC prim (C := C) (c := c) hp2 hpL hy
    rw [← hEdef] at hev
    refine hev.bind_le (detB_pure _) (by omega) (max_le le_rfl ?_)
    have := bits_int_le (natAbs_lt_of_nonneg (Int.emod_nonneg ((C.ftil c).eval (y : ℤ)) hpz.ne')
      (lt_of_lt_of_le (Int.emod_lt_of_pos ((C.ftil c).eval (y : ℤ)) hpz)
        (by exact_mod_cast hpL.le) : _ < ((2 ^ L : ℕ) : ℤ)))
    omega
  have hheld : ∀ (y : ℕ) (acc : List (ℕ × ℕ)), y < p →
      acc = acc₀ ++ ((List.range y).filter Pr).map (fun s => (p, s)) →
      Sized.bits acc + Sh ≤ C.d * (B + 1) * (2 * (L + 1)) + 1 + Sh := by
    intro y acc hy hI
    have hsub : acc.Sublist (fbList (C.cd c) (C.ftil c) (ps₀ ++ [p])) := by
      rw [hI, fbList_append_single, ite_eq_right hcd]
      exact ((((List.range_sublist).2 hy.le).filter _).map _).append_left _
    have := bits_sublist_fbList_le C c hsub hps' hBL hlen'
    omega
  have hroot := DetB.iterate_range' (step := fbRootPass prim p a)
    (fun s acc => if (C.ftil c).eval (s : ℤ) % p = 0 then acc ++ [(p, s)] else acc)
    (fun y acc => acc = acc₀ ++ ((List.range y).filter Pr).map fun s => (p, s)) p
    (C.d * (3 * (prim.C * E ^ 2))) (C.d * (B + 1) * (2 * (L + 1)) + 1 + Sh)
    (fun y acc hy hI => ⟨hinv y acc hI, Sh, hstep y acc hy, hheld y acc hy hI⟩) p 0 acc₀
    (by omega) (by simp)
  rw [← List.range_eq_range'] at hroot
  have ba' : Sized.bits ((List.range C.d).reverse.map fun k => (C.ftil c).coeff k % (p : ℤ)) ≤
      C.d * (L + 1) + 1 := ba
  have hfm := detB_ftilModC prim hc hL hp2 hpL
  rw [← hEdef] at hfm
  have hrest : DetB (ftilModC prim C c p >>=ᶜ fun a' =>
      Comp.iterate (fbRootPass prim p a') (List.range p) acc₀) _
      (C.d * (4 * (prim.C * E ^ 2)) + B * (C.d * (3 * (prim.C * E ^ 2))))
      ((C.d * (L + 1) + 1 + (L + 1) + (3 * (E + 1) + (2 * (E + 1) + prim.C * E))) +
        (C.d * (L + 1) + 1 + (C.d * (B + 1) * (2 * (L + 1)) + 1 + (L + 1 + (2 * (E + 1) +
        (2 * (E + 1) + prim.C * E)))))) :=
    hfm.bind_le hroot
      (by have := Nat.mul_le_mul_right (C.d * (3 * (prim.C * E ^ 2))) (show p ≤ B from hpB); omega)
      (max_le (by omega) (by omega))
  apply DetB.of_out _ fun ω => by rw [out_fbPrimePass, fbList_append_single]
  rotate_left
  unfold fbPrimePass
  exact (detB_divC_of_ne_zero prim hp0 hE hcdE hpE).bind_le
    (by dsimp only; rw [ite_eq_right h0]; exact hrest) le_rfl (max_le (by omega) (by omega))

/-- **The factor base of side `ι` over the primes `p ≤ B`** (`B < 2^L`, `|c_{ι,i}| < 2^L`): at most
`B + 1` primes, each `detB_fbPrimePass`. -/
theorem detB_fbC (hc : ∀ i, (C.coeff c i).natAbs < 2 ^ L) (hBL : C.P.B < 2 ^ L) :
    DetB (fbC prim C c (primesB (P := C.P))) (fbV C c)
      ((C.P.B + 1) * (prim.C * (2 * L) ^ 2 + (C.d * (4 * (prim.C * (2 * L) ^ 2)) +
        C.P.B * (C.d * (3 * (prim.C * (2 * L) ^ 2))))))
      (C.d * (C.P.B + 1) * (2 * (L + 1)) + 1 +
        (2 * (2 * L + 1) + ((C.d * (L + 1) + 1 + (L + 1) + (3 * (2 * L + 1) +
        (2 * (2 * L + 1) + prim.C * (2 * L)))) + (C.d * (L + 1) + 1 +
        (C.d * (C.P.B + 1) * (2 * (L + 1)) + 1 + (L + 1 + (2 * (2 * L + 1) +
        (2 * (2 * L + 1) + prim.C * (2 * L))))))))) := by
  have h := (detB_iterate_mem (step := fbPrimePass prim C c)
    (fun p acc => acc ++ if (p : ℤ) ∣ C.cd c then [] else
      ((List.range p).filter fun (s : ℕ) => (p : ℤ) ∣ (C.ftil c).eval (s : ℤ)).map fun s => (p, s))
    (fun p => p.Prime ∧ p ≤ C.P.B)
    (fun k acc => ∃ ps₀ : List ℕ, acc = fbList (C.cd c) (C.ftil c) ps₀ ∧ ps₀.length = k ∧
      ∀ q ∈ ps₀, q.Prime ∧ q ≤ C.P.B) (C.P.B + 1) _ _
    (fun k p acc hk hQ hI => by
      obtain ⟨ps₀, rfl, hlen, hps₀⟩ := hI
      refine ⟨⟨ps₀ ++ [p], (fbList_append_single ps₀ p).symm, by simp [hlen], fun q hq => ?_⟩, _,
        (detB_fbPrimePass prim hc hBL hps₀ (by omega) hQ.1 hQ.2).of_out fun ω => by
          rw [out_fbPrimePass], ?_⟩
      · rcases List.mem_append.1 hq with hq | hq
        · exact hps₀ q hq
        · rw [List.mem_singleton.1 hq]; exact hQ
      · have := bits_sublist_fbList_le C c (List.Sublist.refl _) hps₀ hBL
          (show ps₀.length ≤ C.P.B + 1 by omega)
        exact Nat.add_le_add_right this _)
    (primesB (P := C.P)) 0 [] (by simpa using length_primesB_le C.P)
    (fun _ hp => (mem_primesB_iff.1 hp).symm) ⟨[], rfl, rfl, by simp⟩).1
  exact (h.mono (Nat.mul_le_mul_right _ (length_primesB_le C.P)) le_rfl).of_out
    fun ω => out_fbC prim C c _ ω

end Side

theorem bits_fbV_le (C : PolyCtx) (c : C.Vec) {L : ℕ} (hBL : C.P.B < 2 ^ L) :
    Sized.bits (fbV C c) ≤ C.d * (C.P.B + 1) * (2 * (L + 1)) + 1 :=
  bits_sublist_fbList_le C c (List.Sublist.refl _)
    (fun _ hp => (mem_primesB_iff.1 hp).symm) hBL (length_primesB_le C.P)

/-- **The enumeration of Step 2 within its stated cost** (Definition 6.1 Step 2, PDF p. 45; PDF
p. 48: "enumerating `F_ι(B)` uses `O(dB²(ln N)²)`"; p. 47: "Step 2 uses `O(dB ln N) + …`
space"): for `d, B ≥ 1`, `B < 2^L` and coefficients `|c_{ι,i}| < 2^L`, `enumC` returns the
primes `p ≤ B`, `F₁(B)` and `F₂(B)` on every coin sequence, in time `≤ 136 C d B² L²` and space
`≤ 100 (C + 1) d B L`. -/
theorem detB_enumC (C : PolyCtx) (c₁ c₂ : C.Vec) {L : ℕ} (hd : 1 ≤ C.d) (hB1 : 1 ≤ C.P.B)
    (hB : C.P.B < 2 ^ L) (hc₁ : ∀ i, (C.coeff c₁ i).natAbs < 2 ^ L)
    (hc₂ : ∀ i, (C.coeff c₂ i).natAbs < 2 ^ L) :
    DetB (enumC prim C c₁ c₂) (primesB (P := C.P), fbV C c₁, fbV C c₂)
      (136 * prim.C * C.d * C.P.B ^ 2 * L ^ 2) (100 * (prim.C + 1) * C.d * C.P.B * L) := by
  have hL : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h; simp at hB; omega
    · exact h
  have hBE : C.P.B < 2 ^ (2 * L) :=
    lt_of_lt_of_le hB (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpr := detB_primesUpToC prim C.P (E := 2 * L) (by omega) hBE
  have hf₁ := detB_fbC prim hc₁ hB
  have hf₂ := detB_fbC prim hc₂ hB
  have bp := bits_primesB_le C.P hB
  have b₁ := bits_fbV_le C c₁ hB
  have b₂ := bits_fbV_le C c₂ hB
  unfold enumC
  refine hpr.bind_le (hf₁.bind_le (hf₂.bind_le (detB_pure _) le_rfl le_rfl) le_rfl le_rfl) ?_ ?_
  all_goals
    set B := C.P.B
    set d := C.d
    set K := prim.C
  · -- time: `(B + 1) B t₀` for the primes, `(B + 1)(t₀ + 4d t₀ + 3dB t₀)` for each side
    set t₀ := K * (2 * L) ^ 2 with ht₀
    have e : 136 * K * d * B ^ 2 * L ^ 2 = 34 * (d * B ^ 2 * t₀) := by rw [ht₀]; ring
    rw [e]
    have fB2 : B ^ 2 * t₀ ≤ d * B ^ 2 * t₀ := by
      have := Nat.mul_le_mul_right (B ^ 2 * t₀) hd
      rw [one_mul] at this; exact this.trans_eq (by ring)
    have fBt : B * t₀ ≤ B ^ 2 * t₀ := by
      have := Nat.mul_le_mul_right t₀ (Nat.mul_le_mul_left B hB1)
      exact this.trans_eq' (by ring) |>.trans_eq (by ring)
    have fdt : d * t₀ ≤ d * B ^ 2 * t₀ := by
      have := Nat.mul_le_mul_right t₀ (Nat.mul_le_mul_left d (Nat.one_le_pow 2 B hB1))
      exact this.trans_eq' (by ring)
    have fdBt : d * B * t₀ ≤ d * B ^ 2 * t₀ := by
      have := Nat.mul_le_mul_right t₀ (Nat.mul_le_mul_left (d * B) hB1)
      exact this.trans_eq' (by ring) |>.trans_eq (by ring)
    have ft : t₀ ≤ d * B ^ 2 * t₀ := by
      have := Nat.mul_le_mul_right t₀ (Nat.mul_le_mul hd (Nat.one_le_pow 2 B hB1))
      exact this.trans_eq' (by ring)
    nlinarith
  · -- space: the lists held, one side's workspace
    have hdB : 0 < d * B := Nat.mul_pos hd hB1
    have f1 : 1 ≤ d * B * L := Nat.mul_pos hdB hL
    have fL : L ≤ d * B * L := Nat.le_mul_of_pos_left L hdB
    have fdB : d * B ≤ d * B * L := Nat.le_mul_of_pos_right (d * B) hL
    have fd : d ≤ d * B * L := (Nat.le_mul_of_pos_right d hB1).trans fdB
    have fB : B ≤ d * B * L := (Nat.le_mul_of_pos_left B hd).trans fdB
    have fBL : B * L ≤ d * B * L := Nat.mul_le_mul_right L (Nat.le_mul_of_pos_left B hd)
    have fdL : d * L ≤ d * B * L := Nat.mul_le_mul_right L (Nat.le_mul_of_pos_right d hB1)
    have fKL : K * L ≤ K * (d * B * L) := Nat.mul_le_mul_left K fL
    simp only [← max_add_add_left, max_le_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

end PhaseC

end IntegerFactorization
