module

public import IntegerFactorization.Sec6.WeightComp
public import IntegerFactorization.Sec6.LapSamplerCost

@[expose] public section

/-!
# The cost of `w̃_{y₁,u₀}(n)` from the factorization of `n` (Lemma 3.5(1), PDF p. 18)

Lemma 3.5(1): "Given the complete prime factorization of `n ∈ [1, N]`, the exact reduced
fraction `w̃_{y₁,u₀}(n)` is deterministically computable in `(ln N)^{O(1)}` bit operations and
`(ln N)^{O(1)}` space". For the algorithm `Primitives.wtC` of its proof (Sec6/WeightComp.lean):
on a factorization list whose entries `(p, e)` have `p ≥ 2`, `e ≥ 1` and `∏ p^e < 2^E`, and for
`u ≤ E`, every integer it forms is below `2^W`, `W = E² + E + 2` (`wtOpBits E`: `M_sm ≤ n`,
`E ≤ log₂ n`, `∏ e_q! ≤ E^E`, `4u ∏ e_q! < 2^{E²+E+2}`), it makes at most `3E + 3` §2.1 calls,
and it holds at most four such integers at once (`detB_wtC`): time `≤ (3E+3) · C W²`, space
`≤ 7(W+1) + C W`. With `E = lg N` this is `O(C (lg N)⁵)` time and `O(C (lg N)²)` space.
-/

namespace IntegerFactorization

open Nat LapCost
open scoped _root_.IntegerFactorization.Comp

/-- The bit bound `W = E² + E + 2` of the integers `wtC` forms when `∏ p^e < 2^E`. -/
def wtOpBits (E : ℕ) : ℕ := E * E + E + 2

namespace Comp

/-- **The overwrite loop with an invariant on the rest of the list**: if every pass on `x` with
rest `xs`, from a state satisfying `J (x :: xs)`, returns `g x s` (satisfying `J xs`) in time
`≤ t x` and space `sp` with `bits s + sp ≤ S`, the loop returns the fold in time `≤ ∑ t x` and
space `≤ S`. -/
theorem DetB.iterate_suffix {γ σ : Type} [Sized σ] {step : γ → σ → Comp σ} (g : γ → σ → σ)
    (J : List γ → σ → Prop) (t : γ → ℕ) (S : ℕ)
    (h : ∀ x xs s, J (x :: xs) s → J xs (g x s) ∧
      ∃ sp, DetB (step x s) (g x s) (t x) sp ∧ Sized.bits s + sp ≤ S) :
    ∀ (xs : List γ) (s : σ), J xs s →
      DetB (Comp.iterate step xs s) (xs.foldl (fun s x => g x s) s) (xs.map t).sum S
  | [], s, _ => (detB_pure s).mono (by simp) (Nat.zero_le _)
  | x :: xs, s, hs => by
    obtain ⟨hJ, sp, hd, hS⟩ := h x xs s hs
    have ih := DetB.iterate_suffix g J t S h xs (g x s) hJ
    refine ⟨fun ω => ?_, fun ω => ?_, fun ω => ?_⟩
    · rw [out_iterate_cons, hd.out, Option.bind_some, ih.out, List.foldl_cons]
    · rw [time_iterate_cons]
      obtain ⟨q, hq, hqt, -⟩ := hd.eq_some (evens ω)
      rw [hq]
      simp only [Option.elim_some, List.map_cons, List.sum_cons]
      have := ih.time (odds ω)
      calc q.time + (Comp.iterate step xs (g x s)).time (odds ω)
          ≤ (t x : ℕ∞) + (((xs.map t).sum : ℕ) : ℕ∞) := add_le_add hqt this
        _ = ((t x + (xs.map t).sum : ℕ) : ℕ∞) := by push_cast; rfl
    · rw [space_iterate_cons]
      obtain ⟨q, hq, -, hqs⟩ := hd.eq_some (evens ω)
      rw [hq]
      simp only [Option.elim_some]
      refine max_le ?_ (ih.space (odds ω))
      calc (Sized.bits s : ℕ∞) + q.space ≤ (Sized.bits s : ℕ∞) + (sp : ℕ∞) :=
            add_le_add le_rfl hqs
        _ = ((Sized.bits s + sp : ℕ) : ℕ∞) := by push_cast; rfl
        _ ≤ (S : ℕ∞) := by exact_mod_cast hS

end Comp

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp

/-- **`e!`** (`factC`: `e` passes of `mul`), when `e! < 2^W`. -/
theorem detB_factC {W e : ℕ} (hW : 1 ≤ W) (he : e ! < 2 ^ W) :
    DetB (prim.factC e) (e ! : ℤ) (e * (prim.C * W ^ 2)) (W + 1 + prim.C * W) := by
  have hit := DetB.iterate_range' (step := prim.factPass) (fun i f => f * (i : ℤ))
    (fun i f => 1 ≤ i ∧ f = ((i - 1) ! : ℤ)) (e + 1) (prim.C * W ^ 2) (W + 1 + prim.C * W)
    (fun i f hi hf => by
      obtain ⟨hi1, rfl⟩ := hf
      have hi' : i ≤ e := by omega
      have h1 : (i - 1) ! < 2 ^ W :=
        lt_of_le_of_lt (Nat.factorial_le (by omega : i - 1 ≤ e)) he
      have h2 : i < 2 ^ W := lt_of_le_of_lt (hi'.trans (Nat.self_le_factorial e)) he
      refine ⟨⟨by omega, ?_⟩, prim.C * W,
        prim.detB_mul hW (natAbs_natCast_lt h1) (natAbs_natCast_lt h2), ?_⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        simp only [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
      · have := bits_int_le (natAbs_natCast_lt h1); omega) e 1 1 (by omega) ⟨le_rfl, by simp⟩
  exact hit.of_out (prim.out_factC e)

/-- **The cost of `wtC`**: on a factorization list `fl` with entries `p ≥ 2`, `e ≥ 1` and
`∏ p^e < 2^E`, and `u ≤ E`, `wtC` returns `wtFrac` in time `≤ (3E + 3) · C W²` and space
`≤ 7(W + 1) + C W`, `W = wtOpBits E`. -/
theorem detB_wtC {E : ℕ} (hE : 1 ≤ E) (y : ℕ) {u : ℕ} (hu : u ≤ E) {fl : List (ℕ × ℕ)}
    (hfl : ∀ x ∈ fl, 2 ≤ x.1 ∧ 1 ≤ x.2) (hR : (fl.map fun x => x.1 ^ x.2).prod < 2 ^ E) :
    DetB (prim.wtC y u fl) (wtFrac y u fl) ((3 * E + 3) * (prim.C * wtOpBits E ^ 2))
      (7 * (wtOpBits E + 1) + prim.C * wtOpBits E) := by
  set W := wtOpBits E with hWdef
  set K := prim.C * W ^ 2 with hK
  have hEW : E ≤ W := by simp only [hWdef, wtOpBits]; nlinarith
  have hW1 : 1 ≤ W := hE.trans hEW
  have h2EW : 2 ^ E ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hEW
  have hW : ∀ {a : ℕ}, a < 2 ^ E → ((a : ℤ)).natAbs < 2 ^ W := fun h =>
    natAbs_natCast_lt (lt_of_lt_of_le h h2EW)
  have hbW : ∀ {a : ℤ}, a.natAbs < 2 ^ W → Sized.bits a ≤ W + 1 := fun h => bits_int_le h
  have hEpow : ∀ k ≤ E, E ^ k < 2 ^ (E * E) := fun k hk => by
    calc E ^ k ≤ E ^ E := Nat.pow_le_pow_right hE hk
      _ < (2 ^ E) ^ E := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
      _ = 2 ^ (E * E) := (pow_mul _ _ _).symm
  have hEEW : 2 ^ (E * E) ≤ 2 ^ W :=
    Nat.pow_le_pow_right (by norm_num) (by simp only [hWdef, wtOpBits]; omega)
  set R : List (ℕ × ℕ) → ℕ := fun xs => (xs.map fun x => x.1 ^ x.2).prod with hRdef
  have hR1 : ∀ xs : List (ℕ × ℕ), (∀ x ∈ xs, 2 ≤ x.1 ∧ 1 ≤ x.2) → 1 ≤ R xs := by
    intro xs hxs
    induction xs with
    | nil => simp [hRdef]
    | cons x xs ih =>
      simp only [hRdef, List.map_cons, List.prod_cons] at ih ⊢
      have h1 := Nat.one_le_pow x.2 x.1 (by have := (hxs x (List.mem_cons_self ..)).1; omega)
      have h2 := ih (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
      nlinarith
  -- the invariant on the rest `xs` of the list
  let J : List (ℕ × ℕ) → ℤ × ℤ × ℤ × Bool → Prop := fun xs s =>
    (∀ x ∈ xs, 2 ≤ x.1 ∧ 1 ≤ x.2) ∧ ∃ m es f : ℕ, s.1 = m ∧ s.2.1 = es ∧ s.2.2.1 = f ∧
      1 ≤ m ∧ 1 ≤ f ∧ 2 ^ es * m * R xs < 2 ^ E ∧ f ≤ E ^ es
  have hJbits : ∀ xs s, J xs s → Sized.bits s ≤ 3 * (W + 1) + 1 ∧
      ∃ m es f : ℕ, s.1 = m ∧ s.2.1 = es ∧ s.2.2.1 = f ∧ m < 2 ^ E ∧ es < E ∧
        f < 2 ^ (E * E) := by
    rintro xs ⟨M, Es, F, b⟩ ⟨hxs, m, es, f, h1, h2, h3, hm, hf, hlt, hfE⟩
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    have hR := hR1 xs hxs
    have hes2 : 2 ^ es < 2 ^ E := lt_of_le_of_lt
      (le_mul_of_le_of_one_le (le_mul_of_le_of_one_le le_rfl hm) hR) hlt
    have hes : es < E := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hes2
    have hmE : m < 2 ^ E := lt_of_le_of_lt (by
      calc m = 1 * m * 1 := by ring
        _ ≤ 2 ^ es * m * R xs := Nat.mul_le_mul (Nat.mul_le_mul_right _ Nat.one_le_two_pow) hR) hlt
    have hfE' : f < 2 ^ (E * E) := lt_of_le_of_lt hfE (hEpow es hes.le)
    refine ⟨?_, m, es, f, rfl, rfl, rfl, hmE, hes, hfE'⟩
    show Sized.bits (m : ℤ) + (Sized.bits (es : ℤ) + (Sized.bits (f : ℤ) + 1)) ≤ _
    have := hbW (hW hmE)
    have := hbW (hW (lt_trans hes Nat.lt_two_pow_self))
    have := hbW (natAbs_natCast_lt (lt_of_lt_of_le hfE' hEEW))
    omega
  -- one pass
  have hstep : ∀ x xs s, J (x :: xs) s → J xs (wtStep y x s) ∧
      ∃ sp, DetB (prim.wtPass y x s) (wtStep y x s) ((x.2 + 2) * K) sp ∧
        Sized.bits s + sp ≤ 7 * (W + 1) + prim.C * W := by
    rintro ⟨p, e⟩ xs ⟨M, Es, F, b⟩ hJ
    have hbs := (hJbits _ _ hJ).1
    obtain ⟨hxs, m, es, f, h1, h2, h3, hm, hf, hlt, hfE⟩ := hJ
    dsimp only at h1 h2 h3
    subst h1 h2 h3
    have hpe := hxs (p, e) (List.mem_cons_self ..)
    have hxs' : ∀ x ∈ xs, 2 ≤ x.1 ∧ 1 ≤ x.2 := fun x hx => hxs x (List.mem_cons_of_mem _ hx)
    have hR := hR1 xs hxs'
    have hRc : R ((p, e) :: xs) = p ^ e * R xs := by simp [hRdef]
    rw [hRc] at hlt
    have hp1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ (by dsimp only at hpe; omega)
    have h2e : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hpe.1 e
    have hlt' : 2 ^ es * m * p ^ e * R xs < 2 ^ E := by
      calc 2 ^ es * m * p ^ e * R xs = 2 ^ es * m * (p ^ e * R xs) := by ring
        _ < 2 ^ E := hlt
    have hmp : m * p ^ e < 2 ^ E := lt_of_le_of_lt (by
      calc m * p ^ e = 1 * m * p ^ e * 1 := by ring
        _ ≤ 2 ^ es * m * p ^ e * R xs := Nat.mul_le_mul (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ Nat.one_le_two_pow)) hR) hlt'
    have hpeE : p ^ e < 2 ^ E := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by omega)) hmp
    have hese : 2 ^ (es + e) * m * R xs < 2 ^ E := lt_of_le_of_lt (by
      calc 2 ^ (es + e) * m * R xs = 2 ^ es * m * 2 ^ e * R xs := by rw [pow_add]; ring
        _ ≤ 2 ^ es * m * p ^ e * R xs :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2e)) hlt'
    have hesE : es + e < E := by
      have : 2 ^ (es + e) < 2 ^ E := lt_of_le_of_lt (by
        calc 2 ^ (es + e) = 2 ^ (es + e) * 1 * 1 := by ring
          _ ≤ 2 ^ (es + e) * m * R xs := Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hR) hese
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    unfold wtPass wtStep
    dsimp only
    split_ifs with h1 h2
    · -- `p > y`
      refine ⟨⟨hxs', m, es, f, rfl, rfl, rfl, hm, hf, lt_of_le_of_lt ?_ hlt, hfE⟩, 0,
        (detB_pure _).mono (Nat.zero_le _) le_rfl, by omega⟩
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    · -- `p ≤ y/2`: `M_sm ← M_sm · p^e`
      have hpow : ∀ j ≤ e, (((p : ℤ)) ^ j).natAbs < 2 ^ W := fun j hj => by
        rw [show ((p : ℤ)) ^ j = ((p ^ j : ℕ) : ℤ) by push_cast; rfl]
        exact hW (lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hj) hpeE)
      have hq := prim.detB_powC (p : ℤ) e hW1 (by
        have := hpow 1 (by dsimp only at hpe; omega); rwa [pow_one] at this) hpow
      have hmul := prim.detB_mul hW1 (hW (a := m) (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hp1)
        hmp)) (hpow e le_rfl)
      have hmq : (((m : ℤ) * (p : ℤ) ^ e)).natAbs < 2 ^ W := by
        rw [show ((m : ℤ) * (p : ℤ) ^ e) = ((m * p ^ e : ℕ) : ℤ) by push_cast; rfl]
        exact hW hmp
      refine ⟨⟨hxs', m * p ^ e, es, f, by push_cast; rfl, rfl, rfl, Nat.one_le_iff_ne_zero.2
        (Nat.mul_ne_zero (by omega) (by omega)), hf, by
          calc 2 ^ es * (m * p ^ e) * R xs = 2 ^ es * m * (p ^ e * R xs) := by ring
            _ < 2 ^ E := hlt, hfE⟩, 2 * (W + 1) + prim.C * W, ?_, by omega⟩
      refine DetB.bind_le hq (DetB.bind_le hmul (detB_pure _) le_rfl le_rfl) ?_ ?_
      · rw [hK]; nlinarith
      · have h1' := hbW (hpow e le_rfl)
        have h2' := hbW hmq
        simp only [add_zero]
        refine max_le (by omega) ?_
        have : max (prim.C * W) (Sized.bits ((m : ℤ) * (p : ℤ) ^ e)) ≤ W + 1 + prim.C * W :=
          max_le (by omega) (by omega)
        omega
    · -- `y/2 < p ≤ y`: `E ← E + e`, `∏ e_q! ← ∏ e_q! · e!`
      have heE : e < E := by omega
      have hfact : e ! ≤ E ^ e := (Nat.factorial_le_pow e).trans (Nat.pow_le_pow_left heE.le e)
      have hfe : f * e ! ≤ E ^ (es + e) := by
        rw [pow_add]; exact Nat.mul_le_mul hfE hfact
      have hfe' : f * e ! < 2 ^ W :=
        lt_of_lt_of_le (lt_of_le_of_lt hfe (hEpow _ hesE.le)) hEEW
      have hef : e ! < 2 ^ W := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ hf) hfe'
      have hff : f < 2 ^ W :=
        lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.factorial_pos e)) hfe'
      have hadd := prim.detB_add hW1 (hW (a := es) (by
        have := (Nat.lt_two_pow_self (n := es)); have := Nat.pow_le_pow_right (n := 2)
          (by norm_num) (by omega : es ≤ E); omega))
        (hW (a := e) (lt_trans heE Nat.lt_two_pow_self))
      have hfac := prim.detB_factC hW1 hef
      have hmul := prim.detB_mul hW1 (natAbs_natCast_lt hff) (natAbs_natCast_lt hef)
      refine ⟨⟨hxs', m, es + e, f * e !, rfl, by push_cast; rfl, by push_cast; rfl, hm,
        Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (Nat.factorial_ne_zero e)), hese,
        hfe⟩, 3 * (W + 1) + prim.C * W, ?_, by omega⟩
      refine DetB.bind_le hadd (DetB.bind_le hfac (DetB.bind_le hmul (detB_pure _) le_rfl le_rfl)
        le_rfl le_rfl) ?_ ?_
      · rw [hK]; nlinarith
      · have h1' := hbW (a := (es : ℤ) + e) (by
          rw [show ((es : ℤ) + e) = ((es + e : ℕ) : ℤ) by push_cast; rfl]
          exact hW (lt_trans hesE Nat.lt_two_pow_self))
        have h2' := hbW (natAbs_natCast_lt hef)
        have h3' := hbW (a := (f : ℤ) * (e ! : ℤ)) (by
          rw [show ((f : ℤ) * (e ! : ℤ)) = ((f * e ! : ℕ) : ℤ) by push_cast; rfl]
          exact natAbs_natCast_lt hfe')
        simp only [add_zero]
        have : max (prim.C * W) (Sized.bits ((f : ℤ) * (e ! : ℤ))) ≤ W + 1 + prim.C * W :=
          max_le (by omega) (by omega)
        have : max (W + 1 + prim.C * W) (Sized.bits (e ! : ℤ) +
            max (prim.C * W) (Sized.bits ((f : ℤ) * (e ! : ℤ)))) ≤ 2 * (W + 1) + prim.C * W :=
          max_le (by omega) (by omega)
        refine max_le (by omega) ?_
        omega
  have hJ0 : J fl (1, 0, 1, true) :=
    ⟨hfl, 1, 0, 1, rfl, rfl, rfl, le_rfl, le_rfl, by simpa [hRdef] using hR, by simp⟩
  have hit := DetB.iterate_suffix (step := prim.wtPass y) (wtStep y) J (fun x => (x.2 + 2) * K)
    (7 * (W + 1) + prim.C * W) hstep fl _ hJ0
  -- the passes: `∑ (e + 2) ≤ 3 ∑ e < 3E`
  have hsum : ∀ xs : List (ℕ × ℕ), (∀ x ∈ xs, 2 ≤ x.1 ∧ 1 ≤ x.2) →
      (xs.map fun x => (x.2 + 2) * K).sum ≤ 3 * (xs.map (·.2)).sum * K ∧
        2 ^ (xs.map (·.2)).sum ≤ R xs := by
    intro xs
    induction xs with
    | nil => intro _; simp [hRdef]
    | cons x xs ih =>
      intro hx
      obtain ⟨ih1, ih2⟩ := ih fun z hz => hx z (List.mem_cons_of_mem _ hz)
      have hx0 := hx x (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons, hRdef, List.prod_cons] at ih1 ih2 ⊢
      refine ⟨?_, ?_⟩
      · have : (x.2 + 2) * K ≤ 3 * x.2 * K := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      · rw [pow_add]; exact Nat.mul_le_mul (Nat.pow_le_pow_left hx0.1 _) ih2
  obtain ⟨hs1, hs2⟩ := hsum fl hfl
  have hsumE : (fl.map (·.2)).sum < E :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).1 (lt_of_le_of_lt hs2 hR)
  -- the end: `4u`, `E + 1`, `4u ∏ e_q!`
  set sF := fl.foldl (fun s x => wtStep y x s) (1, 0, 1, true) with hsF
  have hJF : J [] sF := by
    have key : ∀ (xs : List (ℕ × ℕ)) (s : ℤ × ℤ × ℤ × Bool), J xs s →
        J [] (xs.foldl (fun s x => wtStep y x s) s) := by
      intro xs
      induction xs with
      | nil => intro s hs; exact hs
      | cons x xs ih => intro s hs; exact ih _ (hstep x xs s hs).1
    exact key fl _ hJ0
  obtain ⟨hbF, m, es, f, hm', hes', hf', hmE, hesE, hfE⟩ := hJbits _ _ hJF
  have hE2 : E + 2 ≤ W := by simp only [hWdef, wtOpBits]; nlinarith
  have h4u : 4 * u < 2 ^ (E + 2) := by
    rw [pow_add]; have := (Nat.lt_two_pow_self (n := E)); omega
  have h4W : ((4 : ℤ)).natAbs < 2 ^ W := by
    have : (4 : ℕ) < 2 ^ W := lt_of_lt_of_le (by norm_num : 4 < 2 ^ 3)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    simpa using this
  have hfu := prim.detB_mul hW1 (a := 4) (b := u) h4W
    (hW (lt_of_le_of_lt hu Nat.lt_two_pow_self))
  have hfu' : ((4 : ℤ) * u).natAbs < 2 ^ (E + 2) := by
    rw [show ((4 : ℤ) * u) = ((4 * u : ℕ) : ℤ) by push_cast; rfl]; exact natAbs_natCast_lt h4u
  have hd : ((4 : ℤ) * u * sF.2.2.1).natAbs < 2 ^ W := by
    have := natAbs_mul_lt (b := sF.2.2.1) (e₂ := E * E) hfu'
      (by rw [hf']; exact natAbs_natCast_lt hfE)
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num)
      (by simp only [hWdef, wtOpBits]; omega))
  have hadd := prim.detB_add hW1 (a := sF.2.1) (b := 1)
    (by rw [hes']; exact hW (lt_trans hesE Nat.lt_two_pow_self))
    (by simpa using Nat.one_lt_two_pow (by omega : W ≠ 0))
  have he1 : (sF.2.1 + 1).natAbs < 2 ^ W := by
    rw [hes', show ((es : ℤ) + 1) = ((es + 1 : ℕ) : ℤ) by push_cast; rfl]
    exact hW (lt_of_le_of_lt hesE Nat.lt_two_pow_self)
  have hmul := prim.detB_mul hW1 (a := 4 * u) (b := sF.2.2.1) (natAbs_mono hfu' hE2)
    (by rw [hf']; exact natAbs_natCast_lt (lt_of_lt_of_le hfE hEEW))
  have hb4 := hbW (natAbs_mono hfu' hE2)
  have hb1 := hbW he1
  have hb2 := hbW hd
  unfold wtC
  refine DetB.bind_le (t₂ := 3 * K) (s₂ := 3 * (W + 1) + prim.C * W) hit ?_ ?_ ?_
  · refine DetB.bind_le hfu (DetB.bind_le hadd (DetB.bind_le hmul (detB_pure _) le_rfl le_rfl)
      le_rfl le_rfl) ?_ ?_
    · rw [hK]; omega
    · simp only [add_zero]
      have : max (prim.C * W) (Sized.bits (4 * (u : ℤ) * sF.2.2.1)) ≤ W + 1 + prim.C * W :=
        max_le (by omega) (by omega)
      have : max (prim.C * W) (Sized.bits (sF.2.1 + 1) +
          max (prim.C * W) (Sized.bits (4 * (u : ℤ) * sF.2.2.1))) ≤ 2 * (W + 1) + prim.C * W :=
        max_le (by omega) (by omega)
      exact max_le (by omega) (by omega)
  · have : (fl.map fun x => (x.2 + 2) * K).sum ≤ 3 * E * K :=
      hs1.trans (Nat.mul_le_mul_right _ (by omega))
    exact (Nat.add_le_add_right this _).trans (le_of_eq (by ring))
  · exact max_le le_rfl (by omega)

end Primitives

end IntegerFactorization
