module

public import IntegerFactorization.Sec6.LapSamplerCost
public import IntegerFactorization.Params.Exists

@[expose] public section

/-!
# The fixed-point series of Lemma 2.8 as computations (proof of Lemma 2.8, PDF pp. 12–13)

The truncated exponential series `FixedPoint.expSum` computed by §2.1 arithmetic
(`Primitives.expSumC`): `2^W` (`pow2C`), then one overwrite pass per term on the state
`(2^W cⁱ, dⁱ i!, partial sum, i)`: the term `⌊2^W cⁱ / (dⁱ i!)⌋` (`divmod`), the sum and the
counter (`add`), the next numerator and denominator (`mul`). Its value is `expSum` on every coin
sequence and its cost is `(W + 6n)` §2.1 steps on operands below `2^E` (`detB_expSumC`).
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp
open _root_.IntegerFactorization.Comp LapCost

namespace FixedPoint

/-- One term of the exponential series on the state `(num, den, sum, i)`. -/
def expStep (c d : ℤ) (s : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if s.2.1 = 0 then s else
    (s.1 * c, s.2.1 * d * (s.2.2.2 + 1), s.2.2.1 + s.1 / s.2.1, s.2.2.2 + 1)

/-- The state after `j` terms. -/
def expState (W c d j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  (2 ^ W * c ^ j, d ^ j * j.factorial, (expSum W c d j : ℕ), j)

theorem expStep_state {W c d : ℕ} (hd : 1 ≤ d) (j : ℕ) :
    expStep c d (expState W c d j) = expState W c d (j + 1) := by
  have hden : ((d : ℤ) ^ j * (j.factorial : ℤ)) ≠ 0 := by
    have : (0 : ℤ) < d := by exact_mod_cast hd
    positivity
  unfold expStep expState
  simp only [hden, if_false]
  refine Prod.ext (by push_cast; ring) (Prod.ext (by push_cast [Nat.factorial_succ]; ring)
    (Prod.ext ?_ (by push_cast; ring)))
  simp only [expSum, Finset.sum_range_succ, expTerm]
  push_cast
  ring

/-- One term of the `atanh` series on the state `(2^W a^{2i+1}, b^{2i+1}, sum, 2i+1)`. -/
def atanhStep (a2 b2 : ℤ) (s : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ × ℤ :=
  if s.2.2.2 * s.2.1 = 0 then s else
    (s.1 * a2, s.2.1 * b2, s.2.2.1 + s.1 / (s.2.2.2 * s.2.1), s.2.2.2 + 2)

/-- The state after `j` terms. -/
def atanhState (W a b j : ℕ) : ℤ × ℤ × ℤ × ℤ :=
  (2 ^ W * a ^ (2 * j + 1), b ^ (2 * j + 1), (atanhSum W a b j : ℕ), 2 * j + 1)

theorem atanhStep_state {W a b : ℕ} (hb : 1 ≤ b) (j : ℕ) :
    atanhStep ((a : ℤ) * a) ((b : ℤ) * b) (atanhState W a b j) = atanhState W a b (j + 1) := by
  have hden : ((2 * (j : ℤ) + 1) * (b : ℤ) ^ (2 * j + 1)) ≠ 0 := by
    have : (0 : ℤ) < b := by exact_mod_cast hb
    positivity
  unfold atanhStep atanhState
  simp only [hden, if_false]
  refine Prod.ext (by push_cast; ring) (Prod.ext (by push_cast; ring)
    (Prod.ext ?_ (by push_cast; ring)))
  simp only [atanhSum, Finset.sum_range_succ, atanhTerm]
  push_cast
  ring

end FixedPoint

namespace Primitives

variable (prim : Primitives)

open FixedPoint

/-- One pass of `expSumC` (`expStep` by §2.1 `divmod`, `add`, `mul`). -/
noncomputable def expPass (c d : ℤ) (_ : Unit) (s : ℤ × ℤ × ℤ × ℤ) : Comp (ℤ × ℤ × ℤ × ℤ) :=
  if h : s.2.1 = 0 then Comp.pure s else
  (prim.divmod s.1 s.2.1 h).run >>=ᶜ fun qr =>
  (prim.add s.2.2.1 qr.1).run >>=ᶜ fun sum =>
  (prim.add s.2.2.2 1).run >>=ᶜ fun k =>
  (prim.mul s.1 c).run >>=ᶜ fun num =>
  (prim.mul s.2.1 d).run >>=ᶜ fun dd =>
  (prim.mul dd k).run >>=ᶜ fun den =>
  Comp.pure (num, den, sum, k)

/-- **`∑_{i<n} ⌊2^W cⁱ / (dⁱ i!)⌋`** by §2.1 arithmetic. -/
noncomputable def expSumC (W : ℕ) (c d : ℤ) (n : ℕ) : Comp ℤ :=
  prim.pow2C W >>=ᶜ fun p =>
  Comp.iterate (prim.expPass c d) (List.replicate n ()) (p, 1, 0, 0) >>=ᶜ fun s =>
  Comp.pure s.2.2.1

theorem bits_four_le {a b c e : ℤ} {E : ℕ} (ha : a.natAbs < 2 ^ E) (hb : b.natAbs < 2 ^ E)
    (hc : c.natAbs < 2 ^ E) (he : e.natAbs < 2 ^ E) : Sized.bits (a, b, c, e) ≤ 4 * (E + 1) := by
  have := bits_int_le ha; have := bits_int_le hb; have := bits_int_le hc; have := bits_int_le he
  show Sized.bits a + (Sized.bits b + (Sized.bits c + Sized.bits e)) ≤ _
  omega

theorem ok_expPass (c d : ℤ) (u : Unit) (s : ℤ × ℤ × ℤ × ℤ) : (prim.expPass c d u s).Ok := by
  rw [expPass]
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_pure _

theorem ok_expSumC (W : ℕ) (c d : ℤ) (n : ℕ) : (prim.expSumC W c d n).Ok := by
  rw [expSumC]
  refine Comp.ok_bind (prim.ok_pow2C _) fun _ => Comp.ok_bind ?_ fun _ => Comp.ok_pure _
  exact ⟨Comp.meas_iterate _ (fun x s => (prim.ok_expPass _ _ x s).1) _ _,
    Comp.returns_iterate _ (fun x s => (prim.ok_expPass _ _ x s).2) _ _⟩

/-- The operands of `expSumC` stay below `2^E`. -/
structure ExpBound (W c d n E : ℕ) : Prop where
  hd : 1 ≤ d
  hW : W + 2 ≤ E
  cE : c < 2 ^ E
  dE : d < 2 ^ E
  num : 2 ^ W * (c + 1) ^ n * (n + 1) < 2 ^ E
  den : (d + 1) ^ n * n.factorial * (n + 1) < 2 ^ E

theorem expSum_le (W c d j : ℕ) : expSum W c d j ≤ j * (2 ^ W * (c + 1) ^ j) := by
  unfold expSum
  calc ∑ i ∈ Finset.range j, expTerm W c d i ≤ ∑ _i ∈ Finset.range j, 2 ^ W * (c + 1) ^ j :=
        Finset.sum_le_sum fun i hi => (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_left (Nat.le_succ c) i).trans
            (Nat.pow_le_pow_right (by omega) (Finset.mem_range.1 hi).le)))
    _ = j * (2 ^ W * (c + 1) ^ j) := by simp

theorem ExpBound.state_lt {W c d n E : ℕ} (h : ExpBound W c d n E) {j : ℕ} (hj : j ≤ n) :
    2 ^ W * c ^ j < 2 ^ E ∧ d ^ j * j.factorial < 2 ^ E ∧
      expSum W c d j < 2 ^ E ∧ j < 2 ^ E := by
  have hA : 2 ^ W * (c + 1) ^ j * (j + 1) ≤ 2 ^ W * (c + 1) ^ n * (n + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)) (by omega)
  have hB : d ^ j * j.factorial ≤ (d + 1) ^ n * n.factorial * (n + 1) := by
    calc d ^ j * j.factorial ≤ (d + 1) ^ n * n.factorial :=
          Nat.mul_le_mul ((Nat.pow_le_pow_left (Nat.le_succ d) j).trans
            (Nat.pow_le_pow_right (by omega) hj)) (Nat.factorial_le hj)
      _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
  have hc : 2 ^ W * c ^ j ≤ 2 ^ W * (c + 1) ^ j * (j + 1) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ c) j)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hs := expSum_le W c d j
  have hs' : j * (2 ^ W * (c + 1) ^ j) ≤ 2 ^ W * (c + 1) ^ j * (j + 1) := by
    rw [mul_comm j]; exact Nat.mul_le_mul_left _ (Nat.le_succ j)
  have hj1 : j + 1 ≤ 2 ^ W * (c + 1) ^ j * (j + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.two_pow_pos W) (pow_pos (by omega) _))
  have := h.num
  exact ⟨by omega, by have := h.den; omega, by omega, by omega⟩

theorem natAbs_cast_lt {a : ℕ} {z : ℤ} {E : ℕ} (hz : z = (a : ℤ)) (h : a < 2 ^ E) :
    z.natAbs < 2 ^ E := by subst hz; simpa using h

theorem detB_expPass {W c d n E : ℕ} (h : ExpBound W c d n E) {j : ℕ} (hj : j < n) :
    DetB (prim.expPass c d () (expState W c d j)) (expState W c d (j + 1))
      (6 * (prim.C * E ^ 2)) (7 * (E + 1) + prim.C * E) := by
  obtain ⟨a1, a2, a3, a4⟩ := h.state_lt hj.le
  obtain ⟨b1, b2, b3, b4⟩ := h.state_lt hj
  have hE1 : 1 ≤ E := by have := h.hW; omega
  have hdd : d ^ (j + 1) * j.factorial < 2 ^ E :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.factorial_le (Nat.le_succ j))) b2
  have hd0 : (0 : ℤ) < (d : ℤ) ^ j * (j.factorial : ℤ) := by
    have : (0 : ℤ) < d := by exact_mod_cast h.hd
    positivity
  have hval := expStep_state (W := W) (c := c) h.hd j
  unfold expStep expState at hval
  simp only [hd0.ne', if_false] at hval
  unfold expPass expState
  simp only [hd0.ne', dif_neg, not_false_eq_true]
  rw [← hval]
  set num : ℤ := 2 ^ W * (c : ℤ) ^ j
  set den : ℤ := (d : ℤ) ^ j * (j.factorial : ℤ)
  set sm : ℤ := ((expSum W c d j : ℕ) : ℤ)
  have hn : num.natAbs < 2 ^ E := natAbs_cast_lt (a := 2 ^ W * c ^ j) (by simp [num]) a1
  have hdn : den.natAbs < 2 ^ E := natAbs_cast_lt (a := d ^ j * j.factorial) (by simp [den]) a2
  have hsm : sm.natAbs < 2 ^ E := natAbs_cast_lt rfl a3
  have hk : (j : ℤ).natAbs < 2 ^ E := natAbs_cast_lt rfl a4
  have hq : (num / den).natAbs < 2 ^ E := lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) hn
  have hsq : (sm + num / den).natAbs < 2 ^ E := by
    refine natAbs_cast_lt (a := expSum W c d (j + 1)) ?_ b3
    simp only [sm, expSum, Finset.sum_range_succ, expTerm, num, den]; push_cast; ring
  have hk1 : ((j : ℤ) + 1).natAbs < 2 ^ E := natAbs_cast_lt (a := j + 1) (by push_cast; rfl) b4
  have hone : (1 : ℤ).natAbs < 2 ^ E := by simpa using Nat.one_lt_two_pow (by omega : E ≠ 0)
  have hc : (c : ℤ).natAbs < 2 ^ E := natAbs_cast_lt rfl h.cE
  have hd : (d : ℤ).natAbs < 2 ^ E := natAbs_cast_lt rfl h.dE
  have hnc : (num * c).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := 2 ^ W * c ^ (j + 1)) (by simp only [num]; push_cast; ring) b1
  have hdd' : (den * d).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := d ^ (j + 1) * j.factorial) (by simp only [den]; push_cast; ring) hdd
  have e1 := bits_divmod_le hn hd0 hdn
  have e2 := bits_int_le hsq
  have e3 := bits_int_le hk1
  have e4 := bits_int_le hnc
  have e5 := bits_int_le hdd'
  have hden' : (den * d * ((j : ℤ) + 1)).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := d ^ (j + 1) * (j + 1).factorial)
      (by simp only [den]; push_cast [Nat.factorial_succ]; ring) b2
  have e6 := bits_int_le hden'
  set T := prim.C * E ^ 2
  set U := prim.C * E
  refine (prim.detB_divmod hd0.ne' hE1 hn hdn).bind_le (t₂ := 5 * T) (s₂ := 5 * (E + 1) + U) ?_
    (by omega) (by omega)
  refine (prim.detB_add hE1 hsm hq).bind_le (t₂ := 4 * T) (s₂ := 4 * (E + 1) + U) ?_
    (by omega) (by omega)
  refine (prim.detB_add hE1 hk hone).bind_le (t₂ := 3 * T) (s₂ := 3 * (E + 1) + U) ?_
    (by omega) (by omega)
  refine (prim.detB_mul hE1 hn hc).bind_le (t₂ := 2 * T) (s₂ := 2 * (E + 1) + U) ?_
    (by omega) (by omega)
  refine (prim.detB_mul hE1 hdn hd).bind_le (t₂ := T) (s₂ := (E + 1) + U) ?_
    (by omega) (by omega)
  refine (prim.detB_mul hE1 hdd' hk1).bind_le (t₂ := 0) (s₂ := 0) (detB_pure _)
    (by omega) (by omega)

theorem foldl_expPass_state {W c d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (List.replicate n ()).foldl (fun s _ => expStep c d s) (expState W c d 0) =
      expState W c d n := by
  have := foldl_inv (fun _ s => expStep c d s) (fun j s => s = expState W c d j) n
    (fun k _ s _ hs => by subst hs; exact expStep_state hd k) (List.replicate n ()) 0 _
    (by simp) rfl
  simpa using this

/-- **`expSumC`**: value `expSum W c d n`, time `(W + 6n) C E²`, space `12(E + 1) + C E`. -/
theorem detB_expSumC {W c d n E : ℕ} (h : ExpBound W c d n E) :
    DetB (prim.expSumC W c d n) (expSum W c d n : ℤ) ((W + 6 * n) * (prim.C * E ^ 2))
      (12 * (E + 1) + prim.C * E) := by
  have hp := prim.detB_pow2C W h.hW
  have hit := DetB.iterate (step := prim.expPass c d) (fun _ s => expStep c d s)
    (fun j s => s = expState W c d j) n (6 * (prim.C * E ^ 2)) (11 * (E + 1) + prim.C * E)
    (fun k x s hk hs => by
      subst hs
      refine ⟨expStep_state h.hd k, 7 * (E + 1) + prim.C * E, ?_, ?_⟩
      · rw [expStep_state h.hd k]; exact prim.detB_expPass h hk
      · obtain ⟨a1, a2, a3, a4⟩ := h.state_lt hk.le
        have := bits_four_le
          (natAbs_cast_lt (z := (2 : ℤ) ^ W * (c : ℤ) ^ k) (a := 2 ^ W * c ^ k) (by simp) a1)
          (natAbs_cast_lt (z := (d : ℤ) ^ k * (k.factorial : ℤ)) (a := d ^ k * k.factorial)
            (by simp) a2)
          (natAbs_cast_lt (z := ((expSum W c d k : ℕ) : ℤ)) rfl a3)
          (natAbs_cast_lt (z := (k : ℤ)) rfl a4)
        unfold expState; omega)
    (List.replicate n ()) 0 (expState W c d 0) (by simp) rfl
  rw [foldl_expPass_state h.hd] at hit
  have h0 : ((2 : ℤ) ^ W, (1 : ℤ), (0 : ℤ), (0 : ℤ)) = expState W c d 0 := by
    simp [expState, expSum]
  unfold expSumC
  simp only [List.length_replicate] at hit
  have r := hp.bind (f := fun p =>
    Comp.iterate (prim.expPass c d) (List.replicate n ()) (p, 1, 0, 0) >>=ᶜ fun s =>
      Comp.pure s.2.2.1) (by
      rw [h0]; exact hit.bind (detB_pure (expState W c d n).2.2.1))
  refine r.mono (by ring_nf; omega) ?_
  have := bits_int_le (two_pow_natAbs W ▸ Nat.pow_lt_pow_right (by norm_num) (by
    have := h.hW; omega) : ((2 : ℤ) ^ W).natAbs < 2 ^ E)
  obtain ⟨a1, a2, a3, a4⟩ := h.state_lt le_rfl
  have hst : Sized.bits (expState W c d n) ≤ 4 * (E + 1) := bits_four_le
    (natAbs_cast_lt (z := (2 : ℤ) ^ W * (c : ℤ) ^ n) (a := 2 ^ W * c ^ n) (by simp) a1)
    (natAbs_cast_lt (z := (d : ℤ) ^ n * (n.factorial : ℤ)) (a := d ^ n * n.factorial)
      (by simp) a2)
    (natAbs_cast_lt (z := ((expSum W c d n : ℕ) : ℤ)) rfl a3) (natAbs_cast_lt (z := (n : ℤ)) rfl a4)
  simp only [Nat.add_zero]
  omega

/-- One pass of `atanhSumC` (`atanhStep` by §2.1 `mul`, `divmod`, `add`). -/
noncomputable def atanhPass (a2 b2 : ℤ) (_ : Unit) (s : ℤ × ℤ × ℤ × ℤ) :
    Comp (ℤ × ℤ × ℤ × ℤ) :=
  (prim.mul s.2.2.2 s.2.1).run >>=ᶜ fun den =>
  if h : den = 0 then Comp.pure s else
  (prim.divmod s.1 den h).run >>=ᶜ fun qr =>
  (prim.add s.2.2.1 qr.1).run >>=ᶜ fun sum =>
  (prim.mul s.1 a2).run >>=ᶜ fun num =>
  (prim.mul s.2.1 b2).run >>=ᶜ fun bp =>
  (prim.add s.2.2.2 2).run >>=ᶜ fun k =>
  Comp.pure (num, bp, sum, k)

/-- **`∑_{i<n} ⌊2^W a^{2i+1} / ((2i+1) b^{2i+1})⌋`** by §2.1 arithmetic. -/
noncomputable def atanhSumC (W : ℕ) (a b : ℤ) (n : ℕ) : Comp ℤ :=
  prim.pow2C W >>=ᶜ fun p => (prim.mul p a).run >>=ᶜ fun pa =>
  (prim.mul a a).run >>=ᶜ fun a2 => (prim.mul b b).run >>=ᶜ fun b2 =>
  Comp.iterate (prim.atanhPass a2 b2) (List.replicate n ()) (pa, b, 0, 1) >>=ᶜ fun s =>
  Comp.pure s.2.2.1

theorem ok_atanhPass (a2 b2 : ℤ) (u : Unit) (s : ℤ × ℤ × ℤ × ℤ) :
    (prim.atanhPass a2 b2 u s).Ok := by
  rw [atanhPass]
  refine Comp.ok_bind (DetCost.ok_run _) fun den => ?_
  split
  · exact Comp.ok_pure _
  · exact Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
      Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_pure _

theorem ok_atanhSumC (W : ℕ) (a b : ℤ) (n : ℕ) : (prim.atanhSumC W a b n).Ok := by
  rw [atanhSumC]
  refine Comp.ok_bind (prim.ok_pow2C _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind (DetCost.ok_run _) fun _ => Comp.ok_bind (DetCost.ok_run _) fun _ =>
    Comp.ok_bind ?_ fun _ => Comp.ok_pure _
  exact ⟨Comp.meas_iterate _ (fun x s => (prim.ok_atanhPass _ _ x s).1) _ _,
    Comp.returns_iterate _ (fun x s => (prim.ok_atanhPass _ _ x s).2) _ _⟩

/-- The operands of `atanhSumC` stay below `2^E`. -/
structure AtanhBound (W a b n E : ℕ) : Prop where
  hb : 1 ≤ b
  hW : W + 2 ≤ E
  aE : a * a + a < 2 ^ E
  bE : b * b + b < 2 ^ E
  num : 2 ^ W * (a + 1) ^ (2 * n + 1) * (n + 1) < 2 ^ E
  den : (2 * n + 1) * (b + 1) ^ (2 * n + 1) < 2 ^ E

theorem atanhSum_le (W a b j : ℕ) : atanhSum W a b j ≤ j * (2 ^ W * (a + 1) ^ (2 * j + 1)) := by
  unfold atanhSum
  calc ∑ i ∈ Finset.range j, atanhTerm W a b i
      ≤ ∑ _i ∈ Finset.range j, 2 ^ W * (a + 1) ^ (2 * j + 1) :=
        Finset.sum_le_sum fun i hi => (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _
          ((Nat.pow_le_pow_left (Nat.le_succ a) _).trans
            (Nat.pow_le_pow_right (by omega) (by have := Finset.mem_range.1 hi; omega))))
    _ = j * (2 ^ W * (a + 1) ^ (2 * j + 1)) := by simp

theorem AtanhBound.state_lt {W a b n E : ℕ} (h : AtanhBound W a b n E) {j : ℕ} (hj : j ≤ n) :
    2 ^ W * a ^ (2 * j + 1) < 2 ^ E ∧ (2 * j + 1) * b ^ (2 * j + 1) < 2 ^ E ∧
      b ^ (2 * j + 1) < 2 ^ E ∧ atanhSum W a b j < 2 ^ E ∧ 2 * j + 1 < 2 ^ E := by
  have hA : 2 ^ W * (a + 1) ^ (2 * j + 1) * (j + 1) ≤ 2 ^ W * (a + 1) ^ (2 * n + 1) * (n + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))) (by omega)
  have hB : (2 * j + 1) * b ^ (2 * j + 1) ≤ (2 * n + 1) * (b + 1) ^ (2 * n + 1) :=
    Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.le_succ b) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hb1 : b ^ (2 * j + 1) ≤ (2 * j + 1) * b ^ (2 * j + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hc : 2 ^ W * a ^ (2 * j + 1) ≤ 2 ^ W * (a + 1) ^ (2 * j + 1) * (j + 1) :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a) _)).trans
      (Nat.le_mul_of_pos_right _ (by omega))
  have hs := atanhSum_le W a b j
  have hs' : j * (2 ^ W * (a + 1) ^ (2 * j + 1)) ≤ 2 ^ W * (a + 1) ^ (2 * j + 1) * (j + 1) := by
    rw [mul_comm j]; exact Nat.mul_le_mul_left _ (Nat.le_succ j)
  have hk : 2 * j + 1 ≤ (2 * j + 1) * b ^ (2 * j + 1) :=
    Nat.le_mul_of_pos_right _ (pow_pos (by have := h.hb; omega) _)
  have := h.num; have := h.den
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem detB_atanhPass {W a b n E : ℕ} (h : AtanhBound W a b n E) {j : ℕ} (hj : j < n) :
    DetB (prim.atanhPass ((a : ℤ) * a) ((b : ℤ) * b) () (atanhState W a b j))
      (atanhState W a b (j + 1)) (6 * (prim.C * E ^ 2)) (7 * (E + 1) + prim.C * E) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h.state_lt hj.le
  obtain ⟨b1, -, b3, b4, b5⟩ := h.state_lt hj
  have hE1 : 1 ≤ E := by have := h.hW; omega
  have hd0 : (0 : ℤ) < (2 * (j : ℤ) + 1) * (b : ℤ) ^ (2 * j + 1) := by
    have : (0 : ℤ) < b := by exact_mod_cast h.hb
    positivity
  have hval := atanhStep_state (W := W) (a := a) h.hb j
  unfold atanhStep atanhState at hval
  simp only [hd0.ne', if_false] at hval
  unfold atanhPass atanhState
  rw [← hval]
  set num : ℤ := 2 ^ W * (a : ℤ) ^ (2 * j + 1)
  set bp : ℤ := (b : ℤ) ^ (2 * j + 1)
  set sm : ℤ := ((atanhSum W a b j : ℕ) : ℤ)
  set k : ℤ := 2 * (j : ℤ) + 1
  have hn : num.natAbs < 2 ^ E := natAbs_cast_lt (a := 2 ^ W * a ^ (2 * j + 1)) (by simp [num]) a1
  have hden : (k * bp).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := (2 * j + 1) * b ^ (2 * j + 1)) (by simp only [k, bp]; push_cast; ring) a2
  have hbp : bp.natAbs < 2 ^ E := natAbs_cast_lt (a := b ^ (2 * j + 1)) (by simp [bp]) a3
  have hsm : sm.natAbs < 2 ^ E := natAbs_cast_lt rfl a4
  have hk : k.natAbs < 2 ^ E :=
    natAbs_cast_lt (a := 2 * j + 1) (by simp only [k]; push_cast; ring) a5
  have hq : (num / (k * bp)).natAbs < 2 ^ E := lt_of_le_of_lt (Int.natAbs_ediv_le_natAbs _ _) hn
  have hsq : (sm + num / (k * bp)).natAbs < 2 ^ E := by
    refine natAbs_cast_lt (a := atanhSum W a b (j + 1)) ?_ b4
    simp only [sm, atanhSum, Finset.sum_range_succ, atanhTerm, num, k, bp]; push_cast; ring
  have ha2 : ((a : ℤ) * a).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := a * a) (by push_cast; ring) (by have := h.aE; omega)
  have hb2 : ((b : ℤ) * b).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := b * b) (by push_cast; ring) (by have := h.bE; omega)
  have htwo : (2 : ℤ).natAbs < 2 ^ E := two_natAbs_lt (by have := h.hW; omega)
  have hna : (num * (a * a)).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := 2 ^ W * a ^ (2 * (j + 1) + 1)) (by simp only [num]; push_cast; ring) b1
  have hbb : (bp * (b * b)).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := b ^ (2 * (j + 1) + 1)) (by simp only [bp]; push_cast; ring) b3
  have hk2 : (k + 2).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := 2 * (j + 1) + 1) (by simp only [k]; push_cast; ring) b5
  have e0 := bits_int_le hden
  have e1 := bits_divmod_le hn hd0 hden
  have e2 := bits_int_le hsq
  have e3 := bits_int_le hna
  have e4 := bits_int_le hbb
  have e5 := bits_int_le hk2
  set T := prim.C * E ^ 2
  set U := prim.C * E
  refine (prim.detB_mul hE1 hk hbp).bind_le (t₂ := 5 * T) (s₂ := 6 * (E + 1) + U) ?_
    (by omega) (by omega)
  simp only [hd0.ne', dif_neg, not_false_eq_true]
  refine (prim.detB_divmod hd0.ne' hE1 hn hden).bind_le (t₂ := 4 * T) (s₂ := 4 * (E + 1) + U)
    ?_ (by omega) (by omega)
  refine (prim.detB_add hE1 hsm hq).bind_le (t₂ := 3 * T) (s₂ := 3 * (E + 1) + U) ?_
    (by omega) (by omega)
  refine (prim.detB_mul hE1 hn ha2).bind_le (t₂ := 2 * T) (s₂ := 2 * (E + 1) + U) ?_
    (by omega) (by omega)
  refine (prim.detB_mul hE1 hbp hb2).bind_le (t₂ := T) (s₂ := (E + 1) + U) ?_
    (by omega) (by omega)
  refine (prim.detB_add hE1 hk htwo).bind_le (t₂ := 0) (s₂ := 0) (detB_pure _)
    (by omega) (by omega)

theorem foldl_atanhPass_state {W a b : ℕ} (hb : 1 ≤ b) (n : ℕ) :
    (List.replicate n ()).foldl (fun s _ => atanhStep ((a : ℤ) * a) ((b : ℤ) * b) s)
      (atanhState W a b 0) = atanhState W a b n := by
  have := foldl_inv (fun _ s => atanhStep ((a : ℤ) * a) ((b : ℤ) * b) s)
    (fun j s => s = atanhState W a b j) n
    (fun k _ s _ hs => by subst hs; exact atanhStep_state hb k) (List.replicate n ()) 0 _
    (by simp) rfl
  simpa using this

theorem bits_atanhState_le {W a b n E : ℕ} (h : AtanhBound W a b n E) {j : ℕ} (hj : j ≤ n) :
    Sized.bits (atanhState W a b j) ≤ 4 * (E + 1) := by
  obtain ⟨a1, -, a3, a4, a5⟩ := h.state_lt hj
  exact bits_four_le
    (natAbs_cast_lt (z := (2 : ℤ) ^ W * (a : ℤ) ^ (2 * j + 1)) (a := 2 ^ W * a ^ (2 * j + 1))
      (by simp) a1)
    (natAbs_cast_lt (z := (b : ℤ) ^ (2 * j + 1)) (a := b ^ (2 * j + 1)) (by simp) a3)
    (natAbs_cast_lt (z := ((atanhSum W a b j : ℕ) : ℤ)) rfl a4)
    (natAbs_cast_lt (z := 2 * (j : ℤ) + 1) (a := 2 * j + 1) (by push_cast; ring) a5)

/-- **`atanhSumC`**: value `atanhSum W a b n`, time `(W + 3 + 6n) C E²`,
space `15(E + 1) + C E`. -/
theorem detB_atanhSumC {W a b n E : ℕ} (h : AtanhBound W a b n E) :
    DetB (prim.atanhSumC W a b n) (atanhSum W a b n : ℤ) ((W + 3 + 6 * n) * (prim.C * E ^ 2))
      (15 * (E + 1) + prim.C * E) := by
  have hE1 : 1 ≤ E := by have := h.hW; omega
  have hit := DetB.iterate (step := prim.atanhPass ((a : ℤ) * a) ((b : ℤ) * b))
    (fun _ s => atanhStep ((a : ℤ) * a) ((b : ℤ) * b) s)
    (fun j s => s = atanhState W a b j) n (6 * (prim.C * E ^ 2)) (11 * (E + 1) + prim.C * E)
    (fun k x s hk hs => by
      subst hs
      refine ⟨atanhStep_state h.hb k, 7 * (E + 1) + prim.C * E, ?_, ?_⟩
      · rw [atanhStep_state h.hb k]; exact prim.detB_atanhPass h hk
      · have := bits_atanhState_le h hk.le; omega)
    (List.replicate n ()) 0 (atanhState W a b 0) (by simp) rfl
  rw [foldl_atanhPass_state h.hb] at hit
  simp only [List.length_replicate] at hit
  have hst := bits_atanhState_le h (le_refl n)
  have h0 : atanhState W a b 0 = ((2 : ℤ) ^ W * a, (b : ℤ), 0, 1) := by
    simp [atanhState, atanhSum]
  rw [h0] at hit
  have hp2 : ((2 : ℤ) ^ W).natAbs < 2 ^ E := by
    rw [two_pow_natAbs]; exact Nat.pow_lt_pow_right (by norm_num) (by have := h.hW; omega)
  have ha : (a : ℤ).natAbs < 2 ^ E := natAbs_cast_lt rfl (by have := h.aE; omega)
  have hb : (b : ℤ).natAbs < 2 ^ E := natAbs_cast_lt rfl (by have := h.bE; omega)
  have hpa : ((2 : ℤ) ^ W * a).natAbs < 2 ^ E := by
    obtain ⟨a1, -⟩ := h.state_lt (Nat.zero_le n)
    exact natAbs_cast_lt (a := 2 ^ W * a ^ (2 * 0 + 1)) (by push_cast; ring) a1
  have ha2 : ((a : ℤ) * a).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := a * a) (by push_cast; ring) (by have := h.aE; omega)
  have hb2 : ((b : ℤ) * b).natAbs < 2 ^ E :=
    natAbs_cast_lt (a := b * b) (by push_cast; ring) (by have := h.bE; omega)
  have f1 := bits_int_le hp2
  have f2 := bits_int_le hpa
  have f3 := bits_int_le ha2
  have f4 := bits_int_le hb2
  set T := prim.C * E ^ 2
  set U := prim.C * E
  unfold atanhSumC
  refine (prim.detB_pow2C W h.hW).bind_le (t₂ := (3 + 6 * n) * T) (s₂ := 14 * (E + 1) + U) ?_
    (le_of_eq (by ring)) (by omega)
  refine (prim.detB_mul hE1 hp2 ha).bind_le (t₂ := (2 + 6 * n) * T) (s₂ := 13 * (E + 1) + U) ?_
    (le_of_eq (by ring)) (by omega)
  refine (prim.detB_mul hE1 ha ha).bind_le (t₂ := (1 + 6 * n) * T) (s₂ := 12 * (E + 1) + U) ?_
    (le_of_eq (by ring)) (by omega)
  refine (prim.detB_mul hE1 hb hb).bind_le (t₂ := 6 * n * T) (s₂ := 11 * (E + 1) + U) ?_
    (le_of_eq (by ring)) (by omega)
  refine hit.bind_le (t₂ := 0) (s₂ := 0) (detB_pure _) (le_of_eq (by ring)) (by omega)

end Primitives

end IntegerFactorization
