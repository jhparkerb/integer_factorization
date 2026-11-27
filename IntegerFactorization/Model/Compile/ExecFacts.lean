import IntegerFactorization.Model.Hoare

/-!
# Facts about `exec` used by the compilation theorem (skeleton)

Structural facts about the cost semantics of `Model/Prog.lean` that the simulation proof of
`Model.compile` needs, and the explicit correspondence between `costE` and the per-operation
charges `linCost`, `mulCost`, `divCost` (design note `docs/design/compile.md`, §1).

All proofs here are routine inductions on the fuel (template: `exec_mono` in `Model/Hoare.lean`)
or on the expression.
-/

namespace IntegerFactorization.Model

/-! ### The charges of `costE`, one operation at a time (checkable by `rfl`) -/

theorem costE_add (fr : Frame) (a b : Expr) : costE fr (.add a b) =
    costE fr a + costE fr b + linCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

theorem costE_sub (fr : Frame) (a b : Expr) : costE fr (.sub a b) =
    costE fr a + costE fr b + linCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

theorem costE_lt (fr : Frame) (a b : Expr) : costE fr (.lt a b) =
    costE fr a + costE fr b + linCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

theorem costE_eq (fr : Frame) (a b : Expr) : costE fr (.eq a b) =
    costE fr a + costE fr b + linCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

theorem costE_mul (fr : Frame) (a b : Expr) : costE fr (.mul a b) =
    costE fr a + costE fr b + mulCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

theorem costE_div (fr : Frame) (a b : Expr) : costE fr (.div a b) =
    costE fr a + costE fr b + divCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

theorem costE_mod (fr : Frame) (a b : Expr) : costE fr (.mod a b) =
    costE fr a + costE fr b + divCost (bitlen (evalE fr a)) (bitlen (evalE fr b)) := rfl

/-- Lower bound for `divCost`: it pays for one pass over both operands. -/
theorem le_divCost (la lb : ℕ) : la + lb + 1 ≤ divCost la lb := by
  unfold divCost mulCost
  refine le_min ?_ ?_
  · nlinarith [Nat.zero_le (la * lb)]
  · omega

/-- Lower bound for `divCost`: (number of quotient bits) × (divisor length). -/
theorem le_divCost' (la lb : ℕ) : (la - lb + 1) * (lb + 1) ≤ divCost la lb := by
  unfold divCost mulCost
  refine le_min (Nat.mul_le_mul (by omega) le_rfl) (by omega)

/-- Telescoping for an antitone sequence. -/
theorem sum_range_sub_add (l : ℕ → ℕ) (hl : Antitone l) (k : ℕ) :
    ∑ i ∈ Finset.range k, (l i - l (i + 1)) + l k = l 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := hl (Nat.le_add_right k 1)
    rw [Finset.sum_range_succ]; omega

/-- **Euclid's algorithm costs `O(n²)` under `divCost`** (paper §2.1, extended gcd): along a
remainder sequence `l₀ ≥ l₁ ≥ ⋯` of bit lengths bounded by `n`, the division charges sum to at
most `3 (n + 1) (n + k + 1)`, where `k` is the number of divisions (`k ≤ 2 n + 2` for Euclid).
Stated for an arbitrary antitone sequence of lengths. -/
theorem sum_divCost_le (l : ℕ → ℕ) (hl : Antitone l) (n k : ℕ) (hn : l 0 ≤ n) :
    ∑ i ∈ Finset.range k, divCost (l i) (l (i + 1)) ≤ 3 * (n + 1) * (n + k + 1) := by
  have hb : ∀ i, divCost (l i) (l (i + 1)) ≤ (l i - l (i + 1)) * (n + 1) + 3 * (n + 1) := by
    intro i
    have h1 : l i ≤ n := le_trans (hl (Nat.zero_le i)) hn
    have h2 : l (i + 1) ≤ n := le_trans (hl (Nat.zero_le _)) hn
    have h3 : divCost (l i) (l (i + 1)) ≤
        (l i - l (i + 1) + 1) * (l (i + 1) + 1) + l i + l (i + 1) + 1 := min_le_right _ _
    have h4 : (l i - l (i + 1) + 1) * (l (i + 1) + 1) ≤ (l i - l (i + 1) + 1) * (n + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith only [h3, h4, h1, h2]
  calc ∑ i ∈ Finset.range k, divCost (l i) (l (i + 1))
      ≤ ∑ i ∈ Finset.range k, ((l i - l (i + 1)) * (n + 1) + 3 * (n + 1)) :=
        Finset.sum_le_sum fun i _ => hb i
    _ = (∑ i ∈ Finset.range k, (l i - l (i + 1))) * (n + 1) + k * (3 * (n + 1)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; simp
    _ ≤ 3 * (n + 1) * (n + k + 1) := by
        have h := sum_range_sub_add l hl k
        have h5 : ∑ i ∈ Finset.range k, (l i - l (i + 1)) ≤ n := by omega
        nlinarith only [h5, Nat.zero_le k]

theorem abs_lt_two_pow_bitlen (z : ℤ) : |z| < 2 ^ bitlen z := by
  have h := Nat.lt_size_self z.natAbs
  have : (z.natAbs : ℤ) < 2 ^ bitlen z := by unfold bitlen; exact_mod_cast h
  rwa [Int.natCast_natAbs] at this

theorem bitlen_le_max_add_one (a b : ℤ) (c : ℤ) (hc : |c| ≤ |a| + |b|) :
    bitlen c ≤ max (bitlen a) (bitlen b) + 1 := by
  apply bitlen_le_of_abs_lt
  have ha := abs_lt_two_pow_bitlen a
  have hb := abs_lt_two_pow_bitlen b
  have h1 : (2 : ℤ) ^ bitlen a ≤ 2 ^ max (bitlen a) (bitlen b) :=
    pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have h2 : (2 : ℤ) ^ bitlen b ≤ 2 ^ max (bitlen a) (bitlen b) :=
    pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  rw [pow_succ]
  linarith only [hc, ha, hb, h1, h2]

theorem bitlen_mul_le (a b : ℤ) : bitlen (a * b) ≤ bitlen a + bitlen b := by
  apply bitlen_le_of_abs_lt
  rw [abs_mul, pow_add]
  exact mul_lt_mul'' (abs_lt_two_pow_bitlen a) (abs_lt_two_pow_bitlen b) (abs_nonneg _)
    (abs_nonneg _)

theorem bitlen_ediv_le (a b : ℤ) : bitlen (a / b) ≤ bitlen a := by
  apply bitlen_le_of_abs_lt
  refine lt_of_le_of_lt ?_ (abs_lt_two_pow_bitlen a)
  have : (a / b).natAbs ≤ a.natAbs := Int.natAbs_ediv_le_natAbs a b
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs a]
  exact_mod_cast this

theorem bitlen_emod_le (a b : ℤ) : bitlen (a % b) ≤ max (bitlen a) (bitlen b) := by
  apply bitlen_le_of_abs_lt
  have h2 : (2 : ℤ) ^ bitlen a ≤ 2 ^ max (bitlen a) (bitlen b) :=
    pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
  have h3 : (2 : ℤ) ^ bitlen b ≤ 2 ^ max (bitlen a) (bitlen b) :=
    pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
  by_cases hb : b = 0
  · subst hb
    simp only [Int.emod_zero]
    exact lt_of_lt_of_le (abs_lt_two_pow_bitlen a) h2
  · have h0 : 0 ≤ a % b := Int.emod_nonneg a hb
    have h1 : a % b < |b| := by
      have := Int.emod_lt a hb; rwa [Int.natCast_natAbs] at this
    rw [abs_of_nonneg h0]
    linarith only [h1, abs_lt_two_pow_bitlen b, h3]

theorem bitlen_zero_one (c : ℤ) (h : c = 0 ∨ c = 1) : bitlen c ≤ 1 := by
  rcases h with rfl | rfl <;> decide

theorem Frame.bitlen_getSc_le (fr : Frame) (x : ℕ) : bitlen (fr.getSc x) ≤ fr.size := by
  have h0 : fr.sc.getD x 0 = 0 ∨ fr.sc.getD x 0 ∈ fr.sc := by
    by_cases h : x < fr.sc.length
    · right; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
    · left; exact List.getD_eq_default _ _ (by omega)
  have h1 : bitlen (fr.sc.getD x 0) + 1 ≤ Frame.listSize fr.sc := by
    rcases h0 with h | h
    · rw [h]; have := Frame.length_le_listSize fr.sc; simp [bitlen]; omega
    · unfold Frame.listSize
      have : bitlen (fr.sc.getD x 0) + 1 ∈ fr.sc.map fun z => bitlen z + 1 :=
        List.mem_map.2 ⟨_, h, rfl⟩
      have := List.le_sum_of_mem this
      omega
  unfold Frame.size Frame.getSc
  omega

theorem Frame.bitlen_getAr_getD_le (fr : Frame) (a i : ℕ) :
    bitlen ((fr.getAr a).getD i 0) ≤ Frame.listSize (fr.getAr a) := by
  have h0 : (fr.getAr a).getD i 0 = 0 ∨ (fr.getAr a).getD i 0 ∈ fr.getAr a := by
    by_cases h : i < (fr.getAr a).length
    · right; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
    · left; exact List.getD_eq_default _ _ (by omega)
  rcases h0 with h | h
  · rw [h]; simp [bitlen]
  · unfold Frame.listSize
    have : bitlen ((fr.getAr a).getD i 0) + 1 ∈ (fr.getAr a).map fun z => bitlen z + 1 :=
      List.mem_map.2 ⟨_, h, rfl⟩
    have := List.le_sum_of_mem this
    omega

theorem Frame.length_getAr_le (fr : Frame) (a : ℕ) : (fr.getAr a).length ≤ fr.size := by
  have := Frame.length_le_listSize (fr.getAr a)
  have := Frame.listSize_getAr_le fr a
  omega

theorem bitlen_natCast (n : ℕ) : bitlen (n : ℤ) ≤ n := by
  unfold bitlen
  rw [Int.natAbs_natCast, Nat.size_le]
  exact Nat.lt_two_pow_self

/-- The value of an expression is no longer than its evaluation cost: every operation is
charged at least the length of its result. -/
theorem bitlen_evalE_le_costE (fr : Frame) (e : Expr) : bitlen (evalE fr e) ≤ costE fr e := by
  induction e with
  | const z => simp [evalE, costE]
  | var x => simp [evalE, costE]
  | add a b iha ihb =>
    have := bitlen_le_max_add_one (evalE fr a) (evalE fr b) (evalE fr a + evalE fr b)
      (abs_add_le _ _)
    simp only [evalE, costE]; omega
  | sub a b iha ihb =>
    have := bitlen_le_max_add_one (evalE fr a) (evalE fr b) (evalE fr a - evalE fr b)
      (abs_sub _ _)
    simp only [evalE, costE]; omega
  | mul a b iha ihb =>
    have := bitlen_mul_le (evalE fr a) (evalE fr b)
    simp only [evalE, costE]; nlinarith only [this, Nat.zero_le (bitlen (evalE fr a) *
      bitlen (evalE fr b))]
  | div a b iha ihb =>
    have h1 := bitlen_ediv_le (evalE fr a) (evalE fr b)
    have h2 := le_divCost (bitlen (evalE fr a)) (bitlen (evalE fr b))
    simp only [evalE, costE]; omega
  | mod a b iha ihb =>
    have h1 := bitlen_emod_le (evalE fr a) (evalE fr b)
    have h2 := le_divCost (bitlen (evalE fr a)) (bitlen (evalE fr b))
    simp only [evalE, costE]; omega
  | lt a b iha ihb =>
    have : bitlen (evalE fr (.lt a b)) ≤ 1 :=
      bitlen_zero_one _ (by simp only [evalE]; split_ifs <;> simp)
    simp only [evalE, costE] at this ⊢; omega
  | eq a b iha ihb =>
    have : bitlen (evalE fr (.eq a b)) ≤ 1 :=
      bitlen_zero_one _ (by simp only [evalE]; split_ifs <;> simp)
    simp only [evalE, costE] at this ⊢; omega
  | get arr i ih =>
    have := Frame.bitlen_getAr_getD_le fr arr (evalE fr i).toNat
    simp only [evalE, costE]; omega
  | len arr =>
    have := bitlen_natCast (fr.getAr arr).length
    simp only [evalE, costE]; omega

/-- Intermediate values of a fixed expression are linear in the frame size (so the evaluation
stack of the compiled machine stays within a constant factor of the frame). -/
theorem exists_bitlen_evalE_le (e : Expr) :
    ∃ c : ℕ, ∀ fr : Frame, bitlen (evalE fr e) ≤ c * (fr.size + 1) := by
  induction e with
  | const z =>
    exact ⟨bitlen z, fun fr => by
      simp only [evalE]; nlinarith only [Nat.zero_le (bitlen z * fr.size)]⟩
  | var x =>
    exact ⟨1, fun fr => by
      have := Frame.bitlen_getSc_le fr x; simp only [evalE]; omega⟩
  | add a b iha ihb =>
    obtain ⟨c1, h1⟩ := iha; obtain ⟨c2, h2⟩ := ihb
    refine ⟨c1 + c2 + 1, fun fr => ?_⟩
    have := bitlen_le_max_add_one (evalE fr a) (evalE fr b) (evalE fr a + evalE fr b)
      (abs_add_le _ _)
    have := h1 fr; have := h2 fr
    simp only [evalE]; rw [Nat.add_mul, Nat.add_mul]
    omega
  | sub a b iha ihb =>
    obtain ⟨c1, h1⟩ := iha; obtain ⟨c2, h2⟩ := ihb
    refine ⟨c1 + c2 + 1, fun fr => ?_⟩
    have := bitlen_le_max_add_one (evalE fr a) (evalE fr b) (evalE fr a - evalE fr b)
      (abs_sub _ _)
    have := h1 fr; have := h2 fr
    simp only [evalE]; rw [Nat.add_mul, Nat.add_mul]
    omega
  | mul a b iha ihb =>
    obtain ⟨c1, h1⟩ := iha; obtain ⟨c2, h2⟩ := ihb
    refine ⟨c1 + c2, fun fr => ?_⟩
    have := bitlen_mul_le (evalE fr a) (evalE fr b)
    have := h1 fr; have := h2 fr
    simp only [evalE]; rw [Nat.add_mul]; omega
  | div a b iha ihb =>
    obtain ⟨c1, h1⟩ := iha
    refine ⟨c1, fun fr => ?_⟩
    have := bitlen_ediv_le (evalE fr a) (evalE fr b)
    have := h1 fr
    simp only [evalE]; omega
  | mod a b iha ihb =>
    obtain ⟨c1, h1⟩ := iha; obtain ⟨c2, h2⟩ := ihb
    refine ⟨c1 + c2, fun fr => ?_⟩
    have := bitlen_emod_le (evalE fr a) (evalE fr b)
    have := h1 fr; have := h2 fr
    simp only [evalE]; rw [Nat.add_mul]; omega
  | lt a b iha ihb =>
    refine ⟨1, fun fr => ?_⟩
    have : bitlen (evalE fr (.lt a b)) ≤ 1 :=
      bitlen_zero_one _ (by simp only [evalE]; split_ifs <;> simp)
    omega
  | eq a b iha ihb =>
    refine ⟨1, fun fr => ?_⟩
    have : bitlen (evalE fr (.eq a b)) ≤ 1 :=
      bitlen_zero_one _ (by simp only [evalE]; split_ifs <;> simp)
    omega
  | get arr i ih =>
    refine ⟨1, fun fr => ?_⟩
    have := Frame.bitlen_getAr_getD_le fr arr (evalE fr i).toNat
    have := Frame.listSize_getAr_le fr arr
    simp only [evalE]; omega
  | len arr =>
    refine ⟨1, fun fr => ?_⟩
    have := bitlen_natCast (fr.getAr arr).length
    have := Frame.length_getAr_le fr arr
    simp only [evalE]; omega

/-! ### Structural facts about `exec` -/

variable {procs : List Stmt} {ω : ℕ → Bool} {fuel : ℕ} {s : Stmt} {fr : Frame} {pos : ℕ}
  {o : Outcome}

/-- Every statement execution is charged at least one unit. -/
theorem exec_time_pos (h : exec procs ω fuel s fr pos = some o) : 1 ≤ o.time := by
  sorry

/-- The space of a run is at least the size of the frame it starts in. -/
theorem exec_size_le_space (h : exec procs ω fuel s fr pos = some o) : fr.size ≤ o.space := by
  sorry

/-- The statements `exec` can reach from `s` without a call: `s` and its sub-statements. -/
def Stmt.subs : Stmt → List Stmt
  | .seq s t => .seq s t :: (subs s ++ subs t)
  | .ite c s t => .ite c s t :: (subs s ++ subs t)
  | .while c s => .while c s :: subs s
  | s => [s]

/-- All statements a run of the program can execute (`skip` is the body of a missing
procedure). A finite list: constants that depend on the statement are bounded over it. -/
def Prog.stmts (p : Prog) : List Stmt := .skip :: p.procs.flatMap Stmt.subs

/-- The space of a run is at least the size of the frame it ends in, up to a constant of the
program. The constant is needed only for `pop`/`clear` of an array index beyond the current
array table: `exec` reports `fr.size` for them although the padded table is larger (see the
design note, §1.3; with that fixed the constant is `0`). -/
theorem Prog.exists_size_le_space (p : Prog) : ∃ K : ℕ,
    ∀ (ω : ℕ → Bool) (fuel : ℕ) (s : Stmt) (fr : Frame) (pos : ℕ) (o : Outcome),
      s ∈ p.stmts → exec p.procs ω fuel s fr pos = some o → o.fr.size ≤ o.space + K := by
  sorry

/-- Coins are read in order, and each coin read costs at least one time unit. -/
theorem exec_pos_le (h : exec procs ω fuel s fr pos = some o) :
    pos ≤ o.pos ∧ o.pos ≤ pos + o.time := by
  sorry

/-- A run depends on the coin sequence only through the coins it reads. -/
theorem exec_congr (h : exec procs ω fuel s fr pos = some o) {ω' : ℕ → Bool}
    (hω : ∀ i, pos ≤ i → i < o.pos → ω' i = ω i) :
    exec procs ω' fuel s fr pos = some o := by
  sorry

/-- A run with fuel `fuel` reads fewer than `2 ^ fuel` coins. -/
theorem exec_pos_lt (h : exec procs ω fuel s fr pos = some o) : o.pos < pos + 2 ^ fuel := by
  sorry

namespace Prog

variable (p : Prog) (input : List ℤ)

/-- `run` agrees with `runFuel` at any sufficient fuel. -/
theorem run_eq_runFuel {ω : ℕ → Bool} {fuel : ℕ} (h : (p.runFuel input ω fuel).isSome) :
    p.run input ω = p.runFuel input ω fuel := by
  sorry

/-- **König's lemma for `Prog`.** If the program halts on every coin sequence, one fuel suffices
for all of them. (Compactness of `ℕ → Bool`: the sets `{ω | (runFuel ω F).isSome}` are open by
`exec_congr`/`exec_pos_lt`, increasing in `F` by `exec_mono`, and cover the space.) -/
theorem exists_uniform_fuel (h : ∀ ω, (p.run input ω).isSome) :
    ∃ F : ℕ, ∀ ω, (p.runFuel input ω F).isSome := by
  sorry

/-- If the program halts on every coin sequence, its run depends only on a bounded prefix of the
coins. -/
theorem exists_run_congr_prefix (h : ∀ ω, (p.run input ω).isSome) :
    ∃ B : ℕ, ∀ ω ω' : ℕ → Bool, (∀ i < B, ω i = ω' i) → p.run input ω = p.run input ω' := by
  sorry

end Prog

end IntegerFactorization.Model
