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

/-- The structural facts about one `exec` run, proved together by induction on the fuel. -/
theorem exec_facts (procs : List Stmt) (ω : ℕ → Bool) : ∀ (fuel : ℕ) (s : Stmt) (fr : Frame)
    (pos : ℕ) (o : Outcome), exec procs ω fuel s fr pos = some o →
    1 ≤ o.time ∧ fr.size ≤ o.space ∧ o.fr.size ≤ o.space ∧ pos ≤ o.pos ∧
      o.pos ≤ pos + o.time ∧ o.pos < pos + 2 ^ fuel := by
  intro fuel
  induction fuel with
  | zero => intro s fr pos o h; simp [exec] at h
  | succ f ih =>
    intro s fr pos o h
    have h2 : 1 ≤ 2 ^ f := Nat.one_le_two_pow
    have h3 : (2 : ℕ) ^ (f + 1) = 2 * 2 ^ f := by rw [pow_succ]; ring
    rw [h3]
    cases s with
    | skip => simp only [exec, Option.some.injEq] at h; subst h; simp
    | assign x e => simp only [exec, Option.some.injEq] at h; subst h; simp; omega
    | set arr i e => simp only [exec, Option.some.injEq] at h; subst h; simp; omega
    | push arr e => simp only [exec, Option.some.injEq] at h; subst h; simp; omega
    | pop arr => simp only [exec, Option.some.injEq] at h; subst h; simp
    | clear arr => simp only [exec, Option.some.injEq] at h; subst h; simp
    | coin x => simp only [exec, Option.some.injEq] at h; subst h; simp; omega
    | primeTest x e =>
      simp only [exec, Option.some.injEq] at h; subst h; simp; omega
    | seq s t =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Option.pure_def] at h
      obtain ⟨o₁, h₁, o₂, h₂, rfl⟩ := h
      have a1 := ih _ _ _ _ h₁
      have a2 := ih _ _ _ _ h₂
      simp only; omega
    | ite c s t =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Option.pure_def] at h
      obtain ⟨o₁, h₁, rfl⟩ := h
      have a1 := ih _ _ _ _ h₁
      simp only; omega
    | «while» c body =>
      simp only [exec] at h
      split_ifs at h with hc
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
          Option.pure_def] at h
        obtain ⟨o₁, h₁, o₂, h₂, rfl⟩ := h
        have a1 := ih _ _ _ _ h₁
        have a2 := ih _ _ _ _ h₂
        simp only; omega
      · simp only [Option.some.injEq] at h; subst h; simp; omega
    | call p args arrArgs rets arrRets =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Option.pure_def] at h
      obtain ⟨o₁, h₁, rfl⟩ := h
      have a1 := ih _ _ _ _ h₁
      simp only; omega

variable {procs : List Stmt} {ω : ℕ → Bool} {fuel : ℕ} {s : Stmt} {fr : Frame} {pos : ℕ}
  {o : Outcome}

/-- Every statement execution is charged at least one unit. -/
theorem exec_time_pos (h : exec procs ω fuel s fr pos = some o) : 1 ≤ o.time :=
  (exec_facts procs ω fuel s fr pos o h).1

/-- The space of a run is at least the size of the frame it starts in. -/
theorem exec_size_le_space (h : exec procs ω fuel s fr pos = some o) : fr.size ≤ o.space :=
  (exec_facts procs ω fuel s fr pos o h).2.1

/-- The space of a run is at least the size of the frame it ends in. -/
theorem exec_fr_size_le_space (h : exec procs ω fuel s fr pos = some o) :
    o.fr.size ≤ o.space :=
  (exec_facts procs ω fuel s fr pos o h).2.2.1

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
program. Since `pop`/`clear` now report `max fr.size fr'.size` (design note, §1.3), the constant
is `0` and the statement hypothesis is not needed. -/
theorem Prog.exists_size_le_space (p : Prog) : ∃ K : ℕ,
    ∀ (ω : ℕ → Bool) (fuel : ℕ) (s : Stmt) (fr : Frame) (pos : ℕ) (o : Outcome),
      s ∈ p.stmts → exec p.procs ω fuel s fr pos = some o → o.fr.size ≤ o.space + K :=
  ⟨0, fun _ _ _ _ _ _ _ h => exec_fr_size_le_space h⟩

/-- Coins are read in order, and each coin read costs at least one time unit. -/
theorem exec_pos_le (h : exec procs ω fuel s fr pos = some o) :
    pos ≤ o.pos ∧ o.pos ≤ pos + o.time :=
  ⟨(exec_facts procs ω fuel s fr pos o h).2.2.2.1, (exec_facts procs ω fuel s fr pos o h).2.2.2.2.1⟩

/-- A run with fuel `fuel` reads fewer than `2 ^ fuel` coins. -/
theorem exec_pos_lt (h : exec procs ω fuel s fr pos = some o) : o.pos < pos + 2 ^ fuel :=
  (exec_facts procs ω fuel s fr pos o h).2.2.2.2.2

/-- A run depends on the coin sequence only through the coins it reads. -/
theorem exec_congr (h : exec procs ω fuel s fr pos = some o) {ω' : ℕ → Bool}
    (hω : ∀ i, pos ≤ i → i < o.pos → ω' i = ω i) :
    exec procs ω' fuel s fr pos = some o := by
  induction fuel generalizing s fr pos o with
  | zero => simp [exec] at h
  | succ f ih =>
    cases s with
    | skip | assign x e | set arr i e | push arr e | pop arr | clear arr | primeTest x e =>
      simpa [exec] using h
    | coin x =>
      simp only [exec, Option.some.injEq] at h
      subst h
      have := hω pos le_rfl (by simp)
      simp [exec, this]
    | seq s t =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Option.pure_def] at h ⊢
      obtain ⟨o₁, h₁, o₂, h₂, rfl⟩ := h
      have p1 := (exec_pos_le h₁).1
      have p2 := (exec_pos_le h₂).1
      refine ⟨o₁, ih h₁ (fun i hi hlt => hω i hi (by simp only; omega)), o₂,
        ih h₂ (fun i hi hlt => hω i (by omega) hlt), rfl⟩
    | ite c s t =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Option.pure_def] at h ⊢
      obtain ⟨o₁, h₁, rfl⟩ := h
      exact ⟨o₁, ih h₁ (fun i hi hlt => hω i hi hlt), rfl⟩
    | «while» c body =>
      simp only [exec] at h ⊢
      split_ifs at h ⊢ with hc
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
          Option.pure_def] at h ⊢
        obtain ⟨o₁, h₁, o₂, h₂, rfl⟩ := h
        have p1 := (exec_pos_le h₁).1
        have p2 := (exec_pos_le h₂).1
        refine ⟨o₁, ih h₁ (fun i hi hlt => hω i hi (by simp only; omega)), o₂,
          ih h₂ (fun i hi hlt => hω i (by omega) hlt), rfl⟩
      · exact h
    | call p args arrArgs rets arrRets =>
      simp only [exec, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
        Option.pure_def] at h ⊢
      obtain ⟨o₁, h₁, rfl⟩ := h
      exact ⟨o₁, ih h₁ (fun i hi hlt => hω i hi hlt), rfl⟩

namespace Prog

variable (p : Prog) (input : List ℤ)

/-- `run` agrees with `runFuel` at any sufficient fuel. -/
theorem run_eq_runFuel {ω : ℕ → Bool} {fuel : ℕ} (h : (p.runFuel input ω fuel).isSome) :
    p.run input ω = p.runFuel input ω fuel := by
  have hH : p.Halts input ω := ⟨fuel, h⟩
  unfold run
  split_ifs
  have hf := Nat.find_spec hH
  have hle : Nat.find hH ≤ fuel := Nat.find_min' hH h
  unfold runFuel at hf ⊢
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hf
  rw [Option.map_eq_some_iff] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  rw [ho', exec_mono p.procs ω _ ho' hle]

theorem runFuel_exec {ω : ℕ → Bool} {fuel : ℕ} (h : (p.runFuel input ω fuel).isSome) :
    ∃ o, exec p.procs ω fuel (p.procs.getD p.main .skip) ⟨input, []⟩ 0 = some o := by
  unfold runFuel at h
  cases hx : exec p.procs ω fuel (p.procs.getD p.main .skip) ⟨input, []⟩ 0 with
  | none => rw [hx] at h; simp at h
  | some o => exact ⟨o, rfl⟩

theorem runFuel_mono {ω : ℕ → Bool} {fuel fuel' : ℕ} (h : (p.runFuel input ω fuel).isSome)
    (hle : fuel ≤ fuel') : (p.runFuel input ω fuel').isSome := by
  obtain ⟨o, ho⟩ := runFuel_exec p input h
  simp only [runFuel, exec_mono p.procs ω fuel ho hle, Option.map_some, Option.isSome_some]

theorem run_isSome (h : ∀ ω, (p.run input ω).isSome) (ω' : ℕ → Bool) :
    ∃ F, (p.runFuel input ω' F).isSome := by
  have := h ω'
  unfold run at this
  split_ifs at this with hH
  · exact hH
  · simp at this

/-- **König's lemma for `Prog`.** If the program halts on every coin sequence, one fuel suffices
for all of them. (Compactness of `ℕ → Bool`: the sets `{ω | (runFuel ω F).isSome}` are open by
`exec_congr`/`exec_pos_lt`, increasing in `F` by `exec_mono`, and cover the space.) -/
theorem exists_uniform_fuel (h : ∀ ω, (p.run input ω).isSome) :
    ∃ F : ℕ, ∀ ω, (p.runFuel input ω F).isSome := by
  let U : ℕ → Set (ℕ → Bool) := fun F => {ω | (p.runFuel input ω F).isSome}
  have hopen : ∀ F, IsOpen (U F) := by
    intro F
    rw [isOpen_iff_mem_nhds]
    intro ω hω
    obtain ⟨o, ho⟩ := runFuel_exec p input hω
    have hO : IsOpen {ω' : ℕ → Bool | ∀ i < o.pos, ω' i = ω i} := by
      have : {ω' : ℕ → Bool | ∀ i < o.pos, ω' i = ω i} =
          ⋂ i ∈ Finset.range o.pos, (fun ω' : ℕ → Bool => ω' i) ⁻¹' {ω i} := by
        ext ω'; simp
      rw [this]
      exact isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)
    filter_upwards [hO.mem_nhds (fun i _ => rfl)] with ω' h'
    have := exec_congr ho (ω' := ω') (fun i _ hi => h' i hi)
    simp only [U, runFuel, this, Option.map_some, Set.mem_ofPred_eq, Option.isSome_some]
  have hcover : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ F, U F := by
    intro ω _
    obtain ⟨F, hF⟩ := run_isSome p input h ω
    exact Set.mem_iUnion.2 ⟨F, hF⟩
  have hdir : Directed (· ⊆ ·) U := by
    intro F₁ F₂
    exact ⟨max F₁ F₂, fun ω hω => runFuel_mono p input hω (le_max_left _ _),
      fun ω hω => runFuel_mono p input hω (le_max_right _ _)⟩
  obtain ⟨F, hF⟩ := isCompact_univ.elim_directed_cover U hopen hcover hdir
  exact ⟨F, fun ω => hF (Set.mem_univ ω)⟩

/-- If the program halts on every coin sequence, its run depends only on a bounded prefix of the
coins. -/
theorem exists_run_congr_prefix (h : ∀ ω, (p.run input ω).isSome) :
    ∃ B : ℕ, ∀ ω ω' : ℕ → Bool, (∀ i < B, ω i = ω' i) → p.run input ω = p.run input ω' := by
  obtain ⟨F, hF⟩ := exists_uniform_fuel p input h
  refine ⟨2 ^ F, fun ω ω' hωω' => ?_⟩
  obtain ⟨o, ho⟩ := runFuel_exec p input (hF ω)
  have hlt := exec_pos_lt ho
  have ho' := exec_congr ho (ω' := ω') (fun i _ hi => (hωω' i (by omega)).symm)
  rw [run_eq_runFuel p input (hF ω), run_eq_runFuel p input (hF ω')]
  simp only [runFuel, ho, ho', Option.map_some]

end Prog

end IntegerFactorization.Model
