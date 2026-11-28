import IntegerFactorization.Model.Compile.SimDefs

/-!
# Simulation of the atomic statements and of conditions

Design note `docs/design/compile.md`, §6: `sim_atomic` (one case per atomic constructor, each a
composition of the `exists_…` specifications of `Layout.lean`) and `sim_cond`.
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable {A : KTM}

theorem Frame.size_pos (fr : Frame) : 1 ≤ fr.size := by
  unfold Frame.size Frame.listSize
  omega

theorem Rep.size_eq {ctx : List (Sym A)} {fr : Frame} {c : MCfg A} (h : Rep A ctx fr c) :
    c.size = ctx.length + (fr.size + 1) := by
  have := RepE.size_eq h
  simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero] at this
  rw [this, length_encFrame]

theorem RepE.size_eq1 {ctx : List (Sym A)} {fr : Frame} {v : ℤ} {c : MCfg A}
    (h : RepE A ctx fr [v] c) : c.size = ctx.length + (fr.size + 1) + (bitlen v + 1) := by
  have := RepE.size_eq h
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, length_encInt] at this
  rw [this, length_encFrame]

/-- **Per-constructor lemma, in the form of an upper-bound predicate** (monotone in `C`). -/
def AtomSpec (hA : AKSMachineSpec A) (n : ℕ) (s : Stmt) (C : ℕ) : Prop :=
  ∀ (procs : List Stmt) (procs' : List (Code A)) (ω : ℕ → Bool) (fuel : ℕ) (fr : Frame)
    (pos : ℕ) (o : Outcome), exec procs ω fuel s fr pos = some o →
    ∀ (ctx : List (Sym A)) (c : MCfg A), Rep A ctx fr c →
      ∃ c' t sp, Run procs' ω (compS hA n s) c pos c' o.pos t sp ∧ Rep A ctx o.fr c' ∧
        t + 1 ≤ C * o.time ∧ sp ≤ ctx.length + C * o.space

theorem AtomSpec.mono {hA : AKSMachineSpec A} {n : ℕ} {s : Stmt} {C C' : ℕ}
    (h : AtomSpec hA n s C) (hC : C ≤ C') : AtomSpec hA n s C' := by
  intro procs procs' ω fuel fr pos o he ctx c hc
  obtain ⟨c', t, sp, hr, hq, ht, hs⟩ := h procs procs' ω fuel fr pos o he ctx c hc
  exact ⟨c', t, sp, hr, hq, ht.trans (Nat.mul_le_mul_right _ hC),
    hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hC) _)⟩

/-- `exec` of an atomic statement does not depend on the fuel (as long as it is positive). -/
theorem exec_fuel_pos {procs : List Stmt} {ω : ℕ → Bool} {fuel : ℕ} {s : Stmt} {fr : Frame}
    {pos : ℕ} {o : Outcome} (h : exec procs ω fuel s fr pos = some o) :
    ∃ f, fuel = f + 1 := by
  cases fuel with
  | zero => simp [exec] at h
  | succ f => exact ⟨f, rfl⟩

theorem atom_skip (hA : AKSMachineSpec A) (n : ℕ) : AtomSpec hA n .skip 2 := by
  intro procs procs' ω fuel fr pos o he ctx c hc
  obtain ⟨f, rfl⟩ := exec_fuel_pos he
  simp only [exec, Option.some.injEq] at he
  subst he
  have h1 := Frame.size_pos fr
  refine ⟨⟨id c.reg, c.stk⟩, 1, c.size, Run.op id c pos, hc, ?_, ?_⟩
  · simp only; omega
  · simp only; rw [hc.size_eq]; omega

/-- A single `Sp` piece of code whose charge is `C * (fr.size + 1)` and which leaves the frame
changed to `fr'`: the cases `pop`, `clear`. -/
theorem atom_single (hA : AKSMachineSpec A) (n : ℕ) (s : Stmt) (code : Code A)
    (hcode : compS hA n s = code) (C : ℕ) (fr' : Frame → Frame)
    (hsp : ∀ (ctx : List (Sym A)) (fr : Frame) (c : MCfg A), Rep A ctx fr c →
      Sp A code c (Rep A ctx (fr' fr)) (C * (fr.size + 1)) (ctx.length + C * (fr.size + 1)))
    (hex : ∀ (procs : List Stmt) (ω : ℕ → Bool) (fuel : ℕ) (fr : Frame) (pos : ℕ) (o : Outcome),
      exec procs ω fuel s fr pos = some o →
      o = ⟨fr' fr, pos, fr.size + 1, max fr.size (fr' fr).size⟩) :
    AtomSpec hA n s (2 * C + 1) := by
  intro procs procs' ω fuel fr pos o he ctx c hc
  have ho := hex procs ω fuel fr pos o he
  subst ho
  obtain ⟨c', t, sp, hr, hq, ht, hs⟩ := hsp ctx fr c hc procs' ω pos
  rw [← hcode] at hr
  have h1 := Frame.size_pos fr
  refine ⟨c', t, sp, hr, hq, ?_, ?_⟩
  · simp only
    nlinarith only [ht, h1]
  · simp only
    have : fr.size ≤ max fr.size (fr' fr).size := le_max_left _ _
    nlinarith only [hs, h1, this, Nat.zero_le C]

theorem atom_pop (hA : AKSMachineSpec A) (n arr : ℕ) : ∃ C, AtomSpec hA n (.pop arr) C := by
  obtain ⟨C, h⟩ := (exists_popArrCode A arr).choose_spec
  refine ⟨_, atom_single hA n _ _ rfl C (fun fr => fr.setAr arr (fr.getAr arr).dropLast) h ?_⟩
  intro procs ω fuel fr pos o he
  obtain ⟨f, rfl⟩ := exec_fuel_pos he
  simp only [exec, Option.some.injEq] at he
  exact he.symm

theorem atom_clear (hA : AKSMachineSpec A) (n arr : ℕ) : ∃ C, AtomSpec hA n (.clear arr) C := by
  obtain ⟨C, h⟩ := (exists_clearArrCode A arr).choose_spec
  refine ⟨_, atom_single hA n _ _ rfl C (fun fr => fr.setAr arr []) h ?_⟩
  intro procs ω fuel fr pos o he
  obtain ⟨f, rfl⟩ := exec_fuel_pos he
  simp only [exec, Option.some.injEq] at he
  exact he.symm

theorem atom_coin (hA : AKSMachineSpec A) (n x : ℕ) : ∃ C, AtomSpec hA n (.coin x) C := by
  obtain ⟨C, h⟩ := (exists_coinCode A x).choose_spec
  refine ⟨2 * C + 1, ?_⟩
  intro procs procs' ω fuel fr pos o he ctx c hc
  obtain ⟨f, rfl⟩ := exec_fuel_pos he
  simp only [exec, Option.some.injEq] at he
  subst he
  obtain ⟨c', t, sp, hr, hq, ht, hs⟩ := h procs' ω pos ctx fr c hc
  have h1 := Frame.size_pos fr
  refine ⟨c', t, sp, hr, hq, ?_, ?_⟩
  · simp only
    nlinarith only [ht, h1]
  · simp only
    have : fr.size ≤ max fr.size (fr.setSc x (if ω pos then 1 else 0)).size := le_max_left _ _
    nlinarith only [hs, h1, this, Nat.zero_le C]

/-- Statements of the form "evaluate `e`, then a single pass storing the value": `assign`,
`push`. -/
theorem atom_evalK (hA : AKSMachineSpec A) (n : ℕ) (s : Stmt) (e : Expr) (code2 : Code A)
    (hcode : compS hA n s = .seq (evalCode A e) code2) (fr' : Frame → ℤ → Frame) (Cs : ℕ)
    (hsp : ∀ (ctx : List (Sym A)) (fr : Frame) (v : ℤ) (c : MCfg A), RepE A ctx fr [v] c →
      Sp A code2 c (Rep A ctx (fr' fr v)) (Cs * (fr.size + bitlen v + 1))
        (ctx.length + Cs * (fr.size + bitlen v + 1)))
    (hex : ∀ (procs : List Stmt) (ω : ℕ → Bool) (fuel : ℕ) (fr : Frame) (pos : ℕ)
      (o : Outcome), exec procs ω fuel s fr pos = some o →
      o = ⟨fr' fr (evalE fr e), pos, fr.size + 1 + costE fr e,
        max fr.size (fr' fr (evalE fr e)).size⟩) :
    ∃ C, AtomSpec hA n s C := by
  obtain ⟨Ce, he⟩ := (exists_evalCode A e).choose_spec
  obtain ⟨k, hk⟩ := exists_bitlen_evalE_le e
  refine ⟨(Ce + Cs + 2) + 2 * (Ce + 1) + 2 * Cs * (k + 1), ?_⟩
  intro procs procs' ω fuel fr pos o hexec ctx c hc
  have hex' := hex procs ω fuel fr pos o hexec
  subst hex'
  have h1 := he ctx fr [] c hc
  have key : Sp A (.seq (evalCode A e) code2) c (Rep A ctx (fr' fr (evalE fr e)))
      (Ce * (fr.size + 1 + costE fr e) + Cs * (fr.size + bitlen (evalE fr e) + 1) + 1)
      (max (c.size + Ce * (fr.size + 1)) (ctx.length + Cs * (fr.size + bitlen (evalE fr e) + 1))) :=
    Sp.seq h1 (fun c₁ h₁ => hsp ctx fr _ c₁ h₁)
  obtain ⟨c', t, sp, hr, hq, ht, hsp'⟩ := key procs' ω pos
  rw [← hcode] at hr
  have hF := Frame.size_pos fr
  have hb := bitlen_evalE_le_costE fr e
  have hb2 := hk fr
  have hcs := hc.size_eq
  refine ⟨c', t, sp, hr, hq, ?_, ?_⟩
  · simp only
    have e1 : Cs * (fr.size + bitlen (evalE fr e) + 1) ≤ Cs * (fr.size + 1 + costE fr e) :=
      Nat.mul_le_mul_left _ (by omega)
    have e2 : (Ce + Cs + 2) * (fr.size + 1 + costE fr e) ≤
        ((Ce + Cs + 2) + 2 * (Ce + 1) + 2 * Cs * (k + 1)) * (fr.size + 1 + costE fr e) :=
      Nat.mul_le_mul_right _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    nlinarith only [ht, e1, e2, hF, Nat.zero_le (costE fr e), Nat.zero_le Ce, Nat.zero_le Cs]
  · simp only
    have s1 : (Ce + 1) * (fr.size + 1) ≤ 2 * (Ce + 1) * fr.size := by nlinarith only [hF]
    have s2 : Cs * (fr.size + bitlen (evalE fr e) + 1) ≤ 2 * Cs * (k + 1) * fr.size := by
      have : fr.size + bitlen (evalE fr e) + 1 ≤ 2 * (k + 1) * fr.size := by
        nlinarith only [hF, hb2, Nat.zero_le k]
      nlinarith only [Nat.mul_le_mul_left Cs this]
    have s3 : (2 * (Ce + 1) + 2 * Cs * (k + 1)) * fr.size ≤
        ((Ce + Cs + 2) + 2 * (Ce + 1) + 2 * Cs * (k + 1)) *
          (max fr.size (fr' fr (evalE fr e)).size) :=
      Nat.mul_le_mul (by omega) (le_max_left _ _)
    have : sp ≤ ctx.length + (2 * (Ce + 1) + 2 * Cs * (k + 1)) * fr.size := by
      rcases le_max_iff.1 (hsp'.trans_eq rfl) with h | h
      · nlinarith only [h, s1, hcs, Nat.zero_le (2 * Cs * (k + 1) * fr.size)]
      · nlinarith only [h, s2, Nat.zero_le (2 * (Ce + 1) * fr.size)]
    omega

theorem atom_assign (hA : AKSMachineSpec A) (n x : ℕ) (e : Expr) :
    ∃ C, AtomSpec hA n (.assign x e) C := by
  obtain ⟨Cs, hs⟩ := (exists_storeScCode A x).choose_spec
  refine atom_evalK hA n _ e (storeScCode A x) rfl (fun fr v => fr.setSc x v) Cs hs ?_
  intro procs ω fuel fr pos o he
  obtain ⟨f, rfl⟩ := exec_fuel_pos he
  simp only [exec, Option.some.injEq] at he
  exact he.symm

theorem atom_push (hA : AKSMachineSpec A) (n arr : ℕ) (e : Expr) :
    ∃ C, AtomSpec hA n (.push arr e) C := by
  obtain ⟨Cs, hs⟩ := (exists_pushArrCode A arr).choose_spec
  refine atom_evalK hA n _ e (pushArrCode A arr) rfl
    (fun fr v => fr.setAr arr (fr.getAr arr ++ [v])) Cs hs ?_
  intro procs ω fuel fr pos o he
  obtain ⟨f, rfl⟩ := exec_fuel_pos he
  simp only [exec, Option.some.injEq] at he
  exact he.symm

theorem length_setPad_ge (l : List ℤ) (k : ℕ) (v : ℤ) : k + 1 ≤ (setPad l k v 0).length := by
  unfold setPad
  split_ifs with h
  · simpa using h
  · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
    omega

/-- The padding of `set` is at most the size of the resulting frame. -/
theorem pad_le_size (fr : Frame) (arr : ℕ) (i : ℕ) (v : ℤ) :
    i + 1 - (fr.getAr arr).length ≤
      (fr.setAr arr (setPad (fr.getAr arr) i v 0)).size := by
  have h1 := Frame.length_getAr_le (fr.setAr arr (setPad (fr.getAr arr) i v 0)) arr
  simp only [Frame.getAr_setAr, ite_true] at h1
  have h2 := length_setPad_ge (fr.getAr arr) i v
  omega

theorem atom_set (hA : AKSMachineSpec A) (n arr : ℕ) (i e : Expr) :
    ∃ C, AtomSpec hA n (.set arr i e) C := by
  obtain ⟨Ci, hi⟩ := (exists_evalCode A i).choose_spec
  obtain ⟨Ce, he⟩ := (exists_evalCode A e).choose_spec
  obtain ⟨Cs, hs⟩ := (exists_setArrCode A arr).choose_spec
  obtain ⟨ki, hki⟩ := exists_bitlen_evalE_le i
  obtain ⟨ke, hke⟩ := exists_bitlen_evalE_le e
  refine ⟨(Ci + Ce + Cs + 2) + (2 * (Ci + 1) + 2 * (2 + Ce + ki) + Cs * (2 * (1 + ki + ke) + 1)),
    ?_⟩
  intro procs procs' ω fuel fr pos o hexec ctx c hc
  obtain ⟨f, rfl⟩ := exec_fuel_pos hexec
  simp only [exec, Option.some.injEq] at hexec
  subst hexec
  set vi := evalE fr i with hvi
  set ve := evalE fr e with hve
  set L := fr.getAr arr with hL
  set fr' := fr.setAr arr (setPad L vi.toNat ve 0) with hfr'
  set pad := vi.toNat + 1 - L.length with hpad
  have h1 := hi ctx fr [] c hc
  set S₃ := ctx.length + Cs * (fr.size + bitlen vi + bitlen ve + pad + 1) with hS₃
  have key : Sp A (.seq (evalCode A i) (.seq (evalCode A e) (setArrCode A arr))) c
      (Rep A ctx fr')
      (Ci * (fr.size + 1 + costE fr i) + (Ce * (fr.size + 1 + costE fr e) +
        Cs * (fr.size + bitlen vi + bitlen ve + pad + 1) + 1) + 1)
      (max (c.size + Ci * (fr.size + 1)) (max (c.size + (bitlen vi + 1) + Ce * (fr.size + 1))
        S₃)) := by
    refine (Sp.seq (S₂ := max (c.size + (bitlen vi + 1) + Ce * (fr.size + 1)) S₃) h1
      (fun c₁ h₁ => ?_)).mono (fun _ h => h) le_rfl le_rfl
    have hs1 := RepE.size_push hc h₁
    have h2 := he ctx fr [vi] c₁ h₁
    refine (Sp.seq (S₂ := S₃) h2 (fun c₂ h₂ => ?_)).mono (fun _ h => h) le_rfl ?_
    · exact hs ctx fr ve vi c₂ h₂
    · rw [hs1]
  obtain ⟨c', t, sp, hr, hq, ht, hsp⟩ := key procs' ω pos
  have hF := Frame.size_pos fr
  have hb1 : bitlen vi ≤ costE fr i := bitlen_evalE_le_costE fr i
  have hb2 : bitlen ve ≤ costE fr e := bitlen_evalE_le_costE fr e
  have hk1 : bitlen vi ≤ ki * (fr.size + 1) := hki fr
  have hk2 : bitlen ve ≤ ke * (fr.size + 1) := hke fr
  have hcs := hc.size_eq
  have hpad := pad_le_size fr arr vi.toNat ve
  have hLpos : 1 ≤ Frame.listSize L := by unfold Frame.listSize; omega
  refine ⟨c', t, sp, hr, hq, ?_, ?_⟩
  · simp only
    set Y := fr.size + 1 + costE fr i + costE fr e + Frame.listSize L + pad with hY
    have e1 : Ci * (fr.size + 1 + costE fr i) ≤ Ci * Y := Nat.mul_le_mul_left _ (by omega)
    have e2 : Ce * (fr.size + 1 + costE fr e) ≤ Ce * Y := Nat.mul_le_mul_left _ (by omega)
    have e3 : Cs * (fr.size + bitlen vi + bitlen ve + pad + 1) ≤ Cs * Y :=
      Nat.mul_le_mul_left _ (by omega)
    have e4 : (Ci + Ce + Cs + 2) * Y ≤
        ((Ci + Ce + Cs + 2) + (2 * (Ci + 1) + 2 * (2 + Ce + ki) +
          Cs * (2 * (1 + ki + ke) + 1))) * Y :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hY3 : 3 ≤ Y := by omega
    nlinarith only [ht, e1, e2, e3, e4, hY3, Nat.zero_le Ci, Nat.zero_le Ce, Nat.zero_le Cs]
  · simp only
    set Fm := max fr.size fr'.size with hFm
    have hF1 : fr.size ≤ Fm := le_max_left _ _
    have hpad' : pad ≤ fr'.size := pad_le_size fr arr vi.toNat ve
    have hF2 : pad ≤ Fm := hpad'.trans (le_max_right _ _)
    have hX : fr.size + 1 ≤ 2 * Fm := by omega
    have s1 : (Ci + 1) * (fr.size + 1) ≤ (Ci + 1) * (2 * Fm) := Nat.mul_le_mul_left _ hX
    have s2 : (2 + Ce + ki) * (fr.size + 1) ≤ (2 + Ce + ki) * (2 * Fm) :=
      Nat.mul_le_mul_left _ hX
    have s3 : (1 + ki + ke) * (fr.size + 1) ≤ (1 + ki + ke) * (2 * Fm) :=
      Nat.mul_le_mul_left _ hX
    have s4 : fr.size + bitlen vi + bitlen ve + pad + 1 ≤ (2 * (1 + ki + ke) + 1) * Fm := by
      nlinarith only [hk1, hk2, s3, hF2, hF1]
    have s5 : Cs * (fr.size + bitlen vi + bitlen ve + pad + 1) ≤
        Cs * ((2 * (1 + ki + ke) + 1) * Fm) := Nat.mul_le_mul_left _ s4
    have hC : (2 * (Ci + 1) + 2 * (2 + Ce + ki) + Cs * (2 * (1 + ki + ke) + 1)) * Fm ≤
        ((Ci + Ce + Cs + 2) + (2 * (Ci + 1) + 2 * (2 + Ce + ki) +
          Cs * (2 * (1 + ki + ke) + 1))) * Fm := Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have : sp ≤ ctx.length + (2 * (Ci + 1) + 2 * (2 + Ce + ki) +
        Cs * (2 * (1 + ki + ke) + 1)) * Fm := by
      rcases le_max_iff.1 hsp with h | h
      · nlinarith only [h, s1, hcs, Nat.zero_le ((2 * (2 + Ce + ki) +
          Cs * (2 * (1 + ki + ke) + 1)) * Fm), Nat.zero_le Ci]
      · rcases le_max_iff.1 h with h | h
        · nlinarith only [h, s2, hcs, hk1, Nat.zero_le ((2 * (Ci + 1) +
            Cs * (2 * (1 + ki + ke) + 1)) * Fm)]
        · have hS₃' : S₃ ≤ ctx.length + Cs * ((2 * (1 + ki + ke) + 1) * Fm) := by
            rw [hS₃]; omega
          nlinarith only [hS₃', h, Nat.zero_le ((2 * (Ci + 1) + 2 * (2 + Ce + ki)) * Fm)]
    omega

theorem atom_prime (hA : AKSMachineSpec A) (n x : ℕ) (e : Expr) :
    ∃ C, AtomSpec hA n (.primeTest x e) C := by
  obtain ⟨Ce, he⟩ := (exists_evalCode A e).choose_spec
  obtain ⟨Cp, hp⟩ := (exists_primeCode A hA).choose_spec
  obtain ⟨Cs, hs⟩ := (exists_storeScCode A x).choose_spec
  refine ⟨(Ce + Cp + Cs + 2) + (2 * (Ce + 1) + 2 * (Cp + 1) + 3 * Cs), ?_⟩
  intro procs procs' ω fuel fr pos o hexec ctx c hc
  obtain ⟨f, rfl⟩ := exec_fuel_pos hexec
  simp only [exec, Option.some.injEq] at hexec
  subst hexec
  set v := evalE fr e with hv
  set r : ℤ := if v.toNat.Prime ∧ 0 ≤ v then 1 else 0 with hr
  have hr01 : r = 0 ∨ r = 1 := by rw [hr]; split_ifs <;> simp
  have hbr := bitlen_zero_one r hr01
  set B := bitlen v + 1 with hB
  have h1 := he ctx fr [] c hc
  have hS₃ : ∀ c₂, RepE A ctx fr [r] c₂ → Sp A (storeScCode A x) c₂ (Rep A ctx (fr.setSc x r))
      (Cs * (fr.size + 1 + 1)) (ctx.length + Cs * (fr.size + 1 + 1)) := fun c₂ h₂ =>
    (hs ctx fr r c₂ h₂).mono (fun _ h => h) (Nat.mul_le_mul_left _ (by omega))
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _)
  set S₃ := ctx.length + Cs * (fr.size + 1 + 1) with hS₃d
  have key : Sp A (.seq (evalCode A e) (.seq (primeCode hA) (storeScCode A x))) c
      (Rep A ctx (fr.setSc x r))
      (Ce * (fr.size + 1 + costE fr e) + (Cp * B ^ 11 + Cs * (fr.size + 1 + 1) + 1) + 1)
      (max (c.size + Ce * (fr.size + 1)) (max (c.size + B + Cp * B ^ 7) S₃)) := by
    refine (Sp.seq (S₂ := max (c.size + B + Cp * B ^ 7) S₃) h1 (fun c₁ h₁ => ?_)).mono
      (fun _ h => h) le_rfl le_rfl
    have hs1 := RepE.size_push hc h₁
    have h2 := hp ctx fr [] v c₁ h₁
    refine (Sp.seq (S₂ := S₃) h2 (fun c₂ h₂ => hS₃ c₂ h₂)).mono (fun _ h => h) le_rfl ?_
    rw [hs1]
  obtain ⟨c', t, sp, hrun, hq, ht, hsp⟩ := key procs' ω pos
  have hF := Frame.size_pos fr
  have hb1 : bitlen v ≤ costE fr e := bitlen_evalE_le_costE fr e
  have hcs := hc.size_eq
  have hB1 : 1 ≤ B := by omega
  have hB7 : B ≤ B ^ 7 := by
    calc B = B ^ 1 := (pow_one B).symm
      _ ≤ B ^ 7 := Nat.pow_le_pow_right hB1 (by norm_num)
  refine ⟨c', t, sp, hrun, hq, ?_, ?_⟩
  · simp only
    set Y := fr.size + 1 + costE fr e + B ^ 11 with hY
    have hB11 : 1 ≤ B ^ 11 := Nat.one_le_pow _ _ hB1
    have e1 : Ce * (fr.size + 1 + costE fr e) ≤ Ce * Y := Nat.mul_le_mul_left _ (by omega)
    have e2 : Cp * B ^ 11 ≤ Cp * Y := Nat.mul_le_mul_left _ (by omega)
    have e3 : Cs * (fr.size + 1 + 1) ≤ Cs * Y := Nat.mul_le_mul_left _ (by omega)
    have e4 : (Ce + Cp + Cs + 2) * Y ≤
        ((Ce + Cp + Cs + 2) + (2 * (Ce + 1) + 2 * (Cp + 1) + 3 * Cs)) * Y :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have hY3 : 3 ≤ Y := by omega
    nlinarith only [ht, e1, e2, e3, e4, hY3, Nat.zero_le Ce, Nat.zero_le Cp, Nat.zero_le Cs]
  · simp only
    set Fm := max (fr.size + B ^ 7) (fr.setSc x r).size with hFm
    have hF1 : fr.size + B ^ 7 ≤ Fm := le_max_left _ _
    have hX : fr.size + 1 ≤ 2 * Fm := by omega
    have s1 : (Ce + 1) * (fr.size + 1) ≤ (Ce + 1) * (2 * Fm) := Nat.mul_le_mul_left _ hX
    have s2 : (Cp + 1) * (fr.size + 1 + B ^ 7) ≤ (Cp + 1) * (2 * Fm) :=
      Nat.mul_le_mul_left _ (by omega)
    have s3 : Cs * (fr.size + 1 + 1) ≤ Cs * (3 * Fm) := Nat.mul_le_mul_left _ (by omega)
    have hC : (2 * (Ce + 1) + 2 * (Cp + 1) + 3 * Cs) * Fm ≤
        ((Ce + Cp + Cs + 2) + (2 * (Ce + 1) + 2 * (Cp + 1) + 3 * Cs)) * Fm :=
      Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
    have : sp ≤ ctx.length + (2 * (Ce + 1) + 2 * (Cp + 1) + 3 * Cs) * Fm := by
      rcases le_max_iff.1 hsp with h | h
      · nlinarith only [h, s1, hcs, Nat.zero_le ((2 * (Cp + 1) + 3 * Cs) * Fm), Nat.zero_le Ce]
      · rcases le_max_iff.1 h with h | h
        · nlinarith only [h, s2, hcs, hB7, Nat.zero_le ((2 * (Ce + 1) + 3 * Cs) * Fm),
            Nat.zero_le Cp, Nat.zero_le (B ^ 7)]
        · nlinarith only [h, s3, hS₃d, Nat.zero_le ((2 * (Ce + 1) + 2 * (Cp + 1)) * Fm)]
    omega

/-- The simulation of a condition (the body of `sim_cond`, as a predicate monotone in `C`). -/
def CondSpec (c : Expr) (C : ℕ) : Prop :=
  ∀ (procs' : List (Code A)) (ω : ℕ → Bool) (pos : ℕ) (ctx : List (Sym A)) (fr : Frame)
    (m : MCfg A), Rep A ctx fr m →
    ∃ m' t sp, Run procs' ω (condCode (A := A) c) m pos m' pos t sp ∧ Rep A ctx fr m' ∧
      m'.reg.flag 0 = decide (evalE fr c ≠ 0) ∧
      t + 1 ≤ C * (fr.size + 1 + costE fr c) ∧ sp ≤ ctx.length + C * fr.size

theorem CondSpec.mono {c : Expr} {C C' : ℕ} (h : CondSpec (A := A) c C) (hC : C ≤ C') :
    CondSpec (A := A) c C' := by
  intro procs' ω pos ctx fr m hm
  obtain ⟨m', t, sp, hr, hq, hf, ht, hs⟩ := h procs' ω pos ctx fr m hm
  exact ⟨m', t, sp, hr, hq, hf, ht.trans (Nat.mul_le_mul_right _ hC),
    hs.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hC) _)⟩

/-- **Per-constructor lemma (conditions of `ite` and `while`).** -/
theorem sim_cond (c : Expr) : ∃ C : ℕ,
    ∀ (procs' : List (Code A)) (ω : ℕ → Bool) (pos : ℕ) (ctx : List (Sym A)) (fr : Frame)
      (m : MCfg A), Rep A ctx fr m →
      ∃ m' t sp, Run procs' ω (condCode c) m pos m' pos t sp ∧ Rep A ctx fr m' ∧
        m'.reg.flag 0 = decide (evalE fr c ≠ 0) ∧
        t + 1 ≤ C * (fr.size + 1 + costE fr c) ∧ sp ≤ ctx.length + C * fr.size := by
  obtain ⟨Ce, he⟩ := (exists_evalCode A c).choose_spec
  obtain ⟨Cf, hf⟩ := (exists_flagCode A).choose_spec
  obtain ⟨k, hk⟩ := exists_bitlen_evalE_le c
  refine ⟨(Ce + Cf + 2) + 2 * (Ce + 1) + 2 * (2 + k), ?_⟩
  intro procs' ω pos ctx fr m hm
  set v := evalE fr c with hv
  have h1 := he ctx fr [] m hm
  have key : Sp A (condCode c) m (fun m' => Rep A ctx fr m' ∧ m'.reg.flag 0 = decide (v ≠ 0))
      (Ce * (fr.size + 1 + costE fr c) + Cf * (bitlen v + 1) + 1)
      (max (m.size + Ce * (fr.size + 1)) (m.size + (bitlen v + 1))) := by
    refine Sp.seq (S₂ := m.size + (bitlen v + 1)) h1 (fun c₁ h₁ => ?_)
    have hs1 := RepE.size_push hm h₁
    refine (hf ctx fr v c₁ h₁).mono (fun _ h => h) le_rfl ?_
    rw [hs1]
  obtain ⟨m', t, sp, hr, ⟨hq, hfl⟩, ht, hsp⟩ := key procs' ω pos
  have hF := Frame.size_pos fr
  have hb1 : bitlen v ≤ costE fr c := bitlen_evalE_le_costE fr c
  have hk1 : bitlen v ≤ k * (fr.size + 1) := hk fr
  have hcs := hm.size_eq
  refine ⟨m', t, sp, hr, hq, hfl, ?_, ?_⟩
  · set Y := fr.size + 1 + costE fr c with hY
    have e1 : Cf * (bitlen v + 1) ≤ Cf * Y := Nat.mul_le_mul_left _ (by omega)
    have e4 : (Ce + Cf + 2) * Y ≤ ((Ce + Cf + 2) + 2 * (Ce + 1) + 2 * (2 + k)) * Y :=
      Nat.mul_le_mul_right _ (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hY3 : 2 ≤ Y := by omega
    nlinarith only [ht, e1, e4, hY3, Nat.zero_le Ce, Nat.zero_le Cf]
  · have hX : fr.size + 1 ≤ 2 * fr.size := by omega
    have s1 : (Ce + 1) * (fr.size + 1) ≤ (Ce + 1) * (2 * fr.size) := Nat.mul_le_mul_left _ hX
    have s2 : (2 + k) * (fr.size + 1) ≤ (2 + k) * (2 * fr.size) := Nat.mul_le_mul_left _ hX
    have hC : (2 * (Ce + 1) + 2 * (2 + k)) * fr.size ≤
        ((Ce + Cf + 2) + 2 * (Ce + 1) + 2 * (2 + k)) * fr.size :=
      Nat.mul_le_mul_right _ (by omega)
    have : sp ≤ ctx.length + (2 * (Ce + 1) + 2 * (2 + k)) * fr.size := by
      rcases le_max_iff.1 hsp with h | h
      · nlinarith only [h, s1, hcs, Nat.zero_le (2 * (2 + k) * fr.size)]
      · nlinarith only [h, s2, hcs, hk1, Nat.zero_le (2 * (Ce + 1) * fr.size)]
    omega

/-- **Per-constructor lemma (atomic statements).** For each of `skip`, `assign`, `set`, `push`,
`pop`, `clear`, `coin`, `primeTest`: the compiled code takes a representation of `fr` to a
representation of the frame `exec` produces, reads the same coins, in time `≤ C · o.time - 1`
and space `≤ |ctx| + C · o.space`. One case per constructor, each a composition of the `exists_…`
specifications of `Layout.lean` with `bitlen_evalE_le_costE`. -/
theorem sim_atomic (hA : AKSMachineSpec A) (n : ℕ) (s : Stmt) (hs : Atomic s) : ∃ C : ℕ,
    ∀ (procs : List Stmt) (procs' : List (Code A)) (ω : ℕ → Bool) (fuel : ℕ) (fr : Frame)
      (pos : ℕ) (o : Outcome), exec procs ω fuel s fr pos = some o →
      ∀ (ctx : List (Sym A)) (c : MCfg A), Rep A ctx fr c →
        ∃ c' t sp, Run procs' ω (compS hA n s) c pos c' o.pos t sp ∧ Rep A ctx o.fr c' ∧
          t + 1 ≤ C * o.time ∧ sp ≤ ctx.length + C * o.space := by
  cases s with
  | skip => exact ⟨2, atom_skip hA n⟩
  | assign x e => exact atom_assign hA n x e
  | set arr i e => exact atom_set hA n arr i e
  | push arr e => exact atom_push hA n arr e
  | pop arr => exact atom_pop hA n arr
  | clear arr => exact atom_clear hA n arr
  | coin x => exact atom_coin hA n x
  | primeTest x e => exact atom_prime hA n x e
  | seq _ _ => exact absurd hs not_false
  | ite _ _ _ => exact absurd hs not_false
  | «while» _ _ => exact absurd hs not_false
  | call _ _ _ _ _ => exact absurd hs not_false

end Compile

end IntegerFactorization.Model
