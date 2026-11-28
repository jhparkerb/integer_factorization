import IntegerFactorization.Sec6.DescentLawUnif

/-!
# The law of the sampler `bern` (program-semantics work, Sec. 6)

`bernS` calls `unif(den, cap)` and compares the draw with `num`. Its law is the capped Bernoulli
coin `bernOut` (`Dist.timeout` of `coin (num / den)`, output `[]`, `[1]` or `[0]`):
`expect_bernOut` matches it with the law of the program (`unifGo` composed with the comparison).
-/

namespace IntegerFactorization

open Model
open scoped ENNReal

/-- The coin's attempt ratio `den / 2^{size(den-1)}` lies in `(1/2, 1]` for `den ≥ 1`
(`1` for `den = 1`). -/
theorem bern_ratio {den : ℕ} (hd : 1 ≤ den) :
    (1 : ℝ) / 2 ≤ (den : ℝ) / 2 ^ Nat.size (den - 1) ∧ (den : ℝ) / 2 ^ Nat.size (den - 1) ≤ 1 := by
  have hpos : (0 : ℝ) < 2 ^ Nat.size (den - 1) := by positivity
  rw [le_div_iff₀ hpos, div_le_one hpos]
  have hlt : den - 1 < 2 ^ Nat.size (den - 1) := Nat.lt_size_self _
  have hle : den ≤ 2 ^ Nat.size (den - 1) := by omega
  refine ⟨?_, by exact_mod_cast hle⟩
  rcases Nat.eq_zero_or_pos (Nat.size (den - 1)) with h | h
  · have : den - 1 = 0 := Nat.size_eq_zero.1 h
    rw [h]; have : den = 1 := by omega
    subst this; norm_num
  · have h2 : 2 ^ (Nat.size (den - 1) - 1) ≤ den - 1 := by
      have := Nat.size_le.1 (le_refl (Nat.size (den - 1)))
      rcases Nat.eq_zero_or_pos (den - 1) with hz | hz
      · simp [hz] at h
      · exact Nat.lt_size.1 (by omega)
    have h3 : (2 : ℝ) ^ Nat.size (den - 1) = 2 * 2 ^ (Nat.size (den - 1) - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h4 : (2 : ℝ) ^ (Nat.size (den - 1) - 1) ≤ ((den - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    have h5 : ((den - 1 : ℕ) : ℝ) = den - 1 := by rw [Nat.cast_sub hd]; simp
    rw [h3]; nlinarith only [h4, h5]

/-- The capped Bernoulli coin of procedure `bern` on `(num, den, cap)`: `[]` on timeout, else
`[1]`/`[0]`. -/
noncomputable def bernOut (num den : ℤ) (cap : ℕ) : Dist (List ℤ) :=
  (Dist.timeout ((1 - (den.toNat : ℝ) / 2 ^ Nat.size (den.toNat - 1)) ^ cap)
    (coin ((num : ℝ) / den))).map fun o => o.elim [] fun b => [if b then 1 else 0]

theorem valid_bernOut (num den : ℤ) (hden : 1 ≤ den) (cap : ℕ) : (bernOut num den cap).Valid := by
  have hr := bern_ratio (den := den.toNat) (by omega)
  have h0 : 0 ≤ 1 - (den.toNat : ℝ) / 2 ^ Nat.size (den.toNat - 1) := by linarith [hr.2]
  have h1 : 1 - (den.toNat : ℝ) / 2 ^ Nat.size (den.toNat - 1) ≤ 1 := by
    have : (0 : ℝ) ≤ (den.toNat : ℝ) / 2 ^ Nat.size (den.toNat - 1) := by positivity
    linarith
  exact Dist.valid_map _ (Dist.valid_timeout (pow_nonneg h0 _) (pow_le_one₀ h0 (by linarith))
    (valid_coin _))

/-- The comparison of `bernS`: `[]` if the draw timed out, else `[x < num]`. -/
def bernPost (num : ℤ) (l : List ℤ) : List ℤ :=
  if 0 < l.length then [if l.getD 0 0 < num then 1 else 0] else []

theorem card_filter_lt (K : ℕ) (num : ℤ) :
    (Finset.filter (fun v : ℕ => (v : ℤ) < num) (Finset.range K)).card = min K num.toNat := by
  have : Finset.filter (fun v : ℕ => (v : ℤ) < num) (Finset.range K) =
      Finset.range (min K num.toNat) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
    omega
  rw [this, Finset.card_range]

/-- The coin `Bernoulli(num / K)` against the uniform draw on `[0, K)` compared with `num`. -/
theorem expect_coin_uniform (K : ℕ) (hK : 1 ≤ K) (num : ℤ) (ψ : Bool → ℝ) :
    (coin ((num : ℝ) / K)).expect ψ =
      (∑ v ∈ Finset.range K, ψ (decide ((v : ℤ) < num))) / K := by
  classical
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK
  have hs : ∑ v ∈ Finset.range K, ψ (decide ((v : ℤ) < num)) =
      ((min K num.toNat : ℕ) : ℝ) * ψ true + ((K : ℝ) - ((min K num.toNat : ℕ) : ℝ)) * ψ false := by
    have h1 : ∀ v ∈ Finset.range K, ψ (decide ((v : ℤ) < num)) =
        if (v : ℤ) < num then ψ true else ψ false := fun v _ => by
      by_cases h : (v : ℤ) < num <;> simp [h]
    rw [Finset.sum_congr rfl h1, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
      card_filter_lt, nsmul_eq_mul, nsmul_eq_mul]
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range K)
      (fun v : ℕ => (v : ℤ) < num)
    rw [card_filter_lt, Finset.card_range] at h2
    have : ((Finset.filter (fun v : ℕ => ¬ (v : ℤ) < num) (Finset.range K)).card : ℝ) =
        (K : ℝ) - ((min K num.toNat : ℕ) : ℝ) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact_mod_cast (by omega : min K num.toNat +
        (Finset.filter (fun v : ℕ => ¬ (v : ℤ) < num) (Finset.range K)).card = K)
    rw [this]
  rw [hs]
  by_cases hn : 0 < num
  · have hp : 0 < (num : ℝ) / K := by positivity
    simp only [coin, hp, ite_true, Dist.expect, Dist.bernoulli, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    have hmin : min 1 ((num : ℝ) / K) = ((min K num.toNat : ℕ) : ℝ) / K := by
      rcases le_total K num.toNat with h | h
      · rw [min_eq_left h]
        have : (K : ℝ) ≤ num := by
          have : (K : ℤ) ≤ num := by omega
          exact_mod_cast this
        rw [div_self hKpos.ne', min_eq_left (by rw [le_div_iff₀ hKpos]; linarith)]
      · rw [min_eq_right h]
        have : (num.toNat : ℝ) = num := by
          have := Int.toNat_of_nonneg hn.le
          exact_mod_cast this
        rw [this]
        rw [min_eq_right (by rw [div_le_one hKpos]; exact_mod_cast (by omega : num ≤ K))]
    rw [hmin]
    field_simp
  · have hp : ¬ 0 < (num : ℝ) / K := by
      rw [not_lt]; exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 hn) hKpos.le
    have : num.toNat = 0 := by omega
    simp only [coin, hp, ite_false, Dist.expect_pure, this, Nat.min_zero]
    simp
    field_simp

/-- **The law of the program `bern`**, at the level of expectations: `unif`'s capped uniform draw
compared with `num` has the expectations of the capped coin `bernOut`. -/
theorem expect_bernOut (num den : ℤ) (hden : 1 ≤ den) (cap : ℕ) (φ : List ℤ → ℝ) :
    (bernOut num den cap).expect φ =
      (((unifGo den.toNat (Nat.size (den.toNat - 1)) cap).map
        fun o => o.elim [] fun x => [(x : ℤ)]).map (bernPost num)).expect φ := by
  have hK : 1 ≤ den.toNat := by omega
  have hKn : den.toNat ≤ 2 ^ Nat.size (den.toNat - 1) := by
    have := Nat.lt_size_self (den.toNat - 1); omega
  have hd : (den : ℝ) = (den.toNat : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  simp only [bernOut, Dist.map_map, Dist.expect_map, Function.comp_def]
  rw [expect_unifGo_eq hK hKn, Dist.expect_timeout, Dist.expect_timeout, Dist.expect_uniform]
  simp only [Function.comp_def, Option.elim, Finset.card_range]
  have := expect_coin_uniform den.toNat hK num (fun b => φ [if b then 1 else 0])
  rw [hd]
  rw [this]
  simp [bernPost]

theorem prob_bernOut (num den : ℤ) (hden : 1 ≤ den) (cap : ℕ) (P : List ℤ → Prop) :
    (bernOut num den cap).prob P =
      (((unifGo den.toNat (Nat.size (den.toNat - 1)) cap).map
        fun o => o.elim [] fun x => [(x : ℤ)]).map (bernPost num)).prob P :=
  expect_bernOut num den hden cap _

namespace Model

/-- The tail of `bernS`: array `0` becomes `bernPost num` of array `1`. -/
theorem lawEx_bernTail (procs : List Stmt) (f : Frame) :
    LawEx procs (.seq (.clear 0) (.ite (.lt (.const 0) (.len 1))
      (.push 0 (.lt (.get 1 (.const 0)) (.var 0))) .skip)) f (fun o => o.fr.getAr 0)
      (Dist.pure (bernPost (f.getSc 0) (f.getAr 1))) := by
  have hproj : FrameProj (fun o : Outcome => o.fr.getAr 0) := fun o o' h => by simp [h]
  refine lawEx_seq_dl hproj (lawEx_clear procs 0 f) (lawEx_ite hproj ?_)
  by_cases hl : 0 < (f.getAr 1).length
  · have hc : evalE (f.setAr 0 []) (.lt (.const 0) (.len 1)) ≠ 0 := by
      simp [evalE]
      exact List.length_pos_iff.1 hl
    rw [ite_eq_left hc]
    have := lawEx_proj (fun g => g.getAr 0)
      (lawEx_push procs 0 (.lt (.get 1 (.const 0)) (.var 0)) (f.setAr 0 []))
    simpa [evalE, bernPost, hl] using this
  · have hc : ¬ evalE (f.setAr 0 []) (.lt (.const 0) (.len 1)) ≠ 0 := by
      simp [evalE]
      exact List.length_eq_zero_iff.1 (by omega)
    rw [ite_eq_right hc]
    have := lawEx_proj (fun g => g.getAr 0) (lawEx_skip procs (f.setAr 0 []))
    simpa [bernPost, hl] using this

/-- **Procedure `bern` (10).** On the call frame `⟨[num, den, cap], []⟩` (`den ≥ 1`, `cap ≥ 0`),
with `unif` at its index, `bernS` realizes the capped coin `bernOut`. -/
theorem lawEx_bernS (procs : List Stmt) (hU : procs.getD FP.Idx.unif .skip = FP.unifS)
    (num den cap : ℤ) (hden : 1 ≤ den) (hcap : 0 ≤ cap) :
    LawEx procs FP.bernS ⟨[num, den, cap], []⟩ (fun o => o.fr.getAr 0)
      (bernOut num den cap.toNat) := by
  have hproj : FrameProj (fun o : Outcome => o.fr.getAr 0) := fun o o' h => by simp [h]
  set fr : Frame := ⟨[num, den, cap], []⟩ with hfr
  have hcf : calleeFrame fr [1, 2] [] = ⟨[((den.toNat : ℕ) : ℤ), ((cap.toNat : ℕ) : ℤ)], []⟩ := by
    simp [calleeFrame, hfr, Frame.getSc, Int.toNat_of_nonneg (by omega : 0 ≤ den),
      Int.toNat_of_nonneg hcap]
  have hcall := lawEx_call_out (procs := procs) (p := FP.Idx.unif) (args := [1, 2])
    (arrArgs := []) (rets := []) (arrRets := [1]) (fr := fr) (g := fun f => f.getAr 0)
    (ρ := fun l => fr.setAr 1 l) (fun c => retFrame_out fr c 1) (proj := fun f => f)
    (dg := (unifGo den.toNat (Nat.size (den.toNat - 1)) cap.toNat).map
      fun o => o.elim [] fun x => [(x : ℤ)])
    (by rw [hU, hcf]; exact lawEx_unifS procs den.toNat cap.toNat (by omega))
  unfold FP.bernS
  simp only [FP.seqs]
  have := lawEx_seq_dr' hproj hcall (h := fun l => bernPost num l)
    (fun l => by
      have := lawEx_bernTail procs (fr.setAr 1 l)
      simpa [hfr, Frame.getSc] using this)
  refine this.congr_prob (valid_bernOut num den hden _) fun P => ?_
  exact prob_bernOut num den hden cap.toNat P

end Model

end IntegerFactorization
