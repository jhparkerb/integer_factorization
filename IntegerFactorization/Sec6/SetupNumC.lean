import IntegerFactorization.Sec6.PhaseSetupC

/-!
# Step 2's factor bases: `|F_ι(B)| ≤ d π(B)` (Definition 6.1 Step 2, PDF p. 45)

Definition 6.1 Step 2 (PDF p. 45): "For each `ι ∈ {1, 2}` and each prime `p ≤ B` with
`p ∤ c_{ι,d}`, enumerate all roots `s ∈ {0, …, p − 1}` of `f̃_ι(s) ≡ 0 (mod p)` to build the
degree-1 factor base `F_ι(B)` (`|F_ι(B)| ≤ dπ(B)`)": `f̃_ι` is monic of degree `d`, so it has at
most `d` roots modulo each prime.
-/

namespace IntegerFactorization

open Polynomial Phase

namespace PhaseC

open Classical in
/-- At most `deg f` residues `s < p` with `p ∣ f(s)`, for `f` monic and `p` prime. -/
theorem card_roots_mod_le (f : ℤ[X]) (hf : f.Monic) (p : ℕ) (hp : p.Prime) :
    ((Finset.range p).filter fun s : ℕ => (p : ℤ) ∣ f.eval (s : ℤ)).card ≤ f.natDegree := by
  have := Fact.mk hp
  set g : (ZMod p)[X] := f.map (Int.castRingHom (ZMod p))
  have hg0 : g ≠ 0 := (hf.map _).ne_zero
  have hgd : g.natDegree = f.natDegree := hf.natDegree_map _
  calc ((Finset.range p).filter fun s : ℕ => (p : ℤ) ∣ f.eval (s : ℤ)).card
      ≤ g.roots.toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun s : ℕ => (s : ZMod p)) (fun s hs => ?_) ?_
        · have hs' := (Finset.mem_filter.1 hs).2
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg0, IsRoot.def, eval_map]
          have hc : ((s : ℕ) : ZMod p) = Int.castRingHom (ZMod p) (s : ℤ) := by simp
          show eval₂ _ ((s : ℕ) : ZMod p) f = 0
          rw [hc, eval₂_hom]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd (f.eval (s : ℤ)) p).2 hs'
        · intro a ha b hb hab
          have ha' := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
          have hb' := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
          have := congrArg ZMod.val hab
          simp only [ZMod.val_natCast, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at this
          exact this
    _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := card_roots' g
    _ = f.natDegree := hgd

open Classical in
/-- **`|F_ι(B)| ≤ d π(B)`** (Definition 6.1 Step 2, PDF p. 45). -/
theorem length_fbV_le (C : PolyCtx) (c : C.Vec) (hm : (C.ftil c).Monic)
    (hd : (C.ftil c).natDegree = C.d) :
    (fbV C c).length ≤ C.d * (primesB (P := C.P)).length := by
  unfold fbV primesB
  rw [Finset.length_toList, Finset.length_sort]
  set S := (Finset.range (C.P.B + 1)).filter Nat.Prime
  have hsub : (((Finset.range (C.P.B + 1)) ×ˢ Finset.range (C.P.B + 1)).filter fun ps =>
      ps.1.Prime ∧ ¬ (ps.1 : ℤ) ∣ C.cd c ∧ ps.2 < ps.1 ∧
        (ps.1 : ℤ) ∣ (C.ftil c).eval (ps.2 : ℤ)) ⊆
      (S.sigma (fun p =>
        (Finset.range p).filter fun s : ℕ => (p : ℤ) ∣ (C.ftil c).eval (s : ℤ))).map
        (Equiv.sigmaEquivProd ℕ ℕ).toEmbedding := by
    intro ps hps
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hps
    simp only [Finset.mem_map, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, S]
    exact ⟨⟨ps.1, ps.2⟩, ⟨⟨hps.1.1, hps.2.1⟩, hps.2.2.2.1, hps.2.2.2.2⟩, rfl⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_map, Finset.card_sigma]
  calc ∑ p ∈ S, ((Finset.range p).filter fun s : ℕ => (p : ℤ) ∣ (C.ftil c).eval (s : ℤ)).card
      ≤ ∑ _p ∈ S, C.d := Finset.sum_le_sum fun p hp => by
        rw [← hd]; exact card_roots_mod_le _ hm p (Finset.mem_filter.1 hp).2
    _ = C.d * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

end PhaseC

end IntegerFactorization
