module

public import IntegerFactorization.Sec6.PhaseSetupC

@[expose] public section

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

/-- At most `deg f` entries `(p, s)` per prime `p` in the degree-1 factor-base list of a monic `f`
over primes. -/
theorem length_fbList_le (cd : ℤ) (f : ℤ[X]) (hf : f.Monic) :
    ∀ (ps : List ℕ), (∀ p ∈ ps, p.Prime) → (fbList cd f ps).length ≤ f.natDegree * ps.length
  | [], _ => by simp [fbList]
  | p :: ps, hps => by
    have ih := length_fbList_le cd f hf ps fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hhead : (if (p : ℤ) ∣ cd then [] else
        ((List.range p).filter fun (s : ℕ) => (p : ℤ) ∣ f.eval (s : ℤ)).map
          fun s => (p, s)).length ≤
        f.natDegree := by
      split_ifs
      · simp
      · classical
        rw [List.length_map, ← List.toFinset_card_of_nodup (List.nodup_range.filter _),
          List.toFinset_filter, List.toFinset_range]
        refine le_trans (le_of_eq ?_) (card_roots_mod_le f hf p (hps p (by simp)))
        congr 1
    have e : fbList cd f (p :: ps) = (if (p : ℤ) ∣ cd then [] else
        ((List.range p).filter fun (s : ℕ) => (p : ℤ) ∣ f.eval (s : ℤ)).map fun s => (p, s)) ++
        fbList cd f ps := by
      simp only [fbList, List.flatMap_cons]
    rw [e, List.length_append, List.length_cons, Nat.mul_succ]
    omega

/-- **`|F_ι(B)| ≤ d π(B)`** (Definition 6.1 Step 2, PDF p. 45). -/
theorem length_fbV_le (C : PolyCtx) (c : C.Vec) (hm : (C.ftil c).Monic)
    (hd : (C.ftil c).natDegree = C.d) :
    (fbV C c).length ≤ C.d * (primesB (P := C.P)).length := by
  rw [← hd]
  exact length_fbList_le _ _ hm _ fun p hp => (mem_primesB_iff.1 hp).2

end PhaseC

end IntegerFactorization
