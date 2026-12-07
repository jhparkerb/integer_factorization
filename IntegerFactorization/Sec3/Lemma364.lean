module

public import IntegerFactorization.Sec3.Lemma364.Assembly

@[expose] public section

/-!
# Lemma 3.6(4) — composite bad-conductor avoidance on `Λ_{q,r_q} ∩ B_q`
(PDF pp. 24–28), item L3.6(4)

The steps of the paper's proof, one theorem per claim; the proof of Theorem 1.1 uses them through
the capped descent (`cleanSet_acleanOf_of_goodNode`, Sec6/TreeCancel.lean).

* **Pruning to `A⁰_clean`** (`card_A0clean_ge`, proved): `A₀ \ A⁰_clean` is covered by the
  five deletions of the paper (coprimality to `N`, (i), (iii′), (ii) on points obeying (iii′),
  and `A_alg \ A⁰_clean`), so `|A₀ \ A⁰_clean| ≤ e^{−35(ln ln N)²}|A₀|` with `|A₀| ≥ L_N(1/3,3.99)`.
* **The `f♭` dichotomy** (`H0_lt_fflat_of_dvd_mAP`, proved): for `f ∈ S_bad` dividing
  `m_AP(a₁, a₂)` on `A⁰_clean`, `f'' := f/gcd(f,3)` obeys `f'' ≥ L_N(1/3,10.6)` (`L13_le_fpp`)
  and `f'' ≤ f♭ K₀^r E_gcd^r L_N(1/3,4.01)` (`fpp_le_fflat_mul`, the classes (a)–(c)); so
  `f♭ > H₀`, and the pairs with `f♭ > H₀` are few (`card_A0clean_flat_large_le`).
* **Final pruning**: `A_clean` is the set of `a₁ ∈ A⁰_clean` with at most
  `¼|A⁰_clean|` partners `a₂` failing the `S_bad` condition; Markov's inequality (by double
  counting the ordered pairs) bounds `|A⁰_clean \ A_clean| ≤ 4L_N(1/3,1.50)`, and the partner count
  uses the wedge bound `card_A0clean_wedge_le`.
-/

