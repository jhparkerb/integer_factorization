module

public import IntegerFactorization.Sec4.Lemma441.Assembly

@[expose] public section

/-!
# Lemma 4.4(1) — local second-moment concentration at algebraic nodes
(PDF pp. 35–38), item L4.4(1)

Depth 1: `lemma_4_4_1` is proved from skeleton steps, one theorem per
claim of the paper's proof. The assembly does the parts the paper leaves implicit: the
classification of pairs of `A_clean²`, the variance bound and Chebyshev's inequality, and the
summation of the `E_sk` bound.

Each moment step is stated under both laws (`lap = true`: `P_Lap(·|U ∩ L̃_N)`; `lap = false`:
`P₀(·|U)`). The paper proves them under `P₀` and transfers them to `P_Lap` in its last paragraph
(PDF p. 38, Lemma 4.2(3)(c)), "preserving every stated inequality"; at depth 2 each
step splits into its `P₀` part and the transfer.
-/
