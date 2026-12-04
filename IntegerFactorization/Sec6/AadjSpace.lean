module

public import IntegerFactorization.Sec6.LapSamplerCost

@[expose] public section

/-!
# The `A_adj` step at the space the paper states (PDF p. 30)

PDF p. 30: "compute `A_adj := N B_lat⁻¹ ∈ ℤ^{(d+1)×(d+1)}` by exact Gaussian elimination in
deterministic `(ln N)^{O(1)}` time and `O(d³ ln N)` space".

`Primitives.detB_aadjC` bounds the elimination in terms of a bound `2^e` on the entries of
`B_lat` and an exponent `E ≥ 2 elimExp n e + L + 1` covering every operand of a §2.1 operation
along the run; its space is `Saadj C n E = O(n² E + C E)`. Reproducing the paper's `O(d³ ln N)`
therefore needs `e = O(ln N)`, which is what the `(3/4)`-LLL-reduced basis gives: its rows satisfy
`‖b_j‖² ≤ n N²` (`LLL.RowsInv`, exported by the `lll` field), so every entry is `≤ n N`
(`Primitives.lllV_natAbs_le`) and `e = n + L` works, with
`E = 2 elimExp n (n + L) + L + 1 = 4n² + 2nL + 4n + 3L + 3 ≤ 16 n L` for `1 ≤ n ≤ L`.

The alternative bound on the entries, the `lll` primitive's own space `C n³ lg N`
(`Primitives.lllV_bits`, which is all the postcondition gave before the entry bound was exported),
forces `E = Ω(C n⁴ L)` and so a space `Ω(C n⁶ L)` — a factor `C n³` above the paper. That bound is
still the one the composition of Lemma 4.2(2) uses (`Params.EadjOK`), because there every §2.1
operand is measured against one uniform exponent `Ebig C L = 16(C+1)L⁵`, set by the steps of
p. 30 that come before (`ζ̂` and the radius search) and not by this one; the step's own stated
space is the theorem below.
-/

namespace IntegerFactorization

open scoped _root_.IntegerFactorization.Comp

namespace Primitives

variable (prim : Primitives)

open _root_.IntegerFactorization.Comp LatDraw

/-- **`A_adj` in the paper's `O(d³ ln N)` space** (PDF p. 30: "compute `A_adj := N B_lat⁻¹ ∈
ℤ^{(d+1)×(d+1)}` by exact Gaussian elimination in deterministic `(ln N)^{O(1)}` time and
`O(d³ ln N)` space"): on the `(3/4)`-LLL-reduced basis the §2.1 primitive returns
(`prim.lllV N e = some b`, entries `≤ n N` by `lllV_natAbs_le`), with `N < 2^L` and `1 ≤ n ≤ L`,
the fraction-free elimination `aadjC` returns `A_adj` in space `≤ 512 (C + 1) n³ L` and time
`≤ 4096 C n⁵ L²`. With `n = d + 1` and `L = lg N` the space is the paper's `O(d³ ln N)` (the §2.1
constant `C`, which the paper absorbs into its `O`, kept explicit). -/
theorem detB_aadjC_of_lllV {n : ℕ} (N : ℕ) (e : Fin n → ℤ) {b : Fin n → Fin n → ℤ}
    (h : prim.lllV N e = some b) {L : ℕ} (hNL : N < 2 ^ L) (hn : 1 ≤ n) (hnL : n ≤ L) :
    DetB (prim.aadjC N b) (aadj N b) (4096 * prim.C * n ^ 5 * L ^ 2)
      (512 * (prim.C + 1) * n ^ 3 * L) := by
  have hL1 : 1 ≤ L := le_trans hn hnL
  -- the entries of `B_lat` are below `2^{n + L}`
  have hb : ∀ j i, (b j i).natAbs < 2 ^ (n + L) := fun j i =>
    calc (b j i).natAbs ≤ n * N := prim.lllV_natAbs_le N e h j i
      _ < 2 ^ n * 2 ^ L := Nat.mul_lt_mul'' Nat.lt_two_pow_self hNL
      _ = 2 ^ (n + L) := (pow_add 2 n L).symm
  -- `n³ L` dominates every monomial that appears
  have hnp : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
  have hn2p : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hn (by norm_num)
  have hn4p : n ^ 4 ≤ n ^ 5 := Nat.pow_le_pow_right hn (by norm_num)
  have h1F : 1 ≤ n * L := le_trans hn (Nat.le_mul_of_pos_right n hL1)
  have hX1 : 1 ≤ n ^ 3 * L := le_trans (Nat.one_le_pow 3 n hn) (Nat.le_mul_of_pos_right _ hL1)
  have hX2 : n * L ≤ n ^ 3 * L := Nat.mul_le_mul hnp le_rfl
  have hX3 : n ^ 2 * L ≤ n ^ 3 * L := Nat.mul_le_mul hn2p le_rfl
  have hX4 : prim.C * (n * L) ≤ prim.C * (n ^ 3 * L) := Nat.mul_le_mul le_rfl hX2
  have hX5 : n ^ 4 * L ^ 2 ≤ n ^ 5 * L ^ 2 := Nat.mul_le_mul hn4p le_rfl
  -- the two charges, for every exponent `E ≤ 16 n L`
  have key : ∀ E : ℕ, E ≤ 16 * (n * L) →
      Taadj prim.C n E ≤ 4096 * prim.C * n ^ 5 * L ^ 2 ∧
        Saadj prim.C n E ≤ 512 * (prim.C + 1) * n ^ 3 * L := by
    intro E hE16
    have hE17 : E + 1 ≤ 17 * (n * L) := by linarith
    refine ⟨?_, ?_⟩
    · -- time: `8 n³ C E² + 2 n² C E² ≤ 4096 C n⁵ L²`
      have hsq : E ^ 2 ≤ 256 * (n ^ 2 * L ^ 2) :=
        calc E ^ 2 ≤ (16 * (n * L)) ^ 2 := Nat.pow_le_pow_left hE16 2
          _ = 256 * (n ^ 2 * L ^ 2) := by ring
      have hT : Taadj prim.C n E = 8 * (prim.C * (n ^ 3 * E ^ 2)) +
          2 * (prim.C * (n ^ 2 * E ^ 2)) := by simp only [Taadj]; ring
      rw [hT]
      calc 8 * (prim.C * (n ^ 3 * E ^ 2)) + 2 * (prim.C * (n ^ 2 * E ^ 2))
          ≤ 8 * (prim.C * (n ^ 3 * (256 * (n ^ 2 * L ^ 2)))) +
            2 * (prim.C * (n ^ 2 * (256 * (n ^ 2 * L ^ 2)))) := by gcongr
        _ = 2048 * (prim.C * (n ^ 5 * L ^ 2)) + 512 * (prim.C * (n ^ 4 * L ^ 2)) := by ring
        _ ≤ 2048 * (prim.C * (n ^ 5 * L ^ 2)) + 512 * (prim.C * (n ^ 5 * L ^ 2)) := by
            gcongr
        _ ≤ 4096 * prim.C * n ^ 5 * L ^ 2 := by nlinarith
    · -- space: `7n²(E+1) + 2n(E+1) + 8(E+1) + 2E + 2CE + 8 ≤ 512 (C+1) n³ L`
      have hS : Saadj prim.C n E = 7 * (n ^ 2 * (E + 1)) + 2 * (n * (E + 1)) + 8 * (E + 1) +
          2 * E + 2 * (prim.C * E) + 8 := by simp only [Saadj, Sloop, Sread, Shalf]; ring
      rw [hS]
      calc 7 * (n ^ 2 * (E + 1)) + 2 * (n * (E + 1)) + 8 * (E + 1) + 2 * E +
            2 * (prim.C * E) + 8
          ≤ 7 * (n ^ 2 * (17 * (n * L))) + 2 * (n * (17 * (n * L))) + 8 * (17 * (n * L)) +
            2 * (16 * (n * L)) + 2 * (prim.C * (16 * (n * L))) + 8 := by
            gcongr
        _ = 119 * (n ^ 3 * L) + 34 * (n ^ 2 * L) + 168 * (n * L) +
            32 * (prim.C * (n * L)) + 8 := by ring
        _ ≤ 512 * (prim.C + 1) * n ^ 3 * L := by nlinarith
  -- `E = 2 elimExp n (n + L) + L + 1 = 4n² + 2nL + 4n + 3L + 3 ≤ 16 n L`
  have hE : 2 * AdjElim.elimExp n (n + L) + L + 1 ≤ 16 * (n * L) := by
    have hnn : n * n ≤ n * L := Nat.mul_le_mul le_rfl hnL
    have hn' : n ≤ n * L := Nat.le_mul_of_pos_right n hL1
    have hL' : L ≤ n * L := Nat.le_mul_of_pos_left L hn
    simp only [AdjElim.elimExp]
    nlinarith [hnn, hn', hL', h1F]
  exact (prim.detB_aadjC N b hb hNL le_rfl).mono (key _ hE).1 (key _ hE).2

end Primitives

end IntegerFactorization
