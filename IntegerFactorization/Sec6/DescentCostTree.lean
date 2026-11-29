import IntegerFactorization.Sec6.DescentCostTrial

/-!
# Lemma 4.6(1) for the capped `DescentTree`: the counted recursion (PDF pp. 39–40, 47, 49)

The proof of Lemma 4.6(1) (PDF p. 40): "By Lemma 2.8(3), root children lie in
`⊔_{j₁=2}^{J−1} I_{j₁}`, and children of `q ∈ I_j` lie in `(B, y(j)] = ⊔_{j′=j+2}^{J−1} I_{j′}`
(empty for `j ∈ {J−2, J−1}`). Hence recursion depth is at most `r_max := ⌊(J−1)/2⌋ + 1 ≤ ⌈J/2⌉`
… Since `C_ι C_ι′ ≤ N` implies `ω(C_ι) + ω(C_ι′) ≤ log₂ N`, the tree visits at most
`∑_{r=0}^{r_max} (log₂ N)^r` nodes."

Here: a node of bucket `j` has potential `ρ = ⌊(J − j)/2⌋`; its children have potential `≤ ρ − 1`
(`Num.ladder`); a node has at most `⌊log₂ N⌋` children (`children_len_le`); so `AlgNode` at
potential `ρ` returns at most `nodeCnt ⌊log₂ N⌋ ρ = ∑_{r ≤ ρ} ⌊log₂ N⌋^r` nodes and costs at most
`nodeCnt ⌊log₂ N⌋ ρ` times the cost of one node (`cst_algNodeC`). Its space is the stack: at most
`ρ + 1` frames (`Step 2`, PDF p. 47: "Each `DescentTree` call uses stack depth `≤ ⌈J/2⌉`"), each
holding the node's values and the lists of nodes returned so far.
-/

namespace IntegerFactorization

open Real LapCost
open scoped ENNReal _root_.IntegerFactorization.Comp

namespace DescCtx

open _root_.IntegerFactorization.Comp Primitives

variable {X : DescCtx} {prim : Primitives} {B V : ℕ} {S₂ : ℝ≥0∞} {T : ℕ∞}

/-! ### Results of a subtree -/

/-- A result of `AlgNode` (or of a loop of children): a successful list has at most `K` nodes,
each satisfying `P`; a `SPLIT(g)` has `g < N`. -/
def Res (N K : ℕ) (P : NodeOut → Prop) (o : DOut (List NodeOut)) : Prop :=
  (∀ l, o = .ok l → l.length ≤ K ∧ ∀ x ∈ l, P x) ∧ ∀ g, o = .split g → g < N

theorem res_fail {N K : ℕ} {P : NodeOut → Prop} : Res N K P .fail := by
  unfold Res; constructor <;> intro _ h <;> cases h

theorem res_split {N K g : ℕ} {P : NodeOut → Prop} (hg : g < N) : Res N K P (.split g) := by
  unfold Res
  refine ⟨fun _ h => (by cases h), fun g' h => ?_⟩
  cases h; exact hg

theorem Res.mono {N K K' : ℕ} {P : NodeOut → Prop} {o : DOut (List NodeOut)} (h : Res N K P o)
    (hK : K ≤ K') : Res N K' P o :=
  ⟨fun l hl => ⟨(h.1 l hl).1.trans hK, (h.1 l hl).2⟩, h.2⟩

/-- A result's size: `(4K + 2)` units when every node fits in `4` units and `N < 2^B`. -/
theorem Sz.bits_res (hS : X.Sz prim B V) {K : ℕ} {P : NodeOut → Prop}
    (hP : ∀ x, P x → Sized.bits x ≤ 4 * V) {o : DOut (List NodeOut)} (h : Res X.C.N K P o) :
    Sized.bits o ≤ (4 * K + 2) * V := by
  have hsp := hS.unit.space
  rcases o with _ | g | l
  · show 1 ≤ _; nlinarith
  · have := bits_nat_le (hS.nat_lt_B (h.2 g rfl).le)
    show 1 + Sized.bits g ≤ _; nlinarith
  · obtain ⟨h1, h2⟩ := h.1 l rfl
    have := bits_list_le (l := l) (b := 4 * V) fun x hx => hP x (h2 x hx)
    show 1 + Sized.bits l ≤ _
    have : l.length * (4 * V) ≤ 4 * K * V := by nlinarith
    nlinarith

/-! ### The children of a node (Definition 4.5(2), PDF p. 39) -/

/-- The child filter `childOkC`: one division. -/
theorem cst_childOkC (hS : X.Sz prim B V) (y : ℕ) {cd : ℤ} (hcd : cd.natAbs ≤ X.C.N)
    (pe : ℕ × ℕ) (hpe : pe.1 ≤ X.C.N) :
    (X.childOkC prim y cd pe).Cst V S₂ T 1 0 1 (· = decide (((X.C.P.B : ℤ) < (pe.1 : ℤ) ∧
      (pe.1 : ℤ) ≤ (y : ℤ)) ∧ ¬ (pe.1 : ℤ) ∣ cd ∧ pe.2 % 2 = 1)) := by
  refine Cst.of_allOut (Comp.allOut_of_out (X.out_childOkC prim y cd pe)) ?_
  have h := hS.unit
  unfold childOkC
  refine cst_ite (fun _ => ?_) fun _ => cst_pure' trivial
  refine ((prim.cst_dvdC h (hS.int_lt_of_le_N (by simpa using hpe)) (hS.int_lt_of_le_N hcd)).bind
    (m := 1) (a₂ := 0) (k₂ := 0) (n₂ := 0) (R := fun _ => True)
    (fun _ _ => by have := h.space; show 1 ≤ 1 * V; omega)
    (fun t _ => cst_ite (fun _ => cst_pure' trivial) fun _ => cst_pure' trivial)).mono
    (by omega) (by simp) (by omega) fun _ _ => trivial

/-- **The loop over the factorization of `C_s`** (`kidsC`): per entry the filter, the gate
`gcd(p, N)`, `p ∤ b`, `r = a b⁻¹ mod p` (six units) and the child call. -/
theorem cst_kidsC (hS : X.Sz prim B V) (hX : X.Num) {y : ℕ} {cd : ℤ}
    (hcd : cd.natAbs ≤ X.C.N) {w : ℤ × ℤ} (hw1 : w.1.natAbs ≤ X.C.N) (hw2 : w.2.natAbs ≤ X.C.N)
    (fs : List (ℕ × ℕ)) (hfs : ∀ pe ∈ fs, pe.1 ≤ X.C.N)
    {call : ℕ → ℕ → Comp (DOut (List NodeOut))} {a k n K : ℕ} {P : NodeOut → Prop}
    (hP : ∀ x, P x → Sized.bits x ≤ 4 * V)
    (hcall : ∀ p r, X.C.P.B < p → p ≤ y → r < p → (call p r).Cst V S₂ T a k n (Res X.C.N K P)) :
    (X.kidsC prim y cd w fs call).Cst V S₂ T (fs.length * (a + 6)) (fs.length * k)
      ((4 * (fs.length * K) + 2) + (n + 4 * K + 11)) (Res X.C.N (fs.length * K) P) := by
  have h := hS.unit
  have hsp := h.space
  have hV1 := hS.one_le_V
  have hlg := LapCost.one_le_lg X.C.N
  have hN1 : 1 ≤ X.C.N := by have := hX.Q0_le; omega
  have hEB : (prim.C + 1) * lg X.C.N ≤ B := by
    have := hS.big
    have : lg X.C.N ≤ 16 * lg X.C.N ^ 2 := by nlinarith
    nlinarith
  -- the body on one entry
  have hbody : ∀ pe ∈ fs, (X.childOkC prim y cd pe >>=ᶜ fun t => if t then
      X.childGateC prim pe.1 w (prim.resC w.1 w.2 pe.1 >>=ᶜ fun r => call pe.1 r)
      else Comp.pure (.ok [])).Cst V S₂ T (a + 6) k (n + 9) (Res X.C.N K P) := by
    intro pe hpe
    have hpN := hfs pe hpe
    refine (cst_childOkC hS y hcd pe hpN).bind_det_sub (m := 1) (by show 1 ≤ 1 * V; omega) ?_
      (by omega) (by omega) (by omega)
    refine cst_ite (fun ht => ?_) fun _ => cst_pure' ⟨fun l hl => by cases hl; simp,
      fun g hg => by cases hg⟩
    have ht' := of_decide_eq_true ht
    have hp1 : X.C.P.B < pe.1 := by exact_mod_cast ht'.1.1
    have hp2 : pe.1 ≤ y := by exact_mod_cast ht'.1.2
    have hp0 : 0 < pe.1 := by omega
    unfold childGateC
    refine (prim.cst_gcdC h (hS.int_lt_of_le_N (by simpa using hpN))
      (hS.int_lt_of_le_N (by simp))).bind_det_sub (m := 1)
      (bits_nat_le (hS.nat_lt_B (Nat.le_of_dvd (by omega) (by
        have := Int.gcd_dvd_right (pe.1 : ℤ) (X.C.N : ℤ)
        exact Int.natCast_dvd_natCast.1 (by simpa using this)))) |>.trans (by omega)) ?_
      (by omega) (by omega) (by omega)
    refine cst_gateC ?_ (fun hg => res_split hg.2) (fun _ => res_fail)
    refine (prim.cst_dvdC h (hS.int_lt_of_le_N (by simpa using hpN))
      (hS.int_lt_of_le_N hw2)).bind_det_sub (m := 1) (by show 1 ≤ 1 * V; omega) ?_
      (by omega) (by omega) (by omega)
    refine cst_ite (fun _ => cst_pure' res_fail) fun _ => ?_
    have l := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) =>
      (show x.natAbs < 2 ^ lg X.C.N from lt_of_le_of_lt hx (lt_two_pow_lg X.C.N))
    refine (cst_resC prim h hlg hEB hp0 (l _ hw1) (l _ hw2)
      (lt_of_le_of_lt hpN (lt_two_pow_lg X.C.N))).bind_sub (m := 1)
      (fun r hr => bits_nat_le (hS.nat_lt_B (by omega)) |>.trans (by omega))
      (fun r hr => (hcall pe.1 r hp1 hp2 hr).mono (by omega) (by omega) (by omega)
        fun _ h => h) (by omega) (by omega) (by omega) (by omega)
  -- the loop, with the number of entries left
  let I : List (ℕ × ℕ) → DOut (List NodeOut) → Prop := fun xs s =>
    (∀ pe ∈ xs, pe ∈ fs) ∧ xs.length ≤ fs.length ∧ Res X.C.N ((fs.length - xs.length) * K) P s
  have hbits : ∀ xs s, I xs s → Sized.bits s ≤ (4 * (fs.length * K) + 2) * V := fun xs s hs =>
    (hS.bits_res hP hs.2.2).trans (Nat.mul_le_mul_right _ (by
      have : (fs.length - xs.length) * K ≤ fs.length * K :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      omega))
  have hit := cst_iterate_gen (V := V) (S₂ := S₂) (T := T) (step := seqPass fun pe =>
      X.childOkC prim y cd pe >>=ᶜ fun t => if t then
        X.childGateC prim pe.1 w (prim.resC w.1 w.2 pe.1 >>=ᶜ fun r => call pe.1 r)
      else Comp.pure (.ok [])) I (a := a + 6) (k := k) (n := n + 4 * K + 11) hbits
    (fun x xs s hs => by
      obtain ⟨h1, h2, h3⟩ := hs
      simp only [List.length_cons] at h2 h3
      have hrest : ∀ pe ∈ xs, pe ∈ fs := fun pe h => h1 pe (List.mem_cons_of_mem _ h)
      rcases s with _ | g | acc
      · exact cst_pure' ⟨hrest, by omega, res_fail⟩
      · exact cst_pure' ⟨hrest, by omega, res_split (h3.2 g rfl)⟩
      · unfold seqPass
        refine ((hbody x (h1 x List.mem_cons_self)).bindDC (m := 4 * K + 2)
          (fun o ho => hS.bits_res hP ho) (fun _ => ⟨hrest, by omega, res_fail⟩)
          (fun g hg => ⟨hrest, by omega, res_split (hg.2 g rfl)⟩)
          (fun r hr => cst_pure (Q := I xs) ⟨hrest, by omega, ?_⟩)).mono (by omega) (by omega)
          (by omega) fun _ h => h
        obtain ⟨hacc1, hacc2⟩ := h3.1 acc rfl
        obtain ⟨hr1, hr2⟩ := hr.1 r rfl
        refine ⟨fun l hl => ?_, fun g hg => by cases hg⟩
        cases hl
        refine ⟨?_, fun x hx => ?_⟩
        · rw [List.length_append]
          have e : (fs.length - xs.length) * K = (fs.length - (xs.length + 1)) * K + K := by
            rw [← Nat.succ_mul]; congr 1; omega
          omega
        · rcases List.mem_append.1 hx with hx | hx
          · exact hacc2 x hx
          · exact hr2 x hx) fs (.ok []) ⟨fun _ h => h, le_rfl, by
      simp only [Nat.sub_self, zero_mul]
      exact ⟨fun l hl => by cases hl; simp, fun g hg => by cases hg⟩⟩
  unfold kidsC seqC
  exact hit.weaken fun s hs => by simpa using hs.2.2

end DescCtx

end IntegerFactorization
