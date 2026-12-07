module

public import IntegerFactorization.Sec6.DescentCostTrial
public import IntegerFactorization.Sec6.EqTtryCoarse

@[expose] public section

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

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
  refine cst_ite (fun _ => ?_) fun _ => cst_pure_any trivial
  refine ((prim.cst_dvdC h (hS.int_lt_of_le_N (by simpa using hpe)) (hS.int_lt_of_le_N hcd)).bind
    (m := 1) (a₂ := 0) (k₂ := 0) (n₂ := 0) (R := fun _ => True)
    (fun _ _ => by have := h.space; show 1 ≤ 1 * V; omega)
    (fun t _ => cst_ite (fun _ => cst_pure_any trivial) fun _ => cst_pure_any trivial)).mono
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
  have hlg := one_le_lg X.C.N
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
    refine cst_ite (fun ht => ?_) fun _ => cst_pure_any ⟨fun l hl => by cases hl; simp,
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
    refine cst_ite (fun _ => cst_pure_any res_fail) fun _ => ?_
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
      · exact cst_pure_any ⟨hrest, by omega, res_fail⟩
      · exact cst_pure_any ⟨hrest, by omega, res_split (h3.2 g rfl)⟩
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

/-! ### Small facts for one node -/

/-- `K = ⌊√⌊4E²/‖v‖²⌋⌋ ≤ 2E`. -/
theorem kVal_le {E : ℤ} (hE : 0 ≤ E) (v : ℤ × ℤ) : kVal E v ≤ 2 * E := by
  unfold kVal
  have hn : 0 ≤ v.1 * v.1 + v.2 * v.2 := by nlinarith
  have h1 : 4 * E * E / (v.1 * v.1 + v.2 * v.2) ≤ 4 * E * E :=
    Int.ediv_le_self _ (by positivity)
  have h2 : (4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat ≤ (2 * E).toNat * (2 * E).toNat := by
    have : (2 * E).toNat * (2 * E).toNat = (4 * E * E).toNat := by
      have e : ((2 * E).toNat : ℤ) = 2 * E := Int.toNat_of_nonneg (by omega)
      have : (((2 * E).toNat * (2 * E).toNat : ℕ) : ℤ) = 4 * E * E := by push_cast; rw [e]; ring
      omega
    omega
  have h3 : Nat.sqrt (4 * E * E / (v.1 * v.1 + v.2 * v.2)).toNat ≤ (2 * E).toNat :=
    (Nat.sqrt_le_sqrt h2).trans (Nat.sqrt_eq _).le
  omega

/-- The Lagrange–Gauss reduced basis of `(q, 0), (r, 1)`, `r < q`, has entries `≤ q + 1`. -/
theorem lg_entries_le (prim : Primitives) [StatedStepCosts prim.C] {q r : ℕ} (hr : r < q) :
    let v := lagrangeGauss ((q : ℤ), 0) ((r : ℤ), 1)
    v.1.1.natAbs ≤ q + 1 ∧ v.1.2.natAbs ≤ q + 1 ∧ v.2.1.natAbs ≤ q + 1 ∧ v.2.2.natAbs ≤ q + 1 := by
  intro v
  have hB := lgB0_basis_le hr
  set B₀ := lgB0 ((q : ℤ), 0) ((r : ℤ), 1)
  obtain ⟨n1, n2⟩ := nsq_le_lgB0 ((q : ℤ), 0) ((r : ℤ), 1)
  have hout := prim.out_lgC ((q : ℤ), 0) ((r : ℤ), 1) (fun _ => false)
  have hinv : nsq v.1 ≤ (B₀ : ℤ) ^ 2 ∧ nsq v.2 ≤ (B₀ : ℤ) ^ 2 := by
    push_cast at n1 n2
    exact prim.out_lgC_inv n1 n2 _ _ hout
  have key : ∀ a b : ℤ, nsq (a, b) ≤ (B₀ : ℤ) ^ 2 → a.natAbs ≤ q + 1 ∧ b.natAbs ≤ q + 1 := by
    intro a b h
    unfold nsq at h
    have ha : a.natAbs ≤ B₀ := by
      have : (a.natAbs : ℤ) ^ 2 ≤ (B₀ : ℤ) ^ 2 := by rw [Int.natAbs_sq]; nlinarith [sq_nonneg b]
      exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 this
    have hb : b.natAbs ≤ B₀ := by
      have : (b.natAbs : ℤ) ^ 2 ≤ (B₀ : ℤ) ^ 2 := by rw [Int.natAbs_sq]; nlinarith [sq_nonneg a]
      exact_mod_cast (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).1 this
    omega
  exact ⟨(key _ _ hinv.1).1, (key _ _ hinv.1).2, (key _ _ hinv.2).1, (key _ _ hinv.2).2⟩

/-- The bucket search (`bucketC`, comparisons only): free, returns `j(q)`. -/
theorem cst_bucketC (hS : X.Sz prim B V) (hX : X.Num) {q : ℕ}
    (hq : ∃ j, j < X.C.P.J ∧ X.C.P.InBucket j q) :
    (X.bucketC q X.C.P.J 0).Cst V S₂ T 0 0 2 (· = X.C.P.bucket q) := by
  obtain ⟨j, hj, hjb⟩ := hq
  have hsp := hS.unit.space
  have hJ : X.C.P.J ≤ X.C.N := by
    have := hX.J_le; have : lg X.C.N ≤ X.C.N := max_le (by have := hX.Q0_le; omega)
      (Nat.size_le.2 Nat.lt_two_pow_self)
    omega
  refine Cst.of_allOut (Comp.allOut_of_out fun ω => ?_) ?_
  · rw [hX.bucket_eq j q hj hjb]
    refine X.out_bucketC_aux q j (by exact_mod_cast hjb.1) X.C.P.J 0 (Nat.zero_le _) (by omega)
      (fun i _ hi => ?_) ω
    have h1 := hX.Y_anti (i + 1) j (by omega) hj
    have h2 := hjb.2
    exact_mod_cast (show q ≤ X.C.P.Y (i + 1) by omega)
  let I : List Unit → ℕ × Bool → Prop := fun xs s => s.1 + xs.length ≤ X.C.P.J
  have hbits : ∀ xs s, I xs s → Sized.bits s ≤ 1 * V := fun xs s hs => by
    have := bits_nat_le (hS.nat_lt_B (show s.1 ≤ X.C.N by have := hs; omega))
    show Sized.bits s.1 + 1 ≤ 1 * V; omega
  have hit := cst_iterate_gen (V := V) (S₂ := S₂) (T := T) (step := X.bucketPass q) I (a := 0)
    (k := 0) (n := 0) hbits (fun _ xs s hs => by
      unfold bucketPass
      refine cst_pure (Q := I xs) ?_
      have hs' : s.1 + (xs.length + 1) ≤ X.C.P.J := hs
      show (if s.2 then s else if (X.C.P.Y (s.1 + 1) : ℤ) < (q : ℤ) then (s.1, true)
        else (s.1 + 1, false)).1 + xs.length ≤ X.C.P.J
      split_ifs <;> omega) (List.replicate X.C.P.J ()) (0, false) (by
        show 0 + (List.replicate X.C.P.J ()).length ≤ X.C.P.J; simp)
  unfold bucketC
  exact (hit.bind (m := 1) (fun s hs => hbits _ s hs) (fun s _ => cst_pure (Q := fun _ => True)
    trivial)).mono (by simp) (by simp) (by omega) fun _ _ => trivial

/-! ### The nodes of the tree -/

/-- `∑_{r ≤ ρ} L^r`: the size of an `L`-ary tree of depth `ρ`. -/
def nodeCnt (L : ℕ) : ℕ → ℕ
  | 0 => 1
  | ρ + 1 => 1 + L * nodeCnt L ρ

theorem one_le_nodeCnt (L ρ : ℕ) : 1 ≤ nodeCnt L ρ := by cases ρ <;> simp [nodeCnt]

theorem nodeCnt_mono (L : ℕ) : Monotone (nodeCnt L) := by
  refine monotone_nat_of_le_succ fun m => ?_
  induction m with
  | zero => simp [nodeCnt]
  | succ m ih => simp only [nodeCnt]; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _

variable (X) in
/-- A visited node as `AlgNode` returns it: sign `±1`, a primitive pair in `[1, Q₀]²`, and the
factorizations of `C_ι, C_{ι′} ∈ [1, N]`. -/
def NodeOutRangeOK (nd : NodeOut) : Prop :=
  (nd.σ = 1 ∨ nd.σ = -1) ∧ (1 ≤ nd.a.1 ∧ nd.a.1 ≤ X.C.P.Q0 ∧ 1 ≤ nd.a.2 ∧ nd.a.2 ≤ X.C.P.Q0) ∧
    Int.gcd nd.a.1 nd.a.2 = 1 ∧ (∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ nd.facS = facList m) ∧
    ∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ nd.facO = facList m

theorem Sz.bits_node (hS : X.Sz prim B V) (hX : X.Num) {nd : NodeOut} (h : X.NodeOutRangeOK nd) :
    Sized.bits nd ≤ 4 * V := by
  obtain ⟨hσ, ⟨a1, a2, a3, a4⟩, -, ⟨m, m1, m2, hm⟩, ⟨m', m1', m2', hm'⟩⟩ := h
  have hsp := hS.unit.space
  have hQ := hX.Q0_le
  have e1 := bits_int_le (hS.int_lt_of_le_N (show nd.a.1.natAbs ≤ X.C.N by omega))
  have e2 := bits_int_le (hS.int_lt_of_le_N (show nd.a.2.natAbs ≤ X.C.N by omega))
  have e3 : Sized.bits nd.σ ≤ 2 := by
    rcases hσ with h | h <;> rw [h] <;> decide
  have e4 := hS.bits_facList m1 m2
  have e5 := hS.bits_facList m1' m2'
  rw [← hm] at e4; rw [← hm'] at e5
  show 1 + (Sized.bits nd.a.1 + Sized.bits nd.a.2) + Sized.bits nd.σ + Sized.bits nd.facS +
    Sized.bits nd.facO ≤ 4 * V
  omega

/-- A node has at most `⌊log₂ N⌋` children: `ω(C_ι) + ω(C_{ι′}) ≤ log₂(C_ι C_{ι′}) ≤ log₂ N`
(PDF p. 40). -/
theorem children_len_le {N a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * b ≤ N) :
    (facList a).length + (facList b).length ≤ Nat.log 2 N := by
  rw [length_facList, length_facList]
  have h1 := two_pow_card_le (show 0 < a by omega)
  have h2 := two_pow_card_le (show 0 < b by omega)
  refine Nat.le_log_of_pow_le (by norm_num) ?_
  rw [pow_add]
  exact (Nat.mul_le_mul h1 h2).trans hab

theorem sqrtHalf_sq_le (P : Params) : P.sqrtHalf * P.sqrtHalf ≤ P.N := by
  unfold Params.sqrtHalf
  exact (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)).trans (Nat.sqrt_le _)

theorem cds_natAbs_le (hX : X.Num) (hD : X.DescHypBox) (ι : Side) :
    (X.cds ι).natAbs ≤ X.C.N := by
  obtain ⟨-, hC, hc⟩ := hD
  have h1 := X.cf_natAbs_le hC hc hX.M_pos ι X.C.d
  unfold cf at h1
  rw [dite_eq_left (Nat.lt_succ_self _)] at h1
  unfold cds PolyCtx.cd
  have h2 := hX.coef_le
  exact (show (X.C.coeff (X.vec ι) (Fin.last _)).natAbs ≤ X.C.P.M + 6 * X.C.P.W + 4 from
    h1).trans (by omega)

/-! ### The children of an accepted node -/

/-- The ancestors of the children of a node accepted with `acc` (Definition 4.5(2)). -/
def newH (H : List HEntry) (ι : Side) (acc : NodeAccTuple) : List HEntry :=
  H ++ [(acc.1.1, if ι = .one then acc.1.2.1 else acc.1.2.2.1,
    if ι = .one then acc.1.2.2.1 else acc.1.2.1)]

variable (X prim) in
/-- The end of `AlgNode` after an accepted trial (Definition 4.5(2)): the children on side `ι`,
then on side `ι′`, if `j ≤ J − 3`. -/
noncomputable def kidsPartC [StatedStepCosts prim.C] (fac : ℕ → Comp (List (ℕ × ℕ))) (s : ℤ)
    (fuel : ℕ) (ι : Side)
    (j : ℕ) (H : List HEntry) (σ : ℤ) (acc : NodeAccTuple) : Comp (DOut (List NodeOut)) :=
  if j + 3 ≤ X.C.P.J then
    Comp.bindDC (X.kidsC prim (X.C.P.ycap j) (X.cds ι) acc.1.1 acc.2.1 fun p r =>
        X.algNodeC prim fac s fuel ι p r (newH H ι acc) (-σ)) fun rs₁ =>
    Comp.bindDC (X.kidsC prim (X.C.P.ycap j) (X.cds ι.other) acc.1.1 acc.2.2 fun p r =>
        X.algNodeC prim fac s fuel ι.other p r (newH H ι acc) σ) fun rs₂ =>
    Comp.pure (.ok (⟨ι, acc.1.1, σ, acc.2.1, acc.2.2⟩ :: (rs₁ ++ rs₂)))
  else Comp.pure (.ok [⟨ι, acc.1.1, σ, acc.2.1, acc.2.2⟩])

theorem nodeOK_of_acc (hX : X.Num) {q : ℕ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0) {ι : Side}
    {acc : NodeAccTuple} (hacc : X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q acc) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) : X.NodeOutRangeOK ⟨ι, acc.1.1, σ, acc.2.1, acc.2.2⟩ := by
  obtain ⟨⟨t1, t2, t3, t4⟩, hg, -, -, -, ⟨c1, c2⟩, ⟨o1, o2⟩, hfS, hfO⟩ := hacc
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  show (σ = 1 ∨ σ = -1) ∧ (1 ≤ acc.1.1.1 ∧ acc.1.1.1 ≤ X.C.P.Q0 ∧ 1 ≤ acc.1.1.2 ∧
    acc.1.1.2 ≤ X.C.P.Q0) ∧ Int.gcd acc.1.1.1 acc.1.1.2 = 1 ∧
    (∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ acc.2.1 = facList m) ∧ ∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ acc.2.2 = facList m
  refine ⟨hσ, ⟨by omega, by omega, by omega, by omega⟩, hg, ⟨_, by omega, by omega, hfS⟩,
    ⟨_, by omega, by omega, hfO⟩⟩

theorem cst_kidsPartC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num) (hD : X.DescHypBox)
    {fac : ℕ → Comp (List (ℕ × ℕ))} (fuel : ℕ) (ι : Side) (j : ℕ) (H : List HEntry) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) {q : ℕ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0) {acc : NodeAccTuple}
    (hacc : X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q acc) {ac kc nc K' : ℕ}
    (hcall : ∀ ι' σ' p r, (σ' = 1 ∨ σ' = -1) → X.C.P.B < p → p ≤ X.C.P.ycap j → r < p →
      (X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι' p r (newH H ι acc) σ').Cst V S₂ T
        ac kc nc (Res X.C.N K' X.NodeOutRangeOK)) :
    (X.kidsPartC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι j H σ acc).Cst V S₂ T
      (Nat.log 2 X.C.N * (ac + 6)) (Nat.log 2 X.C.N * kc)
      (8 * (Nat.log 2 X.C.N * K') + 4 * K' + nc + 15)
      (Res X.C.N (1 + Nat.log 2 X.C.N * K') X.NodeOutRangeOK) := by
  have hme := nodeOK_of_acc hX hq hqQ hacc hσ
  have hacc' := hacc
  obtain ⟨⟨t1, t2, t3, t4⟩, hg, -, -, -, ⟨c1, c2⟩, ⟨o1, o2⟩, hfS, hfO⟩ := hacc'
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  set L := Nat.log 2 X.C.N with hLdef
  unfold kidsPartC
  split_ifs with hjJ
  swap
  · refine cst_pure_any ⟨fun l hl => ?_, fun g hg => (by cases hg)⟩
    cases hl
    exact ⟨by simp, fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hme⟩
  -- the lengths of the two factorizations
  have hlen : acc.2.1.length + acc.2.2.length ≤ L := by
    rw [hfS, hfO]
    refine children_len_le (by omega) (by omega) ?_
    have e1 : acc.1.2.2.2.toNat ≤ X.C.P.sqrtHalf := by omega
    have e2 : acc.1.2.2.1.toNat ≤ X.C.P.sqrtHalf := by omega
    exact (Nat.mul_le_mul e1 e2).trans (sqrtHalf_sq_le _)
  have hent : ∀ (m : ℕ), 1 ≤ m → m ≤ X.C.N → ∀ pe ∈ facList m, pe.1 ≤ X.C.N :=
    fun m h1 h2 pe hpe => (mem_facList_exp_lt h1 h2 hpe).2
  have hw1 : acc.1.1.1.natAbs ≤ X.C.N := by omega
  have hw2 : acc.1.1.2.natAbs ≤ X.C.N := by omega
  have hk1 := cst_kidsC hS hX (y := X.C.P.ycap j) (cds_natAbs_le hX hD ι) hw1 hw2 acc.2.1
    (by rw [hfS]; exact hent _ (by omega) (by omega)) (fun x hx => hS.bits_node hX hx)
    (fun p r h1 h2 h3 => hcall ι (-σ) p r (by rcases hσ with h | h <;> simp [h]) h1 h2 h3)
  have hk2 := cst_kidsC hS hX (y := X.C.P.ycap j) (cds_natAbs_le hX hD ι.other) hw1 hw2 acc.2.2
    (by rw [hfO]; exact hent _ (by omega) (by omega)) (fun x hx => hS.bits_node hX hx)
    (fun p r h1 h2 h3 => hcall ι.other σ p r hσ h1 h2 h3)
  set l₁ := acc.2.1.length
  set l₂ := acc.2.2.length
  have e1 : l₁ * (ac + 6) + l₂ * (ac + 6) ≤ L * (ac + 6) := by
    rw [← add_mul]; exact Nat.mul_le_mul_right _ hlen
  have e2 : l₁ * kc + l₂ * kc ≤ L * kc := by rw [← add_mul]; exact Nat.mul_le_mul_right _ hlen
  have e3 : l₁ * K' + l₂ * K' ≤ L * K' := by rw [← add_mul]; exact Nat.mul_le_mul_right _ hlen
  have e4 : l₁ * K' ≤ L * K' := by omega
  have e5 : l₂ * K' ≤ L * K' := by omega
  refine (hk1.bindDC (m := 4 * (l₁ * K') + 2) (a₂ := l₂ * (ac + 6) + 0) (k₂ := l₂ * kc + 0)
    (n₂ := max ((4 * (l₂ * K') + 2) + (nc + 4 * K' + 11)) (4 * (l₂ * K') + 2 + 0))
    (fun o ho => hS.bits_res
    (fun x hx => hS.bits_node hX hx) ho) (fun _ => res_fail) (fun g hg => res_split (hg.2 g rfl))
    (fun rs₁ hrs₁ => ?_)).mono (by omega) (by omega) (by omega) fun _ h => h
  refine (hk2.bindDC (m := 4 * (l₂ * K') + 2) (fun o ho => hS.bits_res
    (fun x hx => hS.bits_node hX hx) ho) (fun _ => res_fail) (fun g hg => res_split (hg.2 g rfl))
    (fun rs₂ hrs₂ => ?_)).mono le_rfl le_rfl (le_refl _) fun _ h => h
  obtain ⟨r1, r1'⟩ := hrs₁.1 rs₁ rfl
  obtain ⟨r2, r2'⟩ := hrs₂.1 rs₂ rfl
  refine cst_pure (V := V) (S₂ := S₂) (T := T) ⟨fun l hl => ?_, fun g hg => by cases hg⟩
  cases hl
  refine ⟨?_, fun x hx => ?_⟩
  · simp only [List.length_cons, List.length_append]; omega
  · rcases List.mem_cons.1 hx with rfl | hx
    · exact hme
    · rcases List.mem_append.1 hx with hx | hx
      · exact r1' x hx
      · exact r2' x hx

/-! ### `AlgNode` -/

variable (X) in
/-- The count of one trial with `h` ancestors (`cst_nodeTrialC`). -/
noncomputable def trialA (h : ℕ) : ℕ := X.C.P.Tbox + 9 * X.C.d + 30 + h * ancA (lg X.C.N) h

theorem facA_mono {L h h' : ℕ} (hh : h ≤ h') : facA L h ≤ facA L h' := by
  unfold facA
  have : (h + 1) * (h * 4) ≤ (h' + 1) * (h' * 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have : L * ((h + 1) * (h * 4) + 1) ≤ L * ((h' + 1) * (h' * 4) + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem trialA_mono {h h' : ℕ} (hh : h ≤ h') : X.trialA h ≤ X.trialA h' := by
  unfold trialA ancA
  have := facA_mono (L := lg X.C.N) hh
  have : h * (5 + (2 * lg X.C.N + 2) + facA (lg X.C.N) h) ≤
      h' * (5 + (2 * lg X.C.N + 2) + facA (lg X.C.N) h') := Nat.mul_le_mul hh (by omega)
  omega

variable (X prim) in
/-- The count of one node with at most `T_m` trials (`cst_algNodeC`): the gate, non-skewness,
the checks against the ancestors, `E_q` and `T_try`, the sampler's setup, the trials, and six
units per entry of the factorizations of `C_ι, C_{ι′}`. -/
noncomputable def nodeU (Tm : ℕ) : ℕ :=
  4 + (X.C.P.J + 1) + (X.C.P.J + 2) * ((X.C.P.J + 1) * 4) +
    (EqTtry.unitTime prim.C (lg X.C.N) + 12 * lg X.C.N + 34) +
    Tm * X.trialA (X.C.P.J + 1) + 6 * Nat.log 2 X.C.N

variable (X) in
/-- The `Factor` calls of one node: at most `T_m` trials, `J + 3` calls each. -/
noncomputable def nodeK (Tm : ℕ) : ℕ := Tm * (X.C.P.J + 3)

variable (X prim) in
/-- The space of one frame (in units). -/
noncomputable def nodeFr : ℕ :=
  EqTtry.unitSpace prim.C (lg X.C.N) + 12 * nodeCnt (Nat.log 2 X.C.N) (X.C.P.J / 2) + 80

theorem Sz.bits_nodeAcc (hS : X.Sz prim B V) (hX : X.Num) (hD : X.DescHypBox) {ι : Side}
    {q : ℕ}
    (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0) {a : NodeAccTuple}
    (h : X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q a) : Sized.bits a ≤ 3 * V := by
  obtain ⟨-, hC, hc⟩ := hD
  obtain ⟨⟨t1, t2, t3, t4⟩, -, hf, -, -, ⟨c1, c2⟩, ⟨o1, o2⟩, hfS, hfO⟩ := h
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hsp := hS.unit.space
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  have hd : X.C.d + 3 ≤ lg X.C.N := hX.d_le
  have hlgN : lg X.C.N ≤ X.C.N := max_le (by have := hX.Q0_le; omega)
    (Nat.size_le.2 Nat.lt_two_pow_self)
  have hfb : (X.fs ι a.1.1).natAbs ≤ X.C.N ^ (X.C.d + 2) := by
    refine (X.fs_natAbs_le hC hc hX.M_pos ι (Q := X.C.P.Q0) (by omega) (by omega)).trans ?_
    calc (X.C.d + 1) * (X.C.P.M + 6 * X.C.P.W + 4) * X.C.P.Q0 ^ X.C.d
        ≤ X.C.N * X.C.N * X.C.N ^ X.C.d :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) hX.coef_le) (Nat.pow_le_pow_left hQN _)
      _ = X.C.N ^ (X.C.d + 2) := by ring
  have e1 := bits_int_le (hS.int_lt_of_le_N (show a.1.1.1.natAbs ≤ X.C.N by omega))
  have e2 := bits_int_le (hS.int_lt_of_le_N (show a.1.1.2.natAbs ≤ X.C.N by omega))
  have e3 := bits_int_le (hS.int_lt_of_le_pow (hf ▸ hfb) (by omega))
  have e4 := bits_int_le (hS.int_lt_of_le_N (show a.1.2.2.1.natAbs ≤ X.C.N by omega))
  have e5 := bits_int_le (hS.int_lt_of_le_N (show a.1.2.2.2.natAbs ≤ X.C.N by omega))
  have e6 := hS.bits_facList (m := a.1.2.2.2.toNat) (by omega) (by omega)
  have e7 := hS.bits_facList (m := a.1.2.2.1.toNat) (by omega) (by omega)
  rw [← hfS] at e6; rw [← hfO] at e7
  show (Sized.bits a.1.1.1 + Sized.bits a.1.1.2) + (Sized.bits a.1.2.1 + (Sized.bits a.1.2.2.1 +
    Sized.bits a.1.2.2.2)) + (Sized.bits a.2.1 + Sized.bits a.2.2) ≤ 3 * V
  omega

variable (X) in
/-- The potential of a node prime: `⌊(J − j(q))/2⌋`. -/
noncomputable def pot (q : ℕ) : ℕ := (X.C.P.J - X.C.P.bucket q) / 2

/-- The new ancestor list satisfies `HOK`. -/
theorem hok_newH (hX : X.Num) {H : List HEntry} (hH : X.HOK H) {q : ℕ} (hq : X.C.P.B < q)
    (hqQ : q ≤ X.C.P.Q0) {ι : Side} {acc : NodeAccTuple}
    (hacc : X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q acc) : X.HOK (newH H ι acc) := by
  obtain ⟨⟨t1, t2, t3, t4⟩, -, hf, hCo, hC, ⟨c1, c2⟩, ⟨o1, o2⟩, -, -⟩ := hacc
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  have hN1 : 1 ≤ X.C.N := by have := hX.Q0_le; omega
  have hwB : acc.1.1 ∈ X.C.P.Bq q := (mem_Bq_iff X.C.P q _).2 ⟨t1, t2, t3, t4⟩
  -- `0 < f_ι(a) ≤ N^{1/10} ≤ N`
  have hfpos : 0 < acc.1.2.1 := by
    by_contra hneg; push Not at hneg
    have : acc.1.2.1 / (q : ℤ) ≤ 0 / (q : ℤ) := Int.ediv_le_ediv (by omega) hneg
    simp only [Int.zero_ediv] at this
    rw [hf] at this
    omega
  -- `f_ι(a) = q C_ι + (f_ι(a) mod q) < q (C_ι + 1) ≤ N²`
  have hfN : acc.1.2.1 ≤ (X.C.N : ℤ) ^ 2 := by
    have e1 : (q : ℤ) * (acc.1.2.1 / q) + acc.1.2.1 % q = acc.1.2.1 := by rw [Int.emod_def]; ring
    have e2 := Int.emod_lt_of_pos acc.1.2.1 (show (0 : ℤ) < q by omega)
    have e3 : acc.1.2.1 / q = acc.1.2.2.2 := by rw [hf, hC]
    rw [e3] at e1
    have hsN : (X.C.P.sqrtHalf : ℤ) + 1 ≤ X.C.N := by
      have := sqrtHalf_sq_le X.C.P
      have h4 := hX.Q0_le
      have : X.C.P.sqrtHalf + 1 ≤ X.C.P.N := by nlinarith
      exact_mod_cast this
    have hqN : (q : ℤ) ≤ X.C.N := by have := hX.Q0_le; omega
    have e4 : (q : ℤ) * acc.1.2.2.2 ≤ (X.C.N : ℤ) * (X.C.N - 1) :=
      mul_le_mul hqN (by omega) (by omega) (by omega)
    nlinarith
  intro e he
  rcases List.mem_append.1 he with he | he
  · exact hH e he
  · simp only [List.mem_singleton] at he
    subst he
    show (0 ≤ acc.1.1.1 ∧ acc.1.1.1 ≤ X.C.P.Q0 ∧ 0 ≤ acc.1.1.2 ∧ acc.1.1.2 ≤ X.C.P.Q0) ∧
      (if ι = .one then acc.1.2.1 else acc.1.2.2.1).natAbs ≤ X.C.N ^ 2 ∧
      (if ι = .one then acc.1.2.2.1 else acc.1.2.1).natAbs ≤ X.C.N ^ 2
    have hs0' : acc.1.2.2.1 ≤ X.C.N := le_trans o2 hs0
    have hNN : (X.C.N : ℤ) ≤ (X.C.N : ℤ) ^ 2 := by nlinarith
    have h2 : ((X.C.N ^ 2 : ℕ) : ℤ) = (X.C.N : ℤ) ^ 2 := by push_cast; ring
    have hfN' : acc.1.2.1.natAbs ≤ X.C.N ^ 2 := by
      have := Int.natAbs_of_nonneg hfpos.le
      omega
    have hCN' : acc.1.2.2.1.natAbs ≤ X.C.N ^ 2 := by
      have := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ acc.1.2.2.1 by omega)
      omega
    refine ⟨⟨by omega, by omega, by omega, by omega⟩, ?_, ?_⟩ <;> split_ifs <;> assumption

variable (X prim) in
/-- The trials of `AlgNode` and, on acceptance, its children (Definition 4.5(2)). -/
noncomputable def nodeTrialsC [StatedStepCosts prim.C] (fac : ℕ → Comp (List (ℕ × ℕ))) (s : ℤ)
    (fuel : ℕ) (ι : Side)
    (j q : ℕ) (E : ℤ) (bd : BoxData) (H : List HEntry) (σ : ℤ) (Tt : ℕ) :
    Comp (DOut (List NodeOut)) :=
  Comp.bindDC (Comp.trialLoopC (X.nodeTrialC prim fac s ι j q E bd H) Tt) fun acc =>
    X.kidsPartC prim fac s fuel ι j H σ acc

variable (X prim) in
/-- `AlgNode` after its checks (Definition 4.5(2)): the bucket `j(q)`, `E_q` and `T_try(q)`, the
sampler's setup from the reduced basis `v`, the trials, and the children. -/
noncomputable def nodeRestC [StatedStepCosts prim.C] (fac : ℕ → Comp (List (ℕ × ℕ))) (s : ℤ)
    (fuel : ℕ) (ι : Side) (q : ℕ)
    (v : (ℤ × ℤ) × (ℤ × ℤ)) (H : List HEntry) (σ : ℤ) : Comp (DOut (List NodeOut)) :=
  X.bucketC q X.C.P.J 0 >>=ᶜ fun j =>
  X.eqTtryC prim q 2 >>=ᶜ fun ET =>
  boxSetupC prim v ET.1 >>=ᶜ fun bd => X.nodeTrialsC prim fac s fuel ι j q ET.1 bd H σ ET.2

theorem max_pad_tree (x : ℕ) : max (4 + 45) (4 + (x + 30)) ≤ x + 50 := by omega

/-- The trials of a node and its children. -/
theorem cst_nodeTrialsC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num)
    (hD : X.DescHypBox)
    {Rg : ℕ → Prop} (hT : RgOK X.C.N Rg X.Tenth)
    {fac : ℕ → Comp (List (ℕ × ℕ))} (hfac : FacOn fac Rg S₂ T) (Tm : ℕ)
    (hTm : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → X.C.P.Ttry q 2 ≤ Tm) (fuel : ℕ)
    (ih : ∀ ι' p r H' σ', X.C.P.B < p → p ≤ X.C.P.Q0 → (∃ j, j < X.C.P.J ∧ X.C.P.InBucket j p) →
      r < p → X.HOK H' → H'.length + fuel ≤ X.C.P.J + 1 → (σ' = 1 ∨ σ' = -1) →
      (X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι' p r H' σ').Cst V S₂ T
        (nodeCnt (Nat.log 2 X.C.N) (X.pot p) * X.nodeU prim Tm)
        (nodeCnt (Nat.log 2 X.C.N) (X.pot p) * X.nodeK Tm) ((X.pot p + 1) * X.nodeFr prim)
        (Res X.C.N (nodeCnt (Nat.log 2 X.C.N) (X.pot p)) X.NodeOutRangeOK))
    (ι : Side) {q rq : ℕ} (H : List HEntry) {σ : ℤ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0)
    (hb : ∃ j, j < X.C.P.J ∧ X.C.P.InBucket j q) (hrq : rq < q) (hH : X.HOK H)
    (bd : BoxData) (hbd : BoxDataBounded X.C.N bd) (hK1 : 2 * bd.2.1.toNat + 1 ≤ X.C.N)
    (hK2 : 2 * bd.2.2.toNat + 1 ≤ X.C.N) (hlen : H.length + (fuel + 1) ≤ X.C.P.J + 1)
    (hσ : σ = 1 ∨ σ = -1) :
    (X.nodeTrialsC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι (X.C.P.bucket q) q (X.C.P.Efun q) bd H σ
        (X.C.P.Ttry q 2)).Cst V S₂ T
      (Tm * X.trialA (X.C.P.J + 1) +
        ((nodeCnt (Nat.log 2 X.C.N) (X.pot q) - 1) * X.nodeU prim Tm + 6 * Nat.log 2 X.C.N))
      (Tm * (X.C.P.J + 3) + (nodeCnt (Nat.log 2 X.C.N) (X.pot q) - 1) * X.nodeK Tm)
      (X.pot q * X.nodeFr prim + 12 * nodeCnt (Nat.log 2 X.C.N) (X.C.P.J / 2) + 50)
      (Res X.C.N (nodeCnt (Nat.log 2 X.C.N) (X.pot q)) X.NodeOutRangeOK) := by
  have h := hS.unit
  have hsp := h.space
  have hV1 := hS.one_le_V
  have hD' := hD
  obtain ⟨⟨hg₀, hg₁⟩, hC, hc⟩ := hD'
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hQ4 := hX.Q0_le
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hlg1 := one_le_lg X.C.N
  have hlgN : lg X.C.N ≤ X.C.N := max_le (by omega) (Nat.size_le.2 Nat.lt_two_pow_self)
  have hlgB : 4 * lg X.C.N + 8 ≤ B := by have := hS.lgN_le; nlinarith
  have l := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) => hS.int_lt_of_le_N hx
  have lL := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) =>
    (show x.natAbs < 2 ^ lg X.C.N from lt_of_le_of_lt hx (lt_two_pow_lg X.C.N))
  obtain ⟨j₀, hj₀, hjb⟩ := hb
  have hbq : X.C.P.bucket q = j₀ := hX.bucket_eq j₀ q hj₀ hjb
  set L := Nat.log 2 X.C.N with hLdef
  set ρ := X.pot q with hρ
  have hρJ : ρ ≤ X.C.P.J / 2 := by rw [hρ]; unfold pot; omega
  set NB := nodeCnt L (X.C.P.J / 2) with hNB
  set U := DescCtx.nodeU X prim Tm with hU
  set K := X.nodeK Tm with hK
  set Fr := DescCtx.nodeFr X prim with hFr
  have hHJ : H.length ≤ X.C.P.J := by omega
  have hHN : ∀ e ∈ H, e.1.1.natAbs ≤ X.C.N ∧ e.1.2.natAbs ≤ X.C.N := fun e he => by
    obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := hH e he; constructor <;> omega
  -- the facts the budget uses
  have hNC1 := one_le_nodeCnt L ρ
  have hUle : U ≤ nodeCnt L ρ * U := Nat.le_mul_of_pos_left _ (by omega)
  have hKle : K ≤ nodeCnt L ρ * K := Nat.le_mul_of_pos_left _ (by omega)
  have hFrle : Fr ≤ (ρ + 1) * Fr := Nat.le_mul_of_pos_left _ (by omega)
  have hUdef : U = 4 + (X.C.P.J + 1) + (X.C.P.J + 2) * ((X.C.P.J + 1) * 4) +
      (EqTtry.unitTime prim.C (lg X.C.N) + 12 * lg X.C.N + 34) +
      Tm * X.trialA (X.C.P.J + 1) + 6 * L := rfl
  have hKdef : K = Tm * (X.C.P.J + 3) := rfl
  have hFrdef : Fr = EqTtry.unitSpace prim.C (lg X.C.N) + 12 * NB + 80 := rfl
  have hG2 : (H.length + 1) * (H.length * 4) ≤ (X.C.P.J + 2) * ((X.C.P.J + 1) * 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hTt := hTm q hq hqQ
  have hTA : X.C.P.Ttry q 2 * X.trialA H.length ≤ Tm * X.trialA (X.C.P.J + 1) :=
    Nat.mul_le_mul hTt (trialA_mono (by omega))
  have hTK : X.C.P.Ttry q 2 * (H.length + 2) ≤ Tm * (X.C.P.J + 3) :=
    Nat.mul_le_mul hTt (by omega)
  have hNBρ : nodeCnt L ρ ≤ NB := nodeCnt_mono L hρJ
  have hka : (nodeCnt L ρ - 1) * U + 6 * L + (nodeCnt L ρ * U - (nodeCnt L ρ - 1) * U) =
      nodeCnt L ρ * U + 6 * L := by
    have : (nodeCnt L ρ - 1) * U ≤ nodeCnt L ρ * U := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have e : nodeCnt L ρ * U - (nodeCnt L ρ - 1) * U = U := by
      rw [← Nat.sub_mul]; rw [show nodeCnt L ρ - (nodeCnt L ρ - 1) = 1 by omega, one_mul]
    omega
  have hkk : nodeCnt L ρ * K - (nodeCnt L ρ - 1) * K = K := by
    rw [← Nat.sub_mul]; rw [show nodeCnt L ρ - (nodeCnt L ρ - 1) = 1 by omega, one_mul]
  have hkk' : (nodeCnt L ρ - 1) * K ≤ nodeCnt L ρ * K := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hka' : (nodeCnt L ρ - 1) * U ≤ nodeCnt L ρ * U := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hfr : (ρ + 1) * Fr = Fr + ρ * Fr := by ring
  unfold nodeTrialsC
  have hst : ∀ s, TrialInv X.C.N (X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q) s →
      Sized.bits s ≤ 4 * V := by
    intro s hs
    rcases s with _ | _ | g | a
    · show 1 ≤ 4 * V; omega
    · show 1 ≤ 4 * V; omega
    · have := bits_nat_le (hS.nat_lt_B (hs.2 g rfl).le)
      show 1 + Sized.bits g ≤ 4 * V; omega
    · have := hS.bits_nodeAcc hX hD hq hqQ (hs.1 a rfl)
      show 1 + Sized.bits a ≤ 4 * V; omega
  have hTL := cst_trialLoopC (V := V) (S₂ := S₂) (T := T) (X.C.P.Ttry q 2) _ trialInv_skip hst
    (X.cst_nodeTrialC hS hX hD hT hfac ι (X.C.P.bucket q) hq hqQ hbd hK1 hK2 H hH)
  have hbo : ∀ o, (∃ s, TrialInv X.C.N (X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q) s ∧
      o = s.toDOut) → Sized.bits o ≤ 4 * V := by
    rintro o ⟨s, hs, rfl⟩
    rcases s with _ | _ | g | a
    · show 1 ≤ 4 * V; omega
    · show 1 ≤ 4 * V; omega
    · have := bits_nat_le (hS.nat_lt_B (hs.2 g rfl).le)
      show 1 + Sized.bits g ≤ 4 * V; omega
    · have := hS.bits_nodeAcc hX hD hq hqQ (hs.1 a rfl)
      show 1 + Sized.bits a ≤ 4 * V; omega
  have hTAdef : X.trialA H.length =
      X.C.P.Tbox + 9 * X.C.d + 30 + H.length * ancA (lg X.C.N) H.length := rfl
  set_option maxRecDepth 10000 in
  refine (hTL.bindDC (m := 4) (a₂ := (nodeCnt L ρ - 1) * U + 6 * L)
    (k₂ := (nodeCnt L ρ - 1) * K) (n₂ := ρ * Fr + 12 * NB + 30)
    (R := Res X.C.N (nodeCnt L ρ) X.NodeOutRangeOK) hbo (fun _ => res_fail)
    (fun g ⟨s, hs, hsg⟩ => by
      rcases s with _ | _ | g' | a <;> simp only [TrialStep.toDOut, reduceCtorEq] at hsg
      cases hsg; exact res_split (hs.2 _ rfl))
    (fun acc hacc => ?_)).mono (Nat.add_le_add (hTAdef ▸ hTA) le_rfl) (Nat.add_le_add hTK le_rfl)
    (max_pad_tree _) fun _ h => h
  obtain ⟨s', hs', hacc'⟩ := hacc
  have hacc'' : X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q acc := by
    rcases s' with _ | _ | g' | a <;> simp only [TrialStep.toDOut, reduceCtorEq] at hacc'
    cases hacc'; exact hs'.1 _ rfl
  -- the children
  by_cases hjJ : X.C.P.bucket q + 3 ≤ X.C.P.J
  · have hρ1 : 1 ≤ ρ := by rw [hρ]; unfold pot; omega
    have hcall : ∀ ι' σ' p r, (σ' = 1 ∨ σ' = -1) → X.C.P.B < p →
        p ≤ X.C.P.ycap (X.C.P.bucket q) → r < p →
        (X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι' p r (newH H ι acc) σ').Cst V S₂ T
          (nodeCnt L (ρ - 1) * U) (nodeCnt L (ρ - 1) * K) (ρ * Fr)
          (Res X.C.N (nodeCnt L (ρ - 1)) X.NodeOutRangeOK) := by
      intro ι' σ' p r hσ' h1 h2 h3
      obtain ⟨j', hj'2, hj'J, hj'b⟩ := hX.ladder _ p (by omega) h1 h2
      have hpQ : p ≤ X.C.P.Q0 := h2.trans (hX.ycap_le _)
      have hρ' : X.pot p ≤ ρ - 1 := by
        rw [hρ]; unfold pot; rw [hX.bucket_eq j' p hj'J hj'b]; omega
      have hlen' : (newH H ι acc).length + fuel ≤ X.C.P.J + 1 := by
        simp only [newH, List.length_append, List.length_singleton]; omega
      exact (ih ι' p r (newH H ι acc) σ' h1 hpQ ⟨j', hj'J, hj'b⟩ h3
        (hok_newH hX hH hq hqQ hacc'') hlen' hσ').mono
        (Nat.mul_le_mul_right _ (nodeCnt_mono L hρ'))
        (Nat.mul_le_mul_right _ (nodeCnt_mono L hρ')) (Nat.mul_le_mul_right _ (by omega))
        fun o ho => ho.mono (nodeCnt_mono L hρ')
    have hk := cst_kidsPartC hS hX hD fuel ι (X.C.P.bucket q) H hσ hq hqQ hacc'' hcall
    simp only [← hLdef] at hk
    have e : nodeCnt L ρ = 1 + L * nodeCnt L (ρ - 1) := by
      rw [show ρ = (ρ - 1) + 1 by omega]; rfl
    have e2 : (nodeCnt L ρ - 1) * U = L * (nodeCnt L (ρ - 1) * U) := by
      rw [e, Nat.add_sub_cancel_left, mul_assoc]
    have e3 : (nodeCnt L ρ - 1) * K = L * (nodeCnt L (ρ - 1) * K) := by
      rw [e, Nat.add_sub_cancel_left, mul_assoc]
    have e4 : L * (nodeCnt L (ρ - 1) * U + 6) = L * (nodeCnt L (ρ - 1) * U) + 6 * L := by ring
    have e5 : L * nodeCnt L (ρ - 1) ≤ NB := by omega
    have e6 : nodeCnt L (ρ - 1) ≤ NB := (nodeCnt_mono L (by omega)).trans hNBρ |>.trans le_rfl
    exact hk.mono (by omega) (by omega) (by omega) fun o ho => ho.mono (by omega)
  · show (X.kidsPartC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι (X.C.P.bucket q) H σ acc).Cst V S₂ T
      _ _ _ _
    unfold kidsPartC
    rw [ite_eq_right hjJ]
    refine cst_pure_any ⟨fun l hl => ?_, fun g hg => (by cases hg)⟩
    cases hl
    exact ⟨by simp; omega, fun x hx => by
      simp only [List.mem_singleton] at hx; subst hx; exact nodeOK_of_acc hX hq hqQ hacc'' hσ⟩

/-- The coarse parameter facts of `EqTtry.detB_eqTtryC_coarse`, from the numeric facts. -/
theorem Num.coarse (hX : X.Num) : EqTtry.Coarse X.C.P (lg X.C.N) where
  hℓ := one_le_lg _
  hN := (LapCost.lt_two_pow_lg X.C.N).le
  hPlog := hX.Plog_le_lg
  hΛ := hX.Λ13h_le_lg
  hL1 := hX.L1h_le_lg
  hΛ0 := hX.Λ13h_pos.le
  hL10 := hX.L1h_pos.le
  hdy := hX.Λ13h_dyadic
  hdyL1 := hX.L1h_dyadic

/-- The `E_q` and `T_try(q, κ)` step (Lemma 2.8): in time `EqTtry.unitTime C (lg N)` units
of `V`, in space `EqTtry.unitSpace C (lg N)` units of `V`, returning the pair. `κ ∈ {2, 11/4}`
and `q ≤ N`; `E_q` and `T_try(q, κ)` are at most `N` (the operand bounds of `detB_eqTtryC`). -/
theorem cst_eqTtryC (hS : X.Sz prim B V) (hX : X.Num) (q : ℕ) (κ : ℚ) (hq : q ≠ 0)
    (hqN : q ≤ X.C.N) (hκ : κ = 2 ∨ κ = 11 / 4) (hEN : X.C.P.Efun q ≤ X.C.N)
    (hTN : X.C.P.Ttry q (κ : ℝ) ≤ X.C.N) :
    (X.eqTtryC prim q κ).Cst V S₂ T (EqTtry.unitTime prim.C (lg X.C.N)) 0
      (EqTtry.unitSpace prim.C (lg X.C.N)) (· = (X.C.P.Efun q, X.C.P.Ttry q (κ : ℝ))) := by
  have hC := prim.one_le_C
  have hTQ : X.C.P.Ttry q (κ : ℝ) = X.C.P.TtryQ q κ := X.C.P.Ttry_eq_TtryQ q hκ
  have hQ4 := hX.Q0_le
  have hdet := EqTtry.detB_eqTtryC_coarse prim hC X.C.P q κ hX.coarse
    (show 1 ≤ X.C.N by omega) hqN hq
    hX.Λ13h_pos hX.L1h_pos (Params.Efun_pos (Nat.pos_of_ne_zero hq)) hκ hEN (hTQ ▸ hTN)
  have hκ0 : 0 ≤ κ := by rcases hκ with rfl | rfl <;> norm_num
  have hκle : (κ : ℝ) ≤ 4 := by rcases hκ with rfl | rfl <;> norm_num
  have hcoef := EqTtry.eqTtryTimeCoeff_le hX.coarse le_rfl hκle hκ0
  have hU := hS.unit
  have hbig := hS.big
  set ℓ := lg X.C.N with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_lg _
  set b := EqTtry.operandB prim.C ℓ with hb
  have hb1 : 1 ≤ b := by
    rw [hb]; unfold EqTtry.operandB
    have : 1 ≤ 16 * ℓ ^ 2 := by nlinarith
    nlinarith
  have hbB : b ≤ B := hbig
  have hB1 := hU.one_le
  have hCD : prim.C * (b + 1) ^ 2 ≤ 4 * V := by
    have h2 : b + 1 ≤ 2 * B := by omega
    calc prim.C * (b + 1) ^ 2 ≤ prim.C * (2 * B) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)
      _ = 4 * (prim.C * B ^ 2) := by ring
      _ ≤ 4 * V := Nat.mul_le_mul_left _ hU.time
  have hCV : prim.C ≤ V := by
    have : prim.C ≤ prim.C * B ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hB1 2)
    exact this.trans hU.time
  have hV1 : 1 ≤ V := hC.trans hCV
  have hEo : EqTtry.operandE b = 2 ^ 30 * (b + 1) ^ 2 := rfl
  have hEo1 : 1 ≤ EqTtry.operandE b := by
    rw [hEo]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have ht : EqTtry.eqTtryTimeCoeff X.C.P κ * (prim.C * (EqTtry.operandE b) ^ 2) ≤
      EqTtry.unitTime prim.C ℓ * V := by
    set D := (b + 1) ^ 2 with hD
    have h1 : EqTtry.eqTtryTimeCoeff X.C.P κ * (prim.C * (EqTtry.operandE b) ^ 2) ≤
        (515 * (ℓ + 1)) * (prim.C * (2 ^ 30 * D) ^ 2) := by
      rw [hEo]; exact Nat.mul_le_mul hcoef le_rfl
    have h2 : (515 * (ℓ + 1)) * (prim.C * (2 ^ 30 * D) ^ 2) =
        515 * 2 ^ 60 * ((ℓ + 1) * D * (prim.C * D)) := by ring
    have h3 : (ℓ + 1) * D * (prim.C * D) ≤ (ℓ + 1) * D * (4 * V) := Nat.mul_le_mul_left _ hCD
    have h4 : EqTtry.unitTime prim.C ℓ * V = 800 * 2 ^ 64 * ((ℓ + 1) * D * V) := by
      unfold EqTtry.unitTime; rw [hD, hb]; unfold EqTtry.operandB; ring
    rw [h4]
    calc _ ≤ 515 * 2 ^ 60 * ((ℓ + 1) * D * (4 * V)) := h1.trans (h2 ▸ Nat.mul_le_mul_left _ h3)
      _ = 2060 * 2 ^ 60 * ((ℓ + 1) * D * V) := by ring
      _ ≤ 800 * 2 ^ 64 * ((ℓ + 1) * D * V) := Nat.mul_le_mul_right _ (by norm_num)
  have hs : 42 * (EqTtry.operandE b + 1) + prim.C * EqTtry.operandE b ≤
      EqTtry.unitSpace prim.C ℓ * V := by
    unfold EqTtry.unitSpace
    rw [← hb]
    set Eo := EqTtry.operandE b
    have h1 : Eo * 1 ≤ Eo * V := Nat.mul_le_mul_left _ hV1
    have h2 : prim.C * Eo ≤ Eo * V := by
      rw [Nat.mul_comm Eo V]; exact Nat.mul_le_mul_right _ hCV
    have e : 85 * Eo * V = 85 * (Eo * V) := by ring
    omega
  have hm : (X.eqTtryC prim q κ).Meas := (X.ok_eqTtryC prim q κ).meas
  exact (DetB.cst hm hdet ht hs).weaken fun x hx => by rw [hx, hTQ]

/-- `cst_eqTtryC` at `κ = 2` (the algebraic nodes), with `T_try` the real `Ttry q 2`. -/
theorem cst_eqTtryC_two (hS : X.Sz prim B V) (hX : X.Num) (q : ℕ) (hq : q ≠ 0)
    (hqN : q ≤ X.C.N) (hEN : X.C.P.Efun q ≤ X.C.N) (hTN : X.C.P.Ttry q 2 ≤ X.C.N) :
    (X.eqTtryC prim q 2).Cst V S₂ T (EqTtry.unitTime prim.C (lg X.C.N)) 0
      (EqTtry.unitSpace prim.C (lg X.C.N)) (· = (X.C.P.Efun q, X.C.P.Ttry q 2)) :=
  (cst_eqTtryC hS hX q 2 hq hqN (Or.inl rfl) hEN (by simpa using hTN)).weaken fun x hx => by
    rw [hx]; norm_num

/-- `cst_eqTtryC` at `κ = 2.75` (the root), with `T_try` the real `Ttry q 2.75`. -/
theorem cst_eqTtryC_root (hS : X.Sz prim B V) (hX : X.Num) (q : ℕ) (hq : q ≠ 0)
    (hqN : q ≤ X.C.N) (hEN : X.C.P.Efun q ≤ X.C.N) (hTN : X.C.P.Ttry q 2.75 ≤ X.C.N) :
    (X.eqTtryC prim q 2.75).Cst V S₂ T (EqTtry.unitTime prim.C (lg X.C.N)) 0
      (EqTtry.unitSpace prim.C (lg X.C.N)) (· = (X.C.P.Efun q, X.C.P.Ttry q 2.75)) :=
  (cst_eqTtryC hS hX q 2.75 hq hqN (Or.inr (by norm_num)) hEN (by simpa using hTN)).weaken
    fun x hx => by rw [hx]; norm_num

/-- The tuned pair `(u₀, y*)` step (Lemma 2.8): `Tuned.tunedC` at the scale `Xr` (denominator at
most `N`) is charged `Tuned.unitTime C (lg N)` units of `V` in time and `Tuned.unitSpace C (lg N)`
units in space, and returns `Params.tuned Xr k`. -/
theorem cst_tunedC (hS : X.Sz prim B V) (hX : X.Num) (Xr : ℚ) (k : ℕ) (hXd : Xr.den ≤ X.C.N) :
    (Tuned.tunedC prim X.C.P Xr k (2 * lg X.C.N) (lg X.C.N)).Cst V S₂ T
      (Tuned.unitTime prim.C (lg X.C.N)) 0 (Tuned.unitSpace prim.C (lg X.C.N))
      (· = X.C.P.tuned Xr k) := by
  have hC := prim.one_le_C
  have hdet := Tuned.detB_tunedC_ctx prim hC hX.tuned_coarse Xr k hXd
  have hU := hS.unit
  have hbig := hS.big
  set ℓ := lg X.C.N with hℓ
  have hℓ1 : 1 ≤ ℓ := one_le_lg _
  set b := EqTtry.operandB prim.C ℓ with hb
  have hb1 : 1 ≤ b := by
    rw [hb]; unfold EqTtry.operandB
    have : 1 ≤ 16 * ℓ ^ 2 := by nlinarith
    nlinarith
  have hbB : b ≤ B := hbig
  have hB1 := hU.one_le
  have hCD : prim.C * (b + 1) ^ 2 ≤ 4 * V := by
    have h2 : b + 1 ≤ 2 * B := by omega
    calc prim.C * (b + 1) ^ 2 ≤ prim.C * (2 * B) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 2)
      _ = 4 * (prim.C * B ^ 2) := by ring
      _ ≤ 4 * V := Nat.mul_le_mul_left _ hU.time
  have hCV : prim.C ≤ V := by
    have : prim.C ≤ prim.C * B ^ 2 := Nat.le_mul_of_pos_right _ (pow_pos hB1 2)
    exact this.trans hU.time
  have hV1 : 1 ≤ V := hC.trans hCV
  have hEo : EqTtry.operandE b = 2 ^ 30 * (b + 1) ^ 2 := rfl
  have hEo1 : 1 ≤ EqTtry.operandE b := by
    rw [hEo]; exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have ht : 2300 * (ℓ + 1) ^ 2 * (prim.C * (EqTtry.operandE b) ^ 2) ≤
      Tuned.unitTime prim.C ℓ * V := by
    set D := (b + 1) ^ 2 with hD
    have h1 : 2300 * (ℓ + 1) ^ 2 * (prim.C * (EqTtry.operandE b) ^ 2) =
        2300 * 2 ^ 60 * ((ℓ + 1) ^ 2 * D * (prim.C * D)) := by rw [hEo]; ring
    have h3 : (ℓ + 1) ^ 2 * D * (prim.C * D) ≤ (ℓ + 1) ^ 2 * D * (4 * V) :=
      Nat.mul_le_mul_left _ hCD
    have h4 : Tuned.unitTime prim.C ℓ * V = 2 ^ 74 * ((ℓ + 1) ^ 2 * D * V) := by
      unfold Tuned.unitTime; rw [hD, hb]; unfold EqTtry.operandB; ring
    rw [h1, h4]
    calc 2300 * 2 ^ 60 * ((ℓ + 1) ^ 2 * D * (prim.C * D))
        ≤ 2300 * 2 ^ 60 * ((ℓ + 1) ^ 2 * D * (4 * V)) := Nat.mul_le_mul_left _ h3
      _ = 9200 * 2 ^ 60 * ((ℓ + 1) ^ 2 * D * V) := by ring
      _ ≤ 2 ^ 74 * ((ℓ + 1) ^ 2 * D * V) := Nat.mul_le_mul_right _ (by norm_num)
  have hs : 42 * (EqTtry.operandE b + 1) + 2 * (prim.C * EqTtry.operandE b) ≤
      Tuned.unitSpace prim.C ℓ * V := by
    unfold Tuned.unitSpace
    rw [← hb]
    set Eo := EqTtry.operandE b
    have h1 : Eo * 1 ≤ Eo * V := Nat.mul_le_mul_left _ hV1
    have h2 : prim.C * Eo ≤ Eo * V := by
      rw [Nat.mul_comm Eo V]; exact Nat.mul_le_mul_right _ hCV
    have e : 100 * Eo * V = 100 * (Eo * V) := by ring
    omega
  have hm : (Tuned.tunedC prim X.C.P Xr k (2 * ℓ) ℓ).Meas :=
    (Tuned.ok_tunedC prim X.C.P Xr k (2 * ℓ) ℓ).meas
  exact (DetB.cst hm hdet ht hs).weaken fun x hx => by rw [hx]

/-- The node after its checks: the bucket, `E_q`, `T_try(q)`, the trials and the children. -/
theorem cst_nodeRestC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num) (hD : X.DescHypBox)
    {Rg : ℕ → Prop} (hT : RgOK X.C.N Rg X.Tenth)
    {fac : ℕ → Comp (List (ℕ × ℕ))} (hfac : FacOn fac Rg S₂ T) (Tm : ℕ)
    (hTm : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → X.C.P.Ttry q 2 ≤ Tm) (fuel : ℕ)
    (ih : ∀ ι' p r H' σ', X.C.P.B < p → p ≤ X.C.P.Q0 → (∃ j, j < X.C.P.J ∧ X.C.P.InBucket j p) →
      r < p → X.HOK H' → H'.length + fuel ≤ X.C.P.J + 1 → (σ' = 1 ∨ σ' = -1) →
      (X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι' p r H' σ').Cst V S₂ T
        (nodeCnt (Nat.log 2 X.C.N) (X.pot p) * X.nodeU prim Tm)
        (nodeCnt (Nat.log 2 X.C.N) (X.pot p) * X.nodeK Tm) ((X.pot p + 1) * X.nodeFr prim)
        (Res X.C.N (nodeCnt (Nat.log 2 X.C.N) (X.pot p)) X.NodeOutRangeOK))
    (ι : Side) {q rq : ℕ} (H : List HEntry) {σ : ℤ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0)
    (hb : ∃ j, j < X.C.P.J ∧ X.C.P.InBucket j q) (hrq : rq < q) (hH : X.HOK H)
    (v : (ℤ × ℤ) × (ℤ × ℤ)) (hv : v.1.1.natAbs ≤ q + 1 ∧ v.1.2.natAbs ≤ q + 1 ∧
      v.2.1.natAbs ≤ q + 1 ∧ v.2.2.natAbs ≤ q + 1)
    (hlen : H.length + (fuel + 1) ≤ X.C.P.J + 1) (hσ : σ = 1 ∨ σ = -1) :
    (X.nodeRestC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι q v H σ).Cst V S₂ T
      (EqTtry.unitTime prim.C (lg X.C.N) + 12 * lg X.C.N + 35 + Tm * X.trialA (X.C.P.J + 1) +
        ((nodeCnt (Nat.log 2 X.C.N) (X.pot q) - 1) * X.nodeU prim Tm + 6 * Nat.log 2 X.C.N))
      (Tm * (X.C.P.J + 3) + (nodeCnt (Nat.log 2 X.C.N) (X.pot q) - 1) * X.nodeK Tm)
      (X.pot q * X.nodeFr prim + EqTtry.unitSpace prim.C (lg X.C.N) +
        12 * nodeCnt (Nat.log 2 X.C.N) (X.C.P.J / 2) + 75)
      (Res X.C.N (nodeCnt (Nat.log 2 X.C.N) (X.pot q)) X.NodeOutRangeOK) := by
  have h := hS.unit
  have hsp := h.space
  have hV1 := hS.one_le_V
  have hD' := hD
  obtain ⟨⟨hg₀, hg₁⟩, hC, hc⟩ := hD'
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hQ4 := hX.Q0_le
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hlg1 := one_le_lg X.C.N
  have hlgN : lg X.C.N ≤ X.C.N := max_le (by omega) (Nat.size_le.2 Nat.lt_two_pow_self)
  have hlgB : 4 * lg X.C.N + 8 ≤ B := by have := hS.lgN_le; nlinarith
  have l := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) => hS.int_lt_of_le_N hx
  have lL := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) =>
    (show x.natAbs < 2 ^ lg X.C.N from lt_of_le_of_lt hx (lt_two_pow_lg X.C.N))
  obtain ⟨j₀, hj₀, hjb⟩ := hb
  have hbq : X.C.P.bucket q = j₀ := hX.bucket_eq j₀ q hj₀ hjb
  set L := Nat.log 2 X.C.N with hLdef
  set ρ := X.pot q with hρ
  have hρJ : ρ ≤ X.C.P.J / 2 := by rw [hρ]; unfold pot; omega
  set NB := nodeCnt L (X.C.P.J / 2) with hNB
  set U := DescCtx.nodeU X prim Tm with hU
  set K := X.nodeK Tm with hK
  set Fr := DescCtx.nodeFr X prim with hFr
  have hHJ : H.length ≤ X.C.P.J := by omega
  have hHN : ∀ e ∈ H, e.1.1.natAbs ≤ X.C.N ∧ e.1.2.natAbs ≤ X.C.N := fun e he => by
    obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := hH e he; constructor <;> omega
  obtain ⟨v11, v12, v21, v22⟩ := hv
  have n11 : v.1.1.natAbs ≤ X.C.N := by omega
  have n12 : v.1.2.natAbs ≤ X.C.N := by omega
  have n21 : v.2.1.natAbs ≤ X.C.N := by omega
  have n22 : v.2.2.natAbs ≤ X.C.N := by omega
  have hvb' : Sized.bits v ≤ 4 * (B + 1) := by
    have := bits_int_le (l v.1.1 (by omega))
    have := bits_int_le (l v.1.2 (by omega))
    have := bits_int_le (l v.2.1 (by omega))
    have := bits_int_le (l v.2.2 (by omega))
    show (Sized.bits v.1.1 + Sized.bits v.1.2) + (Sized.bits v.2.1 + Sized.bits v.2.2) ≤ _
    omega
  have hvb : ∀ b : Bool, Sized.bits (b, v) ≤ 1 * V := fun b => by
    show 1 + Sized.bits v ≤ 1 * V
    omega
  unfold nodeRestC
  -- the bucket, `E_q`, `T_try(q)`, the sampler's setup
  have hbN : X.C.P.bucket q ≤ X.C.N := by have := hX.J_le; omega
  refine (cst_bucketC hS hX ⟨j₀, hj₀, hjb⟩).bind_det_sub (m := 1)
    (by have := bits_nat_le (hS.nat_lt_B hbN); omega) ?_ (by omega) (by omega) (by omega)
  have hTtN : X.C.P.Ttry q 2 ≤ X.C.N := by
    have h1 := hX.Ttry_le q hq hqQ 2 (Or.inl rfl)
    have h2 := hX.L13_le
    exact_mod_cast h1.trans h2
  have hqN : q ≤ X.C.N := by omega
  refine (cst_eqTtryC_two hS hX q (by omega) hqN (by omega) hTtN).bind_det_sub (m := 1)
    (by
      have := bits_nat_le (hS.nat_lt_B (show X.C.P.Efun q ≤ X.C.N by omega))
      have := bits_nat_le (hS.nat_lt_B hTtN)
      show Sized.bits (X.C.P.Efun q) + Sized.bits (X.C.P.Ttry q 2) ≤ 1 * V; omega) ?_
    (by omega) (by omega) (by omega)
  have hEk : ((X.C.P.Efun q : ℕ) : ℤ).natAbs < 2 ^ lg X.C.N := lL _ (by simp; omega)
  have hk1 := kVal_le (E := ((X.C.P.Efun q : ℕ) : ℤ)) (by positivity) v.1
  have hk2 := kVal_le (E := ((X.C.P.Efun q : ℕ) : ℤ)) (by positivity) v.2
  have hk0 := kVal_nonneg ((X.C.P.Efun q : ℕ) : ℤ) v.1
  have hk0' := kVal_nonneg ((X.C.P.Efun q : ℕ) : ℤ) v.2
  have hkB : ∀ k : ℤ, 0 ≤ k → k ≤ 2 * ((X.C.P.Efun q : ℕ) : ℤ) → 2 * k.natAbs + 2 < 2 ^ B :=
    fun k h0 h1 => hS.lt_of_le_pow (k := 2) (by
      have hN2 : 2 ≤ X.C.N := by have := hX.two_B_le; have := hX.B_ge; omega
      have : X.C.N + 1 ≤ X.C.N ^ 2 := by
        rw [sq]; exact le_trans (by omega) (Nat.mul_le_mul_right _ hN2)
      omega) (by omega)
  refine (cst_boxSetupC prim h hlgB hEk (lL _ (by omega)) (lL _ (by omega)) (lL _ (by omega))
    (lL _ (by omega)) (hkB _ hk0 hk1) (hkB _ hk0' hk2)).bind_det_sub (m := 1)
    (by
      have := hvb true
      have := bits_int_le (show (kVal ((X.C.P.Efun q : ℕ) : ℤ) v.1).natAbs < 2 ^ B by
        have := hkB _ hk0 hk1; omega)
      have := bits_int_le (show (kVal ((X.C.P.Efun q : ℕ) : ℤ) v.2).natAbs < 2 ^ B by
        have := hkB _ hk0' hk2; omega)
      show Sized.bits v + (Sized.bits (kVal ((X.C.P.Efun q : ℕ) : ℤ) v.1) +
        Sized.bits (kVal ((X.C.P.Efun q : ℕ) : ℤ) v.2)) ≤ 1 * V
      omega) ?_ (by omega) (by omega) (by omega)
  have hK1 : 2 * (kVal ((X.C.P.Efun q : ℕ) : ℤ) v.1).toNat + 1 ≤ X.C.N := by omega
  have hK2 : 2 * (kVal ((X.C.P.Efun q : ℕ) : ℤ) v.2).toNat + 1 ≤ X.C.N := by omega
  have hbd : BoxDataBounded X.C.N
      (v, (kVal ((X.C.P.Efun q : ℕ) : ℤ) v.1, kVal ((X.C.P.Efun q : ℕ) : ℤ) v.2)) :=
    ⟨n11, n12, n21, n22, hk0, hk0'⟩
  have hr := X.cst_nodeTrialsC hS hX hD hT hfac Tm hTm fuel ih ι H hq hqQ ⟨j₀, hj₀, hjb⟩ hrq hH
    (v, (kVal ((X.C.P.Efun q : ℕ) : ℤ) v.1, kVal ((X.C.P.Efun q : ℕ) : ℤ) v.2)) hbd hK1 hK2 hlen
    hσ
  simp only [← hLdef, ← hρ, ← hU, ← hK, ← hFr, ← hNB] at hr
  exact hr.mono (by omega) (by omega) (by omega) fun _ h => h

/-- **One node, from the counts of its children** (Definition 4.5(2), PDF pp. 38–39). -/
theorem cst_algNodeC_succ [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num)
    (hD : X.DescHypBox)
    {Rg : ℕ → Prop} (hT : RgOK X.C.N Rg X.Tenth)
    {fac : ℕ → Comp (List (ℕ × ℕ))} (hfac : FacOn fac Rg S₂ T) (Tm : ℕ)
    (hTm : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → X.C.P.Ttry q 2 ≤ Tm) (fuel : ℕ)
    (ih : ∀ ι' p r H' σ', X.C.P.B < p → p ≤ X.C.P.Q0 → (∃ j, j < X.C.P.J ∧ X.C.P.InBucket j p) →
      r < p → X.HOK H' → H'.length + fuel ≤ X.C.P.J + 1 → (σ' = 1 ∨ σ' = -1) →
      (X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι' p r H' σ').Cst V S₂ T
        (nodeCnt (Nat.log 2 X.C.N) (X.pot p) * X.nodeU prim Tm)
        (nodeCnt (Nat.log 2 X.C.N) (X.pot p) * X.nodeK Tm) ((X.pot p + 1) * X.nodeFr prim)
        (Res X.C.N (nodeCnt (Nat.log 2 X.C.N) (X.pot p)) X.NodeOutRangeOK))
    (ι : Side) {q rq : ℕ} (H : List HEntry) {σ : ℤ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0)
    (hb : ∃ j, j < X.C.P.J ∧ X.C.P.InBucket j q) (hrq : rq < q) (hH : X.HOK H)
    (hlen : H.length + (fuel + 1) ≤ X.C.P.J + 1) (hσ : σ = 1 ∨ σ = -1) :
    (X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) (fuel + 1) ι q rq H σ).Cst V S₂ T
      (nodeCnt (Nat.log 2 X.C.N) (X.pot q) * X.nodeU prim Tm)
      (nodeCnt (Nat.log 2 X.C.N) (X.pot q) * X.nodeK Tm) ((X.pot q + 1) * X.nodeFr prim)
      (Res X.C.N (nodeCnt (Nat.log 2 X.C.N) (X.pot q)) X.NodeOutRangeOK) := by
  have h := hS.unit
  have hsp := h.space
  have hV1 := hS.one_le_V
  have hD' := hD
  obtain ⟨⟨hg₀, hg₁⟩, hC, hc⟩ := hD'
  have hQN : X.C.P.Q0 ≤ X.C.N := by have := hX.Q0_le; omega
  have hQ4 := hX.Q0_le
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hlg1 := one_le_lg X.C.N
  have hlgN : lg X.C.N ≤ X.C.N := max_le (by omega) (Nat.size_le.2 Nat.lt_two_pow_self)
  have hlgB : 4 * lg X.C.N + 8 ≤ B := by have := hS.lgN_le; nlinarith
  have l := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) => hS.int_lt_of_le_N hx
  have lL := fun (x : ℤ) (hx : x.natAbs ≤ X.C.N) =>
    (show x.natAbs < 2 ^ lg X.C.N from lt_of_le_of_lt hx (lt_two_pow_lg X.C.N))
  obtain ⟨j₀, hj₀, hjb⟩ := hb
  have hbq : X.C.P.bucket q = j₀ := hX.bucket_eq j₀ q hj₀ hjb
  set L := Nat.log 2 X.C.N with hLdef
  set ρ := X.pot q with hρ
  have hρJ : ρ ≤ X.C.P.J / 2 := by rw [hρ]; unfold pot; omega
  set NB := nodeCnt L (X.C.P.J / 2) with hNB
  set U := DescCtx.nodeU X prim Tm with hU
  set K := X.nodeK Tm with hK
  set Fr := DescCtx.nodeFr X prim with hFr
  have hHJ : H.length ≤ X.C.P.J := by omega
  have hHN : ∀ e ∈ H, e.1.1.natAbs ≤ X.C.N ∧ e.1.2.natAbs ≤ X.C.N := fun e he => by
    obtain ⟨⟨a1, a2, a3, a4⟩, -⟩ := hH e he; constructor <;> omega
  -- the facts the budget uses
  have hNC1 := one_le_nodeCnt L ρ
  have hUle : U ≤ nodeCnt L ρ * U := Nat.le_mul_of_pos_left _ (by omega)
  have hKle : K ≤ nodeCnt L ρ * K := Nat.le_mul_of_pos_left _ (by omega)
  have hFrle : Fr ≤ (ρ + 1) * Fr := Nat.le_mul_of_pos_left _ (by omega)
  have hUdef : U = 4 + (X.C.P.J + 1) + (X.C.P.J + 2) * ((X.C.P.J + 1) * 4) +
      (EqTtry.unitTime prim.C (lg X.C.N) + 12 * lg X.C.N + 34) +
      Tm * X.trialA (X.C.P.J + 1) + 6 * L := rfl
  have hKdef : K = Tm * (X.C.P.J + 3) := rfl
  have hFrdef : Fr = EqTtry.unitSpace prim.C (lg X.C.N) + 12 * NB + 80 := rfl
  have hG2 : (H.length + 1) * (H.length * 4) ≤ (X.C.P.J + 2) * ((X.C.P.J + 1) * 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hTt := hTm q hq hqQ
  have hTA : X.C.P.Ttry q 2 * X.trialA H.length ≤ Tm * X.trialA (X.C.P.J + 1) :=
    Nat.mul_le_mul hTt (trialA_mono (by omega))
  have hTK : X.C.P.Ttry q 2 * (H.length + 2) ≤ Tm * (X.C.P.J + 3) :=
    Nat.mul_le_mul hTt (by omega)
  have hNBρ : nodeCnt L ρ ≤ NB := nodeCnt_mono L hρJ
  have hka : (nodeCnt L ρ - 1) * U + 6 * L + (nodeCnt L ρ * U - (nodeCnt L ρ - 1) * U) =
      nodeCnt L ρ * U + 6 * L := by
    have : (nodeCnt L ρ - 1) * U ≤ nodeCnt L ρ * U := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have e : nodeCnt L ρ * U - (nodeCnt L ρ - 1) * U = U := by
      rw [← Nat.sub_mul]; rw [show nodeCnt L ρ - (nodeCnt L ρ - 1) = 1 by omega, one_mul]
    omega
  have hkk : nodeCnt L ρ * K - (nodeCnt L ρ - 1) * K = K := by
    rw [← Nat.sub_mul]; rw [show nodeCnt L ρ - (nodeCnt L ρ - 1) = 1 by omega, one_mul]
  have hkk' : (nodeCnt L ρ - 1) * K ≤ nodeCnt L ρ * K := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hka' : (nodeCnt L ρ - 1) * U ≤ nodeCnt L ρ * U := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hfr : (ρ + 1) * Fr = Fr + ρ * Fr := by ring
  unfold algNodeC
  -- the gate `gcd(q, N)`
  refine (prim.cst_gcdC h (l _ (by simp; omega)) (l _ (by simp))).bind_det_sub (m := 1)
    (bits_nat_le (hS.nat_lt_B (Nat.le_of_dvd (by omega) (by
      have := Int.gcd_dvd_right (q : ℤ) (X.C.N : ℤ)
      exact Int.natCast_dvd_natCast.1 (by simpa using this)))) |>.trans (by omega)) ?_
    (by omega) (by omega) (by omega)
  refine cst_gateC ?_ (fun hg => res_split hg.2) (fun _ => res_fail)
  -- non-skewness and the reduced basis (one stated charge)
  obtain ⟨v11, v12, v21, v22⟩ := lg_entries_le prim hrq
  set v := lagrangeGauss ((q : ℤ), 0) ((rq : ℤ), 1) with hv
  have hvb' : Sized.bits v ≤ 4 * (B + 1) := by
    have := bits_int_le (l v.1.1 (by omega))
    have := bits_int_le (l v.1.2 (by omega))
    have := bits_int_le (l v.2.1 (by omega))
    have := bits_int_le (l v.2.2 (by omega))
    show (Sized.bits v.1.1 + Sized.bits v.1.2) + (Sized.bits v.2.1 + Sized.bits v.2.2) ≤ _
    omega
  have hvb : ∀ b : Bool, Sized.bits (b, v) ≤ 1 * V := fun b => by
    show 1 + Sized.bits v ≤ 1 * V
    omega
  -- the test, at the cost of Lemma 3.6(2)
  obtain ⟨bns, -, hdet⟩ := (lemma_3_6_2.2.1 q rq (by have := hX.B_ge; omega)).2 X prim
  have hqN : q ≤ X.C.N := by have := hX.Q0_le; omega
  refine (DetB.cst (V := V) (S₂ := S₂) (T := T) (X.ok_nonSkewC prim _ _).1
    ⟨fun ω => (hdet ω).1, fun ω => ((hdet ω).2 hrq hqN).1, fun ω => ((hdet ω).2 hrq hqN).2⟩
    (a := 1) (n := 1) (by have := hS.ns; omega) (by have := hS.nonSkewSpace_le; omega)).bind_det_sub
    (m := 1)
        (hvb _) ?_
    (by omega) (by omega) (by omega)
  refine cst_ite (fun _ => ?_) fun _ => cst_pure_any res_fail
  -- `q ∤ y*_{t,ι′}`
  have hhy : ∀ ι' (e : HEntry), e ∈ H → (hyS ι' e).natAbs ≤ X.C.N ^ 2 := fun ι' e he => by
    obtain ⟨-, h1, h2⟩ := hH e he
    cases ι' <;> simpa [hyS, hy]
  have hany := cst_anyC (V := V) (S₂ := S₂) (T := T) hV1 H fun e he =>
    (prim.cst_dvdC h (l (q : ℤ) (by simp; omega))
      (hS.int_lt_of_le_pow (hhy ι.other e he) (by omega))).weaken
      fun _ _ => trivial
  refine hany.bind_sub (m := 1) (fun _ _ => by show 1 ≤ 1 * V; omega) (fun b₁ _ => ?_)
    (by omega) (by omega) (by omega) (by omega)
  refine cst_ite (fun _ => cst_pure_any res_fail) fun _ => ?_
  -- `q ∤ b*_{t₁} a*_{t₂} − a*_{t₁} b*_{t₂}`
  have hE2 : 2 * lg X.C.N + 1 ≤ B := by omega
  have htest : ∀ e₁ ∈ H, ∀ e₂ ∈ H, (crossC prim e₁ e₂ >>=ᶜ fun D => Comp.absC D >>=ᶜ fun aD =>
      prim.dvdC q aD).Cst V S₂ T 4 0 3 fun _ => True := by
    intro e₁ he₁ e₂ he₂
    refine ((cst_crossC prim h hE2 (lL _ (hHN e₁ he₁).1) (lL _ (hHN e₁ he₁).2)
      (lL _ (hHN e₂ he₂).1) (lL _ (hHN e₂ he₂).2)).bind (m := 1) (a₂ := 1) (k₂ := 0) (n₂ := 2)
      (R := fun _ => True) (fun D hD => h.bits_int (natAbs_mono hD hE2))
      (fun D hD => ?_)).mono (by omega) (by simp) (by omega) fun _ _ => trivial
    unfold Comp.absC
    have hD' : (|D|).natAbs < 2 ^ B := by rw [Int.natAbs_abs]; exact natAbs_mono hD hE2
    exact ((cst_pure (V := V) (S₂ := S₂) (T := T) (Q := (· = |D|)) rfl).bind_det_sub (m := 1)
      (h.bits_int hD') (((prim.cst_dvdC h (l (q : ℤ) (by simp; omega)) hD').weaken
        fun _ _ => trivial).mono (by omega) le_rfl (by omega) fun _ h => h)
      (by omega) (by omega) (by omega))
  have hpair := cst_anyPairC (V := V) (S₂ := S₂) (T := T) hV1 H htest
  refine hpair.bind_sub (m := 1) (fun _ _ => by show 1 ≤ 1 * V; omega) (fun b₂ _ => ?_)
    (by omega) (by omega) (by omega) (by omega)
  refine cst_ite (fun _ => cst_pure_any res_fail) fun _ => ?_
  have hr := X.cst_nodeRestC hS hX hD hT hfac Tm hTm fuel ih ι H hq hqQ ⟨j₀, hj₀, hjb⟩ hrq hH _
    ⟨v11, v12, v21, v22⟩ hlen hσ
  simp only [← hLdef, ← hρ, ← hU, ← hK, ← hFr, ← hNB] at hr
  have hNUe : (nodeCnt L ρ - 1) * U + U = nodeCnt L ρ * U := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hNC1]
  have hNKe : (nodeCnt L ρ - 1) * K + K = nodeCnt L ρ * K := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hNC1]
  have hPr : (H.length + 1) * (H.length * 4) ≤ (X.C.P.J + 2) * ((X.C.P.J + 1) * 4) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hFrE : Fr = EqTtry.unitSpace prim.C (lg X.C.N) + 12 * NB + 80 := by
    rw [hFr, hNB, hLdef]; rfl
  have hUe : U = 4 + (X.C.P.J + 1) + (X.C.P.J + 2) * ((X.C.P.J + 1) * 4) +
      (EqTtry.unitTime prim.C (lg X.C.N) + 12 * lg X.C.N + 34) +
      Tm * X.trialA (X.C.P.J + 1) + 6 * Nat.log 2 X.C.N := by
    rw [hU]; rfl
  have hKe : K = Tm * (X.C.P.J + 3) := by rw [hK]; rfl
  generalize (H.length + 1) * (H.length * 4) = Pr at *
  generalize nodeCnt L ρ * U = NU at *
  generalize nodeCnt L ρ * K = NK at *
  generalize (nodeCnt L ρ - 1) * U = NU' at *
  generalize (nodeCnt L ρ - 1) * K = NK' at *
  generalize ρ * Fr = RF at *
  generalize (ρ + 1) * Fr = RF' at *
  exact hr.mono (by omega) (by omega) (by omega) fun _ h => h

/-- **`AlgNode` at potential `ρ = ⌊(J − j(q))/2⌋`** (Lemma 4.6(1), PDF p. 40): it returns at most
`nodeCnt ⌊log₂ N⌋ ρ` nodes, at that many times the count of one node, in `ρ + 1` frames. -/
theorem cst_algNodeC [StatedStepCosts prim.C] (hS : X.Sz prim B V) (hX : X.Num) (hD : X.DescHypBox)
    {Rg : ℕ → Prop} (hT : RgOK X.C.N Rg X.Tenth)
    {fac : ℕ → Comp (List (ℕ × ℕ))} (hfac : FacOn fac Rg S₂ T) (Tm : ℕ)
    (hTm : ∀ q, X.C.P.B < q → q ≤ X.C.P.Q0 → X.C.P.Ttry q 2 ≤ Tm) :
    ∀ (fuel : ℕ) (ι : Side) (q rq : ℕ) (H : List HEntry) (σ : ℤ), X.C.P.B < q →
      q ≤ X.C.P.Q0 → (∃ j, j < X.C.P.J ∧ X.C.P.InBucket j q) → rq < q → X.HOK H →
      H.length + fuel ≤ X.C.P.J + 1 → (σ = 1 ∨ σ = -1) →
      (X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι q rq H σ).Cst V S₂ T
        (nodeCnt (Nat.log 2 X.C.N) (X.pot q) * X.nodeU prim Tm)
        (nodeCnt (Nat.log 2 X.C.N) (X.pot q) * X.nodeK Tm) ((X.pot q + 1) * X.nodeFr prim)
        (Res X.C.N (nodeCnt (Nat.log 2 X.C.N) (X.pot q)) X.NodeOutRangeOK)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => by
    unfold algNodeC; exact cst_pure_any res_fail
  | fuel + 1, ι, q, rq, H, σ, hq, hqQ, hb, hrq, hH, hlen, hσ =>
    X.cst_algNodeC_succ hS hX hD hT hfac Tm hTm fuel
      (fun ι' p r H' σ' h1 h2 h3 h4 h5 h6 h7 =>
        cst_algNodeC hS hX hD hT hfac Tm hTm fuel ι' p r H' σ' h1 h2 h3 h4 h5 h6 h7)
      ι H hq hqQ hb hrq hH hlen hσ

end DescCtx

end IntegerFactorization
