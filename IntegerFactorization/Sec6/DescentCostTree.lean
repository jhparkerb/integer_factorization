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
theorem lg_entries_le (prim : Primitives) {q r : ℕ} (hr : r < q) :
    let v := lagrangeGauss ((q : ℤ), 0) ((r : ℤ), 1)
    v.1.1.natAbs ≤ q + 1 ∧ v.1.2.natAbs ≤ q + 1 ∧ v.2.1.natAbs ≤ q + 1 ∧ v.2.2.natAbs ≤ q + 1 := by
  intro v
  have hB := lgB0_basis_le hr
  set B₀ := lgB0 ((q : ℤ), 0) ((r : ℤ), 1)
  obtain ⟨n1, n2⟩ := nsq_le_lgB0 ((q : ℤ), 0) ((r : ℤ), 1)
  have hout := prim.out_lgC ((q : ℤ), 0) ((r : ℤ), 1) (fun _ => false)
  have hinv : nsq v.1 ≤ (B₀ : ℤ) ^ 2 ∧ nsq v.2 ≤ (B₀ : ℤ) ^ 2 := by
    unfold Primitives.lgC at hout
    push_cast at n1 n2
    split at hout
    · exact prim.out_lgAuxC_inv _ _ n1 n2 _ _ hout
    · obtain ⟨a, b⟩ := prim.out_lgAuxC_inv _ _ n2 n1 _ _ hout
      exact ⟨a, b⟩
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
def NodeOK (nd : NodeOut) : Prop :=
  (nd.σ = 1 ∨ nd.σ = -1) ∧ (1 ≤ nd.a.1 ∧ nd.a.1 ≤ X.C.P.Q0 ∧ 1 ≤ nd.a.2 ∧ nd.a.2 ≤ X.C.P.Q0) ∧
    Int.gcd nd.a.1 nd.a.2 = 1 ∧ (∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ nd.facS = facList m) ∧
    ∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ nd.facO = facList m

theorem Sz.bits_node (hS : X.Sz prim B V) (hX : X.Num) {nd : NodeOut} (h : X.NodeOK nd) :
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
  rw [facList_length, facList_length]
  have h1 := two_pow_card_le (show 0 < a by omega)
  have h2 := two_pow_card_le (show 0 < b by omega)
  refine Nat.le_log_of_pow_le (by norm_num) ?_
  rw [pow_add]
  exact (Nat.mul_le_mul h1 h2).trans hab

theorem sqrtHalf_sq_le (P : Params) : P.sqrtHalf * P.sqrtHalf ≤ P.N := by
  unfold Params.sqrtHalf
  exact (Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)).trans (Nat.sqrt_le _)

theorem rpow_tenth_le_self {N : ℕ} (hN : 1 ≤ N) : (N : ℝ) ^ ((1 : ℝ) / 10) ≤ N := by
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc (N : ℝ) ^ ((1 : ℝ) / 10) ≤ (N : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ = N := Real.rpow_one _

theorem cds_natAbs_le (hX : X.Num) (hD : X.DescHyp) (ι : Side) : (X.cds ι).natAbs ≤ X.C.N := by
  obtain ⟨hC, hc1, hc2⟩ := hD
  have hc : ∀ ι, X.vec ι ∈ X.C.Bt := fun ι => by cases ι; exacts [hc1, hc2]
  have h1 := X.cf_natAbs_le hC hc hX.M_pos ι X.C.d
  unfold cf at h1
  rw [dite_eq_left (Nat.lt_succ_self _)] at h1
  unfold cds PolyCtx.cd
  have h2 := hX.coef_le
  exact (show (X.C.coeff (X.vec ι) (Fin.last _)).natAbs ≤ X.C.P.M + 6 * X.C.P.W + 1 from
    h1).trans (by omega)

/-! ### The children of an accepted node -/

/-- The ancestors of the children of a node accepted with `acc` (Definition 4.5(2)). -/
def newH (H : List HEntry) (ι : Side) (acc : NodeAccC) : List HEntry :=
  H ++ [(acc.1.1, if ι = .one then acc.1.2.1 else acc.1.2.2.1,
    if ι = .one then acc.1.2.2.1 else acc.1.2.1)]

variable (X prim) in
/-- The end of `AlgNode` after an accepted trial (Definition 4.5(2)): the children on side `ι`,
then on side `ι′`, if `j ≤ J − 3`. -/
noncomputable def kidsPartC (fac : ℕ → Comp (List (ℕ × ℕ))) (s : ℤ) (fuel : ℕ) (ι : Side)
    (j : ℕ) (H : List HEntry) (σ : ℤ) (acc : NodeAccC) : Comp (DOut (List NodeOut)) :=
  if j + 3 ≤ X.C.P.J then
    Comp.bindDC (X.kidsC prim (X.C.P.ycap j) (X.cds ι) acc.1.1 acc.2.1 fun p r =>
        X.algNodeC prim fac s fuel ι p r (newH H ι acc) (-σ)) fun rs₁ =>
    Comp.bindDC (X.kidsC prim (X.C.P.ycap j) (X.cds ι.other) acc.1.1 acc.2.2 fun p r =>
        X.algNodeC prim fac s fuel ι.other p r (newH H ι acc) σ) fun rs₂ =>
    Comp.pure (.ok (⟨ι, acc.1.1, σ, acc.2.1, acc.2.2⟩ :: (rs₁ ++ rs₂)))
  else Comp.pure (.ok [⟨ι, acc.1.1, σ, acc.2.1, acc.2.2⟩])

theorem nodeOK_of_acc (hX : X.Num) {q : ℕ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0) {ι : Side}
    {acc : NodeAccC} (hacc : X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q acc) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) : X.NodeOK ⟨ι, acc.1.1, σ, acc.2.1, acc.2.2⟩ := by
  obtain ⟨⟨t1, t2, t3, t4⟩, hg, -, -, -, ⟨c1, c2⟩, ⟨o1, o2⟩, hfS, hfO⟩ := hacc
  obtain ⟨hE8, hEQ⟩ := hX.E_rng q hq hqQ
  have hs0 : (X.C.P.sqrtHalf : ℤ) ≤ X.C.N := by
    unfold Params.sqrtHalf; exact_mod_cast (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
  show (σ = 1 ∨ σ = -1) ∧ (1 ≤ acc.1.1.1 ∧ acc.1.1.1 ≤ X.C.P.Q0 ∧ 1 ≤ acc.1.1.2 ∧
    acc.1.1.2 ≤ X.C.P.Q0) ∧ Int.gcd acc.1.1.1 acc.1.1.2 = 1 ∧
    (∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ acc.2.1 = facList m) ∧ ∃ m, 1 ≤ m ∧ m ≤ X.C.N ∧ acc.2.2 = facList m
  refine ⟨hσ, ⟨by omega, by omega, by omega, by omega⟩, hg, ⟨_, by omega, by omega, hfS⟩,
    ⟨_, by omega, by omega, hfO⟩⟩

theorem cst_kidsPartC (hS : X.Sz prim B V) (hX : X.Num) (hD : X.DescHyp)
    {fac : ℕ → Comp (List (ℕ × ℕ))} (fuel : ℕ) (ι : Side) (j : ℕ) (H : List HEntry) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) {q : ℕ} (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0) {acc : NodeAccC}
    (hacc : X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q acc) {ac kc nc K' : ℕ}
    (hcall : ∀ ι' σ' p r, (σ' = 1 ∨ σ' = -1) → X.C.P.B < p → p ≤ X.C.P.ycap j → r < p →
      (X.algNodeC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι' p r (newH H ι acc) σ').Cst V S₂ T
        ac kc nc (Res X.C.N K' X.NodeOK)) :
    (X.kidsPartC prim fac (X.C.P.sqrtHalf : ℤ) fuel ι j H σ acc).Cst V S₂ T
      (Nat.log 2 X.C.N * (ac + 6)) (Nat.log 2 X.C.N * kc)
      (8 * (Nat.log 2 X.C.N * K') + 4 * K' + nc + 15)
      (Res X.C.N (1 + Nat.log 2 X.C.N * K') X.NodeOK) := by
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
  · refine cst_pure' ⟨fun l hl => ?_, fun g hg => (by cases hg)⟩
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
  have : h * (3 + (2 * lg X.C.N + 2) + facA (lg X.C.N) h) ≤
      h' * (3 + (2 * lg X.C.N + 2) + facA (lg X.C.N) h') := Nat.mul_le_mul hh (by omega)
  omega

variable (X) in
/-- The count of one node with at most `T_m` trials (`cst_algNodeC`): the gate, non-skewness,
the checks against the ancestors, `E_q` and `T_try`, the sampler's setup, the trials, and six
units per entry of the factorizations of `C_ι, C_{ι′}`. -/
noncomputable def nodeU (Tm : ℕ) : ℕ :=
  4 + (X.C.P.J + 1) + (X.C.P.J + 2) * ((X.C.P.J + 1) * 4) + (12 * lg X.C.N + 34) +
    Tm * X.trialA (X.C.P.J + 1) + 6 * Nat.log 2 X.C.N

variable (X) in
/-- The `Factor` calls of one node: at most `T_m` trials, `J + 3` calls each. -/
noncomputable def nodeK (Tm : ℕ) : ℕ := Tm * (X.C.P.J + 3)

variable (X) in
/-- The space of one frame (in units). -/
noncomputable def nodeFr : ℕ := 12 * nodeCnt (Nat.log 2 X.C.N) (X.C.P.J / 2) + 80

theorem Sz.bits_nodeAcc (hS : X.Sz prim B V) (hX : X.Num) (hD : X.DescHyp) {ι : Side} {q : ℕ}
    (hq : X.C.P.B < q) (hqQ : q ≤ X.C.P.Q0) {a : NodeAccC}
    (h : X.NodeAccOK (X.C.P.sqrtHalf : ℤ) ι q a) : Sized.bits a ≤ 3 * V := by
  obtain ⟨hC, hc1, hc2⟩ := hD
  have hc : ∀ ι, X.vec ι ∈ X.C.Bt := fun ι => by cases ι; exacts [hc1, hc2]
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
    calc (X.C.d + 1) * (X.C.P.M + 6 * X.C.P.W + 1) * X.C.P.Q0 ^ X.C.d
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

end DescCtx

end IntegerFactorization
