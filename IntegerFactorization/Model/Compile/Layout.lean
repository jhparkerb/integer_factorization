import IntegerFactorization.ClassicalInputs
import IntegerFactorization.Model.Compile.ExecFacts
import IntegerFactorization.Model.Compile.StackLang

/-!
# Stack layout of the compiled machine and its subroutines (skeleton)

Design note `docs/design/compile.md`, §4. Everything is parametrised by the AKS machine
`A : KTM` of classical input C8.

* **Stacks** (`Stk`): input, output, `L`/`R` (the frame tape: `R` holds the current frame with
  the head at its left end, `L` holds the saved frames of the callers, nearest first), `E` (the
  evaluation stack), four work stacks, and two stacks per tape of `A`.
* **Integers**: binary magnitude, least significant bit on top, closed by a sign symbol
  (`encInt`, `bitlen z + 1` cells). **Lists**: the entries, closed by `endL` (`encList`,
  `Frame.listSize` cells). **Frames**: scalars, then arrays, closed by `endF` (`encFrame`,
  `Frame.size + 1` cells).
* **Invariant** `RepE ctx fr es c`: `R` holds `fr`, `L` holds `ctx`, `E` holds the integers
  `es`, every other stack is empty. `Rep` is the case `es = []` (between statements).
* **Subroutines**: for each primitive, a statement asserting that `SM` code with the stated
  effect and cost exists (`exists_…`), and the code chosen from it (`…Code`). The costs are the
  charges of `Model/Prog.lean` up to a constant; this is where the correspondence of the cost
  model with the multitape machine is proved.
-/

namespace IntegerFactorization.Model

open SM

/-- `[p₁, e₁, p₂, e₂, …] ↦ p₁ # e₁ # p₂ # e₂ # ⋯` (the output convention of a factoring
program; `encodeFactorization` of `Statement.lean` has this shape). -/
def encodeOut (l : List ℤ) : List OutSym :=
  (l.map fun z => encodeNat z.toNat ++ [OutSym.sep]).flatten

namespace Compile

variable (A : KTM)

/-! ### Alphabet, stacks, register -/

/-- Stack symbols. -/
inductive Sym : Type
  /-- binary digits (also the encoding of input bits) -/
  | b0 | b1
  /-- end of a non-negative / negative integer -/
  | pos | neg
  /-- end of a list of integers; end of a frame -/
  | endL | endF
  /-- an output symbol (only on the output stack) -/
  | o (x : OutSym)
  /-- a tape cell of the AKS machine; the flag marks cell `0` of its tape -/
  | aks (g : A.Γ) (origin : Bool)

/-- Stacks. -/
inductive Stk : Type
  | inp | out
  /-- saved caller frames (left of the head) -/
  | L
  /-- the current frame (from the head rightwards) -/
  | R
  /-- evaluation stack -/
  | E
  /-- work stacks -/
  | W (i : Fin 4)
  /-- left and right halves of tape `i` of the AKS machine -/
  | aL (i : Fin A.k) | aR (i : Fin A.k)
  deriving DecidableEq

/-- The register: flags, two symbol buffers, and the state and scanned symbols of the AKS
machine. (Whoever writes the subroutines may add fields; only `flag 0`, the result of a
condition, and `q` are mentioned in the statements below.) -/
structure Reg : Type where
  flag : Fin 8 → Bool
  buf : Fin 2 → Option (Sym A)
  q : A.Q
  rd : Fin A.k → A.Γ

noncomputable instance : Fintype (Sym A) := by
  classical
  exact Fintype.ofSurjective
    (fun x : Fin 6 ⊕ Fin 3 ⊕ A.Γ × Bool => match x with
      | .inl 0 => Sym.b0 | .inl 1 => .b1 | .inl 2 => .pos | .inl 3 => .neg | .inl 4 => .endL
      | .inl 5 => .endF
      | .inr (.inl 0) => .o .zero | .inr (.inl 1) => .o .one | .inr (.inl 2) => .o .sep
      | .inr (.inr (g, b)) => .aks g b)
    (by
      rintro (_ | _ | _ | _ | _ | _ | ⟨_ | _ | _⟩ | ⟨g, b⟩)
      exacts [⟨.inl 0, rfl⟩, ⟨.inl 1, rfl⟩, ⟨.inl 2, rfl⟩, ⟨.inl 3, rfl⟩, ⟨.inl 4, rfl⟩,
        ⟨.inl 5, rfl⟩, ⟨.inr (.inl 0), rfl⟩, ⟨.inr (.inl 1), rfl⟩, ⟨.inr (.inl 2), rfl⟩,
        ⟨.inr (.inr (g, b)), rfl⟩])

noncomputable instance : Fintype (Stk A) := by
  classical
  exact Fintype.ofSurjective
    (fun x : Fin 5 ⊕ Fin 4 ⊕ Fin A.k ⊕ Fin A.k => match x with
      | .inl 0 => Stk.inp | .inl 1 => .out | .inl 2 => .L | .inl 3 => .R | .inl 4 => .E
      | .inr (.inl i) => .W i | .inr (.inr (.inl i)) => .aL i | .inr (.inr (.inr i)) => .aR i)
    (by
      rintro (_ | _ | _ | _ | _ | i | i | i)
      exacts [⟨.inl 0, rfl⟩, ⟨.inl 1, rfl⟩, ⟨.inl 2, rfl⟩, ⟨.inl 3, rfl⟩, ⟨.inl 4, rfl⟩,
        ⟨.inr (.inl i), rfl⟩, ⟨.inr (.inr (.inl i)), rfl⟩, ⟨.inr (.inr (.inr i)), rfl⟩])

noncomputable instance : Fintype (Reg A) := by
  classical
  exact Fintype.ofSurjective
    (fun x : (Fin 8 → Bool) × (Fin 2 → Option (Sym A)) × A.Q × (Fin A.k → A.Γ) =>
      (⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ : Reg A))
    (fun r => ⟨(r.flag, r.buf, r.q, r.rd), rfl⟩)

instance : Inhabited (Reg A) := ⟨⟨fun _ => false, fun _ => none, A.start, fun _ => default⟩⟩

/-- Code of the compiled machine. -/
abbrev Code := SM.Stmt (Stk A) (Sym A) (Reg A)

/-- Configurations of the compiled machine. -/
abbrev MCfg := SM.Cfg (Stk A) (Sym A) (Reg A)

/-! ### Encodings -/

/-- A bit as a stack symbol. -/
def bitSym (b : Bool) : Sym A := if b then .b1 else .b0

/-- An integer: magnitude in binary, least significant bit first, then the sign. -/
def encInt (z : ℤ) : List (Sym A) :=
  (Nat.bits z.natAbs).map (bitSym A) ++ [if z < 0 then .neg else .pos]

/-- A list of integers. -/
def encList (l : List ℤ) : List (Sym A) := (l.map (encInt A)).flatten ++ [.endL]

/-- A frame: the scalars, then each array. -/
def encFrame (fr : Frame) : List (Sym A) :=
  encList A fr.sc ++ (fr.ar.map (encList A)).flatten ++ [.endF]

theorem length_encInt (z : ℤ) : (encInt A z).length = bitlen z + 1 := by
  simp [encInt, bitlen, Nat.size_eq_bits_len]

/-- The encoding of a list has exactly `Frame.listSize` cells. -/
theorem length_encList (l : List ℤ) : (encList A l).length = Frame.listSize l := by
  unfold encList Frame.listSize
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      List.sum_cons, length_encInt] at ih ⊢
    omega

/-- The encoding of a frame has exactly `Frame.size + 1` cells. -/
theorem length_encFrame (fr : Frame) : (encFrame A fr).length = fr.size + 1 := by
  have h : ∀ L : List (List ℤ),
      ((L.map (encList A)).flatten).length = (L.map Frame.listSize).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih => simp [length_encList, ih]
  unfold encFrame Frame.size
  simp only [List.length_append, length_encList, h, List.length_cons, List.length_nil]

/-! ### The invariant -/

/-- `R` holds the frame `fr`, `L` holds `ctx` (the saved frames of the callers), `E` holds the
integers `es` (top first), all other stacks are empty. -/
def RepE (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A) : Prop :=
  c.stk .R = encFrame A fr ∧ c.stk .L = ctx ∧ c.stk .E = (es.map (encInt A)).flatten ∧
  (∀ i, c.stk (.W i) = []) ∧ (∀ i, c.stk (.aL i) = [] ∧ c.stk (.aR i) = []) ∧
  c.stk .out = [] ∧ c.stk .inp = []

/-- The invariant between statements: `RepE` with an empty evaluation stack. -/
def Rep (ctx : List (Sym A)) (fr : Frame) (c : MCfg A) : Prop := RepE A ctx fr [] c

/-- Coin-free, call-free specification of a piece of code from one configuration: it halts in a
configuration satisfying `Q` within time `T` and space `S`, for every procedure table and coin
sequence, without reading coins. -/
def Sp (code : Code A) (c : MCfg A) (Q : MCfg A → Prop) (T S : ℕ) : Prop :=
  ∀ (procs : List (Code A)) (ω : ℕ → Bool) (pos : ℕ),
    ∃ c' t s, Run procs ω code c pos c' pos t s ∧ Q c' ∧ t ≤ T ∧ s ≤ S

/-! ### Arithmetic on the evaluation stack -/

/-- The binary operations of `Expr`. -/
inductive BinOp
  | add | sub | mul | div | mod | lt | eq

/-- Value of a binary operation (as in `evalE`). -/
def BinOp.eval : BinOp → ℤ → ℤ → ℤ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .lt, a, b => if a < b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0

/-- Charge of a binary operation on operands of `la` and `lb` bits (as in `costE`). -/
def BinOp.cost : BinOp → ℕ → ℕ → ℕ
  | .add, la, lb | .sub, la, lb | .lt, la, lb | .eq, la, lb => linCost la lb
  | .mul, la, lb => mulCost la lb
  | .div, la, lb | .mod, la, lb => divCost la lb

/-- **Schoolbook arithmetic.** Each binary operation replaces the two top entries `b`, `a` of
the evaluation stack by `a ∘ b`, in time `O(BinOp.cost)` and `O(|a| + |b|)` extra space:
ripple-carry addition/subtraction/comparison in one pass; shift-and-add multiplication
(`|b|` additions of `|a| + 1` cells at a moving offset); restoring long division that first
loads the top `|b| - 1` bits of `a` and then produces one quotient bit per `O(|b|)` steps. -/
theorem exists_binopCode (op : BinOp) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (a b : ℤ) (c : MCfg A),
      RepE A ctx fr (b :: a :: es) c →
      Sp A code c (RepE A ctx fr (op.eval a b :: es))
        (C * op.cost (bitlen a) (bitlen b)) (c.size + C * (bitlen a + bitlen b + 1)) := by
  sorry

/-! ### Reading the frame -/

/-- Push a constant. -/
theorem exists_constCode (z : ℤ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
      Sp A code c (RepE A ctx fr (z :: es)) C (c.size + C) := by
  sorry

/-- Push scalar `x`: one pass over the frame (the seek charge) and back. -/
theorem exists_varCode (x : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
      Sp A code c (RepE A ctx fr (fr.getSc x :: es))
        (C * (fr.size + 1)) (c.size + C * (fr.size + 1)) := by
  sorry

/-- Replace the index `i` on top of the evaluation stack by entry `i` of array `arr`: one pass
over the frame, counting down a copy of `i` (amortised `O(1)` per entry passed). -/
theorem exists_getCode (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (i : ℤ) (c : MCfg A),
      RepE A ctx fr (i :: es) c →
      Sp A code c (RepE A ctx fr ((fr.getAr arr).getD i.toNat 0 :: es))
        (C * (fr.size + bitlen i + 1)) (c.size + C * (fr.size + bitlen i + 1)) := by
  sorry

/-- Push the length of array `arr`: one pass over the frame with a binary counter. -/
theorem exists_lenCode (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
      Sp A code c (RepE A ctx fr (((fr.getAr arr).length : ℤ) :: es))
        (C * (fr.size + 1)) (c.size + C * (fr.size + 1)) := by
  sorry

/-- **Expressions.** Evaluation of `e` pushes its value, in time `O(fr.size + 1 + costE fr e)`
(one seek per leaf, and the number of leaves is a constant of the program) and `O(fr.size + 1)`
extra space (`exists_bitlen_evalE_le`). Induction on `e` from the four lemmas above and
`exists_binopCode`. -/
theorem exists_evalCode (e : Expr) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (c : MCfg A), RepE A ctx fr es c →
      Sp A code c (RepE A ctx fr (evalE fr e :: es))
        (C * (fr.size + 1 + costE fr e)) (c.size + C * (fr.size + 1)) := by
  sorry

/-! ### Writing the frame -/

/-- Pop the value `v` and store it in scalar `x` (padding the scalars with zeros up to `x`; the
padding is at most the constant `x`). The frame is rewritten in one pass. -/
theorem exists_storeScCode (x : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (v : ℤ) (c : MCfg A), RepE A ctx fr [v] c →
      Sp A code c (Rep A ctx (fr.setSc x v))
        (C * (fr.size + bitlen v + 1)) (ctx.length + C * (fr.size + bitlen v + 1)) := by
  sorry

/-- `set`: pop the value `v` and the index `i`, and store `v` at index `i` of array `arr`,
padding with zeros; each padding cell costs one unit (the padding charge of `exec`). -/
theorem exists_setArrCode (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (v i : ℤ) (c : MCfg A), RepE A ctx fr [v, i] c →
      Sp A code c (Rep A ctx (fr.setAr arr (setPad (fr.getAr arr) i.toNat v 0)))
        (C * (fr.size + bitlen i + bitlen v + (i.toNat + 1 - (fr.getAr arr).length) + 1))
        (ctx.length +
          C * (fr.size + bitlen i + bitlen v + (i.toNat + 1 - (fr.getAr arr).length) + 1)) := by
  sorry

/-- `push`: pop the value `v` and append it to array `arr`. -/
theorem exists_pushArrCode (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (v : ℤ) (c : MCfg A), RepE A ctx fr [v] c →
      Sp A code c (Rep A ctx (fr.setAr arr (fr.getAr arr ++ [v])))
        (C * (fr.size + bitlen v + 1)) (ctx.length + C * (fr.size + bitlen v + 1)) := by
  sorry

/-- `pop`: drop the last entry of array `arr`. -/
theorem exists_popArrCode (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (c : MCfg A), Rep A ctx fr c →
      Sp A code c (Rep A ctx (fr.setAr arr (fr.getAr arr).dropLast))
        (C * (fr.size + 1)) (ctx.length + C * (fr.size + 1)) := by
  sorry

/-- `clear`: empty array `arr`. -/
theorem exists_clearArrCode (arr : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (c : MCfg A), Rep A ctx fr c →
      Sp A code c (Rep A ctx (fr.setAr arr []))
        (C * (fr.size + 1)) (ctx.length + C * (fr.size + 1)) := by
  sorry

/-- Pop the value of a condition into `flag 0`. -/
theorem exists_flagCode : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (v : ℤ) (c : MCfg A), RepE A ctx fr [v] c →
      Sp A code c (fun c' => Rep A ctx fr c' ∧ c'.reg.flag 0 = decide (v ≠ 0))
        (C * (bitlen v + 1)) c.size := by
  sorry

/-- `coin x`: read one coin and store it in scalar `x`. This is the only code that reads a
coin, and it reads exactly one. -/
theorem exists_coinCode (x : ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (procs : List (Code A)) (ω : ℕ → Bool) (pos : ℕ) (ctx : List (Sym A)) (fr : Frame)
      (c : MCfg A), Rep A ctx fr c →
      ∃ c' t s, Run procs ω code c pos c' (pos + 1) t s ∧
        Rep A ctx (fr.setSc x (if ω pos then 1 else 0)) c' ∧
        t ≤ C * (fr.size + 1) ∧ s ≤ ctx.length + C * (fr.size + 1) := by
  sorry

/-! ### Calls -/

/-- Before a call: build the callee frame from the arguments (one seek per argument, plus the
size of what is copied), move the caller frame onto `L`, and install the callee frame on `R`. -/
theorem exists_callPreCode (args arrArgs : List ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (c : MCfg A), Rep A ctx fr c →
      Sp A code c (Rep A ((encFrame A fr).reverse ++ ctx) (calleeFrame fr args arrArgs))
        (C * (fr.size + (calleeFrame fr args arrArgs).size + 1))
        (ctx.length + C * (fr.size + (calleeFrame fr args arrArgs).size + 1)) := by
  sorry

/-- After a call: extract the results from the callee's final frame `ofr`, discard it, move the
caller frame back from `L`, and store the results. -/
theorem exists_callPostCode (rets arrRets : List ℕ) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr ofr : Frame) (c : MCfg A),
      Rep A ((encFrame A fr).reverse ++ ctx) ofr c →
      Sp A code c (Rep A ctx (retFrame fr ofr rets arrRets))
        (C * (fr.size + ofr.size + 1)) (ctx.length + C * (fr.size + ofr.size + 1)) := by
  sorry

/-! ### The AKS machine as a subroutine: one tape is two stacks -/

/-- The tape symbol stored in a stack cell. -/
def symG : Sym A → A.Γ
  | .aks g _ => g
  | _ => default

/-- Stacks `aL i`, `aR i` represent tape `i` of the `KTM` configuration `kc`: `aR i` holds the
cells from the head rightwards, `aL i` the cells to the left of the head (nearest first), cells
beyond the stacks are blank, the cell with index `0` carries the origin mark; the register
holds the state. -/
def TapesRep (kc : A.Cfg) (c : MCfg A) : Prop :=
  c.reg.q = kc.q ∧ ∀ i : Fin A.k,
    (∀ j : ℕ, ((c.stk (.aR i))[j]?.map (symG A)).getD default = kc.tape i (kc.head i + j)) ∧
    (∀ j : ℕ, ((c.stk (.aL i))[j]?.map (symG A)).getD default = kc.tape i (kc.head i - 1 - j)) ∧
    (∀ j : ℕ, ∀ x, (c.stk (.aR i))[j]? = some x → ∃ g, x = .aks g (decide (kc.head i + j = 0))) ∧
    (∀ j : ℕ, ∀ x, (c.stk (.aL i))[j]? = some x →
      ∃ g, x = .aks g (decide (kc.head i - 1 - j = 0)))

/-- **`KTM` → `SM` embedding (one tape = two stacks).** There is code that runs the machine `A`
(fed the constant coin `false`) from a representation of its initial configuration until it
halts: `O(1)` stack operations per transition (pop the `k` scanned cells, apply `δ`, push the
written cells, shift one cell between the two halves of each tape that moves, creating a blank
at a stack bottom), so time `O(t + 1)` and extra space `O(S_A + 1)`. The other stacks are not
touched. -/
theorem exists_ktmCode : ∃ (code : Code A) (C : ℕ),
    ∀ (n t : ℕ) (c : MCfg A), A.Halted (A.cfg n (fun _ => false) t) →
      TapesRep A (A.initCfg n) c →
      ∀ (procs : List (Code A)) (ω : ℕ → Bool) (pos : ℕ),
        ∃ c' T S, Run procs ω code c pos c' pos T S ∧
          TapesRep A (A.cfg n (fun _ => false) t) c' ∧
          (∀ k, (∀ i, k ≠ .aL i ∧ k ≠ .aR i) → c'.stk k = c.stk k) ∧
          T ≤ C * (t + 1) ∧
          (S : ℕ∞) ≤ c.size + C * (A.space n (fun _ => false) + 1) := by
  sorry

/-- The charge of `primeTest` dominates the cost of the AKS machine of classical input C8
(`AKSMachineSpec`: `C · (log₂ n)^11 + C` transitions, `C · (log₂ n)^7 + C` cells), since
`log₂ n ≤ bitlen n`. -/
theorem logb_le_bitlen (n : ℕ) (hn : 2 ≤ n) : Real.logb 2 n ≤ (bitlen (n : ℤ) : ℝ) := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_natCast]
  have h := Nat.lt_size_self n
  have : bitlen (n : ℤ) = Nat.size n := by simp [bitlen]
  rw [this]
  exact_mod_cast h.le

/-- **`primeTest`.** Replace the top `v` of the evaluation stack by `1` if `v` is a prime and
`0` otherwise, at the charge of `exec`: time `O((bitlen v + 1)^11)`, extra space
`O((bitlen v + 1)^7)`. For `v < 2` the answer is immediate. Otherwise: write `v` most significant
bit first on the input tape of `A` (stack `aR kin`, origin mark on the first cell), run
`exists_ktmCode`, walk the output tape back to the origin mark and read the answer
(`KTM.Outputs`), then empty the tape stacks (their total length is at most the running time of
`A`). The bounds are `AKSMachineSpec` with `logb 2 v ≤ bitlen v`. -/
theorem exists_primeCode (hA : AKSMachineSpec A) : ∃ (code : Code A) (C : ℕ),
    ∀ (ctx : List (Sym A)) (fr : Frame) (es : List ℤ) (v : ℤ) (c : MCfg A),
      RepE A ctx fr (v :: es) c →
      Sp A code c (RepE A ctx fr ((if v.toNat.Prime ∧ 0 ≤ v then 1 else 0) :: es))
        (C * (bitlen v + 1) ^ 11) (c.size + C * (bitlen v + 1) ^ 7) := by
  sorry

/-! ### Input and output -/

/-- **Input-decode phase.** From the initial configuration (the bits of `N` on `inp`, least
significant on top) build the main frame `⟨[N], []⟩` on `R`, in `O(|N| + 1)` time and space.
This is the `|N|` term of `compile`. -/
theorem exists_initCode : ∃ (code : Code A) (C : ℕ),
    ∀ (N : ℕ) (c : MCfg A),
      c.stk = (fun k => if k = .inp then (Nat.bits N).map (bitSym A) else []) →
      Sp A code c (Rep A [] ⟨[(N : ℤ)], []⟩) (C * (Nat.size N + 1)) (C * (Nat.size N + 1)) := by
  sorry

/-- **Output phase.** Write `encodeOut` of array `0` of the final main frame on the output
stack (first symbol on top), in `O(fr.size + 1)` time and space. -/
theorem exists_outCode : ∃ (code : Code A) (C : ℕ),
    ∀ (fr : Frame) (c : MCfg A), Rep A [] fr c →
      Sp A code c (fun c' => c'.stk .out = (encodeOut (fr.getAr 0)).map Sym.o)
        (C * (fr.size + 1)) (C * (fr.size + 1)) := by
  sorry

end Compile

end IntegerFactorization.Model
