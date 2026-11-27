import IntegerFactorization.ClassicalInputs
import IntegerFactorization.Model.Compile.ExecFacts
import IntegerFactorization.Model.Compile.StackLang

/-!
# Alphabet, stacks, encodings, invariant and `Sp` of the compiled machine

The definitions of `Model/Compile/Layout.lean` that the proofs of the subroutines depend on
(split off so that the kit files can import them). See `Layout.lean` for the overview.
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

end Compile

end IntegerFactorization.Model
