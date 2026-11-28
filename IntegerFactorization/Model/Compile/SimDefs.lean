import IntegerFactorization.Model.Compile.Layout

/-!
# The compiler `Prog → SM` (definitions)

Design note `docs/design/compile.md`, §6.

`compS` translates a statement structurally (`seq ↦ seq`, `ite ↦ ite`, `while ↦ while`,
`call ↦ call` between a prologue and an epilogue), using the subroutines of `Layout.lean` for
the atomic statements. `smProgram` adds the entry procedure: decode the input, call `main`, write
the output. (Split off from `Sim.lean` so that the per-constructor lemmas can import it.)
-/

namespace IntegerFactorization.Model

open SM

namespace Compile

variable (A : KTM)

/-! ### The chosen subroutines -/

noncomputable def evalCode (e : Expr) : Code A := (exists_evalCode A e).choose
noncomputable def storeScCode (x : ℕ) : Code A := (exists_storeScCode A x).choose
noncomputable def setArrCode (arr : ℕ) : Code A := (exists_setArrCode A arr).choose
noncomputable def pushArrCode (arr : ℕ) : Code A := (exists_pushArrCode A arr).choose
noncomputable def popArrCode (arr : ℕ) : Code A := (exists_popArrCode A arr).choose
noncomputable def clearArrCode (arr : ℕ) : Code A := (exists_clearArrCode A arr).choose
noncomputable def flagCode : Code A := (exists_flagCode A).choose
noncomputable def coinCode (x : ℕ) : Code A := (exists_coinCode A x).choose
noncomputable def callPreCode (args arrArgs : List ℕ) : Code A :=
  (exists_callPreCode A args arrArgs).choose
noncomputable def callPostCode (rets arrRets : List ℕ) : Code A :=
  (exists_callPostCode A rets arrRets).choose
noncomputable def initCode : Code A := (exists_initCode A).choose
noncomputable def outCode : Code A := (exists_outCode A).choose

variable {A}

noncomputable def primeCode (hA : AKSMachineSpec A) : Code A := (exists_primeCode A hA).choose

/-- Evaluate a condition into `flag 0`. -/
noncomputable def condCode (c : Expr) : Code A := .seq (evalCode A c) (flagCode A)

/-- A call of procedure `i` of a table of `n` procedures (a missing procedure is `skip`). -/
def callCode (n i : ℕ) : Code A := if i < n then .call i else .op id

/-- **The compiler.** `n` is the number of procedures of the program. -/
noncomputable def compS (hA : AKSMachineSpec A) (n : ℕ) : Stmt → Code A
  | .skip => .op id
  | .assign x e => .seq (evalCode A e) (storeScCode A x)
  | .set arr i e => .seq (evalCode A i) (.seq (evalCode A e) (setArrCode A arr))
  | .push arr e => .seq (evalCode A e) (pushArrCode A arr)
  | .pop arr => popArrCode A arr
  | .clear arr => clearArrCode A arr
  | .coin x => coinCode A x
  | .seq s t => .seq (compS hA n s) (compS hA n t)
  | .ite c s t => .seq (condCode c) (.ite (fun r => r.flag 0) (compS hA n s) (compS hA n t))
  | .while c s =>
      .seq (condCode c) (.while (fun r => r.flag 0) (.seq (compS hA n s) (condCode c)))
  | .call p args arrArgs rets arrRets =>
      .seq (callPreCode A args arrArgs) (.seq (callCode n p) (callPostCode A rets arrRets))
  | .primeTest x e => .seq (evalCode A e) (.seq (primeCode hA) (storeScCode A x))

/-- The procedure table of the compiled program: the compiled procedures of `p`, then the entry
procedure (index `p.procs.length`). -/
noncomputable def smProcs (hA : AKSMachineSpec A) (p : Prog) : List (Code A) :=
  p.procs.map (compS hA p.procs.length) ++
    [.seq (initCode A) (.seq (callCode p.procs.length p.main) (outCode A))]

/-- The compiled `SM` program. -/
noncomputable def smProgram (hA : AKSMachineSpec A) (p : Prog) : SM.Program where
  K := Stk A
  Γ := Sym A
  σ := Reg A
  procs := smProcs hA p
  main := p.procs.length
  kin := .inp
  inEnc := bitSym A
  kout := .out
  outDec := fun x => match x with
    | .o y => y
    | _ => .sep

/-- Statements simulated without recursion into `exec`. -/
def Atomic : Stmt → Prop
  | .seq _ _ | .ite _ _ _ | .while _ _ | .call _ _ _ _ _ => False
  | _ => True

end Compile

end IntegerFactorization.Model
