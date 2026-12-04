import IntegerFactorization

/-!
Glue audit: the work `Factor` does outside its charges.

A cost is charged only where the code says so: a `Comp.charge` (a `StatedStepCosts` field or a
named `(ln N)^{O(1)}` charge), a `DetCost.run` of a §2.1 primitive, a coin, a sampler. Anything a
Lean term computes elsewhere (the value of a `Comp.pure`, the test of an `if`, an argument passed
to the next call) is free. This audit walks every definition the code of `Factor` reaches and
fails on any computation outside a charge that is not on the allowlist below, where each entry
carries its justification (a `docs/costs.md` row, a paper page or a theorem).

Walk. From the roots (`Factor`, and `prim.sqrtC`, which `Factor` runs in the normal form
`Phase.sqrtChargeC`), each project definition reached in a data position is walked: its body
(the right side of `f.eq_def` for a recursive definition), with `let`s inlined. Proofs, types,
prices (terms of type `ℕ∞`, `ℝ≥0∞` or `StatedCost _ _`), implicit arguments and instance
arguments are skipped, except instances of `Decidable _`, which are the free test of an `if` and
are walked. An argument at a *ghost parameter* of a callee (one with no data occurrence: unused,
or only setting a price, a type or a proof) is not walked: the algorithm never computes it.

Classification of each constant `c` reached at site `s` (the definition being walked):
* kernel (`Comp.pure`, `bind`, `seqWith`, `coin`, `charge`, `iterate`, `diverge`, `race`,
  `DetCost.run`, `DetCost.runSpec` (the same charge, returning the value with `v = v`),
  `DetPrim.run`): trusted (item 3's review), not walked. A raw lambda over the
  coin tape, a cost rule (a term of type `… → Cost` or `Cost`), or a `DetCost.mk`/`DetPrim.mk`
  built in a site is a **K-finding**;
* charged: the value argument of `Comp.charge`, or an argument in a *charged parameter* of a
  charge wrapper (a parameter every data occurrence of which is the whole charged value or a
  direct `Prod.mk` component of it; inferred). Charged values are not audited; each one is a
  **ledger** line, which must be allowlisted with its `docs/costs.md` §B or §C row;
* a project definition returning `Comp`: walked as a site of its own;
* a project definition not returning `Comp` (a helper): walked; if every op in it is free
  (base list, constructors, projections, matchers, free helpers) it is *free-closed* and counts
  as free; otherwise (`s`, `c`) is a finding;
* base-free: literals, constructors, non-class structure projections, matchers, `casesOn`, and
  the ops of `baseFree` (each class with its `docs/costs.md` §A row); in the list argument of
  `Comp.iterate` also the loop-index builders `loopIndexFree`;
* oracle: a `Decidable` instance by `Classical.propDecidable`, `Classical.dec`,
  `Classical.decPred`, `Classical.decEq`, or a use of `Classical.choose`, `Exists.choose`,
  `Classical.epsilon`, also inside a helper; allowlisted only with a theorem;
* anything else: a finding (`s`, op), the op named by its head constant (class methods and casts
  also by the head of their result type, `HAdd.hAdd@Nat`).

A `stored` entry covers the reads of a quantity stored with the Definition 2.7 record; it is
checked against `Params.storedBits` (`storedOk`). A `setupStored` entry covers the reads of the
coefficient data Step 1 computes and stores with the setup; it is checked against
`Setup.storedBits` (`setupStoredOk`, with its self-test). A field read of a record held across a
bind (`Params`, `Setup`, `PolyCtx`, `NodeOut`, `TreeOut`) whose `Sized` instance does not count
the field is a finding `uncounted` (`countedMap`, with its self-test plant P10). Each `race`'s
background thread must read no coins (item 3, R1-10): a K-finding otherwise.

A `knownDefect` entry covers a finding that is a v0 defect, work the paper charges and `Factor` does
free, whose fix the owner deferred. Its reason names the class (`v0 defect V-B` …) and cites the
class's section of `docs/known-defects.md` (`docs/known-defects.md#v-b`), which describes the
defect, its sites and its fix. Known defects are counted and listed apart from the allowed findings,
as a warning, on every run; a known-defect entry that covers nothing is stale like any other entry.

The audit fails on a finding, K-finding, oracle or ledger line that no entry covers, on an entry
that covers nothing (stale), on a `stored` or `setupStored` entry that is not stored, on a reason
that cites no `docs/costs.md` row or PDF page (for a known defect: that names no class, or cites
no anchor of `docs/known-defects.md`, or one of another class), on a missing root and on zero
sites walked. It prints the ledger, the free-closed helpers, every allowed
finding with its reason and every known defect with its class.

Known blind spots:
* data inside types and implicit arguments is treated as ghost (`DetCost.run`'s `{v}` is fixed
  by the `Primitives` field type, item 3's trusted base);
* ops inside charged values are not audited; the ledger is their review point;
* space is not audited beyond the kernel rule;
* each library function is one op, with no cost model; the allowlist reason carries that
  judgement.

Run with `scripts/status.sh` (or `lake env lean scripts/GlueAudit.lean`).
-/

open Lean Meta Elab Command

namespace GlueAudit

/-! ### Findings and the allowlist -/

/-- What a finding is: an op outside the base list, a kernel-level construction, a classical
oracle, or a charged value (a ledger line). -/
inductive Kind where
  | op | kernel | oracle | ledger
  deriving BEq, Hashable, Repr, Inhabited

instance : ToString Kind where
  toString
    | .op => "op"
    | .kernel => "K"
    | .oracle => "oracle"
    | .ledger => "ledger"

/-- One finding: at site `site`, the op `op` of kind `kind`. -/
structure Finding where
  site : Name
  op : String
  kind : Kind
  deriving BEq, Hashable, Inhabited

/-- The sites an `allow` entry covers. -/
inductive Sites where
  | all
  | only (l : List Name)

/-- An allowlist entry. `reason` must cite a `docs/costs.md` row (`costs.md §A`, `§B`, `§C`) or
a paper page (`PDF p.`); `oracle` entries also name a theorem, which must exist. -/
inductive Entry where
  /-- The op `op` at `sites` (`.all` only for a `docs/costs.md` §A class). -/
  | allow (op : String) (sites : Sites) (reason : String)
  /-- The charged value whose head is `value` at `site`. -/
  | ledger (site : Name) (value : String) (reason : String)
  /-- A kernel-level construction `what` at `site`. -/
  | kernel (site : Name) (what : String) (reason : String)
  /-- The classical decision `op` at `site`, justified by the theorem `thm`. -/
  | oracle (site : Name) (op : String) (thm : Name) (reason : String)
  /-- The helper `h`, a quantity stored with the Definition 2.7 record, at every site (op or
  oracle findings): it must be one of the stored quantities `Params.storedBits` counts, or be
  built from them by projections alone (`storedOk`). -/
  | stored (h : Name) (reason : String)
  /-- The helper `h`, a reader of the coefficient data Step 1 stores with the setup (`c⁽ι⁾` and
  the coefficients of `f̃_ι`), at every site (op or oracle findings): it must be one of the
  quantities `Setup.storedBits` counts, or be built from them by projections, matches, index
  arithmetic and helpers of the same kind alone (`setupStoredOk`). -/
  | setupStored (h : Name) (reason : String)
  /-- The op `op` at `sites` (op or oracle findings): a v0 defect found by this audit whose fix the
  owner deferred. It is counted and listed apart from the allowed findings. Its reason names the
  defect's class (`v0 defect V-X`) and cites its section `docs/known-defects.md#v-x`. -/
  | knownDefect (op : String) (sites : List Name) (reason : String)

/-- The op key of a constant. -/
def op (c : Name) : String := toString c

/-- The op key of a class method or cast `c` whose result type has head `ty`. -/
def opAt (c ty : Name) : String := s!"{c}@{ty}"

/-! ### The walker -/

/-- The result of a walk. -/
structure Result where
  findings : Array Finding := #[]
  sites : Nat := 0
  helpersFree : Array Name := #[]
  wrappers : Array Name := #[]
  coinReaders : Array Name := #[]
  deriving Inhabited

open IntegerFactorization in
/-- The trusted combinators of the cost model (item 3's review). They are not walked; their
arguments are. -/
def kernelNames : List Name :=
  [``Comp.pure, ``Comp.bind, ``Comp.seqWith, ``Comp.coin, ``Comp.charge, ``Comp.iterate,
    ``Comp.diverge, ``race, ``DetCost.run, ``DetCost.runSpec, ``DetPrim.run]

open IntegerFactorization in
/-- Constructors that build a cost by hand: a K-finding wherever a site builds one. -/
def costCtors : List Name := [``DetCost.mk, ``DetPrim.mk, ``Cost.mk, ``StatedCost.mk]

open IntegerFactorization in
/-- The steps that read coins: the coin and the §2.1 samplers. -/
def coinReads : List Name :=
  [``Comp.coin, ``Primitives.uniformCapped, ``Primitives.bernoulli, ``Primitives.irredF3]

/-- Classical decisions and choices. -/
def oracleNames : List Name :=
  [``Classical.propDecidable, ``Classical.dec, ``Classical.decPred, ``Classical.decRel,
    ``Classical.decEq, ``Classical.choose, ``Exists.choose, ``Classical.epsilon,
    ``Classical.indefiniteDescription, ``Classical.choice]

/-- The base list: ops the paper never charges (`docs/costs.md` §A), each with its class. -/
def baseFree : List (String × String) :=
  let cmp := "comparison, equality or zero test (costs.md §A)"
  let bool := "Boolean connective on single bits (costs.md §A)"
  let rep := "representation change ℕ ↔ ℤ (costs.md §A)"
  [(op ``ite, cmp), (op ``dite, cmp), (op ``cond, cmp), (opAt ``Decidable.decide ``Bool, cmp),
    (op ``Nat.decLt, cmp), (op ``Nat.decLe, cmp), (op ``Nat.decEq, cmp),
    (op ``instDecidableEqNat, cmp), (op ``Int.decLt, cmp), (op ``Int.decLe, cmp),
    (op ``Int.decEq, cmp), (op ``Int.instDecidableEq, cmp), (op ``instDecidableEqBool, cmp),
    (op ``Bool.decEq, cmp),
    (op ``instDecidableAnd, bool), (op ``instDecidableOr, bool), (op ``instDecidableNot, bool),
    (op ``instDecidableIff, bool), (op ``Bool.and, bool), (op ``Bool.or, bool),
    (op ``Bool.not, bool), (op ``and, bool), (op ``or, bool), (op ``not, bool),
    (op ``instDecidableTrue, bool), (op ``instDecidableFalse, bool),
    (opAt ``Neg.neg ``Int, "negation (costs.md §A)"),
    (opAt ``Nat.cast ``Int, rep), (op ``Int.toNat, rep), (op ``Int.natAbs, rep),
    (op ``Int.ofNat, rep)]

/-- Loop-index builders, free only as the list argument of `Comp.iterate` (the loop control row
of `docs/costs.md` §A). -/
def loopIndexFree : List String :=
  [op ``List.replicate, op ``List.range, op ``List.range', op ``List.finRange, op ``List.tails]

/-- Whether `n` is project code: declared under `IntegerFactorization`, or in this file. -/
def isProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`IntegerFactorization).isPrefixOf (env.header.moduleNames[i.toNat]!)
  | none => true

/-- Whether `c`'s type ends in `Comp _`. -/
def isCompDef (c : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? c | return false
  forallTelescope ci.type fun _ r => pure (r.getAppFn.isConstOf ``IntegerFactorization.Comp)

/-- The number of leading binders of `c`'s type (not unfolding `Comp`). -/
def arity (c : Name) : MetaM Nat := do
  let some ci := (← getEnv).find? c | return 0
  forallTelescope ci.type fun xs _ => pure xs.size

/-- The body of `c`: the right side of `c.eq_def` (which keeps `match` readable for a recursive
definition) or its value, with `let`s inlined, as a lambda over its parameters. -/
def bodyOf (c : Name) : MetaM (Option Expr) := do
  let some ci := (← getEnv).find? c | return none
  let eq? ← try getUnfoldEqnFor? c (nonRec := true) catch _ => pure none
  match eq? with
  | some eqn =>
    let t ← inferType (← mkConstWithLevelParams eqn)
    forallTelescope t fun xs eqT => do
      let some (_, _, rhs) := eqT.eq? | return ci.value?
      return some (← zetaReduce (← mkLambdaFVars xs rhs))
  | none => match ci.value? with
    | some v => return some (← zetaReduce v)
    | none => return none

/-- Whether a type is a price (`ℕ∞`, `ℝ≥0∞`, a `StatedCost`), possibly under binders. -/
def isPriceTy (t : Expr) : MetaM Bool :=
  forallTelescope t fun _ r => do
    let r ← instantiateMVars r
    return r.isConstOf ``ENat || r.isConstOf ``ENNReal ||
      r.getAppFn.isConstOf ``IntegerFactorization.StatedCost

/-- Whether a type is a cost (`Cost`), possibly under binders: a cost rule. -/
def isCostTy (t : Expr) : MetaM Bool :=
  forallTelescope t fun _ r => return (← instantiateMVars r).isConstOf ``IntegerFactorization.Cost

/-- Whether `e` is ghost for the audit: a proof, a type or a price. -/
def skipE (e : Expr) : MetaM Bool := do
  try
    if (← isProof e) then return true
    if (← isTypeFormer e) then return true
    return (← isPriceTy (← inferType e))
  catch _ => return true

/-- Whether `a` is a `Decidable _` instance (possibly under binders). -/
def isDecInst (a : Expr) : MetaM Bool := do
  try
    let t ← inferType a
    forallTelescopeReducing t fun _ r => do
      let r ← whnfR r
      return r.getAppFn.isConstOf ``Decidable
  catch _ => return false

/-- The binder infos of `f`'s first `n` parameters. -/
def binderInfos (f : Expr) (n : Nat) : MetaM (Array BinderInfo) := do
  try
    let fi ← getFunInfoNArgs f n
    return fi.paramInfo.map (·.binderInfo)
  catch _ => return #[]

/-- Whether the argument at position `i` (binder info `bi`) is data to walk: explicit arguments
and `Decidable` instances. -/
def isDataArg (bis : Array BinderInfo) (i : Nat) (a : Expr) : MetaM Bool := do
  match bis[i]? with
  | some .instImplicit => isDecInst a
  | some .implicit | some .strictImplicit => return false
  | _ => return true

/-- The op key of `c` applied in `e`: the name, and for a class method or cast the head of the
result type. -/
def opKey (c : Name) (e : Expr) : MetaM String := do
  let isCls := (← getProjectionFnInfo? c).any (·.fromClass)
  if isCls || c == ``Nat.cast || c == ``Int.cast then
    try
      let t ← forallTelescope (← inferType e) fun _ r => pure r
      return opAt c ((← whnfR t).getAppFn.constName?.getD `other)
    catch _ => return op c
  return op c

/-- The role of a parameter of a callee (`paramRoles`). -/
inductive Role where
  | data | charged | ghost
  deriving BEq, Inhabited

/-- Walker state. -/
structure St where
  todo : Array Name := #[]
  seen : NameSet := {}
  findings : Std.HashSet Finding := {}
  /-- (site, helper) edges. -/
  helperEdges : Std.HashSet (Name × Name) := {}
  /-- (site, Comp callee) edges. -/
  compEdges : Std.HashSet (Name × Name) := {}
  compSites : NameSet := {}
  /-- Sites that read coins directly. -/
  coinSites : NameSet := {}
  /-- (site, background thread head) of every `race`. -/
  races : Array (Name × Name) := #[]
  /-- Memo of the charged parameters of each callee. -/
  charged : NameMap (Array Role) := {}
  wrappers : NameSet := {}
  loop : Bool := false
  /-- For each record held across a bind, the projections its `Sized` instance counts
  (`countedMap`). -/
  counted : NameMap NameSet := {}

abbrev M := StateRefT St MetaM

/-- The constants the definition `n` uses directly (no unfolding of helpers). -/
def usedBy (n : Name) : MetaM NameSet := do
  let some ci := (← getEnv).find? n | throwError "counted check: {n} not found"
  return ci.value!.getUsedConstantsAsSet

/-- The `Sized` instance of the type `t`, by instance search. -/
def sizedInst (t : Expr) : MetaM Name := do
  let i ← synthInstance (mkApp (mkConst ``IntegerFactorization.Sized) t)
  let some n := i.getAppFn.constName? | throwError "counted check: no named Sized {t}"
  return n

open IntegerFactorization in
/-- **The records held across a bind and what their `Sized` instances count.** A value a later
step reads is held across the bind that passes it, and the bind's space counts it by its `Sized`
instance; a field of a record whose instance does not count it would be held free. For each record
type with its own `Sized` instance whose fields `Factor`'s run reads (`Params`, `Setup`,
`NodeOut`, `TreeOut`), the projections that instance (or the `storedBits` it is) uses directly;
`PolyCtx`, the context a setup holds, by `Setup.storedBits`, with `PolyCtx.P` the parameter
record, held and counted as `Params`. A non-class projection of one of these records whose
field is data (not a proof) and is not counted is a finding (`note`). -/
def countedMap : MetaM (NameMap NameSet) := do
  let p ← usedBy ``Params.storedBits
  let st ← usedBy ``Phase.Setup.storedBits
  let n ← usedBy (← sizedInst (mkConst ``NodeOut))
  let t ← usedBy (← sizedInst (mkConst ``TreeOut))
  return ({} : NameMap NameSet)
    |>.insert ``Params p |>.insert ``Phase.Setup st |>.insert ``PolyCtx (st.insert ``PolyCtx.P)
    |>.insert ``NodeOut n |>.insert ``TreeOut t

/-- Whether the projection `c` returns a proof. -/
def isProofField (c : Name) : MetaM Bool := do
  let ci ← getConstInfo c
  forallTelescopeReducing ci.type fun _ b => isProp b

def enqueue (c : Name) : M Unit := do
  unless (← get).seen.contains c do
    modify fun s => { s with seen := s.seen.insert c, todo := s.todo.push c }

def addFinding (site : Name) (o : String) (k : Kind) : M Unit :=
  modify fun s => { s with findings := s.findings.insert ⟨site, o, k⟩ }

/-- The key of a charged value: its head op (`opKey`; a pair by its components, a parameter as
`parameter`). -/
partial def valueKey (e : Expr) : MetaM String := do
  let e := e.consumeMData
  if e.isFVar then return "parameter"
  if e.isAppOfArity ``Prod.mk 4 then
    return s!"({← valueKey (e.getArg! 2)}, {← valueKey (e.getArg! 3)})"
  match e.getAppFn with
  | .const c _ => opKey c e
  | .lam .. => return "lambda"
  | _ => return "other"

mutual

/-- The roles of the arguments of the constant `c` applied to `n` arguments: `Comp.charge`'s
value is charged; a project `Comp` definition's from `paramRoles`; all others data. -/
partial def rolesAt (c : Name) (n : Nat) : M (Array Role) := do
  if c == ``IntegerFactorization.Comp.charge then
    return (List.range n).toArray.map fun i => if i == 3 then .charged else .data
  if isProject (← getEnv) c && (← isCompDef c) && !kernelNames.contains c then
    return ← paramRoles c
  return #[]

/-- The role of each parameter of the `Comp` definition `c`: `charged` if it occurs in data and
every data occurrence is a charged value (the value argument of `Comp.charge`, or a charged
parameter of another wrapper) or a direct `Prod.mk` component of one; `ghost` if it has no data
occurrence at all (it is unused, or only sets a price, a type or a proof), so the algorithm never
computes it; `data` otherwise. Memoised; a callee still being computed (recursion) has only
`data` parameters. -/
partial def paramRoles (c : Name) : M (Array Role) := do
  if let some r := (← get).charged.find? c then return r
  modify fun s => { s with charged := s.charged.insert c #[] }
  let some body ← bodyOf c | return #[]
  let n ← arity c
  let r ← lambdaBoundedTelescope body n fun xs b => do
    if xs.size < n then return #[]
    let ids := xs.map (·.fvarId!)
    let (_, (bad, good)) ← (occ ids b).run (Array.replicate n false, Array.replicate n false)
    return (List.range n).toArray.map fun i =>
      if bad[i]! then Role.data else if good[i]! then Role.charged else Role.ghost
  modify fun s => { s with charged := s.charged.insert c r }
  if r.any (· == .charged) then modify fun s => { s with wrappers := s.wrappers.insert c }
  return r

/-- Record the occurrences of the parameters `ids` in `e`: in `bad` those in data outside a
charged value, in `good` those that are a charged value. -/
partial def occ (ids : Array FVarId) (e : Expr) :
    StateT (Array Bool × Array Bool) M Unit := do
  match e with
  | .fvar x =>
    if let some i := ids.idxOf? x then modify fun (b, g) => (b.set! i true, g)
  | .mdata _ b => occ ids b
  | .lam n d b bi => withLocalDecl n bi d fun x => occ ids (b.instantiate1 x)
  | .letE n t v b _ => do occ ids v; withLetDecl n t v fun x => occ ids (b.instantiate1 x)
  | .proj _ _ s => occ ids s
  | .app .. =>
    if ← skipE e then return
    let f := e.getAppFn
    let args := e.getAppArgs
    let bis ← binderInfos f args.size
    let cp ← match f with
      | .const c _ => rolesAt c args.size
      | _ => pure #[]
    occ ids f
    for h : i in [0:args.size] do
      let a := args[i]
      match cp[i]?.getD .data with
      | .charged => occCharged ids a
      | .ghost => pure ()
      | .data => if ← isDataArg bis i a then occ ids a
  | _ => return

/-- `occ` on a charged value: a parameter, or a pair of charged values, is a charged occurrence. -/
partial def occCharged (ids : Array FVarId) (e : Expr) :
    StateT (Array Bool × Array Bool) M Unit := do
  let e := e.consumeMData
  if let .fvar x := e then
    if let some i := ids.idxOf? x then modify fun (b, g) => (b, g.set! i true)
  else if e.isAppOfArity ``Prod.mk 4 then
    occCharged ids (e.getArg! 2); occCharged ids (e.getArg! 3)
  else occ ids e

end

/-- Classify the constant `c`, the head of `e`, at `site`. -/
def note (site c : Name) (e : Expr) : M Unit := do
  let env ← getEnv
  if kernelNames.contains c then return
  if coinReads.contains c then
    modify fun s => { s with coinSites := s.coinSites.insert site }
  if costCtors.contains c then addFinding site (op c) .kernel; return
  if oracleNames.contains c then addFinding site (op c) .oracle; return
  if let some (.ctorInfo _) := env.find? c then return
  if let some pi ← getProjectionFnInfo? c then
    unless pi.fromClass do
      if let some cs := (← get).counted.find? pi.ctorName.getPrefix then
        unless cs.contains c || (← isProofField c) do addFinding site s!"uncounted {c}" .op
      return
  if (← isMatcher c) || isAuxRecursor env c || isCasesOnRecursor env c then return
  if isProject env c then
    match env.find? c with
    | some (.defnInfo _) | some (.opaqueInfo _) =>
      enqueue c
      if ← isCompDef c then
        modify fun s => { s with compEdges := s.compEdges.insert (site, c) }
      else
        modify fun s => { s with helperEdges := s.helperEdges.insert (site, c) }
    | _ => pure ()
    return
  let k ← opKey c e
  if k.startsWith "OfNat.ofNat" || k.startsWith "OfScientific.ofScientific" || c == ``Unit.unit then
    return
  if baseFree.any (·.1 == k) then return
  if (← get).loop && loopIndexFree.contains k then return
  addFinding site k .op

/-- Walk `e`, part of the body of `site`. -/
partial def walk (site : Name) (e : Expr) : M Unit := do
  match e with
  | .mdata _ b => walk site b
  | .lam n d b bi =>
    if d.isArrow && d.bindingDomain!.isConstOf ``Nat && d.bindingBody!.isConstOf ``Bool then
      addFinding site "raw coin-tape lambda" .kernel
    else withLocalDecl n bi d fun x => walk site (b.instantiate1 x)
  | .forallE .. | .lit _ | .fvar _ | .bvar _ | .sort _ | .mvar _ => return
  | .letE n t v b _ =>
    walk site v
    withLetDecl n t v fun x => walk site (b.instantiate1 x)
  | .proj _ _ s => walk site s
  | .app .. | .const .. =>
    try
      if ← isCostTy (← inferType e) then addFinding site "cost rule" .kernel; return
    catch _ => pure ()
    if ← skipE e then return
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const c _ =>
      note site c e
      let bis ← binderInfos f args.size
      let cp ← rolesAt c args.size
      if c == ``IntegerFactorization.race then
        if let some b := args[3]? then
          modify fun s => { s with races := s.races.push (site, b.getAppFn.constName?.getD `other) }
      for h : i in [0:args.size] do
        let a := args[i]
        match cp[i]?.getD .data with
        | .charged => addFinding site (← valueKey a) .ledger; continue
        | .ghost => continue
        | .data => pure ()
        unless ← isDataArg bis i a do continue
        if c == ``IntegerFactorization.Comp.iterate && i == 4 then
          let old := (← get).loop
          modify fun s => { s with loop := true }
          walk site a
          modify fun s => { s with loop := old }
          continue
        walk site a
    | .lam .. => walk site e.headBeta
    | _ =>
      walk site f
      for a in args do walk site a

/-- Walk the body of `c` (bound over its parameters). -/
def walkDecl (c : Name) : M Unit := do
  if ← isCompDef c then modify fun s => { s with compSites := s.compSites.insert c }
  let some body ← bodyOf c | return
  let n ← arity c
  lambdaBoundedTelescope body n fun _ b => walk c b

/-- Walk everything the code of `root` reaches, and close the helpers: a helper is free if its
own body has no finding and every helper it uses is free; a `Comp` site's use of a helper that
is not free is a finding (an oracle if an oracle is reached through it). -/
def walkRoot (roots : List Name) : MetaM Result := do
  let go : M Unit := do
    for root in roots do enqueue root
    while !(← get).todo.isEmpty do
      let c := (← get).todo.back!
      modify fun s => { s with todo := s.todo.pop }
      walkDecl c
  let ((), st) ← go.run { counted := ← countedMap }
  let isSite := fun n => st.compSites.contains n
  -- helpers: not free / oracle-tainted, by fixpoint
  let mut notFree : NameSet := {}
  let mut oracle : NameSet := {}
  for f in st.findings.toList do
    unless isSite f.site do
      notFree := notFree.insert f.site
      if f.kind == .oracle then oracle := oracle.insert f.site
  let mut changed := true
  while changed do
    changed := false
    for (s, h) in st.helperEdges.toList do
      if isSite s then continue
      if notFree.contains h && !notFree.contains s then
        notFree := notFree.insert s; changed := true
      if oracle.contains h && !oracle.contains s then
        oracle := oracle.insert s; changed := true
  let mut out : Array Finding := st.findings.toArray.filter fun f => isSite f.site
  for (s, h) in st.helperEdges.toList do
    if isSite s && notFree.contains h then
      out := out.push ⟨s, op h, if oracle.contains h then .oracle else .op⟩
  -- coin readers, closed over `Comp` calls; a race's background thread must read none
  let mut coins := st.coinSites
  changed := true
  while changed do
    changed := false
    for (s, c) in st.compEdges.toList do
      if coins.contains c && !coins.contains s then coins := coins.insert s; changed := true
  for (s, b) in st.races do
    if coins.contains b || !isSite b then
      out := out.push ⟨s, s!"race background {b} reads coins or is not a walked site", .kernel⟩
  let helpers := (st.seen.toArray.filter fun n => !isSite n && !notFree.contains n).qsort Name.lt
  return { findings := out, sites := st.compSites.size, helpersFree := helpers,
           wrappers := st.wrappers.toArray.qsort Name.lt,
           coinReaders := (coins.toArray.filter isSite).qsort Name.lt }

/-! ### Checking a result against an allowlist -/

/-- Whether `r` contains `k`. -/
def hasSub (r k : String) : Bool := (r.splitOn k).length > 1

/-- Whether a reason cites a `docs/costs.md` row or a paper page. -/
def reasonOk (r : String) : Bool :=
  ["costs.md §A", "costs.md §B", "costs.md §C", "PDF p."].any (hasSub r)

/-- The document that describes the known defects, class by class. -/
def knownDoc : System.FilePath := "docs/known-defects.md"

/-- The anchors of the known-defects document: the ids of its `<a id="…"></a>` tags. -/
def docAnchors (doc : String) : List String :=
  (doc.splitOn "<a id=\"").drop 1 |>.map fun t => (t.splitOn "\"").headD ""

/-- The anchor a reason cites: what follows `docs/known-defects.md#`, up to the first character
that is neither alphanumeric nor `-`. -/
def citedAnchor? (r : String) : Option String :=
  match r.splitOn "docs/known-defects.md#" with
  | [_, rest] => some (String.mk (rest.toList.takeWhile fun c => c.isAlphanum || c == '-'))
  | _ => none

/-- Whether a known-defect reason names its class and cites the class's section of the
known-defects document: the reason cites `docs/known-defects.md#v-x`, `v-x` is one of `anchors`,
and the reason names the class `v0 defect V-X`. -/
def knownReasonOk (anchors : List String) (r : String) : Bool :=
  match citedAnchor? r with
  | some a => anchors.contains a && hasSub r s!"v0 defect {a.toUpper}"
  | none => false

/-- Whether an entry is a known defect. -/
def Entry.isKnown : Entry → Bool
  | .knownDefect .. => true
  | _ => false

/-- The entries' covered (site, op, kind) triples, with `none` sites for `.all`. -/
def Entry.covers : Entry → Finding → Bool
  | .allow o .all _, f => f.kind == .op && f.op == o
  | .allow o (.only l) _, f => f.kind == .op && f.op == o && l.contains f.site
  | .ledger s v _, f => f.kind == .ledger && f.site == s && f.op == v
  | .kernel s w _, f => f.kind == .kernel && f.site == s && f.op == w
  | .oracle s o _ _, f => f.kind == .oracle && f.site == s && f.op == o
  | .stored h _, f => (f.kind == .op || f.kind == .oracle) && f.op == toString h
  | .setupStored h _, f => (f.kind == .op || f.kind == .oracle) && f.op == toString h
  | .knownDefect o l _, f => (f.kind == .op || f.kind == .oracle) && f.op == o && l.contains f.site

/-- The reason of an entry. -/
def Entry.reason : Entry → String
  | .allow _ _ r | .ledger _ _ r | .kernel _ _ r | .oracle _ _ _ r | .stored _ r
  | .setupStored _ r | .knownDefect _ _ r => r

/-- Whether the reason of an entry is well formed: a known defect names its class and cites its
section of the known-defects document (whose anchors are `anchors`), any other entry cites a
`docs/costs.md` row or a paper page. -/
def Entry.reasonWellFormed (anchors : List String) (e : Entry) : Bool :=
  if e.isKnown then knownReasonOk anchors e.reason else reasonOk e.reason

/-- The single (site, op) items of an entry, for the staleness check: an `.all` entry is one
item, an `.only` entry one item per site. -/
def Entry.items : Entry → List (Option Name × String)
  | .allow o .all _ => [(none, o)]
  | .allow o (.only l) _ => l.map fun s => (some s, o)
  | .ledger s v _ => [(some s, v)]
  | .kernel s w _ => [(some s, w)]
  | .oracle s o _ _ => [(some s, o)]
  | .stored h _ => [(none, toString h)]
  | .setupStored h _ => [(none, toString h)]
  | .knownDefect o l _ => l.map fun s => (some s, o)

/-- The check of a result against an allowlist: the uncovered findings, the findings covered by a
known-defect entry, the stale entry items, and the entries whose reason is not well formed. -/
structure Verdict where
  uncovered : Array Finding
  known : Array Finding
  stale : Array (Option Name × String)
  badReason : Array String

/-- Check `r` against `allow`; `anchors` are the anchors of the known-defects document. -/
def check (anchors : List String) (r : Result) (allow : List Entry) : Verdict := Id.run do
  let uncovered := r.findings.filter fun f => !allow.any (·.covers f)
  let known := r.findings.filter fun f => allow.any fun e => e.isKnown && e.covers f
  let mut stale := #[]
  for e in allow do
    for (s?, o) in e.items do
      let hit := r.findings.any fun f => e.covers f && f.op == o && (s?.all (· == f.site))
      unless hit do stale := stale.push (s?, o)
  let badReason := (allow.filter fun e => !e.reasonWellFormed anchors).toArray.map fun e =>
    toString (e.items.map fun (s, o) => s!"{s.getD `all} | {o}")
  return ⟨uncovered, known, stale, badReason⟩

/-! ### Self-test: planted defects and controls -/

namespace Plant
open IntegerFactorization
open scoped IntegerFactorization.Comp

variable (prim : Primitives)

/-- P1: a free `gcd` in a returned value. -/
noncomputable def p1 (N : ℕ) : Comp ℕ := Comp.pure (Nat.gcd N 6)
/-- P2: a free primality decision. -/
noncomputable def p2 (N : ℕ) : Comp ℕ := if Nat.Prime N then Comp.pure 1 else Comp.pure 0
/-- P3: a free quotient passed to a primitive. -/
noncomputable def p3 (N : ℕ) : Comp ℤ := (prim.mul ((N / 2 : ℕ) : ℤ) 3).run
/-- P4: a raw computation that builds its own cost. -/
def p4 : Comp ℕ := fun _ => some (0, ⟨0, 0⟩)
open Classical in
/-- P5: a classical decision. -/
noncomputable def p5 (N : ℕ) : Comp ℕ :=
  if ∃ p, p.Prime ∧ p ∣ N then Comp.pure 1 else Comp.pure 0
/-- A charge wrapper whose parameter is used inside an op (so it is an input). -/
def wrap (n : ℕ) : Comp ℕ := Comp.charge 1 1 (n + 1)
/-- P6: free work passed to a wrapper that is an input, not a charged value. -/
noncomputable def p6 (N : ℕ) : Comp ℕ := wrap (Nat.factorial N)
/-- P7: free work bound by a `let`. -/
noncomputable def p7 (N : ℕ) : Comp ℕ := let g := Nat.gcd N 6; Comp.pure g
/-- P8: a hand-made cost rule. -/
noncomputable def p8 (c : Comp ℕ) : Comp ℕ := Comp.seqWith (fun _ _ _ => ⟨0, 0⟩) c Comp.pure
/-- P9: a hand-made `DetCost` with time `0`. -/
noncomputable def p9 (a : ℤ) : Comp ℤ :=
  (⟨0, 0, Nat.zero_le _, Nat.zero_le _, le_rfl⟩ : DetCost (a * a) 0 (Sized.bits (a * a))).run
/-- P10: a field of the parameter record its `Sized` instance does not count, read. -/
def p10 (P : Params) : Comp ℕ := Comp.pure (P.ygrid 2 2)
/-- N7: a field of the parameter record its `Sized` instance counts, read. -/
def n7 (P : Params) : Comp ℕ := Comp.pure P.B
/-- N1: a §2.1 primitive. -/
noncomputable def n1 (a b : ℤ) : Comp ℤ := (prim.add a b).run
/-- N2: a charged value. -/
def n2 (a b : ℕ) : Comp ℕ := Comp.charge 5 5 (Nat.gcd a b)
/-- N3: a comparison. -/
def n3 (a b : ℕ) : Comp ℕ := if a < b then Comp.pure a else Comp.pure b
/-- A loop step. -/
def step (_ : Unit) (s : ℕ) : Comp ℕ := Comp.charge 1 1 s
/-- N4: a loop over indices. -/
noncomputable def n4 (T s : ℕ) : Comp ℕ := Comp.iterate step (List.replicate T ()) s
/-- A callee whose parameter `B` only sets a price (a ghost parameter). -/
def ghost (B : ℕ) : Comp ℕ := Comp.charge (B : ℕ∞) 0 0
/-- N5: an argument at a ghost parameter is not computed by the algorithm. -/
noncomputable def n5 (N : ℕ) : Comp ℕ := ghost (Nat.factorial N)
/-- A charged step whose input is a real number. -/
noncomputable def realIn (κ : ℝ) : Comp ℕ := Comp.charge 1 1 ⌈κ⌉₊
/-- N6: a literal input. -/
noncomputable def n6 : Comp ℕ := realIn 2.75

/-- The root of the self-test: calls every plant and control. -/
noncomputable def root (N : ℕ) (c : Comp ℕ) (P : Params) : Comp ℕ :=
  p1 N >>=ᶜ fun _ => p2 N >>=ᶜ fun _ => p3 prim N >>=ᶜ fun _ => p4 >>=ᶜ fun _ =>
  p5 N >>=ᶜ fun _ => p6 N >>=ᶜ fun _ => p7 N >>=ᶜ fun _ => p8 c >>=ᶜ fun _ =>
  p9 N >>=ᶜ fun _ => n1 prim N N >>=ᶜ fun _ => n2 N N >>=ᶜ fun _ => n3 N N >>=ᶜ fun _ =>
  n4 N N >>=ᶜ fun _ => n5 N >>=ᶜ fun _ => n6 >>=ᶜ fun _ => p10 P >>=ᶜ fun _ => n7 P

end Plant

/-- The findings the self-test must report exactly (sites by name, ops by key, kinds). -/
def plantExpected : List Finding := [
  ⟨``Plant.p1, op ``Nat.gcd, .op⟩,
  ⟨``Plant.p2, op ``Nat.decidablePrime, .op⟩,
  ⟨``Plant.p3, opAt ``HDiv.hDiv ``Nat, .op⟩,
  ⟨``Plant.p4, "raw coin-tape lambda", .kernel⟩,
  ⟨``Plant.p5, op ``Classical.propDecidable, .oracle⟩,
  ⟨``Plant.p6, op ``Nat.factorial, .op⟩,
  ⟨``Plant.p7, op ``Nat.gcd, .op⟩,
  ⟨``Plant.p8, "cost rule", .kernel⟩,
  ⟨``Plant.p9, op ``IntegerFactorization.DetCost.mk, .kernel⟩,
  ⟨``Plant.p10, s!"uncounted {``IntegerFactorization.Params.ygrid}", .op⟩]

/-- The ledger lines the self-test must report: the charged values of `wrap`, `n2`, `step`. -/
def plantLedger : List Finding := [
  ⟨``Plant.wrap, opAt ``HAdd.hAdd ``Nat, .ledger⟩,
  ⟨``Plant.n2, op ``Nat.gcd, .ledger⟩,
  ⟨``Plant.step, "parameter", .ledger⟩, ⟨``Plant.ghost, opAt ``OfNat.ofNat ``Nat, .ledger⟩,
  ⟨``Plant.realIn, op ``Nat.ceil, .ledger⟩]

open IntegerFactorization in
elab "#glue_selftest" : command => liftTermElabM do
  let r ← walkRoot [``Plant.root]
  let got := r.findings.filter (·.kind != .ledger)
  let ledger := r.findings.filter (·.kind == .ledger)
  let missing := plantExpected.filter fun f => !got.contains f
  let extra := got.filter fun f => !plantExpected.contains f
  let missingL := plantLedger.filter fun f => !ledger.contains f
  let controls := [``Plant.n1, ``Plant.n2, ``Plant.n3, ``Plant.n4, ``Plant.n5, ``Plant.n6,
    ``Plant.n7]
  let dirty := controls.filter fun c => got.any (·.site == c)
  let v := check ["v-x"] r
    [.allow "Nat.nonexistent" (.only [``Plant.p1]) "costs.md §A (stale test)"]
  let staleOk := v.stale.size == 1
  -- known defects: one covering P1 (counted apart, uncovered no more), one covering nothing
  -- (stale), and three covering P7 with bad reasons: one names no class, one cites an anchor the
  -- document lacks, one names a class other than its anchor's
  let kr := "v0 defect V-X (self-test), deferred; docs/known-defects.md#v-x"
  let vk := check ["v-x"] r [.knownDefect (op ``Nat.gcd) [``Plant.p1] kr,
    .knownDefect "Nat.nonexistent" [``Plant.p1] kr,
    .knownDefect (op ``Nat.gcd) [``Plant.p7] "costs.md §A (no class)",
    .knownDefect (op ``Nat.gcd) [``Plant.p7]
      "v0 defect V-Y (self-test); docs/known-defects.md#v-y",
    .knownDefect (op ``Nat.gcd) [``Plant.p7] "v0 defect V-Z (self-test); docs/known-defects.md#v-x"]
  let p1 : Finding := ⟨``Plant.p1, op ``Nat.gcd, .op⟩
  let p7 : Finding := ⟨``Plant.p7, op ``Nat.gcd, .op⟩
  let knownOk := vk.known.toList == [p1, p7] || vk.known.toList == [p7, p1]
  let knownCovOk := !vk.uncovered.contains p1 && !vk.uncovered.contains p7
  let knownStaleOk := vk.stale.toList == [(some ``Plant.p1, "Nat.nonexistent")]
  let knownReasonOk := vk.badReason.size == 3
  if missing.isEmpty && extra.isEmpty && missingL.isEmpty && dirty.isEmpty && staleOk &&
      knownOk && knownCovOk && knownStaleOk && knownReasonOk then
    logInfo m!"self-test: {plantExpected.length} planted findings flagged, {controls.length} \
      controls clean, stale entry detected; known defects counted apart, a stale one and the \
      three with a bad reason detected"
  else
    logError m!"self-test failed: missing {missing.map fun f => s!"{f.site} | {f.op} | {f.kind}"}; \
      extra {extra.toList.map fun f => s!"{f.site} | {f.op} | {f.kind}"}; missing ledger \
      {missingL.map fun f => s!"{f.site} | {f.op}"}; dirty controls {dirty}; stale entries \
      detected {v.stale.size} (expected 1); known defects \
      {vk.known.toList.map fun f => s!"{f.site} | {f.op}"} (expected P1 and P7 Nat.gcd), \
      covered {knownCovOk}, stale {vk.stale.toList.map fun (s, o) => s!"{s.getD `all} | {o}"} \
      (expected P1 Nat.nonexistent), bad reasons {vk.badReason.size} (expected 3)"

#glue_selftest

/-! ### The audit of `Factor` -/

/-! Reasons. Each names the `docs/costs.md` row (or paper page) that leaves the step uncharged. -/

def rMove : String :=
  "data movement: reading, writing, copying, reindexing stored lists, tuples, options and \
  representations (costs.md §A, data movement)"
def rCount : String :=
  "counting and index arithmetic: loop and bucket indices, list lengths, bit lengths, all \
  below lg N + 1 (costs.md §A, loop control)"
def rTest : String := "comparison, equality or zero test (costs.md §A)"
def rNeg : String := "absolute value or negation: a sign test and a negation (costs.md §A)"
def rSign : String :=
  "parity (the last bit), a multiplication by a sign ±1, a product of signs (costs.md §A, \
  parity and signs; costs.md §C parity vector row: sign assembly uncharged)"
def rBit : String :=
  "the test of one stored bit (λ_s = 0, v_j = 0 in Gaussian elimination) (costs.md §A, parity \
  and signs)"
def rRecord : String :=
  "the first nonzero bit of a reduced column (tests of single stored bits, costs.md §A parity \
  and signs) and the recording of the pivot or null vector (costs.md §A, data movement)"
def rUnit : String :=
  "writing the unit vector e_i, the initial combination of column i (costs.md §A, data \
  movement)"
def rConst : String :=
  "a constant of the algorithm: N_alg = 2^10000 (PDF p. 44), 2^100 (PDF p. 18), the seven λ \
  (PDF p. 46) (costs.md §A, constants)"
def rLin : String :=
  "linear arithmetic whose result only feeds a comparison (costs.md §A, arithmetic done only \
  to feed a comparison)"
def rIndex : String := "index advance i + 1 (costs.md §A, index advance)"
def rFuel : String :=
  "termination fuel of a loop that stops by its own test (costs.md §A, termination fuel)"
def rHalve : String :=
  "exponent halving and parity test in square-and-multiply (costs.md §A)"
def rNorm : String := "normalisation of stored polynomials (costs.md §A)"
def rPolyEq : String := "equality of stored polynomials (costs.md §A)"
def rSort : String := "sorting and grouping by comparisons (costs.md §C, sorting rows)"
def rQuot : String :=
  "the quotient of the divmod that the divisibility test charges, kept (costs.md §C, trial \
  division row)"
def rBbit : String := "the bit length of Q − 1, read (costs.md §C, B_bit row)"
def rFinal : String :=
  "|b̂_j| ≤ 2^{B_bit} is a bit-length comparison (costs.md §C, balanced representative row)"
def rK : String :=
  "the comparison with 2^{B+2} forms no 2^{B+2} (costs.md §C, K minimal row)"
def rStored : String :=
  "a quantity stored with the Definition 2.7 record, read (costs.md §A, stored parameters; \
  costs.md §B, parameters row)"

def rSetupStored : String :=
  "the coefficient vector c⁽ι⁾ = c̄ + 3c̃⁽ι⁾ or the coefficients of f̃_ι, which Step 1 computes \
  (coeffC, ftilC) and stores with the setup (Setup.storedBits), read (PDF p. 45, Step 1: \"Set \
  f_ι := f_{c̃⁽ι⁾}\"; costs.md §C, Step 1 coefficient rows)"
def rRelShape : String :=
  "RelShape decided by comparisons, counts and equality tests on the stored factor lists: \
  exponents = 1, lengths = r₀, distinct primes, Q₀/2 < q ≤ Q₀ (costs.md §A)"
def rFlist : String :=
  "the coefficients of f̃_ι, Lemma 5.2's input (PDF p. 43: the algorithm is given f̃), read: \
  Factor runs sqrtC on formOf σ ι, whose f̃ is the setup's f̃_ι (Matches.ftil_eq), so flist is \
  the list Step 1 stored (costs.md §C, Lemma 5.2 input row)"

/-- The reasons a `@[glue_allow op key]` attribute may name, by key (the name of the reason's
definition). `rStored` and `rSetupStored` are not among them: they belong to the central `stored`
and `setupStored` entries, which carry their own checks. -/
def reasonKeys : List (Name × String) :=
  [(`rMove, rMove), (`rCount, rCount), (`rTest, rTest), (`rNeg, rNeg), (`rSign, rSign),
    (`rBit, rBit), (`rRecord, rRecord), (`rUnit, rUnit), (`rConst, rConst), (`rLin, rLin),
    (`rIndex, rIndex), (`rFuel, rFuel), (`rHalve, rHalve), (`rNorm, rNorm), (`rPolyEq, rPolyEq),
    (`rSort, rSort), (`rQuot, rQuot), (`rBbit, rBbit), (`rFinal, rFinal), (`rK, rK),
    (`rRelShape, rRelShape), (`rFlist, rFlist)]

open IntegerFactorization.AuditAttr in
/-- The entries the attributes on the sites record: a `@[glue_allow op key]` on the site `s` is the
entry `.allow op (.only [s])` with the reason `key` names in `reasonKeys`, a
`@[glue_ledger value reason]` on `s` the entry `.ledger s value reason`. Also the records whose
reason key is unknown (`site | op | key`). -/
def siteEntries (allows : Array AllowEntry) (ledgers : Array LedgerEntry) :
    List Entry × List String := Id.run do
  let mut es : List Entry := []
  let mut unknown : List String := []
  for a in allows do
    match reasonKeys.lookup a.reason with
    | some r => es := .allow a.op (.only [a.site]) r :: es
    | none => unknown := s!"{a.site} | {a.op} | {a.reason}" :: unknown
  for l in ledgers do es := .ledger l.site l.value l.reason :: es
  return (es.reverse, unknown.reverse)

/-- Self-test of `siteEntries`: a record with a known key and a ledger record become entries, a
record with an unknown key is reported. -/
elab "#site_entries_selftest" : command => do
  let (es, unknown) := siteEntries #[⟨`a, "Nat.gcd", `rTest⟩, ⟨`b, "Nat.gcd", `rNope⟩]
    #[⟨`c, "Nat.gcd", "costs.md §B (self-test)"⟩]
  let shapeOk := match es with
    | [.allow "Nat.gcd" (.only [`a]) r, .ledger `c "Nat.gcd" _] => r == rTest
    | _ => false
  if shapeOk && unknown == ["b | Nat.gcd | rNope"] then
    logInfo "site entries self-test: a known reason key and a ledger record read, an unknown \
      reason key reported"
  else
    logError m!"site entries self-test failed: {es.length} entries, unknown keys {unknown}"

#site_entries_selftest

open IntegerFactorization in
/-- The allowlist of the audit of `Factor`. -/
def allowlist : List Entry := [
  .allow (op ``Nat.size) (.only [``Primitives.bbitC]) rBbit,
  .allow (op ``Finset.decidableMem) (.only [``PhaseC.primeYC, ``PhaseC.uEntryC]) rTest,
  .allow (op ``IntegerFactorization.instDecidableEqSide) (.only [``DescCtx.algNodeC]) rTest,
  .allow (op ``List.decidableBAll) (.only [``DescCtx.sqfreeDyC, ``Primitives.finalC]) rTest,
  .allow (op ``Nat.decidableForallFin) (.only [``Primitives.propDetC]) rTest,
  .allow (op ``forall_prop_decidable) (.only [``DescCtx.sqfreeDyC]) rTest,
  .allow (op ``instDecidableEqFin) (.only [``Params.radiusPass, ``Primitives.elimRowOpC,
      ``Primitives.vecPass]) rTest,
  .allow (op ``IntegerFactorization.AdjElim.pivotRow) (.only [``Primitives.elimPassC]) rTest,
  .allow (op ``IntegerFactorization.AdjElim.readRow) (.only [``Primitives.adjReadC]) rTest,
  .allow (op ``instDecidableEqList) (.only [``Primitives.chPrime, ``Primitives.finalC,
      ``Primitives.initC]) rTest,
  .allow (op ``instDecidableEqProd) (.only [``Primitives.lgPassC]) rTest,
  .allow (opAt ``HAdd.hAdd ``Nat) (.only [``DescCtx.algNodeC, ``DescCtx.bucketPass,
      ``DescCtx.eH0Pass, ``PhaseC.coeffC,
      ``DescCtx.nodeTrialC, ``Params.latBounds, ``Params.latProp, ``Params.latSetup,
      ``Params.radiusSampler, ``PhaseC.fdPass, ``PhaseC.hornModC, ``Primitives.etaC,
      ``Primitives.halvePass, ``Primitives.kPass, ``Primitives.newtonPassC, ``Primitives.vcapPass]
    ) rCount,
  .allow (opAt ``HMul.hMul ``Nat) (.only [``Params.radiusDraw, ``Params.radiusSearchC]) rCount,
  .allow (opAt ``HSub.hSub ``Nat) (.only [``PhaseC.fdC, ``PhaseC.gateValC,
      ``Primitives.chBoundsC]) rCount,
  .allow (op ``IntegerFactorization.lg) (.only [``PhaseC.vpC, ``Primitives.baseC,
      ``Primitives.ppExtC, ``Primitives.strip2C]) rCount,
  .allow (op ``IntegerFactorization.oddList) (.only [``Primitives.bgC, ``Primitives.findDivC]
    ) rCount,
  .allow (op ``List.length) (.only [``Comp.mapC, ``PhaseC.collectPass, ``PhaseC.sqrtSideC,
      ``PhaseC.step2C, ``PhaseC.step3C, ``Primitives.chPrime, ``Primitives.finalC,
      ``Primitives.flDivPass, ``Primitives.flGcdC, ``Primitives.flGcdPass, ``Primitives.flZipC,
      ``Primitives.zLinC, ``Primitives.zRemPass, ``Primitives.zRemZPass]) rCount,
  .allow (op ``List.range') (.only [``Primitives.basePass, ``Primitives.minDivC]) rCount,
  .allow (op ``Polynomial.natDegree) (.only [``PhaseC.hornModC]) rCount,
  .allow (opAt ``HPow.hPow ``Int) (.only [``DescCtx.nodeTrialC, ``DescCtx.rootTrialC]) rConst,
  .allow (op ``IntegerFactorization.Nalg) (.only [``Primitives.factorC, ``Primitives.findDivC]
    ) rConst,
  .allow (op ``IntegerFactorization.Phase.lambdas) (.only [``PhaseC.step45C]) rConst,
  .allow (opAt ``HPow.hPow ``Int) (.only [``Primitives.finalC]) rFinal,
  .allow (op ``instDecidableEqList) (.only [``Primitives.flEqC]) rPolyEq,
  .allow (opAt ``HAdd.hAdd ``Nat) (.only [``Primitives.flGcdC, ``Primitives.flPowModC,
      ``Primitives.fxPowC, ``Primitives.kC, ``Primitives.lgC, ``Primitives.powSqC]) rFuel,
  .allow (op ``Nat.size) (.only [``DescCtx.eH0C]) rFuel,
  .allow (opAt ``HMod.hMod ``Nat) (.only [``Primitives.flPowPass, ``Primitives.fxPowPass,
      ``Primitives.powSqPass]) rHalve,
  .allow (op ``IntegerFactorization.Primitives.powExps) (.only [``Primitives.flPowAuxC,
      ``Primitives.fxPowC, ``Primitives.powSqC]) rHalve,
  .allow (opAt ``HAdd.hAdd ``Int) (.only [``PhaseC.fdPass, ``Primitives.flScalePass]) rIndex,
  .allow (opAt ``HPow.hPow ``Int) (.only [``Primitives.kPass]) rK,
  .allow (opAt ``HAdd.hAdd ``Int) (.only [``Primitives.csqrtPass]) rLin,
  .allow (opAt ``HDiv.hDiv ``Int) (.only [``DescCtx.sqfreeDyC, ``Primitives.wtC,
      ``Primitives.wtPass]) rLin,
  .allow (opAt ``HMul.hMul ``Int) (.only [``Primitives.balStepC]) rLin,
  .allow (opAt ``HSub.hSub ``Nat) (.only [``Primitives.basePass, ``Primitives.bgC,
      ``Primitives.findDivC, ``Primitives.minDivC]) rLin,
  .allow (opAt ``HAdd.hAdd ``Nat) (.only [``PhaseC.primesUpToC, ``Params.searchPass]) rLin,
  .allow (opAt ``Min.min ``Nat) (.only [``Primitives.findDivC]) rLin,
  .allow (opAt ``DFunLike.coe ``Int) (.only [``PhaseC.hornModC]) rMove,
  .allow (op ``Fin.cast) (.only [``Comp.mapC]) rMove,
  .allow (op ``Function.update) (.only [``Params.radiusPass, ``Primitives.vecPass]) rMove,
  .allow (opAt ``GetElem.getElem ``Nat) (.only [``Primitives.chPrime]) rMove,
  .allow (opAt ``HAdd.hAdd ``Nat) (.only [``Comp.bitPass]) rMove,
  .allow (opAt ``HAppend.hAppend ``List) (.only [``Comp.iidPass, ``Comp.mapPass, ``Comp.pushPass,
      ``Comp.seqPass, ``DescCtx.algNodeC, ``PhaseC.coeffPass,
      ``PhaseC.collectPass, ``PhaseC.fbRootPass, ``PhaseC.ftilModPass, ``PhaseC.listPass,
      ``PhaseC.primesUpToPass,
      ``PhaseC.parityC, ``PhaseC.relCheckC, ``PhaseC.trialC, ``Primitives.factorC,
      ``Primitives.flScalePass, ``Primitives.flZipC, ``Primitives.initC, ``Primitives.kPass,
      ``Primitives.procC]) rMove,
  .allow (opAt ``HMul.hMul ``Nat) (.only [``Comp.bitPass]) rMove,
  .allow (op ``IntegerFactorization.Comp.listToFin) (.only [``Comp.iidDraw]) rMove,
  .allow (op ``IntegerFactorization.FlPoly.repZ) (.only [``Primitives.chDraw]) rMove,
  .allow (op ``IntegerFactorization.FlPoly.toPolyR) (.only [``Primitives.finalC]) rMove,
  .allow (op ``IntegerFactorization.AdjElim.initSt) (.only [``Primitives.aadjC]) rMove,
  .allow (op ``IntegerFactorization.LatDraw.stdBasis) (.only [``Primitives.lllC]) rMove,
  .allow (op ``IntegerFactorization.Phase.pairs) (.only [``PhaseC.lamPass]) rMove,
  .allow (op ``IntegerFactorization.Phase.rsOf) (.only [``PhaseC.lamPass, ``PhaseC.yzComp]) rMove,
  .allow (op ``IntegerFactorization.PhaseC.accList) (.only [``PhaseC.step45C]) rMove,
  .allow (op ``IntegerFactorization.PhaseC.ctxOf) (.only [``PhaseC.step1C, ``PhaseC.step2C]) rMove,
  .allow (op ``IntegerFactorization.PhaseC.relOf) (.only [``PhaseC.trialC]) rMove,
  .allow (op ``IntegerFactorization.PhaseC.storedV) (.only [``PhaseC.step45C]) rMove,
  .allow (op ``IntegerFactorization.PhaseC.tList) (.only [``PhaseC.yzComp]) rMove,
  .allow (op ``IntegerFactorization.ZPoly.pad) (.only [``Primitives.finalC, ``Primitives.zLinC]
    ) rMove,
  .allow (op ``IntegerFactorization.czNext) (.only [``Primitives.czPass]) rMove,
  .allow (op ``IntegerFactorization.czPlace) (.only [``Primitives.czRootsC]) rMove,
  .allow (op ``List.drop) (.only [``Primitives.flZipC]) rMove,
  .allow (op ``List.dropLast) (.only [``Primitives.zRemPass, ``Primitives.zRemZPass]) rMove,
  .allow (op ``List.filter) (.only [``PhaseC.sideYC]) rMove,
  .allow (op ``List.flatMap) (.only [``PhaseC.primeYC, ``PhaseC.sideYC, ``PhaseC.yC]) rMove,
  .allow (op ``List.get) (.only [``Comp.mapC, ``PhaseC.sqrtSideC]) rMove,
  .allow (op ``List.getD) (.only [``PhaseC.yzComp, ``Primitives.chainC, ``Primitives.chainPass,
      ``Primitives.newtonPassC, ``Primitives.sqrtC]) rMove,
  .allow (op ``List.getLastD) (.only [``Primitives.flDivModC, ``Primitives.flDivPass,
      ``Primitives.flGcdC, ``Primitives.kPass, ``Primitives.zRemPass, ``Primitives.zRemZPass]
    ) rMove,
  .allow (op ``List.headD) (.only [``Primitives.chainPass, ``Primitives.czFinishC]) rMove,
  .allow (op ``List.map) (.only [``PhaseC.hornModC, ``PhaseC.primeYC, ``PhaseC.relCheckC,
      ``PhaseC.step45C, ``PhaseC.trialC, ``PhaseC.yzComp, ``Primitives.czFinishC]) rMove,
  .allow (op ``List.ofFn) (.only [``PhaseC.parityC]) rMove,
  .allow (op ``List.replicate) (.only [``Primitives.factorC, ``Primitives.procC]) rMove,
  .allow (op ``List.reverse) (.only [``PhaseC.fdC, ``PhaseC.ftilC, ``PhaseC.ftilModC,
      ``PhaseC.hornModC,
      ``PolyCtx.hornC,
      ``Primitives.chainC, ``Primitives.dotC, ``Primitives.flDivAuxC, ``Primitives.flMulRawC,
      ``Primitives.flProdLinC, ``Primitives.hornerC, ``Primitives.zMulC, ``Primitives.zMulZC,
      ``Primitives.zRemC, ``Primitives.zRemZC]) rMove,
  .allow (op ``List.tail) (.only [``Primitives.flDerivC]) rMove,
  .allow (op ``List.zip) (.only [``Primitives.flZipC]) rMove,
  .allow (op ``Option.bind) (.only [``Comp.iidDraw]) rMove,
  .allow (op ``Option.getD) (.only [``Primitives.bgC, ``Primitives.minDivC]) rMove,
  .allow (op ``Option.join) (.only [``Comp.capLoop]) rMove,
  .allow (op ``Option.map) (.only [``Comp.iidPass, ``Primitives.vecPass]) rMove,
  .allow (op ``ZMod.val) (.only [``PhaseC.yzComp]) rMove,
  .allow (opAt ``Neg.neg ``Prod) (.only [``Primitives.lgOutC]) rNeg,
  .allow (op ``abs) (.only [``Comp.absC, ``Primitives.finalC, ``Primitives.propDetC]) rNeg,
  .allow (op ``IntegerFactorization.FlPoly.normV) (.only [``Primitives.flNormC]) rNorm,
  .allow (opAt ``HDiv.hDiv ``Nat) (.only [``Primitives.basePass, ``Primitives.procC]) rQuot,
  .allow (opAt ``HMod.hMod ``Nat) (.only [``DescCtx.childOkC]) rSign,
  .allow (opAt ``HMul.hMul ``Int) (.only [``PhaseC.primeYC, ``PhaseC.uEntryC,
      ``Primitives.adjReadEntryC]) rSign,
  .allow (op ``IntegerFactorization.AdjElim.pivSign) (.only [``Primitives.adjReadC]) rSign,
  .allow (opAt ``Int.cast ``ZMod) (.only [``PhaseC.fbEntryC, ``PhaseC.sum2C, ``PhaseC.uEntryC]
    ) rSign,
  .allow (op ``IntegerFactorization.Phase.sideList) (.only [``PhaseC.parityC, ``PhaseC.sideYC]
    ) rSign,
  .allow (op ``IntegerFactorization.PhaseC.cdExponentTerms) (.only [``PhaseC.parityC, ``PhaseC.yC]
    ) rSign,
  .allow (op ``IntegerFactorization.PhaseC.expGTerms) (.only [``PhaseC.parityC, ``PhaseC.yC]) rSign,
  .allow (op ``List.prod) (.only [``PhaseC.chEntryC]) rSign,
  .allow (op ``ZMod.decidableEq) (.only [``PhaseC.redStepC, ``PhaseC.xvecPass]) rBit,
  .allow (op ``IntegerFactorization.Gauss.recordCol) (.only [``PhaseC.stepC]) rRecord,
  .allow (op ``Pi.single) (.only [``PhaseC.stepC]) rUnit,
  .allow (op ``instDecidableEqFin) (.only [``PhaseC.stepC]) rUnit,
  .allow (op ``IntegerFactorization.Gauss.firstThree) (.only [``PhaseC.gaussC]) rMove,
  .allow (op ``IntegerFactorization.Primitives.groupL) (.only [``Primitives.finishC]) rSort,
  .allow (op ``List.insertionSort) (.only [``Primitives.czFinishC]) rSort,
  .stored ``Lch rStored,
  .stored ``Params.J rStored,
  .stored ``Params.M rStored,
  .stored ``Params.TGbox rStored,
  .stored ``Params.Tbox rStored,
  .stored ``Params.Tel rStored,
  .stored ``Params.W rStored,
  .stored ``Params.Y rStored,
  .stored ``Params.d rStored,
  .stored ``Params.prec rStored,
  .stored ``Params.ycap rStored,
  .stored ``Params.Λ0 rStored,
  .stored ``PhaseC.Th0 rStored,
  .stored ``PolyCtx.d rStored,
  .stored ``Primitives.Tcz rStored,
  .allow (op ``PhaseC.instDecidableRelShape) (.only [``PhaseC.relCheckC]) rRelShape,
  -- classical decisions, each with the theorem that settles it
  .oracle ``Primitives.lllC (op ``Classical.propDecidable) ``LatDraw.lllOk_entV
    "the test LLLOk of the basis entries holds for every 2 ≤ N, m < N (lllOk_entV), so lllC's \
    else branch is never taken in latSetup (PDF p. 30)",
  .oracle ``PhaseC.sqrtSideC (op ``Phase.formOf) ``PhaseC.sqrtChargeC_eq_of_matches
    "the form field is a classical choice, but Lemma 5.2's algorithm reads only F.d and F.c, \
    which Matches pins to the setup's coefficients (sqrtChargeC_eq_of_matches); a matching \
    field exists almost surely on the setups the phase accepts (SetupOK.sqrt), and where none \
    exists sqrtSideC returns none at no cost (PDF p. 43)",
  -- the coefficient data Step 1 stores with the setup, read
  .setupStored ``DescCtx.cds rSetupStored,
  .setupStored ``DescCtx.cf rSetupStored,
  .setupStored ``Phase.cdS rSetupStored,
  .setupStored ``PhaseC.cfN rSetupStored,
  .setupStored ``PolyCtx.cd rSetupStored,
  .setupStored ``PolyCtx.ftil rSetupStored,
  .allow (op ``IntegerFactorization.FormField.flist) (.only [``Primitives.sqrtC]) rFlist,
  -- the charged values (ledger)
  .ledger ``DescCtx.eqTtryC s!"({op ``Params.Efun}, {op ``Params.Ttry})"
    "field eqTtry (costs.md §B, E_q … row)",
  .ledger ``DescCtx.tunedC (op ``Params.tuned) "field tuned (costs.md §B, E_q … row)",
  .ledger ``Phase.sqrtChargeC (op ``Primitives.sqrtCV)
    "Lemma 5.2 in normal form: the cost of the run of prim.sqrtC (sqrtChargeC_eq), the second \
    root of this audit (costs.md §B, Lemma 5.2 row)",
  .ledger ``Primitives.paramBC (op ``Params.B)
    "field smoothnessBound (costs.md §B, parameters row)",
  .ledger ``Primitives.paramsC s!"({op ``Params.ofN}, {opAt ``Decidable.decide ``Bool})"
    "field params (costs.md §B, parameters row)",
  .ledger ``Primitives.polyLogC "parameter"
    "the (ln N)^{O(1)} charge wrapper; the charged values are its callers' ledger lines \
    (costs.md §B)",
  .ledger ``Primitives.sqrtC (op ``FormField.Γlist)
    "field gammaTilde (costs.md §B, Γ̃(X) row)"]

/-- The constants `Params.storedBits` reads: the quantities stored with the record. -/
def storedConsts : MetaM NameSet := do
  let some ci := (← getEnv).find? ``IntegerFactorization.Params.storedBits | return {}
  return ci.value!.getUsedConstantsAsSet

/-- Whether the helper `h` is a stored quantity: read by `Params.storedBits`, or an index into
the stored ladder, its value using only stored quantities, non-class structure projections, types,
instances and the index arithmetic `+`, `min` on literals (as `Params.ycap j = Y_{min(j+2, J)}`). -/
def storedOk (S : NameSet) (h : Name) : MetaM Bool := do
  if S.contains h then return true
  let some ci := (← getEnv).find? h | return false
  let some v := ci.value? | return false
  for c in v.getUsedConstants do
    if S.contains c || (← isInstance c) then continue
    if let some pi ← getProjectionFnInfo? c then
      unless pi.fromClass do continue
    if let some (.inductInfo _) := (← getEnv).find? c then continue
    if [``HAdd.hAdd, ``Min.min, ``OfNat.ofNat].contains c then continue
    return false
  return true

/-- The constants `Setup.storedBits` reads: the coefficient data stored with the setup. -/
def setupStoredConsts : MetaM NameSet := do
  let some ci := (← getEnv).find? ``IntegerFactorization.Phase.Setup.storedBits | return {}
  return ci.value!.getUsedConstantsAsSet

/-- The index operations a reader of the stored setup data may use: `if` (and the negation of its
condition), `Fin` indices, `<`, `+`, literals, and `Unit` (in the motive of a match). -/
def setupIndexOps : List Name :=
  [``dite, ``ite, ``Not, ``Fin.last, ``LT.lt, ``HAdd.hAdd, ``OfNat.ofNat, ``Unit]

/-- Whether the helper `h` reads the coefficient data stored with the setup: `Setup.storedBits`
reads it, or its value uses only such data, instances, non-class structure projections, types and
constructors, matches, the index operations `setupIndexOps`, and project helpers of the same kind
(to depth `fuel`). -/
partial def setupStoredOk (S : NameSet) (h : Name) (fuel : ℕ := 8) : MetaM Bool := do
  if S.contains h then return true
  if fuel == 0 then return false
  let env ← getEnv
  let some ci := env.find? h | return false
  let some v := ci.value? | return false
  for c in v.getUsedConstants do
    if S.contains c || (← isInstance c) || setupIndexOps.contains c then continue
    if let some pi ← getProjectionFnInfo? c then
      unless pi.fromClass do continue
    match env.find? c with
    | some (.inductInfo _) | some (.ctorInfo _) => continue
    | _ => pure ()
    if (← isMatcher c) || isCasesOnRecursor env c then continue
    if isProject env c then
      if ← setupStoredOk S c (fuel - 1) then continue
    return false
  return true

open IntegerFactorization in
/-- Self-test of `setupStoredOk`: the readers of the stored coefficients pass; the value of `f_{c̃}`
(a sum of products of the coefficients) and the gate value `g₁^{d−1} f̃′(c_d m_N)` (arithmetic on
them) do not. -/
elab "#setup_stored_selftest" : command => liftTermElabM do
  let S ← setupStoredConsts
  let good := [``PolyCtx.cd, ``PhaseC.cfN, ``DescCtx.cds, ``DescCtx.cf, ``Phase.cdS]
  let bad := [``PolyCtx.f, ``PhaseC.gateVal]
  let mut wrong : List Name := []
  for g in good do
    unless ← setupStoredOk S g do wrong := g :: wrong
  for b in bad do
    if ← setupStoredOk S b then wrong := b :: wrong
  if S.isEmpty || !wrong.isEmpty then
    logError m!"setupStored self-test failed: misjudged {wrong} (stored set empty: {S.isEmpty})"
  else
    logInfo m!"setupStored self-test: {good.length} readers of the stored coefficients pass, \
      {bad.length} computations on them rejected"

#setup_stored_selftest

/-- Run the walker from `root`, check it against `allow`, print the ledger, the free-closed
helpers and every allowed finding with its reason, and fail on anything uncovered or stale. -/
def runAudit (roots : List Name) (central : List Entry) : CommandElabM Unit := do
  for root in roots do
    unless (← getEnv).contains root do logError m!"root {root} not found"; return
  let r ← liftTermElabM <| walkRoot roots
  if r.sites == 0 then logError "no site walked"; return
  let env ← getEnv
  let (onSites, unknown) := siteEntries (IntegerFactorization.AuditAttr.allowRecords env)
    (IntegerFactorization.AuditAttr.ledgerRecords env)
  let allow := central ++ onSites
  let anchors := docAnchors (← IO.FS.readFile knownDoc)
  let v := check anchors r allow
  let show1 := fun (f : Finding) => s!"{f.site} | {f.op} | {f.kind}"
  let ledger := r.findings.filter (·.kind == .ledger)
  let other := r.findings.filter (·.kind != .ledger)
  logInfo m!"glue audit of {roots}: {r.sites} sites, {r.helpersFree.size} free-closed helpers, \
    {other.size} findings, {ledger.size} ledger lines, {central.length} central entries, \
    {onSites.length} site entries (@[glue_allow], @[glue_ledger])"
  let reasonOf := fun (known : Bool) (f : Finding) =>
    (allow.find? fun e => e.isKnown == known && e.covers f).map (·.reason)
  let lines := fun (known : Bool) (fs : Array Finding) => (fs.filterMap fun f =>
    (reasonOf known f).map fun rs => s!"{f.site} | {f.op} | {rs}").qsort (· < ·)
  let allowed := lines false (other.filter fun f => !v.known.contains f)
  logInfo m!"ledger (site | charged value | row):\n{"\n".intercalate (lines false ledger).toList}"
  logInfo m!"allowed findings, {allowed.size} (site | op | reason):\n\
    {"\n".intercalate allowed.toList}"
  unless v.known.isEmpty do
    logWarning m!"known defects, {v.known.size}: v0 defects whose fix is deferred \
      (site | op | class and section):\n{"\n".intercalate (lines true v.known).toList}"
  logInfo m!"free-closed helpers: {r.helpersFree}"
  logInfo m!"charge wrappers (charged parameters inferred): {r.wrappers}"
  unless v.uncovered.isEmpty do
    logError m!"{v.uncovered.size} unexplained findings:\n\
      {"\n".intercalate ((v.uncovered.map show1).qsort (· < ·)).toList}"
  unless v.stale.isEmpty do
    logError m!"{v.stale.size} stale entries (they cover nothing; an entry is in `allowlist` or \
      an attribute @[glue_allow]/@[glue_ledger] on its site):\n\
      {"\n".intercalate (v.stale.toList.map fun (s, o) => s!"{s.getD `all} | {o}")}"
  unless unknown.isEmpty do
    logError m!"{unknown.length} @[glue_allow] attributes name a reason key not in `reasonKeys` \
      (site | op | key):\n{"\n".intercalate unknown}"
  let S ← liftTermElabM storedConsts
  for e in allow do
    if let .stored h _ := e then
      unless ← liftTermElabM (storedOk S h) do
        logError m!"{h} is not a quantity stored with the parameter record (Params.storedBits)"
  let S' ← liftTermElabM setupStoredConsts
  for e in allow do
    if let .setupStored h _ := e then
      unless ← liftTermElabM (setupStoredOk S' h) do
        logError m!"{h} does not read the coefficient data stored with the setup \
          (Setup.storedBits)"
  unless v.badReason.isEmpty do
    logError m!"entries whose reason cites no costs.md row or PDF page, or (known defects) names \
      no class or cites no section of {knownDoc}: {v.badReason}"
  if v.uncovered.isEmpty && v.stale.isEmpty && v.badReason.isEmpty && unknown.isEmpty then
    logInfo m!"glue audit: 0 unexplained findings, 0 stale entries; {allowed.size} allowed \
      findings, {v.known.size} known defects"

/-- The roots: `Factor`, and the algorithm `prim.sqrtC` of Lemma 5.2, which `Factor` runs in its
normal form `Phase.sqrtChargeC` (one charge of `sqrtC`'s cost, `Phase.sqrtChargeC_eq`). -/
def roots : List Name :=
  [``IntegerFactorization.Factor, ``IntegerFactorization.Primitives.sqrtC]

elab "#glue_audit" : command => runAudit roots allowlist

#glue_audit

end GlueAudit
