import IntegerFactorization

/-!
Glue audit: the work `Factor` does outside its charges.

A cost is charged only where the code says so: a `Comp.charge`, a `DetCost.run` of a §2.1
primitive, a coin, a sampler. Anything a
Lean term computes elsewhere (the value of a `Comp.pure`, the test of an `if`, an argument passed
to the next call) is free. This audit walks every definition the code of `Factor` reaches and
fails on any computation outside a charge that no allowlist entry covers, where each entry
carries its justification (a `docs/costs.md` row, a paper page or a theorem).

Where the entries live. An entry for one op at one site is an attribute on the site's definition
(`IntegerFactorization/AuditAttr.lean`), next to the code it covers, so that work on different
sites never meets in one list: `@[glue_allow op key]` (`@[glue_allow op@T key]` for a class method
or cast) allows the finding `op` there for the reason named `key`, one of `reasonKeys`;
`@[glue_ledger "value" "reason"]` records a ledger line of a charge site with its `docs/costs.md`
row. The central `allowlist` below keeps the entries that are reviewed as a whole rather than
with one site's code: the `stored` and `setupStored` entries (one helper at every site, each
checked against the stored record), the `oracle` entries (each with its theorem), the `kernel`
entries (a K-finding, a cost built outside the trusted base of item 3), the `knownDefect` entries
(deferred v0 defects, counted apart) and any `.all` entry (a class of `docs/costs.md` §A at every
site); the reason texts (`rMove`, `rTest`, …) are defined here too, once each. An attribute
whose reason key is not in `reasonKeys` is an error, and a stale attribute is reported like a
stale central entry. Each reason also declares the ops its text describes (`reasonScope`), and an
attribute naming a reason outside that scope is an error: a reason is prose, and this keeps the
prose from being stretched to an operation it does not describe while its text goes unread.

Walk. From the roots (`Factor`, and `prim.sqrtC`, which `Factor` runs in the normal form
`Phase.sqrtChargeC`), each project definition reached in a data position is walked: its body
(the right side of `f.eq_def` for a recursive definition), with `let`s inlined. Proofs, types,
prices (terms of type `ℕ∞` or `ℝ≥0∞`), implicit arguments and instance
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
no anchor of `docs/known-defects.md`, or one of another class), on an op outside its reason's
declared scope (`reasonScope`), on a missing root and on zero sites walked. It prints the ledger,
the free-closed helpers, every allowed finding with its reason and every known defect with its
class.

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
def costCtors : List Name := [``DetCost.mk, ``DetPrim.mk, ``Cost.mk]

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

/-- Whether a type is a price (`ℕ∞`, `ℝ≥0∞`), possibly under binders. -/
def isPriceTy (t : Expr) : MetaM Bool :=
  forallTelescope t fun _ r => do
    let r ← instantiateMVars r
    return r.isConstOf ``ENat || r.isConstOf ``ENNReal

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
  | [_, rest] => some (String.ofList (rest.toList.takeWhile fun c => c.isAlphanum || c == '-'))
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
/-- P10: a derived parameter its `Sized` instance does not count (`Params.ygrid`, a
`noncomputable` def; `storedBits` counts the `Y` ladder, not the grid), read as an oracle. -/
noncomputable def p10 (P : Params) : Comp ℕ := Comp.pure (P.ygrid 2 2)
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
  ⟨``Plant.p10, op ``IntegerFactorization.Params.ygrid, .oracle⟩]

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
  "counting, index and loop-bound arithmetic: loop and bucket indices, list lengths, bit \
  lengths, the degree of a stored polynomial, small multiples of the stored precision P (4P, \
  5P, 6P, up to 54 lg N since P ≤ 9 lg N) and the list of passes a loop runs over (List.range, \
  List.range', oddList: its length is the number of passes, up to the trial-division bound). \
  Each is a loop bound, index, pass count or exponent, never an operand of a charged step \
  (costs.md §A, loop control)"
def rTest : String :=
  "a comparison, equality or zero test, or a loop of them over stored data (a pivot search over \
  a row, a ∀ over a stored list or over a basis, the equality of two stored lists); the loop of \
  m tests is dominated by the m charges of the same priced step (costs.md §A, comparisons)"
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
def rPrec : String :=
  "a working precision, scale, pass count or series length of the fixed-point chain of \
  Lemma 2.8, computed from the bit length of the input: P₀ = 2⌈log₂ lg N₂⌉ + 80 \
  (ParamsVal.P0), the working precision 2P + ⌊log₂(u/v)⌋ + 10 of lnDyC and halfLn2DyC, the \
  rounding shifts W − P and W − P − 1 of roundDyC, the grid exponent s − 30k of \
  rootDyC, the pass counts \
  lg N₂, P₀ + lg N₂ + 3 and P₀ + 2 lg N₂ + 37 and the scale 3P₀ of the searches, and the \
  series length 2P_log + m + 8, the pow2C exponents P_log and P_log − 1 (the scale 2^{P_log} \
  and the half-scale 2^{P_log−1} of the tuned pair), and the series length m + w + 2 of the \
  grid exponential y_{k,ℓ}. Each is a pass count of pow2C or of an overwrite loop, or an \
  exponent, never an operand of a charged step (costs.md §A, precisions of the Lemma 2.8 chain)"
def rAssemble : String :=
  "the record of Definition 2.7 formed from the computed numerators: each dyadic field is the \
  pair (numerator, scale 2^30 or 2^{P_log}) that the record stores (Params.storedBits counts the \
  numerator), so the cast and the division by the power of two denote the dyadic and no \
  arithmetic is performed on it (costs.md §A, stored parameters; costs.md §B, parameters row)"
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
def rLitMul : String :=
  "a literal small-constant multiple of one already computed or stored integer (4·p, 4·bh, \
  4·den, 10·u_cap in the tuned-pair chain u₀, ℓ*): the multiplier is a fixed constant of the \
  formula (4 or 10), so this is a shift-and-add of one operand, never a product of two \
  computed operands (those are charged `mul` steps); formed once as the operand of the next \
  charged step (costs.md §A, small constants)"
def rParamRead : String :=
  "a read of a quantity stored with the Definition 2.7 record (u_cap, L_grid), a stored \
  parameter used as a constant factor or a comparison bound (costs.md §A, stored parameters; \
  costs.md §B, parameters row)"
def rTunedArg : String :=
  "the arguments handed to the charged tuned-pair chain Tuned.tunedC and its sub-steps: the \
  rational scale X* = num/den formed from two stored integers, the operand bit lengths \
  L_x = 2 lg N and L_y = lg N, and the casts (Nat.cast, Int.cast) that re-represent a stored \
  natural or integer as the rational or integer a primitive expects; each is formed once, \
  consumed as an argument of a charged step, and no cast or division is an operand step \
  (costs.md §A, data movement and casts)"
def rGuard : String :=
  "the range guards TunedIn and TunedOut of the tuned pair, a comparison of a rational or \
  natural with a stored parameter or constant, and the numerator max 1 Y_k of the grid \
  exponential, a comparison with the constant 1 that selects one operand (costs.md §A, \
  comparisons)"
def rYgArg : String :=
  "the argument −ℓ/(10 u_cap) of the grid exponential y_{k,ℓ}: the grid index ℓ over the \
  stored constant 10 u_cap, negated, whose reduced numerator and denominator feed the charged \
  expScaleFloorC; one constant multiple, quotient and negation of stored values, formed once \
  to feed a charged step (costs.md §A)"
def rExpArg : String :=
  "the argument and divisor of a Lemma 2.8 fixed-point evaluation of E_q or T_try, formed from \
  stored values and the constants of Definition 4.5: the dyadic exponent 2Λ̂ (for E_q) and ±κΛ̂ \
  (for T_try, κ ∈ {2, 11/4}), each the stored dyadic Λ̂ times a constant, whose reduced \
  numerator and denominator feed the charged expScaleCeilC; and the divisor 31q of ⌈E²/(31q)⌉, \
  the special-q times the constant 31, which feeds the charged ceilDivNatC. Each is one constant \
  multiple, negation or reduction of a stored value, formed once to feed a charged step, never \
  itself a charged operand step (costs.md §A)"

/-- The reasons a `@[glue_allow op key]` attribute may name, by key (the name of the reason's
definition). `rStored` and `rSetupStored` are not among them: they belong to the central `stored`
and `setupStored` entries, which carry their own checks. -/
def reasonKeys : List (Name × String) :=
  [(`rMove, rMove), (`rCount, rCount), (`rTest, rTest), (`rNeg, rNeg), (`rSign, rSign),
    (`rBit, rBit), (`rRecord, rRecord), (`rUnit, rUnit), (`rConst, rConst), (`rLin, rLin),
    (`rIndex, rIndex), (`rPrec, rPrec), (`rFuel, rFuel), (`rHalve, rHalve), (`rNorm, rNorm),
    (`rPolyEq, rPolyEq),
    (`rSort, rSort), (`rQuot, rQuot), (`rBbit, rBbit), (`rFinal, rFinal), (`rK, rK),
    (`rRelShape, rRelShape), (`rFlist, rFlist), (`rExpArg, rExpArg),
    (`rLitMul, rLitMul), (`rParamRead, rParamRead), (`rTunedArg, rTunedArg),
    (`rGuard, rGuard), (`rYgArg, rYgArg), (`rAssemble, rAssemble)]

open IntegerFactorization in
/-- The ops each reason's text names, by reason key: a `@[glue_allow op key]` whose `op` is not
among `key`'s ops is an error. A reason is prose, and the prose says which operations the step
performs; this table binds the prose to the ops the attributes use it for, so that a reason
cannot be stretched to an operation it does not describe while its text goes unread. Every key of
`reasonKeys` has a row; a row may not be empty.

(The check exists because `rCount` had been stretched that way: its text claimed every value was
"below `lg N + 1`" while its users had grown to include `4P`, `5P`, `6P` — up to `54 lg N` — and
whole pass lists of a loop.) -/
def reasonScope : List (Name × List String) :=
  [(`rMove, [op ``AdjElim.initSt, op ``Comp.listToFin, op ``czNext, op ``czPlace,
      opAt ``DFunLike.coe ``Int, op ``Fin.cast, op ``FlPoly.repZ, op ``FlPoly.toPolyR,
      op ``Function.update, op ``Gauss.firstThree, opAt ``GetElem.getElem ``Nat,
      opAt ``HAdd.hAdd ``Nat, opAt ``HAppend.hAppend ``List, opAt ``HMul.hMul ``Nat,
      op ``LatDraw.stdBasis, op ``List.drop, op ``List.dropLast, op ``List.filter,
      op ``List.flatMap, op ``List.get, op ``List.getD, op ``List.getLastD, op ``List.headD,
      op ``List.map, op ``List.ofFn, op ``List.replicate, op ``List.reverse, op ``List.tail,
      op ``List.zip, op ``Option.bind, op ``Option.getD, op ``Option.join, op ``Option.map,
      op ``PhaseC.accList, op ``PhaseC.ctxOf, op ``PhaseC.relOf, op ``PhaseC.storedV,
      op ``PhaseC.tList, op ``Phase.pairs, op ``Phase.rsOf, op ``ZMod.val, op ``ZPoly.coeffsFZ,
      op ``ZPoly.pad]),
    (`rCount, [opAt ``HAdd.hAdd ``Nat, opAt ``HMul.hMul ``Nat, opAt ``HSub.hSub ``Nat, op ``lg,
      op ``List.length, op ``List.range, op ``List.range', op ``oddList,
      op ``Polynomial.natDegree]),
    (`rTest, [op ``AdjElim.pivotRow, op ``AdjElim.readRow, op ``Finset.decidableMem,
      op ``forall_prop_decidable, op ``instDecidableEqFin, op ``instDecidableEqList,
      op ``instDecidableEqProd, op ``instDecidableEqSide, op ``List.decidableBAll,
      op ``Nat.decidableForallFin]),
    (`rNeg, [op ``abs, opAt ``Neg.neg ``Prod]),
    (`rSign, [op ``AdjElim.pivSign, opAt ``HMod.hMod ``Nat, opAt ``HMul.hMul ``Int,
      opAt ``Int.cast ``ZMod, op ``List.prod, op ``PhaseC.cdExponentTerms, op ``PhaseC.expGTerms,
      op ``Phase.sideList]),
    (`rBit, [op ``ZMod.decidableEq]),
    (`rRecord, [op ``Gauss.recordCol]),
    (`rUnit, [op ``instDecidableEqFin, op ``Pi.single]),
    (`rConst, [opAt ``HPow.hPow ``Int, op ``Nalg, op ``Phase.lambdas]),
    (`rLin, [opAt ``HAdd.hAdd ``Int, opAt ``HAdd.hAdd ``Nat, opAt ``HDiv.hDiv ``Int,
      opAt ``HMul.hMul ``Int, opAt ``HSub.hSub ``Nat, opAt ``Min.min ``Nat]),
    (`rIndex, [opAt ``HAdd.hAdd ``Int]),
    (`rPrec, [opAt ``HAdd.hAdd ``Nat, opAt ``HMul.hMul ``Nat, opAt ``HSub.hSub ``Nat,
      op ``lg, op ``ParamsVal.P0, op ``FixedPoint.expW, op ``FixedPoint.expM, op ``Params.Plog]),
    (`rFuel, [opAt ``HAdd.hAdd ``Nat, op ``Nat.size]),
    (`rHalve, [opAt ``HMod.hMod ``Nat, op ``Primitives.powExps]),
    (`rNorm, [op ``FlPoly.normV]),
    (`rPolyEq, [op ``instDecidableEqList]),
    (`rSort, [op ``List.insertionSort, op ``Primitives.groupL]),
    (`rQuot, [opAt ``HDiv.hDiv ``Nat]),
    (`rBbit, [op ``Nat.size]),
    (`rFinal, [opAt ``HPow.hPow ``Int]),
    (`rK, [opAt ``HPow.hPow ``Int]),
    (`rRelShape, [op ``PhaseC.instDecidableRelShape]),
    (`rFlist, [op ``FormField.flist]),
    (`rExpArg, [opAt ``HMul.hMul ``Rat, opAt ``HMul.hMul ``Int, opAt ``HMul.hMul ``Nat,
      opAt ``Neg.neg ``Rat]),
    (`rLitMul, [opAt ``HMul.hMul ``Int]),
    (`rParamRead, [op ``Params.ucap, op ``Params.Lgrid]),
    (`rTunedArg, [opAt ``HDiv.hDiv ``Rat, opAt ``HMul.hMul ``Nat, opAt ``Int.cast ``Rat, op ``lg,
      opAt ``Nat.cast ``Rat]),
    (`rGuard, [op ``Rat.instDecidableLe, opAt ``Max.max ``Nat]),
    (`rAssemble, [op ``Params.assemble]),
    (`rYgArg, [op ``Tuned.ygT, opAt ``Neg.neg ``Rat])]

open IntegerFactorization.AuditAttr in
/-- The `@[glue_allow op key]` records whose op is outside the scope `reasonScope` gives `key`
(`site | op | key`), and the keys of `reasonKeys` with no scope row or an empty one. -/
def scopeViolations (allows : Array AllowEntry) : List String × List Name := Id.run do
  let mut out : List String := []
  for a in allows do
    if reasonKeys.lookup a.reason |>.isSome then
      match reasonScope.lookup a.reason with
      | some ops => unless ops.contains a.op do
          out := s!"{a.site} | {a.op} | {a.reason}" :: out
      | none => pure ()
  let missing := (reasonKeys.map (·.1)).filter fun k =>
    match reasonScope.lookup k with
    | some ops => ops.isEmpty
    | none => true
  return (out.reverse, missing)

open IntegerFactorization.AuditAttr in
/-- Self-test of `scopeViolations`: an op the reason's scope names passes, one it does not is
reported, and every key of `reasonKeys` has a nonempty scope row. -/
elab "#scope_selftest" : command => do
  let (bad, missing) := scopeViolations
    #[⟨`a, op ``IntegerFactorization.lg, `rCount⟩, ⟨`b, "Nat.gcd", `rCount⟩]
  if bad == [s!"b | Nat.gcd | rCount"] && missing.isEmpty then
    logInfo "reason scope self-test: an op in the reason's scope passes, one outside it is \
      reported, every reason key has a scope"
  else
    logError m!"reason scope self-test failed: reported {bad}, keys with no scope {missing}"

#scope_selftest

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
/-- The central allowlist of the audit of `Factor`: the entries reviewed as a whole (see the
module doc). The entries for one op at one site are the `@[glue_allow]` and `@[glue_ledger]`
attributes on the sites (`siteEntries`). -/
def allowlist : List Entry := [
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
  -- classical decisions, each with the theorem that settles it
  .oracle ``Primitives.paramsTailC (op ``Classical.propDecidable) ``Primitives.out_paramsTailC
    "the verdict `ParamsValid(N)` returned with the record is the classical decision of `Valid` \
    on the computed record; its value is that of `Params.ofN N` (out_paramsTailC). No charged \
    step computes it: the paper's test of ParamsValid is part of Lemma 2.8's (ln N)^{O(1)} \
    computation (PDF p. 12), while here only the parameters are charged (paramsCoreC, costs.md \
    §B, parameters row)",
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
  .setupStored ``PolyCtx.ftil rSetupStored]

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
  let (outOfScope, noScope) := scopeViolations (IntegerFactorization.AuditAttr.allowRecords env)
  unless noScope.isEmpty do
    logError m!"reason keys with no scope row in `reasonScope`: {noScope}"
  unless outOfScope.isEmpty do
    logError m!"{outOfScope.length} @[glue_allow] attributes name a reason whose text does not \
      describe their op (site | op | key); read the reason and say what is true of the op, or \
      use another reason:\n{"\n".intercalate outOfScope}"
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
  if v.uncovered.isEmpty && v.stale.isEmpty && v.badReason.isEmpty && unknown.isEmpty &&
      outOfScope.isEmpty && noScope.isEmpty then
    logInfo m!"glue audit: 0 unexplained findings, 0 stale entries; {allowed.size} allowed \
      findings, {v.known.size} known defects"

/-- The roots: `Factor`, and the algorithm `prim.sqrtC` of Lemma 5.2, which `Factor` runs in its
normal form `Phase.sqrtChargeC` (one charge of `sqrtC`'s cost, `Phase.sqrtChargeC_eq`). -/
def roots : List Name :=
  [``IntegerFactorization.Factor, ``IntegerFactorization.Primitives.sqrtC]

elab "#glue_audit" : command => runAudit roots allowlist

#glue_audit

end GlueAudit
