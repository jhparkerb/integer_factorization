import IntegerFactorization

/-!
Glue audit: the work `Factor` does outside its charges.

A cost is charged only where the code says so: a `Comp.charge` (a `StatedStepCosts` field or a
named `(ln N)^{O(1)}` charge), a `DetCost.run` of a §2.1 primitive, a coin, a sampler. Anything a
Lean term computes elsewhere (the value of a `Comp.pure`, the test of an `if`, an argument passed
to the next call) is free. This audit walks every definition the code of `Factor` reaches and
fails on any computation outside a charge that is not on the allowlist below, where each entry
carries its justification (a `docs/costs.md` row, a paper page or a theorem).

Walk. From the root, each project definition reached in a data position is walked: its body
(the right side of `f.eq_def` for a recursive definition), with `let`s inlined. Proofs, types,
prices (terms of type `ℕ∞`, `ℝ≥0∞`), implicit arguments and instance arguments are skipped,
except instances of `Decidable _`, which are the free test of an `if` and are walked.

Classification of each constant `c` reached at site `s` (the definition being walked):
* kernel (`Comp.pure`, `bind`, `seqWith`, `coin`, `charge`, `iterate`, `diverge`, `race`,
  `DetCost.run`, `DetPrim.run`): trusted (item 3's review), not walked. A raw lambda over the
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

The audit fails on a finding, K-finding, oracle or ledger line that no entry covers, on an entry
that covers nothing (stale), on a missing root and on zero sites walked. It prints the ledger,
the free-closed helpers and every allowed finding with its reason.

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
    ``Comp.diverge, ``race, ``DetCost.run, ``DetPrim.run]

open IntegerFactorization in
/-- Constructors that build a cost by hand: a K-finding wherever a site builds one. -/
def costCtors : List Name := [``DetCost.mk, ``DetPrim.mk, ``Cost.mk, ``StatedCost.mk]

open IntegerFactorization in
/-- The steps that read coins: the coin and the §2.1 samplers. -/
def coinReads : List Name :=
  [``Comp.coin, ``Primitives.uniform, ``Primitives.bernoulli, ``Primitives.irredF3]

/-- Classical decisions and choices. -/
def oracleNames : List Name :=
  [``Classical.propDecidable, ``Classical.dec, ``Classical.decPred, ``Classical.decRel,
    ``Classical.decEq, ``Classical.choose, ``Exists.choose, ``Classical.epsilon,
    ``Classical.indefiniteDescription, ``Classical.choice]

/-- The base list: ops the paper never charges (`docs/costs.md` §A), each with its class. -/
def baseFree : List (String × String) :=
  let cmp := "comparison, equality or zero test (costs.md §A)"
  let bool := "Boolean connective (costs.md §A)"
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

abbrev M := StateRefT St MetaM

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
    unless pi.fromClass do return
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
  let ((), st) ← go.run {}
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

/-- Whether a reason cites a `docs/costs.md` row or a paper page. -/
def reasonOk (r : String) : Bool :=
  ["costs.md §A", "costs.md §B", "costs.md §C", "PDF p."].any fun k => (r.splitOn k).length > 1

/-- The entries' covered (site, op, kind) triples, with `none` sites for `.all`. -/
def Entry.covers : Entry → Finding → Bool
  | .allow o .all _, f => f.kind == .op && f.op == o
  | .allow o (.only l) _, f => f.kind == .op && f.op == o && l.contains f.site
  | .ledger s v _, f => f.kind == .ledger && f.site == s && f.op == v
  | .kernel s w _, f => f.kind == .kernel && f.site == s && f.op == w
  | .oracle s o _ _, f => f.kind == .oracle && f.site == s && f.op == o

/-- The reason of an entry. -/
def Entry.reason : Entry → String
  | .allow _ _ r | .ledger _ _ r | .kernel _ _ r | .oracle _ _ _ r => r

/-- The single (site, op) items of an entry, for the staleness check: an `.all` entry is one
item, an `.only` entry one item per site. -/
def Entry.items : Entry → List (Option Name × String)
  | .allow o .all _ => [(none, o)]
  | .allow o (.only l) _ => l.map fun s => (some s, o)
  | .ledger s v _ => [(some s, v)]
  | .kernel s w _ => [(some s, w)]
  | .oracle s o _ _ => [(some s, o)]

/-- The check of a result against an allowlist: the uncovered findings, the stale entry items,
and the entries whose reason cites nothing. -/
structure Verdict where
  uncovered : Array Finding
  stale : Array (Option Name × String)
  badReason : Array String

/-- Check `r` against `allow`. -/
def check (r : Result) (allow : List Entry) : Verdict := Id.run do
  let uncovered := r.findings.filter fun f => !allow.any (·.covers f)
  let mut stale := #[]
  for e in allow do
    for (s?, o) in e.items do
      let hit := r.findings.any fun f => e.covers f && f.op == o && (s?.all (· == f.site))
      unless hit do stale := stale.push (s?, o)
  let badReason := (allow.filter fun e => !reasonOk e.reason).toArray.map fun e =>
    toString (e.items.map fun (s, o) => s!"{s.getD `all} | {o}")
  return ⟨uncovered, stale, badReason⟩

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
noncomputable def root (N : ℕ) (c : Comp ℕ) : Comp ℕ :=
  p1 N >>=ᶜ fun _ => p2 N >>=ᶜ fun _ => p3 prim N >>=ᶜ fun _ => p4 >>=ᶜ fun _ =>
  p5 N >>=ᶜ fun _ => p6 N >>=ᶜ fun _ => p7 N >>=ᶜ fun _ => p8 c >>=ᶜ fun _ =>
  p9 N >>=ᶜ fun _ => n1 prim N N >>=ᶜ fun _ => n2 N N >>=ᶜ fun _ => n3 N N >>=ᶜ fun _ =>
  n4 N N >>=ᶜ fun _ => n5 N >>=ᶜ fun _ => n6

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
  ⟨``Plant.p9, op ``IntegerFactorization.DetCost.mk, .kernel⟩]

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
  let controls := [``Plant.n1, ``Plant.n2, ``Plant.n3, ``Plant.n4, ``Plant.n5, ``Plant.n6]
  let dirty := controls.filter fun c => got.any (·.site == c)
  let v := check r [.allow "Nat.nonexistent" (.only [``Plant.p1]) "costs.md §A (stale test)"]
  let staleOk := v.stale.size == 1
  if missing.isEmpty && extra.isEmpty && missingL.isEmpty && dirty.isEmpty && staleOk then
    logInfo m!"self-test: {plantExpected.length} planted findings flagged, {controls.length} \
      controls clean, stale entry detected"
  else
    logError m!"self-test failed: missing {missing.map fun f => s!"{f.site} | {f.op} | {f.kind}"}; \
      extra {extra.toList.map fun f => s!"{f.site} | {f.op} | {f.kind}"}; missing ledger \
      {missingL.map fun f => s!"{f.site} | {f.op}"}; dirty controls {dirty}; stale entries \
      detected {v.stale.size} (expected 1)"

#glue_selftest

end GlueAudit
