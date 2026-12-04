module

public meta import Lean.Elab.Command

public meta section

/-!
Audit attributes: the per-site entries of the audits in `scripts/`, recorded next to the code they
cover, so that changes to different sites do not meet in one central list.

* `@[glue_allow op key]`, `@[glue_allow op@T key]` on a site of the glue audit
  (`scripts/GlueAudit.lean`): the finding `op` at this site is allowed, for the reason named by
  `key`, one of the reasons defined in `scripts/GlueAudit.lean` (`rMove`, `rTest`, …). `op`
  is a constant; for a class method or cast, `@T` names the head of its result type, as the
  audit's op keys do (`HAdd.hAdd@Nat`). Repeatable: one attribute per op allowed at the site.
* `@[glue_ledger "value" "reason"]` on a charge site of the glue audit: the charged value whose
  key is `value` is a ledger line of this site, with its `docs/costs.md` §B or §C row in `reason`.
* `@[stated_cost field]` on a site charged a cost the paper states (`scripts/Audit.lean`): the
  site reads the field `field` of `StatedStepCosts`.

The attributes only record data: the op and the type `glue_allow` names must be constants, nothing
else is checked here. The audits in `scripts/` read the records and do all checking: an unknown
reason key, an entry that covers no finding (stale), a site that reads a field it does not declare.
The records are exported uniformly at every level of the module system (exported, server and
private), so the scripts, which import the project without the module system, read them all.
-/

open Lean Elab

namespace IntegerFactorization.AuditAttr

/-- A `@[glue_allow op key]` record: the op `op` (an op key of the glue audit) is allowed at
`site`, for the reason named `reason`. -/
structure AllowEntry where
  site : Name
  op : String
  reason : Name
  deriving Inhabited, Repr

/-- A `@[glue_ledger value reason]` record: the charged value with key `value` at `site`, with its
`docs/costs.md` row. -/
structure LedgerEntry where
  site : Name
  value : String
  reason : String
  deriving Inhabited, Repr

/-- A `@[stated_cost field]` record: `site` reads the field `field` of `StatedStepCosts`. -/
structure StatedCostEntry where
  site : Name
  field : Name
  deriving Inhabited, Repr

/-- The records of one attribute: the state is the imported modules' records, one array per
module, kept as imported (no work at import); the current module's records are the extension's
local entries. -/
abbrev RecordExt (α : Type) := SimplePersistentEnvExtension α (Array (Array α))

/-- An extension holding records of type `α`, exported uniformly at every level. -/
def mkRecordExt (α : Type) (name : Name) : IO (RecordExt α) :=
  registerSimplePersistentEnvExtension {
    name
    addImportedFn := id
    addEntryFn := fun s _ => s }

initialize allowExt : RecordExt AllowEntry ←
  mkRecordExt AllowEntry `IntegerFactorization.AuditAttr.allowExt
initialize ledgerExt : RecordExt LedgerEntry ←
  mkRecordExt LedgerEntry `IntegerFactorization.AuditAttr.ledgerExt
initialize statedCostExt : RecordExt StatedCostEntry ←
  mkRecordExt StatedCostEntry `IntegerFactorization.AuditAttr.statedCostExt

/-- All records of `ext` in `env`: those of every imported module, then the current module's. -/
def records {α : Type} (ext : RecordExt α) (env : Environment) : Array α :=
  (ext.getState env).flatten ++ (ext.getEntries env).reverse.toArray

/-- The records of `@[glue_allow]`. -/
def allowRecords (env : Environment) : Array AllowEntry := records allowExt env
/-- The records of `@[glue_ledger]`. -/
def ledgerRecords (env : Environment) : Array LedgerEntry := records ledgerExt env
/-- The records of `@[stated_cost]`. -/
def statedCostRecords (env : Environment) : Array StatedCostEntry := records statedCostExt env

/-- Fails unless the attribute `attr` is global and `decl` is declared in the current module. -/
def checkSite (attr decl : Name) (kind : AttributeKind) : AttrM Unit := do
  unless kind == .global do throwAttrMustBeGlobal attr kind
  unless ((← getEnv).getModuleIdxFor? decl).isNone do throwAttrDeclInImportedModule attr decl

/-- `@[glue_allow op key]` or `@[glue_allow op@T key]`: see the module doc. -/
syntax (name := glue_allow) "glue_allow " ident (noWs "@" noWs ident)? ppSpace ident : attr

/-- `@[glue_ledger "value" "reason"]`: see the module doc. -/
syntax (name := glue_ledger) "glue_ledger " str ppSpace str : attr

/-- `@[stated_cost field]`: see the module doc. -/
syntax (name := stated_cost) "stated_cost " ident : attr

initialize registerBuiltinAttribute {
  name := `glue_allow
  descr := "glue audit: an allowed op at this site, with the key of its reason"
  add := fun decl stx kind => do
    checkSite `glue_allow decl kind
    -- `glue_allow` op (`@` ty)? key
    let c ← realizeGlobalConstNoOverloadWithInfo stx[1]
    -- the optional part is a null node: empty, or the two children `@` and ty
    let op ← if stx[2].getNumArgs == 2 then
        pure s!"{c}@{← realizeGlobalConstNoOverloadWithInfo stx[2][1]}"
      else pure (toString c)
    modifyEnv (allowExt.addEntry · { site := decl, op, reason := stx[3].getId })
}

initialize registerBuiltinAttribute {
  name := `glue_ledger
  descr := "glue audit: a ledger line of this charge site, with its docs/costs.md row"
  add := fun decl stx kind => do
    checkSite `glue_ledger decl kind
    match stx with
    | `(attr| glue_ledger $v:str $r:str) =>
      modifyEnv (ledgerExt.addEntry · { site := decl, value := v.getString, reason := r.getString })
    | _ => throwUnsupportedSyntax
}

initialize registerBuiltinAttribute {
  name := `stated_cost
  descr := "project audit: this site reads the given field of StatedStepCosts"
  add := fun decl stx kind => do
    checkSite `stated_cost decl kind
    match stx with
    | `(attr| stated_cost $f:ident) =>
      modifyEnv (statedCostExt.addEntry · { site := decl, field := f.getId })
    | _ => throwUnsupportedSyntax
}

end IntegerFactorization.AuditAttr
