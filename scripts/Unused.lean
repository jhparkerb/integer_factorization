import IntegerFactorization

/-!
Unused-declaration report: lists the declarations of the project that nothing needs, grouped by
module.

A declaration is needed if it is reachable from a root through the constants that types and
values use. The roots are:

* `Theorem_1_1`, `nonempty_primitives`, `primitivesWitness` and `StatedStepCosts.nonempty`;
* the names in the `example`s of the project (`PrimitivesInhabited.lean`,
  `StatedStepCostsExact.lean` and the smoke tests), read from the source;
* the names the scripts in `scripts/` quote (``` ``X ``` and `` `X `` in their code, outside
  comments), and the names of `docs/factor-vs-paper.md`, whose anchors `scripts/FactorMap.lean`
  checks;
* the keep-list `keep`: supporting evidence that `docs/costs.md` cites, each entry with its reason.

Instances and lemmas that a proof uses, through type-class search, `simp` or a tactic, appear in
its term and are followed with it. Two kinds of use leave no trace in a term and are followed
explicitly: a `@[simp]` lemma proved by `rfl` (`dsimp` and `simp` rewrite with it by unfolding)
is needed when a needed declaration that can see it (in a module that imports its module) mentions
the head of its left side; and a declaration of a meta-level type (notation,
macros, elaborators: a type in the `Lean` namespace) is a root. A constant generated with another
(constructors, recursors, projections, `ext` lemmas, `where` functions: see `owner`) is reported
with the declaration it belongs to, which is needed if any of its parts is.

A self-test runs first: planted declarations (a needed chain, a dead one, an `rfl` simp lemma
on a needed head and one on a dead head, a notation, a structure used only through a projection)
must be classified exactly.

The report is informational: `scripts/status.sh` prints it and does not fail on it. Run with
`lake env lean scripts/Unused.lean` from the repository root.
-/

open Lean Elab Command Meta

namespace Unused

/-- A kept declaration: its name and the reason it is kept although the proof does not use it. -/
structure Keep where
  name : Name
  reason : String

/-- The keep-list: declarations `docs/costs.md` cites as supporting evidence. -/
def keep : List Keep := [
  ⟨`IntegerFactorization.lemma_5_2_alg,
    "costs.md §B, Lemma 5.2 row: Lemma 5.2 as the paper states it (value and cost of prim.sqrtC)"⟩,
  ⟨`IntegerFactorization.nonempty_detPrimitives,
    "costs.md §B: each deterministic primitive charged exactly its stated bound is satisfiable"⟩,
  ⟨`IntegerFactorization.PolyCtx.space_lapSampler_le,
    "costs.md §D, Lemma 4.2(2) sampler row: the sampler's space"⟩,
  ⟨`IntegerFactorization.Primitives.time_lgC_basis_le,
    "costs.md §D, non-skewness row: the stated time of nonSkewC is achievable"⟩,
  ⟨`IntegerFactorization.Primitives.space_lgC_basis_le,
    "costs.md §D, non-skewness row: the stated space of nonSkewC is achievable"⟩,
  ⟨`IntegerFactorization.DescCtx.descentTreeC_sb,
    "costs.md §D, DescentTree per tree row: the tree's space"⟩]

/-- The fixed roots. -/
def fixedRoots : List Name :=
  [`IntegerFactorization.Theorem_1_1, `IntegerFactorization.nonempty_primitives,
   `IntegerFactorization.primitivesWitness, `IntegerFactorization.StatedStepCosts.nonempty]

/-! ### The walk -/

/-- The constants `ci` uses: those of its type and value, and the constructors of an inductive
type. -/
def uses (ci : ConstantInfo) : Array Name :=
  let base := ci.getUsedConstantsAsSet.toArray
  match ci with
  | .inductInfo v => base ++ v.ctors.toArray ++ v.all.toArray
  | _ => base

/-- The constants reachable from `roots`. -/
def cone (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := roots
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    for c in uses ci do
      unless seen.contains c do stack := stack.push c
  return seen

/-- Whether `ty`, after its binders, is a meta-level type (notation, macro, elaborator): its head
is in the `Lean` namespace and it is not a proposition or data type of the object level. -/
def isMetaType (ty : Expr) : Bool :=
  match ty.getForallBody.getAppFn.constName? with
  | some h => (`Lean).isPrefixOf h
  | none => false

/-- The head constant of the left side of a `@[simp]` lemma's statement (`=` or `↔`). -/
def lhsHead (ty : Expr) : MetaM (Option Name) :=
  forallTelescopeReducing ty fun _ body => do
    let body ← whnfR body
    match body.eq? with
    | some (_, l, _) => return l.getAppFn.constName?
    | none => match body.iff? with
      | some (l, _) => return l.getAppFn.constName?
      | none => return body.getAppFn.constName?

/-- The declaration a constant is reported with: itself, or, for a constant generated with
another, that one. A constructor, recursor or projection belongs to its inductive type; any
other constant without its own declaration range, or whose range lies within the range of its
namespace's declaration in the same module (an `ext` lemma, a `where` function), belongs to that
declaration. -/
partial def owner (n : Name) : MetaM Name := do
  let env ← getEnv
  match env.find? n with
  | some (.ctorInfo v) => return v.induct
  | some (.recInfo v) => return v.getMajorInduct
  | _ => pure ()
  if isAuxRecursor env n || isNoConfusion env n then return ← owner n.getPrefix
  if let some pi ← getProjectionFnInfo? n then
    if let some (.ctorInfo v) := env.find? pi.ctorName then return v.induct
  let p := n.getPrefix
  unless env.contains p && env.getModuleIdxFor? p == env.getModuleIdxFor? n do return n
  let r ← findDeclarationRanges? n
  match r with
  | none => owner p
  | some r => do
    let some rp ← findDeclarationRanges? p | return n
    if rp.range.pos.line ≤ r.range.pos.line && r.range.endPos.line ≤ rp.range.endPos.line then
      owner p
    else return n

/-- The verdict of a walk: the reported declarations in scope, each needed or not. -/
structure Verdict where
  needed : NameSet
  dead : Array Name

/-- Walk from `roots`, following `rfl` simp lemmas and meta-level declarations, and classify the
declarations of `scope` (by their owners). -/
def classify (scope : Name → Bool) (roots : Array Name) : MetaM Verdict := do
  let env ← getEnv
  let simpLemmas := (simpExtension.getState env).lemmaNames
  let mut decls : Array Name := #[]
  for (n, ci) in env.constants.toList do
    unless scope n do continue
    if ((privateToUserName? n).getD n).isInternalDetail then continue
    if isMetaType ci.type then continue
    decls := decls.push n
  let metaRoots := (env.constants.toList.filter fun (n, ci) => scope n && isMetaType ci.type).map
    (·.1)
  -- rfl simp lemmas in scope, with the head of their left side
  let mut rflSimp : Array (Name × Name) := #[]
  for n in decls do
    if simpLemmas.contains (.decl n) && (← isRflTheorem n) then
      if let some ci := env.find? n then
        if let some h ← lhsHead ci.type then rflSimp := rflSimp.push (n, h)
  -- for each of their modules, which modules import it (the current module imports every one)
  let idx : Std.HashMap Name Nat := env.header.moduleNames.zipIdx.foldl (init := {})
    fun m (n, i) => m.insert n i
  let mut importers : Std.HashMap Nat (Array Bool) := {}
  for (n, _) in rflSimp do
    let some m := env.getModuleIdxFor? n | continue
    if importers.contains m.toNat then continue
    let mut imp : Array Bool := #[]
    for (d, i) in env.header.moduleData.zipIdx do
      imp := imp.push (i == m.toNat || d.imports.any fun j => (idx.get? j.module).any (imp[·]!))
    importers := importers.insert m.toNat imp
  -- the lemma is needed if a needed declaration that sees it (in a module importing its module)
  -- mentions the head of its left side
  let sees := fun (n c : Name) => match env.getModuleIdxFor? n, env.getModuleIdxFor? c with
    | some m, some k => ((importers.get? m.toNat).map (·[k.toNat]!)).getD true
    | _, _ => true
  let mut rs := roots ++ metaRoots.toArray
  let mut live := cone env rs
  let mut changed := true
  while changed do
    changed := false
    for (n, h) in rflSimp do
      if live.contains n || !live.contains h then continue
      let users := live.toList.filter fun c => scope c && sees n c &&
        ((env.find? c).map fun ci => (uses ci).contains h).getD false
      unless users.isEmpty do
        rs := rs.push n; changed := true
    if changed then live := cone env rs
  -- owners: a declaration is needed if any of its parts is
  let mut owners : Std.HashMap Name Bool := {}
  for n in decls do
    let o ← owner n
    -- a generated lemma about a declaration of another project (`ZMod.chineseRemainder.congr_simp`)
    if (← findDeclarationRanges? o).isNone then continue
    owners := owners.insert o (owners.getD o false || live.contains n)
  let mut needed : NameSet := {}
  let mut dead := #[]
  for (o, l) in owners.toList do
    if l then needed := needed.insert o else dead := dead.push o
  return ⟨needed, dead.qsort Name.lt⟩

/-! ### Roots read from the source -/

/-- The code of a Lean source, with comments and string literals replaced by spaces. -/
def leanCode (src : String) : String := Id.run do
  let cs := src.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  let mut depth := 0
  let mut inStr := false
  let mut inLine := false
  while i < cs.size do
    let c := cs[i]!
    let d := cs[i+1]?.getD ' '
    if inLine then
      if c == '\n' then inLine := false; out := out.push c else out := out.push ' '
      i := i + 1
    else if depth > 0 then
      if c == '/' && d == '-' then depth := depth + 1; out := out ++ #[' ', ' ']; i := i + 2
      else if c == '-' && d == '/' then depth := depth - 1; out := out ++ #[' ', ' ']; i := i + 2
      else out := out.push (if c == '\n' then c else ' '); i := i + 1
    else if inStr then
      if c == '\\' then out := out ++ #[' ', ' ']; i := i + 2
      else
        if c == '"' then inStr := false
        out := out.push (if c == '\n' then c else ' '); i := i + 1
    else if c == '-' && d == '-' then inLine := true; out := out ++ #[' ', ' ']; i := i + 2
    else if c == '/' && d == '-' then depth := 1; out := out ++ #[' ', ' ']; i := i + 2
    else if c == '"' && !(i > 0 && cs[i-1]! == '\'') then
      inStr := true; out := out.push ' '; i := i + 1
    else out := out.push c; i := i + 1
  return String.ofList out.toList

/-- Characters of a name token. -/
def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '\'' || c == '!' || c == '?' ||
    "₀₁₂₃₄₅₆₇₈₉ᵢⱼₖₘₙ".contains c || (c.toNat ≥ 0x370 && c.toNat < 0x2000) ||
    c == '«' || c == '»'

/-- The name tokens of `s`: maximal runs of name characters that start with a letter or `_`. -/
def tokens (s : String) : Array String := Id.run do
  let mut out := #[]
  let mut cur := ""
  for c in s.toList ++ [' '] do
    if nameChar c then cur := cur.push c
    else
      let t := String.ofList (cur.toList.reverse.dropWhile (· == '.')).reverse
      if !t.isEmpty && (t.front.isAlpha || t.front == '_' || t.front.toNat ≥ 0x370) then
        out := out.push t
      cur := ""
  return out

/-- The tokens of `code` quoted by a backtick (`` `X `` or ``` ``X ```). -/
def quoted (code : String) : Array String := Id.run do
  let parts := code.splitOn "`"
  let mut out := #[]
  for p in parts.drop 1 do
    if let some t := (tokens p).toList.head? then
      if p.startsWith t then out := out.push t
  return out

/-- The `example` blocks of `code`: from each line that starts with `example` to the next line
that starts a command at column 0. -/
def examples (code : String) : Array String := Id.run do
  let mut out := #[]
  let mut cur : Option String := none
  for l in code.splitOn "\n" do
    let starts := !l.isEmpty && !l.front.isWhitespace
    if starts then
      if let some b := cur then out := out.push b
      cur := if l.startsWith "example" then some l else none
    else if let some b := cur then cur := some (b ++ "\n" ++ l)
  if let some b := cur then out := out.push b
  return out

/-- The project constants a token can name: those whose name ends with the token's components;
if there are none, those that end with the token without its first component (dot notation on a
variable, `prim.sqrtC`), and so on. -/
def resolve (byLast : Std.HashMap String (Array Name)) (t : String) : Array Name := Id.run do
  let comps := (t.splitOn ".").filter (!·.isEmpty)
  let mut cs := comps
  while !cs.isEmpty do
    let some last := cs.getLast? | break
    let cands := (byLast.getD last #[]).filter fun n =>
      let nc := n.components.map toString
      nc.length ≥ cs.length && nc.drop (nc.length - cs.length) == cs
    unless cands.isEmpty do return cands
    cs := cs.drop 1
  return #[]

/-- The project constants, by the last component of their name. -/
def byLastComponent (env : Environment) (scope : Name → Bool) : Std.HashMap String (Array Name) :=
  env.constants.fold (init := {}) fun m n _ =>
    if scope n then
      let k := match n with
        | .str _ s => s
        | _ => ""
      m.insert k ((m.getD k #[]).push n)
    else m

/-! ### Self-test -/

namespace Plant
/-- A needed definition. -/
def used (n : Nat) : Nat := n + 1
/-- A definition only rflHead and rootThm read. -/
def head (n : Nat) : Nat := used n
/-- An `rfl` simp lemma on a needed head: needed (dsimp may rewrite with it, leaving no trace). -/
@[simp] theorem rflHead (n : Nat) : head n = n + 1 := rfl
/-- A dead definition. -/
def dead (n : Nat) : Nat := n + 2
/-- An `rfl` simp lemma on a dead head: dead. -/
@[simp] theorem rflDead (n : Nat) : dead n = n + 2 := rfl
/-- A structure used only through a projection: needed with all its parts. -/
@[ext] structure S where
  a : Nat
  b : Nat
/-- A notation: a root. -/
scoped notation "⟦" x "⟧ᵤ" => used x
/-- The root. -/
theorem rootThm (s : S) : head s.a = s.a + 1 := by simp
/-- A dead theorem about a needed definition. -/
theorem deadThm : used 0 = 1 := rfl
end Plant

/-- The planted declarations the self-test must report dead. -/
def plantDead : List Name := [``Plant.dead, ``Plant.rflDead, ``Plant.deadThm]

/-- The planted declarations the self-test must report needed. -/
def plantNeeded : List Name := [``Plant.used, ``Plant.head, ``Plant.rflHead, ``Plant.S,
  ``Plant.rootThm]

elab "#unused_selftest" : command => liftTermElabM do
  let v ← classify (fun n => (`Unused.Plant).isPrefixOf n) #[``Plant.rootThm]
  let wrongDead := plantNeeded.filter v.dead.contains
  let missedDead := plantDead.filter (!v.dead.contains ·)
  let extraDead := v.dead.toList.filter (!plantDead.contains ·)
  -- the source readers
  let code := leanCode ("def a := 1 -- `Plant.nope\n/- ``Plant.nope -/\n" ++
    "example : Plant.used 0 = 1 := rfl\ntheorem t := ``Plant.dead \"``Plant.nope\"\n")
  let ex := examples code
  let q := quoted code
  let srcOk := ex.size == 1 && (tokens ex[0]!).contains "Plant.used" && q.toList == ["Plant.dead"]
  if wrongDead.isEmpty && missedDead.isEmpty && extraDead.isEmpty && srcOk then
    logInfo m!"self-test: {plantDead.length} planted dead declarations reported, \
      {plantNeeded.length} needed ones not; source readers ok"
  else
    logError m!"self-test failed: needed reported dead {wrongDead}; dead not reported \
      {missedDead}; reported dead, not planted {extraDead}; source readers ok {srcOk} \
      (examples {ex}, quoted {q})"

#unused_selftest

/-! ### The report -/

/-- Whether `n` is a declaration of the project (a module under `IntegerFactorization`). -/
def inProject (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => (`IntegerFactorization).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

/-- The module of a project declaration. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- The `.lean` files under a directory. -/
def leanFiles (d : System.FilePath) : IO (Array System.FilePath) := do
  return (← d.walkDir).filter (·.extension == some "lean")

elab "#unused" : command => liftTermElabM do
  let env ← getEnv
  let scope := inProject env
  let byLast := byLastComponent env scope
  let mut roots : Array Name := fixedRoots.toArray ++ (keep.map (·.name)).toArray
  for k in keep do
    unless env.contains k.name do logError m!"keep-list entry {k.name} names nothing"
  for r in fixedRoots do
    unless env.contains r do logError m!"root {r} not found"
  -- examples of the project
  let mut nEx : Nat := 0
  for f in ← leanFiles "IntegerFactorization" do
    for b in examples (leanCode (← IO.FS.readFile f)) do
      nEx := nEx + 1
      for t in tokens b do roots := roots ++ resolve byLast t
  -- names the scripts quote
  let mut nScript : Nat := 0
  for f in ← leanFiles "scripts" do
    if f.fileName == some "Unused.lean" then continue
    for t in quoted (leanCode (← IO.FS.readFile f)) do
      let r := resolve byLast t
      nScript := nScript + r.size
      roots := roots ++ r
  -- the names of docs/factor-vs-paper.md (anchors checked by scripts/FactorMap.lean)
  for l in (← IO.FS.readFile "docs/factor-vs-paper.md").splitOn "\n" do
    for (s, i) in (l.splitOn "`").zipIdx do
      if i % 2 == 1 then
        for t in tokens s do roots := roots ++ resolve byLast t
  let v ← classify scope roots
  let mut byMod : Std.HashMap Name (Array Name) := {}
  for n in v.dead do
    let m := moduleOf env n
    byMod := byMod.insert m ((byMod.getD m #[]).push n)
  let mods := byMod.toArray.qsort fun a b => a.1.lt b.1
  let kind := fun (n : Name) => match env.find? n with
    | some (.thmInfo _) => "thm" | some (.defnInfo _) => "def" | some (.inductInfo _) => "ind"
    | some (.opaqueInfo _) => "opaque" | some (.axiomInfo _) => "axiom" | _ => "other"
  let mut lines : Array String := #[]
  for (m, ns) in mods do
    lines := lines.push s!"{m} ({ns.size}):"
    for n in ns do lines := lines.push s!"  {kind n} {n}"
  let nThm := v.dead.filter (kind · == "thm") |>.size
  logInfo m!"roots: {fixedRoots.length} fixed, {nEx} examples, {nScript} script names, \
    {keep.length} kept; {v.needed.size} declarations needed"
  if v.dead.isEmpty then
    logInfo m!"unused declarations: none"
  else
    logWarning m!"unused declarations: {v.dead.size} ({nThm} theorems, \
      {v.dead.size - nThm} others) in {mods.size} modules:\n{"\n".intercalate lines.toList}"

#unused

end Unused
