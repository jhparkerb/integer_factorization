import IntegerFactorization

/-!
Unused-declaration report: lists the declarations of the project that nothing needs, grouped by
module.

A declaration is needed if it is reachable from a root through the constants that types and
values use. The roots are:

* `Theorem_1_1`, the stronger facts stated after it (`factor_halts`, `factor_halts_within`),
  `nonempty_primitives`, `primitivesWitness` and `Theorem_1_1_realized` (Theorem 1.1 with
  `Primitives` discharged by the concrete witness);
* the names in the `example`s of the project (the smoke tests), read from the source;
* the names the scripts in `scripts/` use in their code, outside comments and strings — quoted
  (``` ``X ```, `` `X ``) or written plainly, as the audit scripts write
  `AuditAttr.allowRecords` — and the names of `docs/factor-vs-paper.md`, whose anchors
  `scripts/FactorMap.lean` checks;
* the keep-list `keep`: supporting evidence that a document cites, each entry with its reason.

Instances and lemmas that a proof uses, through type-class search, `simp` or a tactic, appear in
its term and are followed with it. Three kinds of use leave no trace in a term and are followed
from the source:

* a declaration is needed if the source text of a needed one names it (comments, strings and case
  tags such as `| nil =>` removed; a token is resolved as Lean would, in the innermost namespace
  of the declaration that has it, then in a namespace the file opens, else among the declarations
  whose name ends with it that the module can see, the needed ones if any: nameIn). This keeps a
  lemma named to `simp only` or `dsimp`, which may rewrite with an `rfl` lemma by unfolding, and
  a lemma named to a tactic alternative that failed;
* a `@[simp]` lemma proved by `rfl` is needed if a needed declaration that can see it (in a module
  that imports its module) mentions the head of its left side;
* a syntax declaration (`syntax`, `notation`, `macro`) is needed if the source of a needed
  declaration that can see it contains one of its atoms; its macros and elaborators then are, with
  the names in their source.

A constant generated with another (constructors, recursors, projections, `ext` lemmas, `where`
functions: see `owner`) is reported with the declaration it belongs to, which is needed if any of
its parts is.

A self-test runs first: planted declarations (a needed chain, a dead one, an `rfl` simp lemma on a
needed head and one on a dead head, an `rfl` lemma named only to `simp only`, a notation and a
tactic a root uses, a tactic only a dead theorem uses and the lemma only its expansion names, a
structure used only through a projection) must be classified exactly, and the source readers must
skip comments and strings.

The report is informational: `scripts/status.sh` prints it and does not fail on it. Run with
`lake env lean scripts/Unused.lean` from the repository root.
-/

open Lean Elab Command Meta

namespace Unused

/-- A kept declaration: its name and the reason it is kept although the proof does not use it. -/
structure Keep where
  name : Name
  reason : String

/-- The keep-list: declarations a document (`docs/costs.md`, `docs/classical-inputs.md`,
`docs/DEVIATIONS.md`, `docs/known-defects.md`) cites as supporting evidence. -/
def keep : List Keep := [
  ⟨`IntegerFactorization.DetPrimitives.detB_perfectPowerC,
    "perfectPower is derivable from the core ops mul, add, divmod with proven O(lg⁵ n) cost"⟩,
  ⟨`IntegerFactorization.DetPrimitives.detB_modpowSqC,
    "modpow is derivable from the core ops mul, divmod with proven O(lg e · lg²m) cost"⟩,
  ⟨`IntegerFactorization.nonempty_detPrimitives,
    "costs.md §B: each deterministic primitive charged exactly its stated bound is satisfiable"⟩,
  ⟨`IntegerFactorization.PolyCtx.space_lapSampler_le,
    "costs.md §D, Lemma 4.2(2) sampler row: the sampler's space"⟩,
  ⟨`IntegerFactorization.DescCtx.descentTreeC_sb,
    "costs.md §D, DescentTree per tree row: the tree's space"⟩,
  ⟨`IntegerFactorization.exists_artinSymbolEq,
    "classical-inputs.md C7: `ArtinSymbolEq` has a class for every unramified prime"⟩,
  ⟨`IntegerFactorization.ArtinSymbolEq.unique,
    "classical-inputs.md C7: `ArtinSymbolEq` has only one class per unramified prime"⟩,
  ⟨`IntegerFactorization.DescCtx.algNodeC_fuel_add,
    "DEVIATIONS (loop-bounds): extra fuel gives the same computation: fuel branches \
     unreachable"⟩,
  ⟨`IntegerFactorization.DescCtx.depth_le_J,
    "DEVIATIONS (loop-bounds): the root's fuel J covers every depth"⟩,
  ⟨`IntegerFactorization.Primitives.det2_sizeReduce_swap,
    "DEVIATIONS (loop-bounds): the swapped pair is again a basis: lgPassC zero branches \
     never taken"⟩,
  ⟨`IntegerFactorization.DescCtx.wtC_range_node,
    "costs.md §C, w̃ row: every wtC call at a node is in Lemma 3.5(1)'s range"⟩,
  ⟨`IntegerFactorization.DescCtx.wtC_range_root,
    "costs.md §C, w̃ row: every wtC call at the root is in Lemma 3.5(1)'s range"⟩,
  ⟨`IntegerFactorization.Params.WtCostRange,
    "costs.md §C, w̃ row: the range of Lemma 3.5(1) that wtC_range_node and wtC_range_root state"⟩,
  ⟨`IntegerFactorization.Params.TunedGood.wtCostRange,
    "costs.md §C, w̃ row: a good tuned pair is in Lemma 3.5(1)'s range"⟩,
  ⟨`IntegerFactorization.Primitives.detB_aadjC_of_lllV,
    "costs.md §C, A_adj row; DEVIATIONS (lll-postcondition): the step runs in the stated \
     O(d³ ln N) space"⟩,
  ⟨`IntegerFactorization.EqTtry.coarse_of_spec,
    "known-defects.md (Fixed in v2, eqTtry): the coarse operand-chain E-bound from Params.Spec"⟩,
  ⟨`IntegerFactorization.Tuned.ok_Q0C,
    "known-defects.md (Fixed in v2, tuned): Q₀ = Tuned.Q0C is a well-formed computation"⟩,
  ⟨`IntegerFactorization.Tuned.out_Q0C,
    "known-defects.md (Fixed in v2, tuned): Q₀ = Tuned.Q0C computes P.Q0, the binary-search root"⟩,
  ⟨`IntegerFactorization.Primitives.detB_expFloorC,
    "known-defects.md (Fixed in v2, scalar routines): ⌊expDy⌋ = Primitives.expFloorC, proven cost"⟩,
  ⟨`IntegerFactorization.FixedPoint.expFloor_eq_num,
    "known-defects.md (Fixed in v2, scalar routines): the value Primitives.expFloorC returns"⟩]

/-- The fixed roots. -/
def fixedRoots : List Name :=
  [`IntegerFactorization.Theorem_1_1, `IntegerFactorization.factor_halts,
   `IntegerFactorization.factor_halts_within, `IntegerFactorization.nonempty_primitives,
   `IntegerFactorization.primitivesWitness, `IntegerFactorization.Theorem_1_1_realized]

/-! ### The walk -/

/-- The constants `ci` uses: those of its type and value, and the constructors of an inductive
type. -/
def uses (ci : ConstantInfo) : Array Name :=
  let base := ci.getUsedConstantsAsSet.toArray
  match ci with
  | .inductInfo v => base ++ v.ctors.toArray ++ v.all.toArray
  | _ => base

/-- The constants reachable from `roots`, added to `seen` (closed already). -/
def cone (env : Environment) (roots : Array Name) (seen : NameSet := {}) : NameSet := Id.run do
  let mut seen := seen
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

/-- Whether `ty`, after its binders, is a meta-level type (syntax, macro, elaborator, unexpander):
its head is in the `Lean` namespace. -/
def isMetaType (ty : Expr) : Bool :=
  match ty.getForallBody.getAppFn.constName? with
  | some h => (`Lean).isPrefixOf h
  | none => false

/-- Whether a constant is a syntax declaration (`syntax`, `notation`, `macro`): its type is a
parser description. -/
def isSyntaxDecl (ci : ConstantInfo) : Bool :=
  ci.type.isConstOf ``ParserDescr || ci.type.isConstOf ``TrailingParserDescr

/-- The atoms of a syntax declaration: the symbols of its parser description, trimmed. -/
def atoms (ci : ConstantInfo) : Array String := Id.run do
  let some v := ci.value? | return #[]
  let syms := [``ParserDescr.symbol, ``ParserDescr.nonReservedSymbol, ``ParserDescr.unicodeSymbol]
  let mut out := #[]
  let mut stack := #[v]
  while !stack.isEmpty do
    let e := stack.back!
    stack := stack.pop
    match e with
    | .app .. =>
      let f := e.getAppFn
      if f.isConst && syms.contains f.constName! then
        for x in e.getAppArgs do
          if let .lit (.strVal str) := x then
            let t := str.trimAscii.toString
            unless t.isEmpty do out := out.push t
      else
        stack := stack ++ e.getAppArgs.push f
    | .lam _ t b _ | .forallE _ t b _ => stack := stack.push t |>.push b
    | .letE _ t x b _ => stack := stack.push t |>.push x |>.push b
    | .mdata _ b | .proj _ _ b => stack := stack.push b
    | _ => pure ()
  return out

/-- The declarations that implement the syntax kind `k`: its macros and elaborators. -/
def implementations (env : Environment) (k : Name) : List Name :=
  (macroAttribute.getEntries env k).map (·.declName) ++
    (Tactic.tacticElabAttribute.getEntries env k).map (·.declName) ++
    (Term.termElabAttribute.getEntries env k).map (·.declName)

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

/-! ### Reading the source -/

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
      -- an escape consumes two source characters; keep a `\<newline>` continuation's newline so
      -- the stripped source has the same line count (declaration ranges are physical line numbers)
      if c == '\\' then out := out.push ' ' |>.push (if d == '\n' then '\n' else ' '); i := i + 2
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

/-- `s` with the case tags blanked: the identifier after `|` (an alternative, `| nil =>`) and after
`case` and `next`. A tag names a constructor or a goal, so it is no use of a declaration (a
constructor counts with its type). -/
def dropTags (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out : Array Char := #[]
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    let word := fun (w : String) => String.ofList (cs.extract i (i + w.length)).toList == w &&
      (i == 0 || !nameChar cs[i-1]!) && !nameChar (cs[i + w.length]?.getD ' ')
    let n := if c == '|' then 1 else if word "case" || word "next" then 4 else 0
    if n == 0 then out := out.push c; i := i + 1; continue
    out := out ++ cs.extract i (i + n); i := i + n
    while i < cs.size && cs[i]! == ' ' do out := out.push ' '; i := i + 1
    while i < cs.size && nameChar cs[i]! do out := out.push ' '; i := i + 1
  return String.ofList out.toList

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

/-- The project constants a token can name, among those `ok` accepts: those whose name ends with
the token's components; if there are none, those that end with the token without its first
component (dot notation on a variable, `prim.sqrtC`), and so on. -/
def resolve (byLast : Std.HashMap String (Array Name)) (t : String)
    (ok : Name → Bool := fun _ => true) : Array Name := Id.run do
  let comps := (t.splitOn ".").filter (!·.isEmpty)
  let mut cs := comps
  while !cs.isEmpty do
    let some last := cs.getLast? | break
    let cands := (byLast.getD last #[]).filter fun n =>
      let nc := n.components.map toString
      ok n && nc.length ≥ cs.length && nc.drop (nc.length - cs.length) == cs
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

/-- Whether `s` contains `t`. -/
def hasSub (s t : String) : Bool := (s.splitOn t).length > 1

/-- The namespaces a source opens: the names after each `open` (up to `in`, `hiding` or
`renaming`; `scoped` skipped), wherever it stands in the file. -/
def opens (lines : Array String) : Array Name := Id.run do
  let mut out := #[]
  for l in lines do
    let ws := (l.splitOn " ").filter (!·.isEmpty)
    match ws with
    | "open" :: rest =>
      for w in rest do
        if w == "in" || w == "hiding" || w == "renaming" || w.startsWith "(" then break
        unless w == "scoped" do out := out.push w.toName
    | _ => pure ()
  return out

/-- The declarations a token in the source of the declaration `u` can name. As Lean resolves a
name, the innermost namespace of `u` in which the token names a constant wins (`out_pure` in
`Primitives.out_rdC` is `Primitives.out_pure`), then a namespace the file opens (`log` under
`open Real` is `Real.log`), taken relative to the namespaces of `u` too. Otherwise (dot notation
on a variable), the candidates are the declarations whose name ends with the token (`resolve`)
that `ok` accepts, narrowed to the needed ones (`live`) if there are any. The opens of the whole
file are used, so a name can be taken for an opened one where that `open` is not in force; the
build is the check of that case. -/
def nameIn (env : Environment) (byLast : Std.HashMap String (Array Name)) (live : NameSet)
    (ok : Name → Bool) (os : Array Name) (u : Name) (t : String) : Array Name := Id.run do
  let tn := t.toName
  if tn.isAnonymous then return #[]
  let mut nss := #[]
  let mut ns := u.getPrefix
  repeat
    nss := nss.push ns
    if ns.isAnonymous then break
    ns := ns.getPrefix
  for p in nss do
    if env.contains (p ++ tn) then return #[p ++ tn]
  for o in os do
    for p in nss do
      if env.contains (p ++ o ++ tn) then return #[p ++ o ++ tn]
  let cs := resolve byLast t ok
  let l := cs.filter live.contains
  return if l.isEmpty then cs else l

/-- The verdict of a walk: the reported declarations in scope, each needed or not. -/
structure Verdict where
  needed : NameSet
  dead : Array Name

/-- What a walk classifies: the declarations reported (`decl`), the imported modules they live in
(`mod`), and the source file of a module (`file`; the current module is `Name.anonymous`). -/
structure Scope where
  decl : Name → Bool
  mod : Name → Bool
  file : Name → Option System.FilePath

/-- Walk from `roots` through the constants of types and values and the three uses read from the
source (module doc), and classify the declarations of the scope by their owners. -/
def classify (sc : Scope) (roots : Array Name) : MetaM Verdict := do
  let env ← getEnv
  let simpLemmas := (simpExtension.getState env).lemmaNames
  let mut decls : Array Name := #[]
  for (n, ci) in env.constants.toList do
    unless sc.decl n do continue
    if ((privateToUserName? n).getD n).isInternalDetail then continue
    if isMetaType ci.type && !isSyntaxDecl ci then continue
    decls := decls.push n
  -- syntax declarations in scope, with their atoms
  let syntaxDecls := decls.filterMap fun n =>
    (env.find? n).bind fun ci => if isSyntaxDecl ci then some (n, atoms ci) else none
  -- the in-scope modules each in-scope module imports, itself included (imports precede)
  let names := env.header.moduleNames
  let idx : Std.HashMap Name Nat := names.zipIdx.foldl (init := {}) fun m (n, i) => m.insert n i
  let mut closure : Std.HashMap Nat (Std.HashSet Nat) := {}
  for (d, i) in env.header.moduleData.zipIdx do
    unless sc.mod names[i]! do continue
    let mut c : Std.HashSet Nat := ({} : Std.HashSet Nat).insert i
    for j in d.imports do
      if let some k := idx.get? j.module then
        if let some cj := closure.get? k then c := cj.fold (·.insert ·) c
    closure := closure.insert i c
  -- whether a declaration of the module of `u` can see `c`
  let sees := fun (u c : Name) => match env.getModuleIdxFor? u, env.getModuleIdxFor? c with
    | none, _ => true
    | some _, none => false
    | some m, some k => ((closure.get? m.toNat).map (·.contains k.toNat)).getD false
  -- rfl simp lemmas in scope, with the head of their left side
  let mut rflSimp : Array (Name × Name) := #[]
  for n in decls do
    if simpLemmas.contains (.decl n) && (← isRflTheorem n) then
      if let some ci := env.find? n then
        if let some h ← lhsHead ci.type then rflSimp := rflSimp.push (n, h)
  let byLast := byLastComponent env sc.decl
  let mut code : Std.HashMap System.FilePath (Array String × Array Name) := {}
  let mut scanned : NameSet := {}
  let mut rs := roots
  let mut live := cone env rs
  let mut texts : Array (Name × String) := #[]
  let mut seen := 0
  let mut changed := true
  while changed do
    changed := false
    rs := #[]
    let liveScope := live.toList.filter sc.decl
    for u in liveScope do
      unless !scanned.contains u do continue
      scanned := scanned.insert u
      -- the rfl simp lemmas whose head `u` mentions and can see
      let us := ((env.find? u).map uses).getD #[]
      for (n, h) in rflSimp do
        if !live.contains n && sees u n && us.contains h then rs := rs.push n; changed := true
      -- the names in the source text of `u`
      let some r ← findDeclarationRanges? u | continue
      let m := match env.getModuleIdxFor? u with
        | some i => names[i.toNat]!
        | none => .anonymous
      let some f := sc.file m | continue
      let (lines, os) ← match code.get? f with
        | some c => pure c
        | none => do
          let ls := ((leanCode (← IO.FS.readFile f)).splitOn "\n").toArray
          code := code.insert f (ls, opens ls)
          pure (ls, opens ls)
      let text := "\n".intercalate (lines.extract (r.range.pos.line - 1) r.range.endPos.line).toList
      texts := texts.push (u, text)
      for t in tokens (dropTags text) do
        for c in nameIn env byLast live (sees u) os u t do
          unless live.contains c do rs := rs.push c; changed := true
    -- a syntax declaration is needed if a needed declaration that can see it uses one of its
    -- atoms; its macros and elaborators then are, with the names in their source
    let fresh := texts.extract seen texts.size
    seen := texts.size
    for (k, as) in syntaxDecls do
      if live.contains k || rs.contains k || as.isEmpty then continue
      if fresh.any fun (u, t) => sees u k && as.any fun a => hasSub t a then
        rs := rs.push k |>.append (implementations env k).toArray; changed := true
    if changed then live := cone env rs live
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
/-- A notation a root uses: needed. -/
scoped notation (name := plantNotation) "⟦" x "⟧ᵤ" => used x
/-- Named only by the expansion of plant_live_tac. -/
theorem viaMacro : used 2 = 3 := rfl
/-- Named only by the expansion of plant_dead_tac. -/
theorem macroOnly : used 0 = 1 := rfl
/-- A tactic a root uses: needed, with the lemma its expansion names. -/
syntax (name := plantLiveTac) "plant_live_tac" : tactic
macro_rules | `(tactic| plant_live_tac) => `(tactic| exact viaMacro)
/-- A tactic only a dead theorem uses: dead, with the lemma only its expansion names. -/
syntax (name := plantDeadTac) "plant_dead_tac" : tactic
macro_rules | `(tactic| plant_dead_tac) => `(tactic| exact macroOnly)
/-- A dead theorem that uses plant_dead_tac. -/
theorem deadByMacro : used 0 = 1 := by plant_dead_tac
namespace Aux
/-- A dead definition whose name is also that of an opened one (`Nat.succ`): dead. -/
def succ (n : Nat) : Nat := n + 1
end Aux
open Nat in
/-- The fourth root: `succ` under `open Nat` is `Nat.succ`. -/
theorem rootOpen : succ 0 = 1 := rfl
/-- The third root: uses the notation and plant_live_tac. -/
theorem rootMeta : ⟦2⟧ᵤ = 3 := by plant_live_tac
/-- The root. -/
theorem rootThm (s : S) : head s.a = s.a + 1 := by simp
/-- A definition the second root reads. -/
def wrap (n : Nat) : Nat := n + 3
/-- An `rfl` lemma without `@[simp]`: needed, as rootSimp names it to `simp only`, which
rewrites with it leaving no trace in the term. -/
theorem rflNamed (n : Nat) : wrap n = n + 3 := rfl
/-- The second root. -/
theorem rootSimp (n : Nat) : wrap n = n + 3 := by simp only [rflNamed]
/-- A dead theorem about a needed definition. -/
theorem deadThm : used 0 = 1 := rfl
end Plant

/-- The planted declarations the self-test must report dead. -/
def plantDead : List Name := [``Plant.dead, ``Plant.rflDead, ``Plant.deadThm, ``Plant.plantDeadTac,
  ``Plant.macroOnly, ``Plant.deadByMacro, ``Plant.Aux.succ]

/-- The planted declarations the self-test must report needed. -/
def plantNeeded : List Name := [``Plant.used, ``Plant.head, ``Plant.rflHead, ``Plant.S,
  ``Plant.rootThm, ``Plant.wrap, ``Plant.rflNamed, ``Plant.rootSimp, ``Plant.plantNotation,
  ``Plant.plantLiveTac, ``Plant.viaMacro, ``Plant.rootMeta, ``Plant.rootOpen]

elab "#unused_selftest" : command => liftTermElabM do
  let sc : Scope := ⟨fun n => (`Unused.Plant).isPrefixOf n, fun _ => false,
    fun m => if m.isAnonymous then some "scripts/Unused.lean" else none⟩
  let v ← classify sc #[``Plant.rootThm, ``Plant.rootSimp, ``Plant.rootMeta, ``Plant.rootOpen]
  let wrongDead := plantNeeded.filter v.dead.contains
  let missedDead := plantDead.filter (!v.dead.contains ·)
  let extraDead := v.dead.toList.filter (!plantDead.contains ·)
  -- the source readers
  let code := leanCode ("def a := 1 -- `Plant.nope\n/- ``Plant.nope -/\n" ++
    "example : Plant.used 0 = 1 := rfl\ntheorem t := ``Plant.dead \"``Plant.nope\"\n")
  let ex := examples code
  -- the reader the scripts' names come from: every identifier of the code, quoted or plain,
  -- with the names in comments and in strings gone
  let q := tokens (dropTags code)
  let tagOk := tokens (dropTags "induction l with\n  | nil => simp [f]\n  case cons => g\n  | x||y")
    == #["induction", "l", "with", "simp", "f", "case", "g"]
  let srcOk := ex.size == 1 && (tokens ex[0]!).contains "Plant.used" &&
    q.contains "Plant.dead" && q.contains "Plant.used" && !q.contains "Plant.nope" && tagOk
  if wrongDead.isEmpty && missedDead.isEmpty && extraDead.isEmpty && srcOk then
    logInfo m!"self-test: {plantDead.length} planted dead declarations reported, \
      {plantNeeded.length} needed ones not; source readers ok"
  else
    logError m!"self-test failed: needed reported dead {wrongDead}; dead not reported \
      {missedDead}; reported dead, not planted {extraDead}; source readers ok {srcOk} \
      (examples {ex}, tokens {q})"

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
  -- the names in the examples of the project and the scripts, and the names the scripts quote,
  -- resolved as in a declaration of the namespace `IntegerFactorization` (nameIn)
  let u := `IntegerFactorization.«example»
  let res := fun (os : Array Name) (t : String) => nameIn env byLast {} (fun _ => true) os u t
  let mut nEx : Nat := 0
  let mut nScript : Nat := 0
  for f in (← leanFiles "IntegerFactorization") ++ (← leanFiles "scripts") do
    if f.fileName == some "Unused.lean" then continue
    let code := leanCode (← IO.FS.readFile f)
    let os := opens (code.splitOn "\n").toArray
    for b in examples code do
      nEx := nEx + 1
      for t in tokens (dropTags b) do roots := roots ++ res os t
    if f.components.head? == some "scripts" then
      -- a script is Lean code that imports the project: every identifier in it is a use, whether
      -- the script quotes the name (``X``) or writes it plainly (`AuditAttr.allowRecords`).
      -- Comments and strings are already gone (leanCode), so these are the script's real uses.
      for t in tokens (dropTags code) do
        let r := res os t
        nScript := nScript + r.size
        roots := roots ++ r
  -- the names of docs/factor-vs-paper.md (anchors checked by scripts/FactorMap.lean): its
  -- backticked tokens that look like declaration names (a `_`, a `.` or a capital)
  for l in (← IO.FS.readFile "docs/factor-vs-paper.md").splitOn "\n" do
    for (s, i) in (l.splitOn "`").zipIdx do
      if i % 2 == 1 then
        for t in tokens s do
          if t.contains '_' || t.contains '.' || t.any Char.isUpper then roots := roots ++ res #[] t
  let sc : Scope := ⟨scope, (`IntegerFactorization).isPrefixOf,
    fun m => some (System.mkFilePath (m.components.map toString) |>.addExtension "lean")⟩
  let v ← classify sc roots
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
