import IntegerFactorization

/-!
Map check for `docs/factor-vs-paper.md`, the line-by-line audit of `Factor` against
Definitions 6.1 and 4.5 of the paper. It reads the document and fails (an error, so `lean` exits
with a nonzero status) if

* an anchor names no declaration of the project. An anchor is a backticked name followed, after
  blanks only, by a backticked `Path.lean:N` (`Path` under `IntegerFactorization/`), for example
  `factorC` then `Sec6/FactorC.lean:971`. The name may be a suffix of the full name
  (`Comp.anyC` for `IntegerFactorization.Comp.anyC`);
* the named declaration is not in the module of the cited file (the declaration moved);
* a cell of a table column headed `Tag` holds anything but `=`, `§A`, `§B`, `§C`, `CM` or
  `D(slug)` for an entry `(slug)` of `docs/DEVIATIONS.md` (tags are separated by commas; a slug is
  letters, digits and `-`). In particular an open `NEW` tag fails;
* an entry `(slug)` of `docs/DEVIATIONS.md` is never mentioned as `D(slug)` in the document (each
  entry is cited by a row or excluded with a reason);
* it found no anchor or no tagged row (the format changed under the parser).

Line numbers are pinned to the commit the document names; a cited line that no longer matches the
declaration is listed (information, not an error). Run with `scripts/status.sh` (or
`lake env lean scripts/FactorMap.lean`, from the repository root).
-/

open Lean Elab Command

namespace FactorMap

/-- The audit document. -/
def mapFile : String := "docs/factor-vs-paper.md"

/-- The deviations list whose entries the tags `D(slug)` cite. -/
def devFile : String := "docs/DEVIATIONS.md"

/-- The source root: paths in anchors are relative to it, and it is the module prefix. -/
def srcRoot : String := "IntegerFactorization"

/-- Characters of a name in an anchor. -/
def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '\'' || "₀₁₂₃₄₅₆₇₈₉ᵢⱼₖₘₙ".contains c

/-- A backticked span that is a declaration name (not a formula). -/
def isName (s : String) : Bool :=
  !s.isEmpty && s.front.isAlpha && s.all nameChar && !s.endsWith "."

/-- `Sec6/FactorC.lean:971` ↦ `("Sec6/FactorC.lean", 971)`. -/
def parseLoc (s : String) : Option (String × Nat) :=
  match s.splitOn ":" with
  | [p, l] =>
    if p.endsWith ".lean" && !p.startsWith "/" then (l.toNat?).map fun n => (p, n) else none
  | _ => none

/-- `Sec6/FactorC.lean` ↦ `IntegerFactorization.Sec6.FactorC`. -/
def moduleOfPath (p : String) : Name :=
  let cs := p.splitOn "/"
  let cs := cs.dropLast ++ [(cs.getLast!.splitOn ".lean").head!]
  cs.foldl (fun n c => Name.str n c) (Name.mkSimple srcRoot)

/-- Blanks only. -/
def blank (s : String) : Bool := s.all fun c => c == ' ' || c == '\t'

/-- The anchors of a line: `(name, path, line)` for each backticked name followed, after blanks,
by a backticked `Path.lean:N`. -/
def anchors (line : String) : List (String × String × Nat) :=
  let parts := (line.splitOn "`").toArray
  (List.range parts.size).filterMap fun j =>
    if j % 2 == 1 && j + 3 < parts.size && blank parts[j+1]! && isName parts[j]! then
      (parseLoc parts[j+2]!).map fun (p, n) => (parts[j]!, p, n)
    else none

/-- The cells of a table row `| a | b | c |` (an escaped `\|` stays inside its cell). -/
def cells (line : String) : List String :=
  let marked := line.replace "\\|" "⟦bar⟧"
  let cs := (marked.splitOn "|").map fun c => (c.replace "⟦bar⟧" "|").trimAscii.toString
  -- drop the empty pieces before the first and after the last `|`
  (cs.drop 1).dropLast

/-- A table separator row `|---|---|`. -/
def isSep (line : String) : Bool :=
  line.startsWith "|" && line.all fun c => c == '|' || c == '-' || c == ':' || c == ' '

/-- A slug character: an ASCII letter, a digit, or `-`. -/
def slugChar (c : Char) : Bool := c.isAlpha || c.isDigit || c == '-'

/-- A valid entry slug: nonempty and all kebab-case characters. -/
def isSlug (s : String) : Bool := !s.isEmpty && s.all slugChar

/-- The entry slugs `(slug)` of the deviations list: lines `- **(slug) …`. -/
def devSlugs (src : String) : List String :=
  (src.splitOn "\n").filterMap fun l =>
    if l.startsWith "- **(" then
      match ((l.drop 5).toString.splitOn ")") with
      | x :: _ :: _ => if isSlug x then some x else none
      | _ => none
    else none

/-- The problem with one tag, if any. -/
def tagProblem (slugs : List String) (t : String) : Option String :=
  if t == "=" || t == "§A" || t == "§B" || t == "§C" || t == "CM" then none
  else if t.startsWith "NEW" then some s!"open NEW tag `{t}`"
  else if t.startsWith "D(" && t.endsWith ")" then
    let inner := (t.drop 2)
    let x := (inner.take (inner.length - 1)).toString
    if !isSlug x then some s!"`{t}`: `{x}` is not a kebab-case slug"
    else if slugs.contains x then none else some s!"`{t}`: no entry ({x}) in {devFile}"
  else some s!"unknown tag `{t}`"

end FactorMap

open FactorMap in
elab "#factormap" : command => do
  let env ← getEnv
  let root := Name.mkSimple srcRoot
  -- project declarations, indexed by their last name component
  let mut byLast : Std.HashMap String (Array Name) := {}
  for (n, _) in env.constants.toList do
    if n.isInternal then continue
    let some idx := env.getModuleIdxFor? n | continue
    unless root.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    let some last := n.components.getLast? | continue
    byLast := byLast.insert last.toString ((byLast.getD last.toString #[]).push n)
  let src ← IO.FS.readFile mapFile
  let slugs := devSlugs (← IO.FS.readFile devFile)
  if slugs.isEmpty then logError m!"{devFile}: no entry `- **(slug)` found"
  let lines := (src.splitOn "\n").toArray
  let mut bad : Array String := #[]
  let mut drift : Array String := #[]
  let mut nAnchors := 0
  let mut nRows := 0
  let mut tagCol : Option Nat := none
  for h : i in [0:lines.size] do
    let l := lines[i]
    let loc := s!"{mapFile}:{i+1}"
    -- anchors
    for (t, p, ln) in anchors l do
      nAnchors := nAnchors + 1
      let comps := t.splitOn "."
      let mod := moduleOfPath p
      let cands := (byLast.getD comps.getLast! #[]).filter fun n =>
        (n.components.map (·.toString)).drop (n.components.length - comps.length) == comps
      if cands.isEmpty then
        bad := bad.push s!"{loc}: `{t}` names no declaration of the project"
        continue
      let inMod := cands.filter fun n =>
        match env.getModuleIdxFor? n with
        | some idx => env.header.moduleNames[idx.toNat]! == mod
        | none => false
      if inMod.isEmpty then
        let mods := cands.filterMap fun n =>
          (env.getModuleIdxFor? n).map fun idx => env.header.moduleNames[idx.toNat]!
        bad := bad.push s!"{loc}: `{t}` is not in {mod} (cited `{p}`); it is in {mods.toList}"
        continue
      -- the line of the declaration's name (`selectionRange`; `range` starts at its docstring)
      let mut found : Array Nat := #[]
      for n in inMod do
        if let some r ← findDeclarationRanges? n then found := found.push r.selectionRange.pos.line
      unless found.contains ln do
        drift := drift.push s!"{loc}: `{t}` `{p}:{ln}` (now line {found.toList})"
    -- tags: the column headed `Tag` of the current table
    if l.startsWith "|" then
      if i + 1 < lines.size && isSep lines[i+1]! then
        tagCol := (cells l).idxOf? "Tag"
      else if !isSep l then
        if let some c := tagCol then
          nRows := nRows + 1
          let cell := (cells l).getD c ""
          for t in cell.splitOn "," do
            if let some e := tagProblem slugs t.trimAscii.toString then
              bad := bad.push s!"{loc}: {e}"
    else
      tagCol := none
  -- every deviation entry is cited or excluded
  for x in slugs do
    unless (src.splitOn s!"D({x})").length > 1 do
      bad := bad.push
        s!"{devFile}: entry ({x}) is cited by no row of {mapFile} (cite or exclude it)"
  if nAnchors == 0 then logError m!"{mapFile}: no anchor `name` `Path.lean:N` found"
  if nRows == 0 then logError m!"{mapFile}: no table row with a `Tag` column found"
  logInfo m!"anchors checked: {nAnchors}; tagged rows checked: {nRows}; \
    deviation entries: {slugs}"
  unless drift.isEmpty do
    logInfo m!"{drift.size} anchors cite a line that is no longer the declaration's (lines are \
      pinned to the commit the document names):\n{"\n".intercalate drift.toList}"
  unless bad.isEmpty do
    logError m!"{bad.size} problems in {mapFile}:\n{"\n".intercalate bad.toList}"

#factormap
