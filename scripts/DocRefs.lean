import IntegerFactorization

/-!
Doc-reference check: every backticked identifier in the documentation must name something that
exists. It reads `README.md`, `docs/*.md`, and the comments (docstrings, module docs, `--` and
`/- -/` comments) of every `.lean` file under `IntegerFactorization/` and `scripts/`. A backticked
span on one line that looks like a Lean name (letters, digits, `_`, `.`, `'`, subscripts; with a
`_`, a `.` or a capital) must be

* a suffix of (a prefix of) the name of a constant or module of the environment (the project
  and its imports), e.g. `Theorem_1_1`, `Phase.formOf`, `Nat.Prime`, `PhaseCore`, possibly after
  leading variables (`prim.factorC`, `σ.GoodF`, `X.C.Hyp`: dot notation);
* or mathematical notation or a local name (`isNotation`);
* or a file or module path (`Sec6/FactorC.lean`, `CostModel.lean`);
* or listed in `scripts/docrefs-allow.txt` (names of the paper's subroutines, local names in
  proofs, tactics and files: one token per line, each with a reason after `--`).

It fails (an error, so `lean` exits with a nonzero status) on any other token, listing each with
`file:line`, if the allowlist has an entry no document needs, and if it read no file. Run with
`scripts/status.sh` (or `lake env lean scripts/DocRefs.lean`, from the repository root).
-/

open Lean Elab Command

namespace DocRefs

/-- Characters allowed in a name-like token: alphanumerics (including subscripts), `_`, `.`,
`'`. -/
def nameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '\'' || "₀₁₂₃₄₅₆₇₈₉ᵢⱼₖₘₙ".contains c

/-- A token that looks like a Lean name rather than a word or a formula. -/
def identLike (s : String) : Bool :=
  !s.isEmpty && s.front.isAlpha && s.all nameChar && !s.endsWith "." &&
    (s.contains '_' || s.contains '.' || s.any Char.isUpper)

/-- Mathematical notation and local names, not declaration names: an all-capitals word (the
paper's output symbols `FAIL`, `NOT_SQUARE`); a subscripted symbol (`z_m`, `G_box`, `R_tot`,
`P₀`, `N₂`): one or two letters, then `_` and at most five letters or digits, or subscript
digits; a hypothesis name (`hC`, `hT0`: `h` and at most three more characters); a projection of
a local (`x.1`, `h.1.2`). -/
def isNotation (t : String) : Bool :=
  let sub := "₀₁₂₃₄₅₆₇₈₉ᵢⱼₖₘₙ"
  let cs := t.toList
  let allCaps := cs.length ≥ 2 && cs.all (fun c => c.isUpper || c == '_')
  let subscripted := match t.splitOn "_" with
    | [b, e] => 1 ≤ b.length && b.length ≤ 2 && b.all Char.isAlpha &&
        1 ≤ e.length && e.length ≤ 5 && e.all Char.isAlphanum
    | _ => false
  let uniSub := match cs.span Char.isAlpha with
    | (b, e@(_ :: _)) => 1 ≤ b.length && b.length ≤ 2 && e.all (fun c => sub.contains c)
    | _ => false
  let hyp := cs.head? == some 'h' && cs.length ≤ 4 && cs.all (fun c => c.isAlphanum || c == '\'')
  let proj := match t.splitOn "." with
    | v :: rest@(_ :: _) =>
      !v.isEmpty && v.front.isLower && rest.all (fun r => !r.isEmpty && r.all Char.isDigit)
    | _ => false
  allCaps || subscripted || uniSub || hyp || proj

/-- The comment text of a Lean source, line by line (code replaced by spaces, so line numbers
are kept). Handles nested `/- -/` comments, `--` comments, string and character literals. -/
def leanComments (src : String) : Array String := Id.run do
  let cs := src.toList.toArray
  let mut out : Array String := #[]
  let mut cur : String := ""
  let mut depth : Nat := 0
  let mut inLine := false
  let mut inStr := false
  let mut i := 0
  while i < cs.size do
    let c := cs[i]!
    let n := if i + 1 < cs.size then cs[i+1]! else ' '
    if c == '\n' then
      out := out.push cur
      cur := ""
      inLine := false
      i := i + 1
      continue
    if inLine then
      cur := cur.push c; i := i + 1
    else if depth > 0 then
      if c == '/' && n == '-' then depth := depth + 1; cur := cur ++ "  "; i := i + 2
      else if c == '-' && n == '/' then depth := depth - 1; cur := cur ++ "  "; i := i + 2
      else cur := cur.push c; i := i + 1
    else if inStr then
      if c == '\\' then i := i + 2
      else
        if c == '"' then inStr := false
        i := i + 1
    else if c == '/' && n == '-' then depth := 1; cur := cur ++ "  "; i := i + 2
    else if c == '-' && n == '-' then inLine := true; i := i + 2
    else if c == '"' then inStr := true; i := i + 1
    else if c == '\'' && i + 2 < cs.size && cs[i+2]! == '\'' then i := i + 3
    else i := i + 1
  out := out.push cur
  return out

/-- The backticked spans of a line (the text between the 1st and 2nd backtick, the 3rd and 4th,
…). A span that does not close on its line is ignored. -/
def spans (line : String) : List String :=
  let parts := line.splitOn "`"
  (List.range parts.length).filterMap fun j =>
    if j % 2 == 1 && j + 1 < parts.length then some parts[j]! else none

end DocRefs

open DocRefs in
elab "#docrefs" : command => do
  let env ← getEnv
  let mut suff : Std.HashSet String := {}
  -- every suffix of every infix of a constant's name (so namespaces count) and of a module name
  let addSuffixes (suff : Std.HashSet String) (n : Name) : Std.HashSet String := Id.run do
    let cs := n.components
    let mut suff := suff
    for j in [1:cs.length+1] do
      for i in [0:j] do
        suff := suff.insert (Name.fromComponents ((cs.take j).drop i)).toString
    return suff
  for (n, _) in env.constants.toList do
    if n.isInternal then continue
    suff := addSuffixes suff n
  for m in env.header.moduleNames do
    suff := addSuffixes suff m
  let mut allow : Std.HashSet String := {}
  for l in (← IO.FS.readFile "scripts/docrefs-allow.txt").splitOn "\n" do
    let tok := ((l.splitOn "--").head!).trimAscii.toString
    unless tok.isEmpty do allow := allow.insert tok
  -- `t` resolves, possibly after dropping leading variables (`prim.factorC`, `X.C.Hyp`): a
  -- component that starts in lower case or is a single letter
  let rec dotted (cs : List String) : Bool :=
    match cs with
    | v :: rest@(_ :: _) =>
      suff.contains (".".intercalate cs) ||
        ((v.length == 1 || (!v.isEmpty && v.front.isLower)) && dotted rest)
    | _ => suff.contains (".".intercalate cs)
  let resolves (t : String) : Bool :=
    isNotation t || t.endsWith ".lean" || t.endsWith ".md" || dotted (t.splitOn ".")
  let mut files : Array (String × Bool) := #[("README.md", false)]
  for f in ← System.FilePath.walkDir "docs" do
    if f.extension == some "md" then files := files.push (f.toString, false)
  for d in ["IntegerFactorization", "scripts"] do
    for f in ← System.FilePath.walkDir d do
      if f.extension == some "lean" then files := files.push (f.toString, true)
  if files.size ≤ 1 then logError "no documentation file found (run from the repository root)"
  let mut bad : Array String := #[]
  let mut used : Std.HashSet String := {}
  for (f, isLean) in files.qsort (fun a b => a.1 < b.1) do
    let src ← IO.FS.readFile f
    let lines := if isLean then leanComments src else (src.splitOn "\n").toArray
    for h : i in [0:lines.size] do
      for tok in spans lines[i] do
        if identLike tok && !resolves tok then
          if allow.contains tok then used := used.insert tok
          else bad := bad.push s!"{f}:{i+1}: `{tok}`"
  logInfo m!"files checked: {files.size}"
  let unused := allow.toList.filter (!used.contains ·)
  unless unused.isEmpty do
    logError m!"scripts/docrefs-allow.txt lists tokens the documentation no longer needs: {unused}"
  unless bad.isEmpty do
    logError m!"{bad.size} backticked names in the documentation name nothing:\n\
      {"\n".intercalate bad.toList}"

#docrefs
