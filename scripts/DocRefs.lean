import IntegerFactorization

/-!
Doc-reference check: every backticked identifier in the documentation must name something that
exists, and every location the documentation gives for a name must be right. It reads
`README.md`, `docs/*.md`, and the comments (docstrings, module docs, `--` and `/- -/` comments)
of every `.lean` file under `IntegerFactorization/` and `scripts/`. A backticked span may run over
several lines of a paragraph. A span that looks like a Lean name (letters, digits, `_`, `.`, `'`,
subscripts; with a `_`, a `.` or a capital) must be

* a suffix of (a prefix of) the name of a constant or module of the environment (the project
  and its imports), e.g. `Theorem_1_1`, `Phase.formOf`, `Nat.Prime`, `PhaseCore`, possibly after
  leading variables (`prim.factorC`, `σ.GoodF`, `X.C.Hyp`: dot notation);
* or mathematical notation or a local name (`isNotation`);
* or a file or module path (`Sec6/FactorC.lean`, `CostModel.lean`);
* or listed in `scripts/docrefs-allow.txt` (names of the paper's subroutines, local names in
  proofs, tactics and files: one token per line, each with a reason after `--`).

A span with spaces (a formula, or a name applied to arguments) is split into its name-like
tokens, and each token that is not formula notation (`isFormulaNotation`) is checked the same
way.

A location claim, a backticked name followed by " (" or " in " and a path ending in ".lean"
(`locClaims`), must hold: the file exists, and the name is declared in it (if the name is no
project declaration, a local or a script definition, the file's text must contain it).

A backticked path ending in ".md" (a span made only of path characters) must name a file that
exists: at that path, under `docs/`, or by its basename. A path token of that form still resolves
for the name check; this existence check is separate.

It fails (an error, so `lean` exits with a nonzero status) on any other token or claim, listing
each with `file:line`, if the allowlist has an entry no document needs, and if it read no file.
Run with `scripts/status.sh` (or `lake env lean scripts/DocRefs.lean`, from the repository root).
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

/-- The backticked spans of a document, each with the index of the line it starts on. A span may
run over several lines of one paragraph (a line break counts as a space); a blank line drops a
span that is still open, and Markdown fenced code blocks (`md`) are skipped. Also returns, for
each line, whether it starts inside a span. -/
def docSpans (lines : Array String) (md : Bool) : Array (Nat × String) × Array Bool := Id.run do
  let mut out : Array (Nat × String) := #[]
  let mut starts : Array Bool := #[]
  let mut cur : Option (Nat × String) := none
  let mut fence := false
  for h : i in [0:lines.size] do
    let l := lines[i]
    if md && l.trimAscii.toString.startsWith "```" then
      fence := !fence; cur := none; starts := starts.push false; continue
    if fence || l.trimAscii.isEmpty then
      cur := none; starts := starts.push false; continue
    starts := starts.push cur.isSome
    for c in l.toList do
      if c == '`' then
        match cur with
        | some sp => out := out.push sp; cur := none
        | none => cur := some (i, "")
      else
        cur := cur.map fun (j, t) => (j, t.push c)
    cur := cur.map fun (j, t) => (j, t.push ' ')
  return (out, starts)

/-- The maximal runs of `nameChar` characters of `s`. -/
def tokens (s : String) : List String :=
  let (acc, cur) := s.toList.foldl (fun (acc, cur) c =>
    if nameChar c then (acc, cur.push c) else (if cur.isEmpty then acc else acc ++ [cur], ""))
    ([], "")
  if cur.isEmpty then acc else acc ++ [cur]

/-- A token of a span with spaces (a formula or a phrase) that is notation rather than a name:
a subscript base (the c of c_{i}); at most two letters once subscripts, digits and primes are
dropped (products of symbols such as aR, B0, K′); a product with a subscript inside (K₀H₀,
log₂N); a symbol with one subscript (rel_m, max_j, Var_I: a base of at most five letters, primes
or subscripts, without ASCII digits); a script name (ending in .py or .sh). -/
def isFormulaNotation (t : String) : Bool :=
  let sub := "₀₁₂₃₄₅₆₇₈₉ᵢⱼₖₘₙ"
  let cs := t.toList
  let core := cs.filter fun c => !(sub.contains c || c.isDigit || c == '\'')
  let innerSub := (List.range cs.length).any fun k =>
    sub.contains cs[k]! && k + 1 < cs.length && cs[k+1]!.isAlpha
  let oneSub := match t.splitOn "_" with
    | [b, e] => !b.isEmpty && !e.isEmpty && !b.contains '.' &&
        b.all (fun c => c.isAlpha || sub.contains c || c == '\'') &&
        (b.toList.filter Char.isAlpha).length ≤ 5
    | _ => false
  t.endsWith "_" || core.length ≤ 2 || innerSub || oneSub || t.endsWith ".py" ||
    t.endsWith ".sh"

/-- The location claims of a line: each `(names, files)` where a backticked name is followed by
" (" or " in " and a path ending in ".lean" (the path possibly backticked, possibly followed by
more paths after ", "). The name may be the last of a list of backticked names separated by
", ", " and " or ", and "; each of them is claimed. The flag says that the line starts inside a
span, so that its first backtick closes it. -/
def locClaims (line : String) (inSpan : Bool) : Array (Array String × Array String) := Id.run do
  let cs := line.toList.toArray
  -- the spans that open and close on this line, as (open index, close index)
  let mut sps : Array (Nat × Nat) := #[]
  let mut opn : Option Nat := if inSpan then some 0 else none
  let mut first := inSpan
  for h : k in [0:cs.size] do
    if cs[k] == '`' then
      match opn with
      | some o =>
        if !first then sps := sps.push (o, k)
        opn := none; first := false
      | none => opn := some k
  let text (a b : Nat) : String := String.ofList (cs.extract a b).toList
  let spanEndingAt (k : Nat) : Option (Nat × Nat) := sps.find? (·.2 == k)
  let pathChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '/' || c == '.'
  -- the path ending at `e` (exclusive), if `e` ends `….lean`: its start
  let pathAt (e : Nat) : Option Nat := Id.run do
    unless 5 ≤ e && e ≤ cs.size && text (e - 5) e == ".lean" do return none
    if e < cs.size && pathChar cs[e]! then return none
    let mut p := e - 5
    while p > 0 && pathChar cs[p-1]! do p := p - 1
    return some p
  let mut out : Array (Array String × Array String) := #[]
  for h : e in [5:cs.size+1] do
    let some p := pathAt e | continue
    -- a line anchor `F.lean:97` is `scripts/FactorMap.lean`'s to check; Mathlib is not read
    if e + 1 < cs.size && cs[e]! == ':' && cs[e+1]!.isDigit then continue
    if (text p e).startsWith "Mathlib/" then continue
    -- the paths listed after this one: `(A.lean, B.lean`
    let mut paths := #[text p e]
    let mut k := e
    repeat
      let k' := if k < cs.size && cs[k]! == '`' then k + 1 else k
      unless text k' (k' + 2) == ", " do break
      let mut j := k' + 2
      if j < cs.size && cs[j]! == '`' then j := j + 1
      let mut j' := j
      while j' < cs.size && pathChar cs[j']! do j' := j' + 1
      unless pathAt j' == some j do break
      paths := paths.push (text j j'); k := j'
    let before := if p > 0 && cs[p-1]! == '`' then p - 1 else p
    let pre := text 0 before
    let q := if pre.endsWith " (" then before - 2 else if pre.endsWith " in " then before - 4
      else 0
    unless q > 0 do continue
    let some sp := spanEndingAt (q - 1) | continue
    let mut names : Array String := #[text (sp.1 + 1) sp.2]
    let mut o := sp.1
    repeat
      let pre2 := text 0 o
      let sep := if pre2.endsWith ", and " then 6 else if pre2.endsWith " and " then 5
        else if pre2.endsWith ", " then 2 else 0
      if sep == 0 || o < sep + 1 then break
      match spanEndingAt (o - sep - 1) with
      | some sp2 => names := names.push (text (sp2.1 + 1) sp2.2); o := sp2.1
      | none => break
    out := out.push (names, paths)
  return out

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
  -- the modules declaring each name suffix of a project constant (private ones included)
  let mut declMods : Std.HashMap String (Array Name) := {}
  for (n, _) in env.constants.toList do
    let n := (privateToUserName? n).getD n
    if n.isInternal then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`IntegerFactorization).isPrefixOf m do continue
    let cs := n.components
    for i in [0:cs.length] do
      let k := (Name.fromComponents (cs.drop i)).toString
      declMods := declMods.insert k ((declMods.getD k #[]).push m)
  -- the modules that declare `t`, possibly after dropping leading variables
  let rec declaredIn (cs : List String) : Array Name :=
    match cs with
    | v :: rest@(_ :: _) =>
      let r := declMods.getD (".".intercalate cs) #[]
      if !r.isEmpty then r
      else if v.length == 1 || (!v.isEmpty && v.front.isLower) then declaredIn rest else #[]
    | _ => declMods.getD (".".intercalate cs) #[]
  let leanFiles := (files.filter (·.2)).map (·.1)
  let mut bad : Array String := #[]
  let mut used : Std.HashSet String := {}
  for (f, isLean) in files.qsort (fun a b => a.1 < b.1) do
    let src ← IO.FS.readFile f
    let lines := if isLean then leanComments src else (src.splitOn "\n").toArray
    let (sps, starts) := docSpans lines (!isLean)
    for (i, sp) in sps do
      -- a span with a space is a formula or a phrase: check each name-like token in it
      let toks := if sp.any Char.isWhitespace then
        (tokens sp).filter (!isFormulaNotation ·) else [sp]
      for tok in toks do
        if identLike tok && !resolves tok then
          if allow.contains tok then used := used.insert tok
          else bad := bad.push s!"{f}:{i+1}: `{tok}`"
      -- a backticked .md path (a span of path characters ending in ".md") must name a file that
      -- exists: at that path, under docs/, or by its basename
      let s := sp.trimAscii.toString
      if s.endsWith ".md" &&
          s.all (fun c => c.isAlphanum || c == '_' || c == '.' || c == '/' || c == '-') then
        let base := (s.splitOn "/").getLast!
        let ok ← (([s, "docs/" ++ base, base].anyM
          fun p => (System.FilePath.mk p).pathExists) : IO Bool)
        unless ok do bad := bad.push s!"{f}:{i+1}: `{s}` is not a file of the project"
    -- location claims: each name is declared in the file (or, if it names no project
    -- declaration, occurs in the file's text)
    for h : i in [0:lines.size] do
      for (names, paths) in locClaims lines[i] (starts[i]?.getD false) do
        let cands := leanFiles.filter fun g => paths.any fun p => g == p || g.endsWith ("/" ++ p)
        let path := ", ".intercalate paths.toList
        if cands.isEmpty then
          bad := bad.push s!"{f}:{i+1}: `{path}` is not a file of the project"; continue
        for n in names do
          unless identLike n do continue
          let mods := declaredIn (n.splitOn ".")
          let ok ← if mods.isEmpty then
              cands.anyM fun g => do
                let src ← IO.FS.readFile (System.FilePath.mk g)
                return (src.splitOn ((n.splitOn ".").getLast!)).length > 1
            else pure (mods.any fun m =>
              cands.contains ((m.components.map (·.toString)).foldl
                (fun a c => if a.isEmpty then c else a ++ "/" ++ c) "" ++ ".lean"))
          unless ok do bad := bad.push s!"{f}:{i+1}: `{n}` is not in {path}"
  logInfo m!"files checked: {files.size}"
  let unused := allow.toList.filter (!used.contains ·)
  unless unused.isEmpty do
    logError m!"scripts/docrefs-allow.txt lists tokens the documentation no longer needs: {unused}"
  unless bad.isEmpty do
    logError m!"{bad.size} backticked names in the documentation name nothing or are not where \
      the documentation says:\n{"\n".intercalate bad.toList}"

#docrefs
