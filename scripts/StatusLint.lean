import IntegerFactorization

/-!
Status-lint check: a module header or docstring must not carry stale "work outstanding" wording
once the work is done. It reads `README.md`, `docs/*.md`, and the comments (docstrings, module
docs, `--` and `/- -/` comments) of every `.lean` file under `IntegerFactorization/` and
`scripts/` — the same corpus as `scripts/DocRefs.lean` — and fails (an error, so `lean` exits
nonzero) if a comment or document line matches a stale-status marker that no allow-list entry
covers.

The markers it flags are listed in `markerPhrases` and `markerWords` below (kept in code, not in
this comment, so the checker never flags its own description): a multi-word "outstanding work"
phrase, a bracketed draft tag, and the usual uppercase placeholder words (matched only as whole
words, so such a word used as a code identifier is not a hit — code is blanked before scanning).

Legitimate uses are listed in `scripts/statuslint-allow.txt`, one per line, a distinctive
substring of the allowed comment line followed by a reason after `--`. A line is allowed if it
contains such a substring. It fails if the allow-list holds an entry no line needs, and if it read
no file. Run with `scripts/status.sh` (or `lake env lean scripts/StatusLint.lean`, from the
repository root).
-/

open Lean Elab Command

namespace StatusLint

/-- Characters that make up a word, for whole-word marker matching. -/
def wordChar (c : Char) : Bool := c.isAlphanum || c == '_'

/-- The lower-cased copy of a string. -/
def lower (s : String) : String := String.ofList (s.toList.map Char.toLower)

/-- Whether `line` contains `pat` as a substring. -/
def hasInfix (line pat : String) : Bool := (line.splitOn pat).length ≥ 2

/-- The maximal runs of `wordChar` characters of `s`. -/
def words (s : String) : List String :=
  let (acc, cur) := s.toList.foldl (fun (acc, cur) c =>
    if wordChar c then (acc, cur.push c) else (if cur.isEmpty then acc else acc ++ [cur], ""))
    ([], "")
  if cur.isEmpty then acc else acc ++ [cur]

/-- Multi-word stale-status phrases, lower case, matched as substrings. -/
def markerPhrases : List String := ["to be done", "unbuilt draft"]

/-- Placeholder marker words, lower case, matched only as whole words. -/
def markerWords : List String := ["todo", "fixme", "xxx"]

/-- The marker that `line` (as written) carries, if any: the display label for the finding. -/
def markerOf (line : String) : Option String := Id.run do
  let l := lower line
  for p in markerPhrases do
    if hasInfix l p then return some p
  let ws := words l
  for w in markerWords do
    if ws.contains w then return some w
  return none

/-- The comment text of a Lean source, line by line (code replaced by spaces, so line numbers are
kept). Handles nested `/- -/` comments, `--` comments, string and character literals. (Copied from
`scripts/DocRefs.lean`; the two checks scan the same comment corpus.) -/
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

end StatusLint

open StatusLint in
elab "#statuslint" : command => do
  -- allow-list: a distinctive substring of a line that legitimately carries a marker
  let mut allow : Array String := #[]
  for l in (← IO.FS.readFile "scripts/statuslint-allow.txt").splitOn "\n" do
    let tok := ((l.splitOn "--").head!).trimAscii.toString
    unless tok.isEmpty do allow := allow.push (lower tok)
  -- the files to scan: README, docs/*.md, and the comments of *.lean under the two source trees
  let mut files : Array (String × Bool) := #[("README.md", false)]
  for f in ← System.FilePath.walkDir "docs" do
    if f.extension == some "md" then files := files.push (f.toString, false)
  for d in ["IntegerFactorization", "scripts"] do
    for f in ← System.FilePath.walkDir d do
      if f.extension == some "lean" then files := files.push (f.toString, true)
  if files.size ≤ 1 then logError "no documentation file found (run from the repository root)"
  let mut bad : Array String := #[]
  let mut used : Array String := #[]
  for (f, isLean) in files.qsort (fun a b => a.1 < b.1) do
    let src ← IO.FS.readFile f
    let lines := if isLean then leanComments src else (src.splitOn "\n").toArray
    for h : i in [0:lines.size] do
      let line := lines[i]
      let some m := markerOf line | continue
      match allow.find? (fun a => hasInfix (lower line) a) with
      | some a => used := used.push a
      | none => bad := bad.push s!"{f}:{i+1}: stale-status marker \"{m}\": {line.trimAscii}"
  logInfo m!"files checked: {files.size}"
  let unused := allow.toList.filter (fun a => !used.contains a)
  unless unused.isEmpty do
    logError m!"scripts/statuslint-allow.txt lists entries no line needs: {unused}"
  unless bad.isEmpty do
    logError m!"{bad.size} stale-status markers in comments or docs (fix the wording, or add a \
      justified entry to scripts/statuslint-allow.txt):\n{"\n".intercalate bad.toList}"

#statuslint
