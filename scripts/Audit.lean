import IntegerFactorization

/-!
Project audit: lists every declaration of the project (module prefix `IntegerFactorization`)
that depends on `sorryAx` or on any axiom other than `propext`, `Classical.choice`, `Quot.sound`,
and prints the axioms of `theorem_1_1_of_classical`. It fails (an error, so `lean` exits with a
nonzero status) if any such declaration exists, if `theorem_1_1_of_classical` is missing or
depends on another axiom, or if no declaration was checked. Run with `scripts/status.sh` (or
`lake env lean scripts/Audit.lean`); CI runs it (`.github/workflows/ci.yml`).
-/

open Lean Elab Command

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

elab "#audit_project" : command => do
  let env ← getEnv
  let mut sorried : Array Name := #[]
  let mut nonstd : Array (Name × Array Name) := #[]
  let mut total : Nat := 0
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`IntegerFactorization).isPrefixOf mod do continue
    if n.isInternal then continue
    total := total + 1
    let axs ← liftCoreM <| Lean.collectAxioms n
    if axs.contains ``sorryAx then sorried := sorried.push n
    let other := axs.filter fun a => a != ``sorryAx && !standardAxioms.contains a
    unless other.isEmpty do nonstd := nonstd.push (n, other)
  logInfo m!"declarations checked: {total}"
  logInfo m!"depending on sorryAx ({sorried.size}): {sorried.qsort Name.lt}"
  logInfo m!"depending on non-standard axioms ({nonstd.size}): {nonstd.map (·.1)}"
  let main := `IntegerFactorization.theorem_1_1_of_classical
  if env.contains main then
    let axs ← liftCoreM <| Lean.collectAxioms main
    logInfo m!"axioms of {main}: {axs.qsort Name.lt}"
    unless axs.all standardAxioms.contains do
      logError m!"{main} depends on an axiom other than {standardAxioms}"
  else
    logError m!"{main} not found"
  if total == 0 then logError "no project declaration was checked"
  unless sorried.isEmpty do logError m!"{sorried.size} declarations depend on sorryAx"
  unless nonstd.isEmpty do
    logError m!"{nonstd.size} declarations depend on an axiom other than {standardAxioms}"

#audit_project
