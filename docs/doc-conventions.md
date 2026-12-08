# Documentation conventions

How the prose of this development — module headers, declaration docstrings, and the files
under `docs/` — is kept in step with the code and the paper. Some of this is checked
mechanically by `scripts/status.sh`; the rest is convention, listed here so a reader knows
what the checkers do and do not guarantee.

## What the checkers cover

`scripts/status.sh` builds the project and runs, in a fixed order:

- **Audit** — the sorry / axiom census and self-tests (`Theorem_1_1` depends on no
  `sorryAx` and only the three standard axioms).
- **GlueAudit** — every step `Factor` does outside its charges is accounted (`@[glue_allow]`
  / `@[glue_ledger]`).
- **DocRefs** — every backticked `*.md` path named in a docstring or doc resolves to a file
  that exists.
- **StatusLint** — no comment or doc carries stale "work outstanding" wording
  (`scripts/statuslint-allow.txt` lists the deliberate exceptions).
- **FactorMap** — `docs/factor-vs-paper.md`: every anchored `` `name` `` resolves and sits
  in the cited module; every `Tag` cell is one of the known tags; every `D(slug)` resolves to
  an entry of `docs/DEVIATIONS.md`, and every entry is cited by a row.
- **WitnessCoinCheck** — the sampler witnesses read coins only through the allowed primitives.
- **Unused** (non-gating) — reports declarations reachable from nothing; the deliberate
  keep-list, with a one-line reason each, is in `scripts/Unused.lean`.

A green `scripts/status.sh` therefore guarantees: the build, the axiom base, the glue accounting,
the `*.md` paths, the absence of stale status wording, and the `factor-vs-paper.md` ↔ `DEVIATIONS.md`
correspondence.

## What is convention, not checked

Four classes of prose fact are maintained by hand, because a clean gate was shown not to be
worth its false-positive rate:

1. **A header or docstring that names a declaration living in another file.** Headers list the
   results a file or its sibling files prove; the named result may sit in a neighbour (an
   umbrella header file, a `Part`/`Assembly` split). There is no gate, because most such names
   are prose, not anchors. Convention: a header names only results that it or a file it directly
   umbrellas actually proves; when a result moves, update the header that announced it.

2. **Numeric constants quoted in prose.** A docstring or header often restates a bound from the
   statement below it (`2^22 E³`, `20000 (ln y)³`, `e^{-27}`, `2^71 C E^{C+12}`). These are not
   mechanically tied to the statement. Convention: **when you change a numeric constant in a
   statement or a `docs/` charge, grep the headers and docstrings for the old value and update
   every copy.** `scripts/docnumerics.py` is the aid — see below.

3. **A short name reused with different statements in different namespaces.** Lean keeps these
   apart; a reader may not. Convention: prefer a name that states what it proves. (The three
   lemmas that once shared the name card_class_le were disambiguated this way —
   `card_pairwise_congr_le`, `card_residue_Icc_le`, `card_class_diam_le`.) Where a short name
   must stay shared across namespaces, the docstrings must each be exact.

4. **Paper-page citations.** A `(PDF p. N)` or `§/Lemma` reference points into `paper.pdf`;
   `docs/paper-pages.md` pins the printed page of each stated result. Convention: a citation
   names the page of the clause it supports, and spans (statement / proof / use) are each cited
   to their own page.

## The numeric-triage aid

`scripts/docnumerics.py` (on demand, not part of `scripts/status.sh`) supports the convention of class 2:

- `python3 scripts/docnumerics.py grep '<token>'` — lists every occurrence of `<token>` in a
  **doc or comment** context (Lean docstrings and `--` comments, and `docs/*.md`), so a changed
  constant can be chased through the prose without wading through code hits.
- `python3 scripts/docnumerics.py scan [path…]` — for each docstring, lists the numeric tokens
  it contains alongside those of the declaration it introduces, flagging a docstring number that
  does not appear in the statement. This is a triage list for human review, not a gate: a
  flagged pair may be a legitimate restatement (a bound loosened, a different variable) rather
  than a drift.

## A documented limitation

GlueAudit checks that every **projection** read of a `Sized` type (`Params`, `Setup`,
`PolyCtx`, `NodeOut`, `TreeOut`) in `Factor` is counted by that type's `Sized` instance. A field
read by `match` / `casesOn` is not a projection, so it is outside GlueAudit's reach; the
affected outcome-type reads stay a by-hand check, recorded in the table of
`docs/known-defects.md`. This is a coverage limit of the checker, not a gap in what is proved.
