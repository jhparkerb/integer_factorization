#!/usr/bin/env python3
"""Numeric-prose triage for the documentation convention of docs/doc-conventions.md
(class 2: numeric constants quoted in prose). On demand; not part of status.sh.

Usage (run from the repository root):

  python3 scripts/docnumerics.py grep '<token>'
      List every occurrence of <token> in a DOC or COMMENT context — Lean docstrings
      (/-- -/, /-! -/) and `--` line comments, plus docs/*.md — so a changed constant
      can be chased through the prose without code hits. <token> is a literal substring
      (e.g. '2^66', '20000', 'e^{-27}', 'card_Xheavy_le').

  python3 scripts/docnumerics.py scan [path ...]
      For each docstring, list numeric tokens it contains that do NOT appear in the
      declaration it introduces. A triage list for human review, not a gate: a flagged
      pair may be a legitimate restatement (a loosened bound, a different variable).
      With no path, scans IntegerFactorization/**.lean.
"""
import os, re, sys

LEAN_ROOTS = ["IntegerFactorization", "scripts"]
DOC_GLOB = "docs"

def lean_files(paths=None):
    if paths:
        for p in paths:
            if os.path.isdir(p):
                for d, _, fs in os.walk(p):
                    for f in fs:
                        if f.endswith(".lean"):
                            yield os.path.join(d, f)
            elif p.endswith(".lean"):
                yield p
        return
    for root in ["IntegerFactorization"]:
        for d, _, fs in os.walk(root):
            for f in fs:
                if f.endswith(".lean"):
                    yield os.path.join(d, f)

def md_files():
    if os.path.isdir(DOC_GLOB):
        for f in sorted(os.listdir(DOC_GLOB)):
            if f.endswith(".md"):
                yield os.path.join(DOC_GLOB, f)

# --- grep mode: doc/comment context only --------------------------------------
def comment_lines(path):
    """Yield (lineno, text) for lines that are in a Lean doc/block comment or carry a
    `--` line comment. For .md files, yield every line."""
    if path.endswith(".md"):
        for i, l in enumerate(open(path, encoding="utf-8"), 1):
            yield i, l.rstrip("\n")
        return
    depth = 0  # block-comment nesting (/- ... -/, incl /-- and /-!)
    for i, l in enumerate(open(path, encoding="utf-8"), 1):
        line = l.rstrip("\n")
        in_block_at_start = depth > 0
        # scan for /- and -/ to update depth (coarse: ignores strings, good enough for prose)
        j = 0
        has_line_comment = False
        while j < len(line):
            two = line[j:j+2]
            if depth == 0 and two == "/-":
                depth += 1; j += 2; continue
            if depth > 0 and two == "-/":
                depth -= 1; j += 2; continue
            if depth == 0 and two == "--":
                has_line_comment = True; break
            j += 1
        if in_block_at_start or depth > 0 or has_line_comment:
            yield i, line

def do_grep(token):
    hits = 0
    for path in list(lean_files()) + list(md_files()):
        for i, text in comment_lines(path):
            if token in text:
                print(f"{path}:{i}: {text.strip()}")
                hits += 1
    print(f"-- {hits} doc/comment occurrence(s) of {token!r}", file=sys.stderr)
    return 0 if hits else 1

# --- scan mode: docstring numbers missing from the declaration ----------------
# a braced power 2^{NN}, a bare power 2^NN, or a run of >=2 digits (symbolic
# exponents like 2^{3P} match nothing — they carry no concrete constant to drift)
NUM = re.compile(r'2\s*\^\s*\{[0-9]+\}|2\s*\^\s*[0-9]+|[0-9]{2,}')

def norm(tok):
    return tok.replace(" ", "")

def do_scan(paths):
    DOC = re.compile(r'/--(.*?)-/', re.S)
    flagged = 0
    for path in lean_files(paths or None):
        src = open(path, encoding="utf-8").read()
        for m in DOC.finditer(src):
            doc = m.group(1)
            tail = src[m.end():m.end()+800]           # the declaration that follows
            sig = tail.split(":=", 1)[0]               # its signature, up to :=
            docnums = {norm(t) for t in NUM.findall(doc)}
            signums = {norm(t) for t in NUM.findall(sig)}
            missing = sorted(docnums - signums)
            if missing:
                line = src.count("\n", 0, m.start()) + 1
                decl = (sig.strip().split("\n", 1)[0])[:70]
                print(f"{path}:{line}: doc has {missing} not in `{decl}`")
                flagged += 1
    print(f"-- {flagged} docstring(s) with a number absent from the declaration "
          f"(review each; restatements are expected)", file=sys.stderr)
    return 0

def main(argv):
    if len(argv) >= 2 and argv[1] == "grep" and len(argv) >= 3:
        return do_grep(argv[2])
    if len(argv) >= 2 and argv[1] == "scan":
        return do_scan(argv[2:])
    print(__doc__)
    return 2

if __name__ == "__main__":
    sys.exit(main(sys.argv))
