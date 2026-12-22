#!/usr/bin/env python3
"""Print the fully qualified name of every `theorem` in the given Lean files.

Used by verify.sh to hand the Lean gate the complete list of theorems to audit. Comments are blanked
with the shared lexer first (scripts/leanlex.py), so a doc-comment line that wraps onto a line starting
with `theorem` is not mistaken for a declaration. Namespaces are tracked through `namespace` / `end`
lines; `end` without a name closes a section and changes nothing.
"""
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanlex import blank  # noqa: E402

NS = re.compile(r"^namespace\s+([\w.«»]+)\s*$")
END = re.compile(r"^end\b\s*([\w.«»]*)\s*$")
DECL = re.compile(r"^(?:(?:private|protected|public|noncomputable|partial|meta)\s+)*theorem\s+([\w.«»]+)")


def names(path):
    code = blank(open(path, encoding="utf-8").read())
    stack, out = [], []
    for line in code.split("\n"):
        s = line.strip()
        m = NS.match(s)
        if m:
            stack.append(m.group(1))
            continue
        m = END.match(s)
        if m:
            if m.group(1):
                if not stack or stack[-1] != m.group(1):
                    raise SystemExit("%s: `end %s` does not close %s" % (path, m.group(1), stack[-1:] ))
                stack.pop()
            continue
        m = DECL.match(s)
        if m:
            name = m.group(1)
            out.append(name if "." in name else ".".join(stack + [name]))
    if stack:
        raise SystemExit("%s: namespaces left open: %s" % (path, stack))
    return out


if __name__ == "__main__":
    seen = set()
    for p in sys.argv[1:]:
        for n in names(p):
            if n in seen:
                raise SystemExit("duplicate theorem name %s" % n)
            seen.add(n)
            print(n)
