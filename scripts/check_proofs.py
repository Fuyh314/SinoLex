#!/usr/bin/env python3
"""
Static proof-integrity checker for SinoLex.

Ensures no Lean source file contains unproven `sorry`, `admit`, or custom `axiom`
declarations outside of comments and string literals.
"""

from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TARGET_DIRS = [ROOT / "SinoLex", ROOT / "Main.lean", ROOT / "SinoLex.lean"]

FORBIDDEN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
]


def strip_lean_comments_and_strings(text: str) -> str:
    """Remove Lean block comments (nested /- ... -/), line comments (-- ...), and string literals."""
    out: list[str] = []
    i = 0
    n = len(text)
    block_depth = 0
    in_string = False

    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            if ch == "\\":
                i += 2
            elif ch == '"':
                in_string = False
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
        elif ch == '"':
            in_string = True
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def collect_lean_files() -> list[pathlib.Path]:
    files: list[pathlib.Path] = []
    for target in TARGET_DIRS:
        if target.is_file():
            files.append(target)
        elif target.is_dir():
            files.extend(sorted(target.rglob("*.lean")))
    return files


def main() -> int:
    lean_files = collect_lean_files()
    violations: list[str] = []
    total_theorems = 0

    for path in lean_files:
        raw = path.read_text(encoding="utf-8")
        cleaned = strip_lean_comments_and_strings(raw)
        total_theorems += len(re.findall(r"(?m)^\s*(?:private\s+|protected\s+)?theorem\s+", cleaned))

        for name, pattern in FORBIDDEN_PATTERNS:
            for match in pattern.finditer(cleaned):
                line_no = cleaned.count("\n", 0, match.start()) + 1
                rel = path.relative_to(ROOT)
                violations.append(f"{rel}:{line_no}: forbidden token `{name}`")

    if violations:
        print("Proof integrity check FAILED:", file=sys.stderr)
        for v in violations:
            print(f"  - {v}", file=sys.stderr)
        return 1

    print(
        f"Proof integrity check PASSED: {len(lean_files)} Lean files, "
        f"{total_theorems} theorems, 0 sorry, 0 admit, 0 custom axioms."
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
