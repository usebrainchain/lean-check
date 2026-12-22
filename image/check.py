#!/usr/bin/env python3
"""Re-check a Left to Solve proof file against the pinned formal-conjectures statement.

Stages: lint the file against the board's rules and compile it inside the formal-conjectures
lake project. Then, with nothing the compile started still running and the compiled module
alone in a fresh directory, replay it through the kernel and read the claim from its
constants: a program that does not import the file and loads none of its extensions
compares the claim's type with the pinned declaration's and lists the axioms it reaches.
Nothing the file declares (instances, notation, options) takes part in that reading.

Prints one JSON verdict on stdout. Exit 0 accepted, 1 rejected, 2 environment problem.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time
import unicodedata
from pathlib import Path

ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")
ALLOWED = {tuple(a.split(".")) for a in ALLOWED_AXIOMS}
# alias names an existing constant under another name: one more declaration the kernel replays and the axiom walk reads.
DECLARATIONS = {"theorem", "lemma", "def", "abbrev", "structure", "inductive", "instance", "alias"}
# include and omit only choose which section variables a declaration takes; the target check sees its type.
COMMANDS = DECLARATIONS | {"open", "namespace", "section", "end", "variable", "universe", "set_option", "include", "omit"}
MODIFIERS = {"private", "protected", "noncomputable"}
# Words that may open a line at top level without being a command of their own.
CONTINUATIONS = MODIFIERS | {"where", "deriving", "termination_by", "decreasing_by"}
OPTIONS = {"maxHeartbeats", "maxRecDepth", "synthInstance.maxHeartbeats", "synthInstance.maxSize"}
BANNED = frozenset({
    "sorry", "admit", "sorryAx", "axiom", "axioms", "native_decide", "unsafe", "partial",
    "implemented_by", "extern", "macro", "macro_rules", "syntax", "syntax_rules",
    "declare_syntax_cat", "elab", "elab_rules", "notation", "infix", "infixl", "infixr",
    "prefix", "postfix", "initialize", "builtin_initialize", "run_cmd", "run_tac", "run_elab",
    "run_meta", "by_elab", "attribute", "opaque", "import", "prelude", "meta",
    "export", "mutual", "example", "class", "public",
    "nonrec", "include_str", "include_bytes", "simproc", "dsimproc",
    "simproc_decl", "dsimproc_decl", "builtin_simproc", "register_simp_attr",
    "register_option", "add_decl_doc", "compile_inductive", "init_quot", "unseal", "seal",
    "irreducible_def", "ofReduceBool", "ofReduceNat", "trustCompiler",
    "BrainChainRecheck", "BrainChainRecheckProof", "BrainChainRecheckTarget",
})
# Where a `#` starts a command: the text there starts with one of these. They are every "#<letter>" string literal in
# the library sources of Lean v4.33.1 and of formal-conjectures 9097e2f9 with the packages its lake-manifest pins
# (hash_commands.py, which the image build runs again on its own sources), and the prefixes Left to Solve's lint refuses.
# Lean reads the longest token the text starts with, so a `#` anywhere else is not a command: `#s` and `#(s ∩ t)`, the
# card of a Finset, pass.
HASH_COMMANDS = (
    "#AMS", "#AX", "#BC", "#BD", "#BI", "#BS", "#CN", "#DEF", "#IND", "#MUT", "#QUOT", "#THM", "#adaptation_note",
    "#aesop_rules", "#aesop_stats", "#align", "#allow", "#browse", "#check", "#clear_deprecations",
    "#click_suggestions", "#compile", "#conv", "#count_heartbeats", "#d62728", "#defeq_abuse", "#define",
    "#discr_tree_key", "#discr_tree_simp_key", "#dump_async_env_state", "#e0e0e0", "#elif", "#endif", "#eval", "#exit",
    "#explode", "#expr_graph", "#ff0000", "#ffd700", "#ffffbf", "#find", "#grind_lint", "#guard", "#help", "#html",
    "#if", "#import", "#include", "#info_trees", "#instances", "#kernel", "#kerodon_tags", "#lang", "#leanchecker",
    "#leansearch", "#lint", "#list_linters", "#lmfdb_tags", "#long_instances", "#long_names", "#loogle", "#mathlib",
    "#min_imports", "#minimize_imports", "#moogle", "#norm_num", "#output", "#parse", "#pragma", "#print", "#pull",
    "#push", "#reduce", "#redundant", "#reexport", "#reset_min_imports", "#rw??", "#sample", "#search", "#show",
    "#simp", "#stacks_tags", "#statesearch", "#stop", "#string_diagram", "#synth", "#tactic", "#test", "#time",
    "#trans", "#unfold?", "#unused", "#v[", "#version", "#whats_new", "#where", "#whnf", "#widget", "#wikidata_tags",
    "#with_exporting",
)
PROOF_MODULE = "BrainChainRecheckProof"
OPEN, CLOSE = "([{⟨⦃‹⟪", ")]}⟩⦄›⟫"
NAME_PART = r"(?:«[^«»\n]+»|[^\W\d][\w'!?]*)"
DECL_RE = re.compile(rf"{NAME_PART}(?:\.{NAME_PART})*")


class EnvironmentProblem(Exception):
    pass


class Token:
    __slots__ = ("value", "line", "column", "depth")

    def __init__(self, value, line, column, depth):
        self.value, self.line, self.column, self.depth = value, line, column, depth

    @property
    def word(self) -> bool:
        return self.value[0].isalpha() or self.value[0] in "_«"

    def __repr__(self):
        return f"{self.value}@{self.line}:{self.column}"


def name_parts(name: str) -> tuple:
    return tuple(p[1:-1] if p.startswith("«") else p for p in re.findall(r"«[^»]*»|[^.]+", name))


# The Lean 4 lexer between the two marker lines is Left to Solve's (lefttosolve2/open-math-agents, tools/lint.py at
# e341998932878bbeebb703cf509e39d47ae6c6fa, Apache License 2.0), copied unchanged so it can be compared with theirs.
# It reads comments, strings, character literals and «» names where Lean reads them. The lint used to blank comments
# with a simpler scan and refuse every double quote, which kept strings from hiding a comment marker but still let
# '«', /-/- or //- put real code inside what the scan took for a comment or a name.
# ---- Lean 4 lexer (begin; kept identical in tools/lint.py and tools/prooflen.py, tests/test_leanlex.py checks) ----
# Splits Lean source into the text Lean compiles and the comments it skips, following Lean 4.33's own lexer
# (Lean/Parser/Basic.lean: whitespace, finishCommentBlock, tokenFnAux, identFnAux, numberFnAux, charLitFnAux,
# strLitFnAux, rawStrLitFnAux; Init/Meta/Defs.lean: isIdFirst, isIdRest). 12 Dec: simpler scanners read
# `'«'`, `'"'`, `r"\"`, `s!"{"/-"}"`, `/-/-/`, `/--/` or `//-` differently from Lean and took real code for a comment.
# Where Lean's reading depends on its token table or grammar, which a text scanner cannot know, the scan reports it:
#   "char"      a character literal ('a', '\n')
#   "char?"     a quote after a symbol that may be a character literal or the end of a token such as ∑'
#               (not after ( [ { ⟨ , where it is a character literal, nor after ], where it is the token ]', nor
#               for 'c' with c a letter followed by whitespace, ) ] } ⟩ or a comma, which reads the same either way)
#   "comment?"  -- or /- right after a symbol, which may be a comment or part of a token such as // or <-
#               (not after brackets or a comma, which no token continues with - or /)
#   "interp?"   a string with { that an s!/m!/f! interpolation would read differently
#   "raw?"      r"..." right after a symbol or numeral, where Lean may read a raw string or not
#   "open"      an unterminated comment, string, raw string or «» identifier (Lean refuses the file)
#   "badchar"   a quote that must start a character literal but does not (Lean refuses the file)
#   "badesc"    an invalid escape in a string, such as \q, or a string gap with two newlines (Lean refuses the file)
# Lean refusing a file is not enough: it reports the error and parses on from where the error was found, which can be
# inside what a scanner took for a token, and runs any #eval it then finds. So each error that can put Lean somewhere
# else than this scan is reported, and lint refuses all of them.
_LEAN_WS = " \t\r\n"
# Symbols after which Lean's token table has no token going on with ' (openers) or with - or / (all of them), so these
# need no "?": ('a', ['a', 'b'], rw [h]-- note, (-- note. The one token that does is ]' (xs[i]'h), read as such.
_LEAN_OPEN, _LEAN_CLOSE = "([{\u27e8,", ")]}\u27e9"
_LEAN_LETTERLIKE = ((0x3b1, 0x3c9), (0x391, 0x3a9), (0x3ca, 0x3fb), (0x1f00, 0x1ffe), (0x2100, 0x214f),
                    (0x1d49c, 0x1d59f), (0xc0, 0xff), (0x100, 0x17f))
_LEAN_SUBSCRIPT = ((0x2080, 0x2089), (0x2090, 0x209c), (0x1d62, 0x1d6a), (0x2c7c, 0x2c7c))


def _lean_letterlike(c):
    v = ord(c)
    if v in (0x3bb, 0x3a0, 0x3a3, 0xd7, 0xf7):     # λ Π Σ × ÷ are symbols
        return False
    return any(a <= v <= b for a, b in _LEAN_LETTERLIKE)


def _lean_id_first(c):
    return ("a" <= c <= "z") or ("A" <= c <= "Z") or c == "_" or (c > "\x7f" and _lean_letterlike(c))


def _lean_id_rest(c):
    return (_lean_id_first(c) or "0" <= c <= "9" or c in "'!?"
            or (c > "\x7f" and any(a <= ord(c) <= b for a, b in _LEAN_SUBSCRIPT)))


def _lean_number_end(s, j):
    """End of the numeral that starts at s[j] (an ASCII digit), as numberFnAux reads it (an exponent sign is taken
    only when a digit follows, so `2e--x` keeps its comment)."""
    n, digits = len(s), "0123456789"
    if s[j] == "0" and j + 1 < n and s[j + 1] in "bBoOxX":
        digits = {"b": "01", "o": "01234567", "x": "0123456789abcdefABCDEF"}[s[j + 1].lower()]
        j += 2
        while j < n and (s[j] == "_" or s[j] in digits):
            j += 1
        return j
    j += 1
    while j < n and (s[j] == "_" or s[j] in digits):
        j += 1
    if s.startswith("..", j):
        return j
    if s.startswith(".", j):
        j += 1
        while j < n and (s[j] == "_" or s[j] in digits):
            j += 1
    if j < n and s[j] in "eE":
        k = j + 2 if j + 1 < n and s[j + 1] in "+-" else j + 1
        if k < n and s[k] in digits:
            j = k
            while j < n and (s[j] == "_" or s[j] in digits):
                j += 1
    return j


def _lean_before(s, i, p, prev):
    """What Lean has just read when it reaches s[p], given that the scan emitted s[i:p] as plain code and that `prev`
    ("start", "ident" or "symbol") ended at i: "space" (s[p] starts a token), "ident" (s[p] would continue an
    identifier), "number" (a numeral ends at p) or "symbol" (a symbol ends at p: Lean's token table decides whether
    s[p] continues it, as in ∑' or //)."""
    if p == 0 or s[p - 1] in _LEAN_WS:
        return "space"
    if p == i:
        return "space" if prev == "start" else prev
    k = p
    while k > i and (_lean_id_rest(s[k - 1]) or s[k - 1] == "."):
        k -= 1
    if k == p:
        return "symbol"
    last, j = ("space" if prev == "start" else prev) if k == i else "symbol", k
    while j < p:
        c = s[j]
        if _lean_id_first(c):
            j += 1
            while j < len(s) and (_lean_id_rest(s[j]) or (s[j] == "." and j + 1 < len(s) and _lean_id_first(s[j + 1]))):
                j += 1
            if j > p:
                return "ident"
            last = "ident"
        elif "0" <= c <= "9":
            j, last = _lean_number_end(s, j), "number"
        else:
            j, last = j + 1, "symbol"
    return last


_LEAN_HEX = "0123456789abcdefABCDEF"


def _lean_char_lit_end(s, p):
    """End of the character literal 'c' or '\\e' starting at s[p] == "'", or -1 if there is none (charLitFnAux)."""
    n, j = len(s), p + 1
    if j >= n:
        return -1
    if s[j] == "\\":
        j += 1
        if j < n and s[j] in "\\\"'rnt":
            j += 1
        elif s.startswith("x", j) and len(s[j + 1:j + 3]) == 2 and all(c in _LEAN_HEX for c in s[j + 1:j + 3]):
            j += 3
        elif s.startswith("u", j) and len(s[j + 1:j + 5]) == 4 and all(c in _LEAN_HEX for c in s[j + 1:j + 5]):
            j += 5
        else:
            return -1
    else:
        j += 1
    return j + 1 if s.startswith("'", j) else -1


def _lean_char_error_at(s, p):
    """Where charLitFnAux stops with an error on a quote at s[p] that starts no character literal: after the quote,
    one character or escape, and the character that should have been the closing quote (Lean parses on from there)."""
    n, j = len(s), p + 1
    if j >= n:
        return n
    j += 1
    if s[j - 1] == "\\":
        if j >= n:
            return n
        if s[j] in "\\\"'rnt":
            j += 1
        elif s[j] in "xu":
            for j in range(j + 1, j + (3 if s[j] == "x" else 5)):
                if j >= n or s[j] not in _LEAN_HEX:
                    return min(j, n)
            j += 1
        else:
            return j
    return min(j + 1, n)


def _lean_starts_special(s, a, b):
    """True if the scan would start a comment, literal or «» identifier at some position in a..b-1. (A
    backslash outside a literal starts nothing, for the scan as for Lean: in ⁻¹' V' \\ it is the token \\.)"""
    for q in range(a, min(b, len(s))):
        c = s[q]
        if c in "'\"\u00ab\u00bb`" or s.startswith(("--", "/-"), q):
            return True
        if c == "r":
            k = q + 1
            while s.startswith("#", k):
                k += 1
            if s.startswith('"', k):
                return True
    return False


def _lean_same_after(s, p, e, budget=None):
    """For a quote at s[p] after a symbol that starts no character literal: Lean goes on at p + 1 if the quote ends a
    token (∑') and at e if it read it as a failed character literal. True if both readings meet again: nothing
    special is skipped, and from e on Lean reads the same tokens or pieces of the scan's identifier (⁻¹' s2, '' K').
    Where the scan is between tokens at e, it reads s[e] afresh as Lean does, and is at least as wary as Lean there."""
    budget = budget or [64]       # bounds the work on runs such as x'
    n = len(s)
    while True:
        budget[0] -= 1
        if budget[0] < 0 or _lean_starts_special(s, p + 1, e):
            return False
        if e >= n:
            return True
        c = s[e]
        if not (_lean_id_rest(s[e - 1]) and _lean_id_rest(c)):
            return True           # between tokens
        # the scan reads on in the identifier it is in; Lean starts a token at e
        if c == "'":
            if s.startswith("''", e):   # the token '' (Mathlib), or without it a failure that skips one quote
                return (_lean_same_after(s, e + 1, e + 2, budget) and _lean_char_lit_end(s, e + 1) < 0
                        and _lean_same_after(s, e + 1, _lean_char_error_at(s, e + 1), budget))
            if _lean_char_lit_end(s, e) > 0:
                return False
            p, e = e, _lean_char_error_at(s, e)
        elif c == "r" and s[e + 1:e + 2] in ("#", '"'):
            return False          # a raw string for Lean, the scan's identifier then a plain string
        elif _lean_id_first(c):
            return True           # Lean reads the rest of the identifier
        elif "0" <= c <= "9":     # Lean reads a numeral, then the rest of the identifier
            e = _lean_number_end(s, e)
            p = e - 1
        else:                     # x₂, x!: Lean reads ₂ or ! as a token of its own or fails and skips it
            p, e = e, e + 1


def _lean_bad_escape(s, j):
    """For a backslash at s[j] inside a plain string: None if Lean accepts the escape (quotedStringFn), else the kind
    of issue ("badesc", or "interp?" for \\{ which only an s!/m!/f! string takes). Returns (kind, end)."""
    n = len(s)
    c = s[j + 1] if j + 1 < n else ""
    if c and c in "\\\"'rnt":
        return None, j + 2
    if c in ("x", "u") and c:
        k = j + (4 if c == "x" else 6)
        return (None if len(s[j + 2:k]) == k - j - 2 and all(d in _LEAN_HEX for d in s[j + 2:k]) else "badesc"), k
    if c == "\n":                # a string gap: whitespace holding exactly this one newline
        k = j + 2
        while k < n and s[k] in _LEAN_WS:
            if s[k] == "\n":
                return "badesc", k
            k += 1
        return None, k
    return ("interp?" if c == "{" else "badesc"), j + 2


def _lean_interp_differs(body):
    """True if a string body (read as a plain string) could read differently as an s!/m!/f! interpolated string: a {
    left open, or code in braces holding a quote, «, \\ or a comment marker."""
    depth, i, n = 0, 0, len(body)
    while i < n:
        c = body[i]
        if c == "\\":
            if depth:
                return True
            i += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}" and depth:
            depth -= 1
        elif depth and (c in "'«" or body.startswith("--", i) or body.startswith("/-", i)):
            return True
        i += 1
    return depth > 0


def lean_scan(s):
    """Returns (spans, issues): the code Lean compiles is "".join(s[a:b] for a, b in spans) (comments left out,
    everything else verbatim); issues lists (kind, position in s, number of spans before it), kinds as above."""
    import re
    interest, closing = re.compile("--|/-|[\"'«]|r#*\""), re.compile("/-|-/")
    spans, issues, n, i, prev = [], [], len(s), 0, "start"
    while i < n:
        m = interest.search(s, i)
        if not m:
            spans.append((i, n))
            break
        p, t = m.start(), m.group()
        if p > i:
            spans.append((i, p))
        if t in ("--", "/-"):
            if _lean_before(s, i, p, prev) == "symbol" and s[p - 1] not in _LEAN_OPEN + _LEAN_CLOSE:
                issues.append(("comment?", p, len(spans)))
            if t == "--":
                j = s.find("\n", p)
                i, prev = (n if j < 0 else j), "start"
                continue
            # /- skips one more character before its body (whitespace in Basic.lean), and /-- and /-! are tokens: in
            # every case the body starts three characters in. Inside it, /- nests and -/ closes.
            j, depth = p + 3, 1
            while depth:
                k = closing.search(s, j) if j <= n else None
                if not k:
                    issues.append(("open", p, len(spans)))
                    j = n
                    break
                depth += 1 if k.group() == "/-" else -1
                j = k.end()
            i, prev = j, "start"
        elif t == "«":
            j = s.find("»", p + 1)
            if j < 0:
                issues.append(("open", p, len(spans)))
                spans.append((p, n))
                break
            spans.append((p, j + 1))
            i, prev = j + 1, "start"
        elif t == "'" or t[0] == "r" and _lean_before(s, i, p, prev) == "ident":
            before = _lean_before(s, i, p, prev)
            if before == "ident":         # h', x'', f'' ...: the identifier goes on
                j = p + 1
                while j < n and _lean_id_rest(s[j]):
                    j += 1
                spans.append((p, j))
                i, prev = j, "ident"
                continue
            if s.startswith("''", p):     # '' is no character literal: it is a token (f '' s) where Mathlib is
                # imported, and without it Lean fails, skips the first quote and reads a character literal from the next
                if _lean_char_lit_end(s, p + 1) > 0 or not _lean_same_after(s, p + 1, _lean_char_error_at(s, p + 1)):
                    issues.append(("char?", p, len(spans)))
                spans.append((p, p + 2))
                i, prev = p + 2, "symbol"
                continue
            if before == "symbol" and s[p - 1] == "]":   # the ]' token of xs[i]'h
                spans.append((p, p + 1))
                i, prev = p + 1, "symbol"
                continue
            if before == "symbol" and s[p - 1] in _LEAN_OPEN:
                before = "space"
            j = _lean_char_lit_end(s, p)
            if j < 0:                     # Lean either fails here or has read the ' as part of a token (∑')
                if before == "space":
                    issues.append(("badchar", p, len(spans)))
                elif not _lean_same_after(s, p, _lean_char_error_at(s, p)):
                    issues.append(("char?", p, len(spans)))
                spans.append((p, p + 1))
                i, prev = p + 1, "symbol"
                continue
            # After a symbol, 'c' with c a letter and then whitespace, a closing bracket or a comma reads the same either
            # way: a character literal, or the quote ends a token (∑') and c' is an identifier; both end there (tag='D' then).
            plain = (before == "symbol" and j == p + 3 and _lean_id_first(s[p + 1]) and j < n
                     and s[j] in _LEAN_WS + _LEAN_CLOSE + ",")
            issues.append(("char" if before == "space" or plain else "char?", p, len(spans)))
            spans.append((p, j))
            i, prev = j, "start"
        else:  # a string: " or r#*"
            if t[0] == "r":
                if _lean_before(s, i, p, prev) != "space":
                    issues.append(("raw?", p, len(spans)))
                close = '"' + "#" * (len(t) - 2)
                j = s.find(close, p + len(t))
                j = j + len(close) if j >= 0 else -1
            else:
                j = p + 1
                while j < n and s[j] != '"':
                    if s[j] == "\\":
                        bad, j = _lean_bad_escape(s, j)
                        if bad:
                            issues.append((bad, p, len(spans)))
                    else:
                        j += 1
                if j >= n:
                    j = -1
                elif "{" in s[p + 1:j] and _lean_interp_differs(s[p + 1:j]):
                    issues.append(("interp?", p, len(spans)))
                if j >= 0:
                    j += 1
            if j < 0:
                issues.append(("open", p, len(spans)))
                spans.append((p, n))
                break
            spans.append((p, j))
            i, prev = j, "start"
    return spans, issues
# ---- Lean 4 lexer (end) ----


# What the lint says of each place the scan reports, other than a plain character literal.
LEXICAL = {
    "char?": "a quote that Lean may read either as a character literal or as part of a token such as \u2211' or ''",
    "comment?": "a comment right after a symbol: put a space before -- or /-",
    "raw?": "a raw string literal",
    "interp?": "a string that an s!, m! or f! interpolation would read differently",
    "badchar": "a quote that starts no valid character literal",
    "badesc": "an invalid escape sequence in a string",
}


def code_of(text: str) -> tuple:
    """The text Lean compiles, with comments and the insides of character literals blanked and every newline kept, so
    positions stay put; and the problems: each place Lean may read differently from this lint or refuses outright, and
    any double quote outside a comment. Strings are not allowed, so a double quote may stand only in a comment."""
    spans, issues = lean_scan(text)
    out = [ch if ch == "\n" else " " for ch in text]
    for a, b in spans:
        out[a:b] = text[a:b]
    problems = []
    quote = next((a + text[a:b].index('"') for a, b in spans if '"' in text[a:b]), None)
    if quote is not None:
        problems.append(f"double-quote character outside a comment on line {text.count(chr(10), 0, quote) + 1}")
    for kind, pos, _ in issues:
        line = text.count("\n", 0, pos) + 1
        if kind == "char":
            end = _lean_char_lit_end(text, pos)
            out[pos + 1:end - 1] = ["\n" if ch == "\n" else " " for ch in text[pos + 1:end - 1]]
        elif kind == "open":
            what = "block comment" if text.startswith("/-", pos) else "\u00ab\u00bb name" if text.startswith("\u00ab", pos) else "string"
            problems.append(f"unterminated {what} on line {line}")
        else:
            problems.append(f"{LEXICAL.get(kind, 'text Lean may read differently from this lint')} on line {line}")
    return "".join(out), problems


def tokenize(code: str) -> list:
    tokens, depth = [], 0
    for line_no, line in enumerate(code.split("\n"), 1):
        col = 0
        while col < len(line):
            ch = line[col]
            if ch.isspace():
                col += 1
                continue
            if ch.isalpha() or ch in "_«":
                match = DECL_RE.match(line, col)
                value = match.group(0) if match else ch
                if not match and ch == "«":
                    raise ValueError(f"unterminated «» at {line_no}:{col + 1}")
            elif ch.isdecimal():
                value = re.match(r"\d[\w.]*", line[col:]).group(0)
            else:
                value = ch
            if value in CLOSE:
                depth = max(depth - 1, 0)
            tokens.append(Token(value, line_no, col + 1, depth))
            if value in OPEN:
                depth += 1
            col += len(value)
    return tokens


def lint(text: str, decl: str) -> dict:
    """Check the file against the board's rules. Returns {kind, module, problems}."""
    problems = []
    result = {"kind": None, "answer": None, "module": None, "problems": problems}
    code, lexical = code_of(text)
    problems.extend(lexical)
    for hash_ in re.finditer("#", code):
        command = next((c for c in HASH_COMMANDS if code.startswith(c, hash_.start())), None)
        if command:
            line = code.count("\n", 0, hash_.start()) + 1
            column = hash_.start() - (code.rfind("\n", 0, hash_.start()) + 1) + 1
            problems.append(f"{command} command is not allowed ({line}:{column})")
    for index, ch in enumerate(text):
        if ch in "\n\r":
            continue
        if unicodedata.category(ch) in {"Cc", "Cf", "Cs", "Co", "Cn"}:
            line = text[:index].count("\n") + 1
            problems.append(f"control, invisible or unassigned character U+{ord(ch):04X} on line {line}")
            break
    try:
        toks = tokenize(code)
    except ValueError as exc:
        problems.append(str(exc))
        return result

    if not text.startswith("import ") or not toks or toks[0].value != "import":
        problems.append("the file must start with the import of the upstream module")
        return result
    k = 0
    imports = []
    while k + 1 < len(toks) and toks[k].value == "import":
        imports.append(toks[k + 1].value)
        k += 2
    upstream = imports[0]
    if name_parts(upstream)[:1] != ("FormalConjectures",):
        problems.append(f"first import {upstream} is not a formal-conjectures module")
    else:
        result["module"] = upstream
    for extra in imports[1:]:
        if name_parts(extra)[:1] != ("Mathlib",):
            problems.append(f"import {extra}: only Mathlib modules may be added")

    body = toks[k:]
    scopes, claims, answers = [], [], []
    for i, tok in enumerate(body):
        nxt = body[i + 1].value if i + 1 < len(body) else ""
        prev = body[i - 1].value if i else ""
        where = f"{tok.line}:{tok.column}"
        if tok.word:
            hit = next((p for p in name_parts(tok.value) if p in BANNED), None)
            if hit:
                problems.append(f"{hit} is not allowed ({where})")
        if tok.value == "decide" and nxt == ":" and body[i + 2:i + 4] and \
                [t.value for t in body[i + 2:i + 4]] == ["=", "true"]:
            problems.append(f"decide := true is not allowed ({where})")
        if tok.value == "native" and (prev == "+" or nxt == ":"):
            problems.append(f"native evaluation is not allowed ({where})")
        if tok.value == "local" and not (prev == "[" and nxt == "simp"):
            problems.append(f"local is only allowed as @[local simp] ({where})")
        if tok.value == "scoped" and prev != "open":
            problems.append(f"scoped is only allowed after open ({where})")
        if tok.value in MODIFIERS and nxt not in MODIFIERS | DECLARATIONS and \
                not (tok.value == "noncomputable" and nxt == "section"):
            problems.append(f"{tok.value} must be followed by a declaration ({where})")
        if tok.value == "deriving" and nxt == "instance":
            problems.append(f"deriving instance is not allowed ({where})")
        if tok.value == "@" and nxt == "[":
            close = next((j for j in range(i + 2, len(body)) if body[j].value == "]"), len(body))
            attrs = " ".join(t.value for t in body[i + 2:close])
            if attrs not in ("simp", "local simp"):
                problems.append(f"attribute @[{attrs}] is not allowed, only @[simp] and @[local simp] ({where})")
        if tok.value == "set_option":
            option = body[i + 1:i + 4]
            if len(option) < 3 or option[0].value not in OPTIONS or \
                    not option[1].value.isdigit() or option[2].value != "in":
                shown = " ".join(t.value for t in option)
                problems.append(f"set_option {shown}: only `set_option <{'|'.join(sorted(OPTIONS))}> <number> in` "
                                f"is allowed ({where})")
        if tok.depth == 0 and tok.column == 1 and tok.word and tok.value not in COMMANDS | CONTINUATIONS:
            problems.append(f"{tok.value} at the start of a line is not an allowed command ({where})")

        label = nxt if nxt and body[i + 1].line == tok.line and body[i + 1].word else ""
        if tok.value in ("namespace", "section"):
            scopes.extend((tok.value, part) for part in (name_parts(label) or ("",)))
        elif tok.value == "end" and tok.depth == 0:
            count = len(name_parts(label)) or 1
            if len(scopes) < count:
                problems.append(f"end without an open namespace or section ({where})")
            del scopes[len(scopes) - count:]
        elif tok.value in DECLARATIONS and tok.depth == 0 and label:
            parts = name_parts(label)
            prefix = [part for kind, part in scopes if kind == "namespace"]
            full = ".".join(parts[1:] if parts[:1] == ("_root_",) else prefix + list(parts))
            # In a namespace, `@<decl>` in the statement could name a declaration of the file's own. A section opens no
            # name, and a section variable the claim takes changes its type, which the target check holds it to.
            nested = any(kind == "namespace" for kind, _ in scopes)
            if full in ("OMA.solution", "OMA.disproof"):
                claims.append((i, tok, full, nested))
            elif full == "OMA.answer":
                answers.append((tok, nested))

    if len(claims) != 1:
        problems.append("the file must declare exactly one of theorem OMA.solution or theorem OMA.disproof "
                        f"(found {len(claims)})")
        return result
    i, tok, full, scoped = claims[0]
    if tok.value != "theorem" or tok.column != 1 or scoped:
        problems.append(f"{full} must be a theorem at the start of a line, outside any namespace ({tok.line}:{tok.column})")
    assign = next((j for j in range(i + 2, len(body) - 1)
                   if body[j].value == ":" and body[j + 1].value == "=" and body[j].depth == 0), None)
    statement = " ".join(t.value for t in body[i + 2:assign]).replace("- >", "→") if assign else ""
    forms = {f"type_of % @ {decl}": "proof", f"{decl}.answer = OMA.answer → type_of % @ {decl}": "answer"} \
        if full == "OMA.solution" else {f"¬ ( type_of % @ {decl} )": "refutation"}
    form = forms.get(statement.replace("«", "").replace("»", "")[2:] if statement.startswith(": ") else "")
    if form is None:
        want = " or ".join(f"`{f.replace(' % @ ', '% @').replace('( ', '(').replace(' )', ')')}`" for f in forms)
        problems.append(f"{full} must state exactly {want} ({tok.line}:{tok.column})")
        return result
    if form == "answer":
        if len(answers) != 1 or answers[0][0].value not in ("def", "abbrev") or answers[0][1]:
            problems.append("an answer claim needs exactly one def OMA.answer outside any namespace")
        result["answer"] = "OMA.answer"
    result["kind"] = "refutation" if form == "refutation" else "proof"
    return result


def run(cmd, cwd, env, timeout):
    start = time.monotonic()
    proc = subprocess.Popen(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            text=True, start_new_session=True)
    try:
        out, err = proc.communicate(timeout=timeout)
        timed_out = False
    except subprocess.TimeoutExpired:
        os.killpg(proc.pid, signal.SIGKILL)
        out, err = proc.communicate()
        timed_out = True
    return {"code": proc.returncode, "stdout": out, "stderr": err, "timed_out": timed_out,
            "seconds": round(time.monotonic() - start, 1)}


def messages_of(stdout: str) -> list:
    out = []
    for line in stdout.splitlines():
        if not line.startswith("{"):
            continue
        try:
            m = json.loads(line)
        except json.JSONDecodeError:
            continue
        pos = m.get("pos") or {}
        out.append({"severity": m.get("severity"), "line": pos.get("line"), "column": pos.get("column"),
                    "text": m.get("data", "")})
    return out


def first_errors(messages: list, limit: int = 5) -> list:
    return [f"{m['line']}:{m['column']}: {m['text'][:600]}" for m in messages if m["severity"] == "error"][:limit]


def module_path(module: str) -> str:
    return "/".join(name_parts(module)) + ".lean"


# Run with `lean --run` after the kernel replay. It imports only Lean, so the proof file has no say in how it is
# elaborated, and loads the compiled proof module as constants alone (`loadExts := false`): no instance, notation,
# option or other extension the file declares is loaded, and none of its code runs. The claim is compared with the
# pinned declaration's type as an expression, the axioms are read off the constants, and the result is printed as one
# line of JSON that holds names only as data.
RECHECK = """import Lean
open Lean

partial def matchLevel (σ : NameMap Level) : Level → Level → Option (NameMap Level)
  | .param p, l => match σ.find? p with
    | some l' => if l' == l then some σ else none
    | none => some (σ.insert p l)
  | .zero, .zero => some σ
  | .succ a, .succ b => matchLevel σ a b
  | .max a b, .max c d => matchLevel σ a c >>= (matchLevel · b d)
  | .imax a b, .imax c d => matchLevel σ a c >>= (matchLevel · b d)
  | _, _ => none

def matchLevels (σ : NameMap Level) : List Level → List Level → Option (NameMap Level)
  | [], [] => some σ
  | a :: as, b :: bs => matchLevel σ a b >>= (matchLevels · as bs)
  | _, _ => none

-- The claim's type is the pinned one once the claim's own universe parameters are instantiated, up to binder names
-- and metadata. Both sides are walked in step, so the work is bounded by the pinned side.
partial def matchExpr (σ : NameMap Level) : Expr → Expr → Option (NameMap Level)
  | .mdata _ a, b => matchExpr σ a b
  | a, .mdata _ b => matchExpr σ a b
  | .bvar i, .bvar j => if i == j then some σ else none
  | .sort u, .sort v => matchLevel σ u v
  | .const m us, .const n vs => if m == n then matchLevels σ us vs else none
  | .app f a, .app g b => matchExpr σ f g >>= (matchExpr · a b)
  | .lam _ t b _, .lam _ u c _ => matchExpr σ t u >>= (matchExpr · b c)
  | .forallE _ t b _, .forallE _ u c _ => matchExpr σ t u >>= (matchExpr · b c)
  | .letE _ t v b _, .letE _ u w c _ => matchExpr σ t u >>= (matchExpr · v w) >>= (matchExpr · b c)
  | .lit l, .lit m => if l == m then some σ else none
  | .proj s i a, .proj t j b => if s == t && i == j then matchExpr σ a b else none
  | _, _ => none

-- Every constant reachable from the roots through types and values. An answer claim's walk does not look inside the
-- upstream placeholder `<decl>.answer`, whose value is `sorry` by construction.
def reach (env : Environment) (roots : Array Name) (sealed : Name) : NameHashSet := Id.run do
  let mut seen : NameHashSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    todo := todo ++ ci.type.getUsedConstants
    if n == sealed then continue
    match ci with
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | _ => pure ()
  return seen

def nameJson (n : Name) : Json :=
  json% {name: $(n.toString), parts: $(Json.arr (n.components.toArray.map fun
    | .str _ s => .str s
    | .num _ k => toJson k
    | .anonymous => .null))}

def namesJson (ns : Array Name) : Json :=
  .arr (ns.qsort Name.lt |>.map nameJson)

def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n >>= (env.header.moduleNames[·.toNat]?)

def statesPinned (kind : String) (decl : Name) (pinned claim : Expr) : Bool :=
  let σ : NameMap Level := {}
  match kind, claim.consumeMData with
  | "proof", c => (matchExpr σ c pinned).isSome
  | "refutation", c => (matchExpr σ c (mkApp (mkConst ``Not) pinned)).isSome
  | "answer", .forallE _ eq body _ =>
    let eq := eq.consumeMData
    eq.isAppOfArity ``Eq 3 && eq.appFn!.appArg!.consumeMData.isConstOf (decl ++ `answer)
      && eq.appArg!.consumeMData.isConstOf `OMA.answer && (matchExpr σ body pinned).isSome
  | _, _ => false

def axiomsOf (env : Environment) (seen : NameHashSet) : Array Name :=
  seen.toArray.filter fun n => env.find? n matches some (.axiomInfo _)

def main (args : List String) : IO UInt32 := do
  let kind :: parts@(_ :: _) := args
    | IO.eprintln "usage: lean --run recheck.lean <proof|refutation|answer> <name parts of the declaration>"; return 2
  let decl := parts.foldl Name.str .anonymous
  let proof := `BrainChainRecheckProof
  let claimName := if kind == "refutation" then `OMA.disproof else `OMA.solution
  let answer := kind == "answer"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := proof }] {} (loadExts := false)
  let declared (n : Name) := moduleOf env n == some proof
  let some pinned := env.find? decl
    | IO.println (json% {upstream: null}).compress; return 0
  let claim := env.find? claimName
  let seen := reach env #[claimName] (if answer then decl ++ `answer else .anonymous)
  let near := if answer then (reach env #[`OMA.answer] .anonymous).toArray.filter (decl.getRoot.isPrefixOf ·) else #[]
  IO.println <| Json.compress <| json% {
    upstream: $(nameJson ((moduleOf env decl).getD .anonymous)),
    claim: $(claim.isSome),
    claimTheorem: $(claim.any (· matches .thmInfo _)),
    claimDeclared: $(declared claimName),
    states: $(claim.any fun c => statesPinned kind decl pinned.type c.type),
    axioms: $(namesJson (axiomsOf env seen)),
    printedAxioms: $(namesJson (axiomsOf env (reach env #[claimName] .anonymous))),
    upstreamUsed: $(seen.contains decl),
    answerDeclared: $(!answer || (env.find? `OMA.answer).any (· matches .defnInfo _) && declared `OMA.answer),
    answerReaches: $(namesJson near)
  }
  return 0
"""
STATED = {"proof": "type_of% @{decl}", "refutation": "¬ (type_of% @{decl})",
          "answer": "{decl}.answer = OMA.answer → type_of% @{decl}"}
RECHECK_FIELDS = {"upstream": dict, "claim": bool, "claimTheorem": bool, "claimDeclared": bool, "states": bool,
                  "axioms": list, "printedAxioms": list, "upstreamUsed": bool, "answerDeclared": bool,
                  "answerReaches": list}


def read_recheck(stdout: str) -> dict:
    """The driver's one line, held to its exact shape; anything else is the environment's fault."""
    lines = [line for line in stdout.splitlines() if line.strip()]
    if len(lines) != 1:
        raise EnvironmentProblem("the recheck printed something other than one line:\n" + stdout[-2000:])
    found = json.loads(lines[0])
    if found == {"upstream": None}:
        return found
    if not isinstance(found, dict) or set(found) != set(RECHECK_FIELDS) or \
            not all(isinstance(found[k], t) for k, t in RECHECK_FIELDS.items()):
        raise EnvironmentProblem("the recheck printed an unexpected result:\n" + lines[0][:2000])
    for key in ("axioms", "printedAxioms", "answerReaches"):
        for item in found[key]:
            if not (isinstance(item, dict) and isinstance(item.get("name"), str) and isinstance(item.get("parts"), list)):
                raise EnvironmentProblem("the recheck printed an unexpected name:\n" + lines[0][:2000])
    return found


def clear_processes():
    """Stop every other process in the container, so nothing the proof's compile started is still running when the
    steps that decide run. Only as the container's first process (session.py under docker): anywhere else -1 would
    mean every process this user may signal."""
    if os.getpid() != 1:
        return
    try:
        os.kill(-1, signal.SIGKILL)
    except ProcessLookupError:
        pass
    deadline = time.monotonic() + 10
    while True:
        try:
            while os.waitpid(-1, os.WNOHANG)[0]:
                pass
        except ChildProcessError:
            pass
        if not any(p.isdigit() and p != "1" for p in os.listdir("/proc")):
            return
        if time.monotonic() > deadline:
            raise EnvironmentProblem("processes the proof's compile started did not stop")
        time.sleep(0.05)


class Lake:
    def __init__(self, fc: Path, timeout: int):
        self.fc, self.timeout = fc, timeout
        if not shutil.which("lake"):
            raise EnvironmentProblem("lake is not on PATH")
        self.env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}

    def lean(self, work: Path, *args, tool="lean", timeout=None):
        # lake env sets up the project's LEAN_PATH; the work directory is added in front of it.
        env = dict(self.env, RECHECK_WORK=str(work))
        script = f'LEAN_PATH="$RECHECK_WORK:$LEAN_PATH" exec "$(lean --print-prefix)/bin/{tool}" "$@"'
        return run(["lake", "env", "sh", "-c", script, tool, *args], self.fc, env, timeout or self.timeout)

    def build(self, module: str):
        olean = self.fc / ".lake" / "build" / "lib" / "lean" / (module_path(module)[:-5] + ".olean")
        if olean.exists():
            return
        result = run(["lake", "build", module], self.fc, self.env, 3600)
        if result["code"] != 0 or not olean.exists():
            raise EnvironmentProblem(f"lake build {module} failed:\n" + (result["stdout"] + result["stderr"])[-3000:])


def check(fc: Path, decl: str, proof: Path, timeout: int, lint_only: bool) -> tuple:
    started = time.monotonic()
    raw = proof.read_bytes()
    verdict = {"accepted": False, "kind": None, "reason": None, "axioms": None, "seconds": None,
               "decl": decl, "answer": None, "upstream_commit": None, "sha256": hashlib.sha256(raw).hexdigest(),
               "stage": "lint", "errors": []}

    def done(code, reason, **extra):
        verdict.update(extra, reason=reason, accepted=code == 0,
                       seconds=round(time.monotonic() - started, 1))
        return verdict, code

    if not DECL_RE.fullmatch(decl):
        return done(2, f"{decl!r} is not a Lean declaration name")
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        return done(1, f"lint: the file is not UTF-8 ({exc})")
    linted = lint(text, decl)
    verdict["kind"], verdict["answer"] = linted["kind"], linted["answer"]
    if linted["problems"]:
        problems = list(dict.fromkeys(linted["problems"]))
        more = f"; and {len(problems) - 8} more" if len(problems) > 8 else ""
        return done(1, "lint: " + "; ".join(problems[:8]) + more, errors=problems)
    module = linted["module"]
    if lint_only:
        verdict, _ = done(0, "lint passed; not compiled")
        verdict["accepted"] = None
        return verdict, 0

    if not (fc / "lean-toolchain").is_file():
        return done(2, f"{fc} is not a formal-conjectures checkout")
    head = run(["git", "-C", str(fc), "rev-parse", "HEAD"], fc, None, 60)
    verdict["upstream_commit"] = head["stdout"].strip() or None
    if not (fc / module_path(module)).is_file():
        return done(1, f"lint: {module} is not a module of formal-conjectures at this commit")

    lake = Lake(fc, timeout)
    verdict["stage"] = "build upstream"
    lake.build(module)

    work, trusted = Path(tempfile.mkdtemp(prefix="recheck-")), None
    try:
        (work / f"{PROOF_MODULE}.lean").write_bytes(raw)
        verdict["stage"] = "compile proof"
        build = lake.lean(work, "--json", "-R", str(work), "-o", str(work / f"{PROOF_MODULE}.olean"),
                          str(work / f"{PROOF_MODULE}.lean"))
        # The compile ran the file's elaboration. Nothing it started may run on into the steps that decide, or into
        # the reference run that follows a timeout.
        clear_processes()
        messages = messages_of(build["stdout"])
        verdict["compile_seconds"] = build["seconds"]
        if build["timed_out"]:
            return done(1, f"the proof did not compile within {timeout} s")
        if any("object file" in m["text"] and "does not exist" in m["text"] for m in messages):
            raise EnvironmentProblem("missing build products:\n" + "\n".join(first_errors(messages)))
        errors = first_errors(messages)
        if build["code"] != 0 or errors:
            detail = errors or [(build["stdout"] + build["stderr"])[-1500:].strip()]
            return done(1, "the proof file does not compile: " + detail[0], errors=detail)

        # Only the object file goes on, alone in a fresh directory, so no other file the compile wrote can stand in
        # for a module.
        olean = work / f"{PROOF_MODULE}.olean"
        if olean.is_symlink() or not olean.is_file():
            raise EnvironmentProblem("the compile left no object file")
        trusted = Path(tempfile.mkdtemp(prefix="recheck-"))
        shutil.copyfile(olean, trusted / olean.name)
        (trusted / "recheck.lean").write_text(RECHECK, encoding="utf-8")

        verdict["stage"] = "kernel replay"
        replay = lake.lean(trusted, PROOF_MODULE, tool="leanchecker")
        if replay["timed_out"]:
            return done(1, f"the kernel replay did not finish within {timeout} s")
        if replay["code"] != 0:
            detail = (replay["stdout"] + replay["stderr"]).strip()[-1500:]
            if replay["code"] in (126, 127):
                raise EnvironmentProblem("leanchecker is not available:\n" + detail)
            return done(1, "the kernel rejected a declaration on replay: " + detail, errors=[detail])

        verdict["stage"] = "check target"
        answer = linted["answer"] is not None
        form = "answer" if answer else linted["kind"]
        result = lake.lean(trusted, "--run", str(trusted / "recheck.lean"), form, *name_parts(decl))
        if result["timed_out"]:
            return done(1, f"the target check did not finish within {timeout} s")
        if result["code"] != 0:
            raise EnvironmentProblem("the recheck failed:\n" + (result["stdout"] + result["stderr"])[-2000:])
        found = read_recheck(result["stdout"])
        claim = "OMA.disproof" if linted["kind"] == "refutation" else "OMA.solution"
        if found["upstream"] is None:
            return done(1, f"{claim} does not prove the pinned statement: {decl} is not declared in {module} "
                           "or the modules it imports")
        if not (found["claim"] and found["claimTheorem"] and found["claimDeclared"]):
            return done(1, f"{claim} is not a theorem the file declares")
        if not found["states"]:
            return done(1, f"{claim} does not prove the pinned statement: its type is not "
                           f"{STATED[form].format(decl=decl)} with {decl} as pinned")
        verdict["axioms"] = [a["name"] for a in found["axioms"]]
        # For an answer claim the printed list includes the placeholder's sorryAx; the walk leaves it out.
        if answer:
            verdict["printed_axioms"] = [a["name"] for a in found["printedAxioms"]]
        verdict["stage"] = "axioms"
        if tuple(found["upstream"]["parts"]) != name_parts(module):
            return done(1, f"the file imports {module}, but {decl} is declared in {found['upstream']['name']}")
        reasons = []
        outside = [a["name"] for a in found["axioms"] if tuple(a["parts"]) not in ALLOWED]
        if outside:
            reasons.append(f"depends on {', '.join(outside)}, outside {{{', '.join(ALLOWED_AXIOMS)}}}")
        if found["upstreamUsed"]:
            reasons.append(f"uses the upstream declaration {decl} itself")
        if not found["answerDeclared"]:
            reasons.append("takes an OMA.answer that is not a definition of the file")
        if found["answerReaches"]:
            reasons.append(f"builds OMA.answer from {', '.join(a['name'] for a in found['answerReaches'][:5])}")
        if reasons:
            return done(1, "axioms: the result " + " and ".join(reasons))
        verdict["stage"] = "done"
        if answer:
            return done(0, f"the kernel accepts OMA.solution: with OMA.answer in place of the placeholder "
                           f"{decl}.answer the pinned statement holds; a person must still check that "
                           f"OMA.answer is an explicit value")
        return done(0, f"the kernel accepts {claim} as a {linted['kind']} of the pinned statement {decl}")
    finally:
        shutil.rmtree(work, ignore_errors=True)
        if trusted:
            shutil.rmtree(trusted, ignore_errors=True)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("proof", type=Path, help="the proof file")
    parser.add_argument("--decl", required=True, help="upstream declaration, e.g. Erdos500.erdos_500")
    parser.add_argument("--fc", type=Path, help="formal-conjectures checkout (not needed with --lint-only)")
    parser.add_argument("--timeout", type=int, default=1800, help="seconds allowed for each Lean run")
    parser.add_argument("--lint-only", action="store_true", help="stop after the lint")
    parser.add_argument("--out", type=Path, help="also write the verdict here")
    args = parser.parse_args()
    if not args.lint_only and args.fc is None:
        parser.error("--fc is required unless --lint-only is given")
    try:
        verdict, code = check(args.fc.resolve() if args.fc else Path("."), args.decl, args.proof,
                              args.timeout, args.lint_only)
    except EnvironmentProblem as exc:
        verdict, code = {"accepted": False, "kind": None, "reason": f"environment: {exc}", "axioms": None,
                         "seconds": None, "decl": args.decl}, 2
    except Exception as exc:  # a crash here must never read as a rejected proof
        verdict, code = {"accepted": False, "kind": None, "reason": f"environment: checker crashed: {exc!r}",
                         "axioms": None, "seconds": None, "decl": args.decl}, 2
    text = json.dumps(verdict, indent=2, ensure_ascii=False)
    if args.out:
        args.out.write_text(text + "\n", encoding="utf-8")
    print(text)
    return code


if __name__ == "__main__":
    sys.exit(main())
