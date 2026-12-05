#!/usr/bin/env python3
"""Mechanical port to Lean's module system.
Usage: port.py <formal-math checkout>/zeta23 <lfunction-gaussian-lean checkout>/lg <this repository> <closure list>
The closure list has one module name of zeta23 per line (first word). The sixteen files of lg/ are
all ported. For each file: a line `module` and a blank line are inserted before the first import
(header comments stay first); each `import X` becomes `public import X`; a blank line and
`@[expose] public section` are inserted after the last import. A file that already has a `module`
line keeps its header. In the files of zeta23 a notice of modification (NOTICE_BLOCK below) is
inserted before the `module` line. Nothing else is touched. The edits that are not mechanical are
applied afterwards by repairs.py."""
import os, sys
zeta, lg, dst, closure = sys.argv[1:5]

NOTICE_BLOCK = """/-
This file is part of a copy of the folder zeta23 of https://github.com/anthropics/formal-math at
commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0). Modified 2026 by James Campbell Ross
Stuart Kerr: ported to Lean's module system and to Lean 4.35.0 / Mathlib v4.35.0. The changes are
listed in PORTING.md.
-/"""

def port(text, name):
    lines = text.split('\n')
    notice = NOTICE_BLOCK.split('\n') if name.startswith('Zeta23/') else []
    if 'module' in lines:  # already a module upstream: header kept
        print('already a module upstream:', name)
        k = lines.index('module')
        return '\n'.join(lines[:k] + notice + lines[k:])
    idx = [i for i, l in enumerate(lines) if l.startswith('import ')]
    assert idx, name
    first, last = idx[0], idx[-1]
    for l in lines[first:last + 1]:
        assert l.startswith('import ') or l.strip() == '', (name, l)
    head = [('public ' + l) if l.startswith('import ') else l for l in lines[first:last + 1]]
    return '\n'.join(lines[:first] + notice + ['module', ''] + head + ['', '@[expose] public section'] + lines[last + 1:])

jobs = []
for l in open(closure):
    if l.strip() and not l.startswith('#'):
        rel = l.split()[0].replace('.', '/') + '.lean'
        jobs.append((os.path.join(zeta, rel), rel))
for root, _, files in os.walk(lg):
    for f in files:
        if f.endswith('.lean'):
            p = os.path.join(root, f)
            jobs.append((p, os.path.relpath(p, lg)))
for src, rel in sorted(jobs, key=lambda j: j[1]):
    out = os.path.join(dst, rel)
    os.makedirs(os.path.dirname(out) or '.', exist_ok=True)
    open(out, 'w', encoding='utf-8').write(port(open(src, encoding='utf-8').read(), rel))
print('ported', len(jobs), 'files')
