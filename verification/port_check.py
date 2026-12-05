#!/usr/bin/env python3
"""Checks the port.
Usage: port_check.py <formal-math checkout>/zeta23 <lfunction-gaussian-lean checkout>/lg <this repository>
1. computes the import closure of the sixteen files of lg/ inside zeta23 (source side) and the set
   of modules `Zeta23.*` of this repository, and compares the two sets;
2. redoes the mechanical port (verification/port.py) of every source file in memory and compares it
   with the file of this repository, byte for byte; the files that differ are listed and their
   unified diffs (mechanical port -> this repository) are written to verification/repairs.diff;
3. checks that every .lean file of this repository starts (after ordinary comments) with `module`
   and has at most 10,000 lines, and that Challenge.lean has at most 1,000 lines and 100 KiB;
4. searches the .lean files, comments removed, for sorry / axiom / native_decide / admit."""
import os, re, sys, difflib
zeta, lg, dst = sys.argv[1:4]

NOTICE_BLOCK = """/-
This file is part of a copy of the folder zeta23 of https://github.com/anthropics/formal-math at
commit 6bb031d7ecd6f25331359cd20e5d4333f389da9b (Apache-2.0). Modified 2026 by James Campbell Ross
Stuart Kerr: ported to Lean's module system and to Lean 4.35.0 / Mathlib v4.35.0. The changes are
listed in PORTING.md.
-/"""

def port(text, name):
    lines = text.split('\n')
    notice = NOTICE_BLOCK.split('\n') if name.startswith('Zeta23/') else []
    if 'module' in lines:
        k = lines.index('module')
        return '\n'.join(lines[:k] + notice + lines[k:])
    idx = [i for i, l in enumerate(lines) if l.startswith('import ')]
    first, last = idx[0], idx[-1]
    head = [('public ' + l) if l.startswith('import ') else l for l in lines[first:last + 1]]
    return '\n'.join(lines[:first] + notice + ['module', ''] + head + ['', '@[expose] public section'] + lines[last + 1:])

def imports(path):
    return [m.group(1) for l in open(path, encoding='utf-8')
            for m in [re.match(r'^(?:public\s+)?import\s+(\S+)', l)] if m]

# 1. closure on the source side
lgfiles = sorted(os.path.relpath(os.path.join(r, f), lg) for r, _, fs in os.walk(lg) for f in fs if f.endswith('.lean'))
seen = set(); stack = [i for f in lgfiles for i in imports(os.path.join(lg, f)) if i.startswith('Zeta23')]
while stack:
    m = stack.pop()
    if m in seen: continue
    seen.add(m)
    stack += [i for i in imports(os.path.join(zeta, m.replace('.', '/') + '.lean')) if i.startswith('Zeta23')]
here = set()
for r, _, fs in os.walk(os.path.join(dst, 'Zeta23')):
    for f in fs:
        if f.endswith('.lean'):
            here.add(os.path.relpath(os.path.join(r, f), dst)[:-5].replace(os.sep, '.'))
print('source closure of lg/ in zeta23:', len(seen), 'modules,',
      sum(len(open(os.path.join(zeta, m.replace('.', '/') + '.lean'), encoding='utf-8').read().splitlines()) for m in seen), 'lines')
print('modules Zeta23.* in this repository:', len(here))
print('in the source closure, not in this repository:', sorted(seen - here))
print('in this repository, not in the source closure:', sorted(here - seen))
print('files of lg/:', len(lgfiles), '| all present here:', all(os.path.exists(os.path.join(dst, f)) for f in lgfiles))

# 2. mechanical port against the repository
pairs = [(os.path.join(zeta, m.replace('.', '/') + '.lean'), m.replace('.', '/') + '.lean') for m in sorted(seen & here)]
pairs += [(os.path.join(lg, f), f) for f in lgfiles]
same = 0; changed = []; diff_out = []
for src, rel in pairs:
    a = port(open(src, encoding='utf-8').read(), rel); b = open(os.path.join(dst, rel), encoding='utf-8').read()
    if a == b: same += 1; continue
    d = list(difflib.unified_diff(a.split('\n'), b.split('\n'), 'mechanical-port/' + rel, 'repository/' + rel, lineterm='', n=1))
    minus = sum(1 for l in d if l.startswith('-') and not l.startswith('---'))
    plus = sum(1 for l in d if l.startswith('+') and not l.startswith('+++'))
    changed.append((rel, minus, plus)); diff_out += d
open(os.path.join(dst, 'verification', 'repairs.diff'), 'w', encoding='utf-8').write('\n'.join(diff_out) + '\n')
print('ported files compared:', len(pairs), '| identical to the mechanical port of the source:', same,
      '| with further edits:', len(changed))
for rel, minus, plus in changed: print('  edited:', rel, '| lines removed:', minus, '| lines added:', plus)
print('total over edited files: lines removed', sum(c[1] for c in changed), '| lines added', sum(c[2] for c in changed))

# 3 and 4
allf = []
for root, dirs, files in os.walk(dst):
    dirs[:] = [d for d in dirs if d not in ('.lake', '.git')]
    allf += [os.path.join(root, f) for f in files if f.endswith('.lean')]
nomod = []; big = []; hits = []; mx = 0; total = 0
for p in sorted(allf):
    t = open(p, encoding='utf-8').read(); n = len(t.splitlines()); mx = max(mx, n); total += n
    if n > 10000: big.append(os.path.relpath(p, dst))
    code = re.sub(r'/-.*?-/', '', t, flags=re.S); code = re.sub(r'--.*', '', code)
    if not code.lstrip().startswith('module'): nomod.append(os.path.relpath(p, dst))
    for kw in ('sorry', 'axiom', 'native_decide', 'admit'):
        k = len(re.findall(r'\b' + kw + r'\b', code))
        if k: hits.append((os.path.relpath(p, dst), kw, k))
print('.lean files:', len(allf), '| lines:', total, '| without module header:', nomod, '| over 10,000 lines:', big, '| longest:', mx, 'lines')
c = open(os.path.join(dst, 'Challenge.lean'), encoding='utf-8').read()
print('Challenge.lean:', len(c.splitlines()), 'lines,', len(c.encode()), 'bytes')
print('keyword hits outside comments (file, keyword, count):', hits)
