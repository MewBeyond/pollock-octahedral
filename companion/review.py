"""Audit the two covering logs. The optional replay runs both C++ traversals."""

import argparse
from collections import Counter
from pathlib import Path
import re
import subprocess
import tempfile

from profiles import HERE, check_lists, forms, require, export, tables

MACHINES = ('roots', 'products')
FINAL = 18


def scan(lines, name, start=0, end=128):
    require(name in MACHINES, name)
    field = 'filled' if name == 'roots' else 'trials'
    require(len(lines) > 2 and lines[0] ==
            'strip,level,boxes,proved,next,visits,nodes,' + field + ',depth'
            and lines[-1] == 'PASS', 'incomplete ' + name)
    fine = {(6*x*x+1) % 512 for x in range(512)}
    dist = Counter(v % 128 for v in fine)
    require(len(fine) == 44 and Counter(dist.values()) == {2: 2, 4: 10},
            'derivative classes')
    total = Counter()
    i = 1
    for a in range(start, end):
        k = 6
        need = len(dist)*512
        area = 0
        remaining = 0
        further = 0
        while need:
            require(k <= FINAL and i < len(lines)-1, ('level', a, k))
            text = lines[i]
            require(re.fullmatch(r'\d+(,\d+){8}', text), ('record', i))
            y, level, n, ok, nxt, calls, nodes, extra, dep = map(int, text.split(','))
            require((a, k, need) == (y, level, n) and ok <= n, ('order', i))
            failed = n-ok
            if k != 9:
                require(nxt == 4*failed, ('split', i))
            else:
                # Each unresolved coarse class lifts to either two or four
                # derivative classes, each with four geometric children.
                require(nxt % 8 == 0 and 8*failed <= nxt <= 16*failed, ('lift', i))
                remaining = failed
                further = nxt << (2*(FINAL-10))
            maxb = (12 if k < 8 else 14) + int(name == 'products') if k < 10 else 17
            require(calls >= n and nodes >= 3*n and dep <= maxb+5, ('node count', i))
            if name == 'roots':
                require(extra <= nodes, ('visits', i))
            total.update(boxes=n, proved=ok, visits=calls, nodes=nodes)
            total['depth'] = max(total['depth'], dep)
            total['level'] = max(total['level'], k)
            # Keep the pre-lift and post-lift areas in separate units.
            if k <= 9:
                area += ok << (2*(9-k))
            else:
                further -= ok << (2*(FINAL-k))
            k += 1
            need = nxt
            i += 1
        require(area + remaining == len(dist)*(512 << 6), ('coarse area', a))
        require(further == 0, ('fine area', a))
    require(i == len(lines)-1, ('trailing lines', name))
    return dict(total)


def replay(cxx, which, first, last, work, reduced):
    with tempfile.TemporaryDirectory(dir=work) as name:
        folder = Path(name).resolve()
        tab = folder/'profiles.txt'
        if 'products' in which:
            export(tab, reduced)
        for program in which:
            exe = folder/(program+'.exe')
            cmd = [*cxx, '-std=c++20', '-O3', '-ftrapv', '-Wall', '-Wextra', '-Werror',
                   str(HERE/(program+'.cpp')), '-o', str(exe)]
            subprocess.run(cmd, cwd=folder, check=True)
            cmd = [str(exe)]
            if program == 'products':
                cmd.append(str(tab))
            cmd.extend([str(first), str(last)])
            if reduced:
                cmd.append('--reduced')
            out = folder/(program+'.csv')
            with out.open('xb') as fp:
                subprocess.run(cmd, stdout=fp, cwd=folder, check=True)
            expected = (HERE/(program+('81' if reduced else '')+'.csv')).read_text(encoding='ascii').splitlines()
            run = out.read_text(encoding='ascii').splitlines()
            stats = scan(run, program, first, last)
            rows = [t for t in expected[1:-1] if first <= int(t.split(',')[0]) < last]
            require(run[1:-1] == rows, ('replay mismatch', program))
            print('PASS replay', program, first, last, stats, flush=True)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work', type=Path)
    p.add_argument('--reduced', action='store_true')
    p.add_argument('--lean', type=Path, default=HERE.parent/'lean/Pollock/Companion/Forms.lean')
    p.add_argument('--replay', choices=['roots', 'products', 'both'])
    p.add_argument('--strips', type=int, nargs=2, default=(0, 128))
    p.add_argument('--cxx', nargs='+', default=['c++'])
    args = p.parse_args()
    check_lists(forms(), args.lean)
    rows, codes = tables(args.reduced)
    require((len(rows), len(codes)) == (83, 1155 if args.reduced else 1226), 'table count')
    suffix = '81' if args.reduced else ''
    for machine in MACHINES:
        print('PASS log', machine+suffix, scan((HERE/(machine+suffix+'.csv')).read_text(
            encoding='ascii').splitlines(), machine), flush=True)
    if args.replay:
        low, high = args.strips
        require(0 <= low < high <= 128, 'bad range')
        replay(args.cxx, MACHINES if args.replay == 'both' else [args.replay], low, high, args.work, args.reduced)
