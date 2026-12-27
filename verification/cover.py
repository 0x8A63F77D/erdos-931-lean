"""Retain every literal of the ordinary Batch2–23 matrices and combination tables.

Run after or before products.py. Copy IntegerOrdinaryCover.lean to the ordinary
directory, then run python3 cover.py ROOT [MAPPING.json] once.
"""
from pathlib import Path
import hashlib
import json
import re
import sys

assert __debug__
IMPORT = 'Erdos931.Integer.Ordinary.IntegerOrdinaryCover'
NAMESPACE = re.compile(r'(?m)(?=^namespace Conjectures\.Erdos\.P931\.IntegerK\d+L\d+D\d+$)')
ORDINARY = Path('Erdos931/Integer/Ordinary')
CHUNK = 4


def digest(s):
    return hashlib.sha256(s.encode('utf-8')).hexdigest()


def transform(s, audit):
    ns = s.splitlines()[0].split()[-1]
    theorem = re.search(r'(?m)^theorem exactCover_ok : homogeneousCoverCheck (\d+) (\d+) (\d+) (\d+) cols rowMatrix comb=true := by\n  decide \+kernel\n', s)
    k, l, A, B = map(int, theorem.groups())
    m = re.search(r'(?s)(def rowMatrix : Matrix \(Fin (\d+)\) \(Fin (\d+)\) ℤ :=\n  )!!\[(.*?)\]\n(def coverTable : Fin (\d+)→List \(Fin (\d+)×ℚ\) :=\n  )!\[(.*?)\]\ndef comb ', s)
    R, N = int(m[2]), int(m[3])
    rows = m[4].split(';\n    ')
    table = m[8].split(',\n    ')
    assert len(rows) == R and all(len(row.split(', ')) == N for row in rows)
    assert all(re.fullmatch(r'-?\d+(, -?\d+)*', row) for row in rows)
    assert len(table) == int(m[6]) == k*l and int(m[7]) == R
    assert all(v == '[]' or re.fullmatch(r'\[\(\d+,\(-?1:ℚ\)\)\]', v) for v in table)
    assert all(0 <= int(v.split(',')[0][2:]) < R for v in table if v != '[]')
    assert f'def cols : Fin {N}→Col {A+B+1} :=' in s
    assert (A, B) in {(1, 1), (2, 1)}
    # These are hints only. The Lean proofs certify every row, lookup and sign.
    reflected = A == 1 and all(v.endswith(',(1:ℚ))]') for v in table)
    if reflected:
        for i in range(k):
            for j in range(l):
                u = (k-1)//2 - min(i, k-1-i)
                v = (l-1)//2 - min(j, l-1-j)
                assert table[i*l+j] == f'[({u*((l+1)//2)+v},(1:ℚ))]'
    chunks, names = [], []
    for start in range(0, R, CHUNK):
        name = f'coverRows{start}'
        names.append(name)
        body = '],\n   ['.join(rows[start:start+CHUNK])
        chunks.append(f'def {name} : List (List ℤ) :=\n  [[{body}]]\n')
    replacement = ''.join(chunks)
    replacement += 'def coverRows : List (List ℤ) :=\n  [' + ', '.join(names) + '].flatten\n'
    replacement += m[1] + 'IntegerOrdinaryCover.matrix coverRows (by decide +kernel)\n'
    replacement += m[5] + 'IntegerOrdinaryCover.table [' + m[8] + '] (by decide +kernel)\ndef comb '
    # Verify the serialized data actually reparse to the original text.
    decoded = re.findall(r'(?s)def coverRows\d+ : List \(List ℤ\) :=\n  \[\[(.*?)\]\]\n', replacement)
    decoded = [r for chunk in decoded for r in chunk.split('],\n   [')]
    assert ';\n    '.join(decoded) == m[4]
    assert replacement.split('IntegerOrdinaryCover.table [',1)[1].split('] (by decide +kernel)',1)[0] == m[8]
    if reflected:
        proof = '''  exact IntegerOrdinaryCover.of_rep _ _ cols coverRows comb (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
'''
    else:
        proof = '''  exact IntegerOrdinaryCover.direct _ _ _ _ cols coverRows comb (by decide +kernel)
'''
    result = s[:m.start()] + replacement + s[m.end():theorem.start()]
    result += theorem[0].split('\n',1)[0] + '\n' + proof + s[theorem.end():]
    assert result.replace(replacement, m[0]).replace(proof, '  decide +kernel\n') == s
    audit.append(dict(namespace=ns, proof='of_rep' if reflected else 'direct',
                      rows=R, columns=N, table=len(table),
                      matrix_sha256=digest(m[4]), table_sha256=digest(m[8])))
    return result


def generate(root, audit=None):
    files = {}
    if audit is None:
        audit = {}
    for path in sorted((root/ORDINARY).glob('IntegerOrdinaryBatch*.lean')):
        if not 2 <= int(re.search(r'Batch(\d+)', path.name)[1]) <= 23:
            continue
        src = path.read_text(encoding='utf-8')
        if 'theorem exactCover_ok :' not in src:
            continue
        head, *systems = NAMESPACE.split(src)
        assert head.startswith('module\n') and systems and IMPORT not in src
        head = head.replace('module\n', f'module\npublic import {IMPORT}\n', 1)
        rec = audit[str(path.relative_to(root))] = []
        dst = head + ''.join(transform(s, rec) for s in systems)
        assert len(dst.splitlines()) <= 10000
        files[path] = dst
    records = [r for group in audit.values() for r in group]
    assert (len(files), len(records), sum(r['proof']=='of_rep' for r in records)) == (36, 51, 34)
    return files


if __name__ == '__main__':
    audit = {}
    for path, src in generate(Path(sys.argv[1]), audit).items():
        path.write_bytes(src.encode('utf-8'))
    if len(sys.argv) > 2:
        Path(sys.argv[2]).write_text(json.dumps(audit, indent=2) + '\n', encoding='utf-8')
    print('36 ordinary batches, 34 reflected and 17 direct exact covers')
