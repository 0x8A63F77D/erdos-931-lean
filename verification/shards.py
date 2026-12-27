"""Project each original inverse row from one certified product per system."""
from pathlib import Path
import re, sys

assert __debug__

def transform(s):
    row = r'^(theorem invRowCheck(\d+) : checkCols 1009 \2 \(invRows.getD \2 \[\]\) 0 bCols = true :=) by decide \+kernel$'
    matches = re.findall(row, s, flags=re.M)
    n = len(matches)
    assert [int(i) for _, i in matches] == list(range(n)) and n > 0
    assert n == s.count('theorem invRowCheck')
    assert s.startswith('module\n')
    s = s.replace('module\n', 'module\npublic import Erdos931.Integer.IntegerDense\n', 1)
    s = re.sub(row, r'\1\n  invRows_checked \2 (by decide)',s,flags=re.M)
    proof = f'''private theorem invRows_checked (i : ℕ) (hi : i < {n}) :
    checkCols 1009 i (invRows.getD i []) 0 bCols = true :=
  IntegerDense.cols_at (by decide +kernel) (IntegerDense.full_inv (by decide +kernel)) i hi

'''
    return s.replace('theorem invRowCheck0 :',proof+'theorem invRowCheck0 :'), n

if __name__ == '__main__':
    root = Path(sys.argv[1])/'Erdos931/Integer/Parameters'
    out = {p : transform(p.read_text()) for p in root.glob('*/*Shard*InvChecks0.lean')}
    assert (len(out),sum(n for s,n in out.values())) == (14,1003)
    for path,(s,n) in out.items():
        path.write_text(s)
    print('14 inverse products, 1003 original checks')
