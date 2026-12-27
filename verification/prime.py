"""Share the proof of primality while keeping each original instance local."""
from pathlib import Path
import sys

assert __debug__
root = Path(sys.argv[1]) / 'Erdos931/Integer'
old = 'local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩'
new = 'local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩'
out = {}
for folder in ['Ordinary','Parameters']:
    for p in sorted((root/folder).rglob('*.lean')):
        s = p.read_text()
        if old in s:
            assert new not in s
            out[p] = s.replace(old,new)
assert sum(s.count(new) for s in out.values()) == 433
for p,s in out.items():
    p.write_text(s)
print('433 local instances in', len(out), 'modules')
