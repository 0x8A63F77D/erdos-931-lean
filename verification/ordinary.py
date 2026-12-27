"""Recover all ordinary inverse and kernel chunks from the full checks."""
from pathlib import Path
import re, sys

assert __debug__
root = Path(sys.argv[1]) / 'Erdos931/Integer/Ordinary'
out = {}
count = 0
for batch in range(24, 38):
    path = root / f'IntegerOrdinaryBatch{batch}.lean'
    s = path.read_text(encoding='utf-8')
    old = 'public import Erdos931.Integer.IntegerFastChecks'
    assert s.count(old) == 1
    s = s.replace(old, 'public import Erdos931.Integer.IntegerDense')
    for name, goal in [('inv', 'checkInvChunk pivCols invRows 0'),
                       ('kernel', 'checkKernelChunk scaledRows kernelList')]:
        first = f'private theorem {name}_c0 :'
        full = (f'private theorem {name}_full : {goal} = true :=\n'
                f'  IntegerDense.full_{name} (by decide +kernel)\n\n')
        s = s.replace(first, full + first, 1)
        pattern = rf'^(private theorem {name}_c\d+ : .*\.drop (\d+) \|>\.take (\d+)\).* :=) by decide \+kernel$'
        s, n = re.subn(pattern, rf'\1\n  IntegerDense.{name}_range {name}_full \2 \3', s, flags=re.M)
        assert n == s.count(f'private theorem {name}_c') > 0
        count += n
    out[path] = s
assert count == 231
for path, s in out.items():
    path.write_bytes(s.encode('utf-8'))
print(len(out), 'ordinary batches,', count, 'checks')
