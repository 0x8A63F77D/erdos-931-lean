"""Verify signed singleton and zero combinations in the original cover chunks."""
from pathlib import Path
import re, sys

assert __debug__
root = Path(sys.argv[1])/'Erdos931/Integer/Parameters'
out = {}
checks = 0
for p in sorted(root.glob('*/*Shard*Cover[0-9]*.lean')):
    text = p.read_text()
    assert text.startswith('module\n')
    text = text.replace('module\n', 'module\npublic import Erdos931.Integer.IntegerShardCover\n', 1)
    new,n = re.subn(r'^(theorem coverPart(\d+) : coverChunk\2\.all .* :=) by decide \+kernel$',
                    r'\1\n  IntegerShardCover.verify (by decide +kernel)',text,flags=re.M)
    assert n == text.count('theorem coverPart') > 0
    out[p] = new
    checks += n
assert (len(out),checks) == (70,94)
for p,s in out.items():
    p.write_text(s)
print(len(out),'modules,',checks,'cover chunks')
