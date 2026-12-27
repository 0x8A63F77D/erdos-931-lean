"""Reconstruct groups on a scratch tree."""
from pathlib import Path
import re, sys
from collections import defaultdict

assert __debug__
root = Path(sys.argv[1])
section = '\n@[expose] public section\n'
mapping, parts, grouped = {}, {}, {}
buckets = defaultdict(list)
def key(p):
    return tuple(int(x) if x.isdigit() else x for x in re.split(r'(\d+)', p.stem))

def module(p):
    return '.'.join(p.with_suffix('').parts)

patterns = {
    'FourThree': r'(.*(?:PortValues|PortEnum|BlockChunk|BlockPart|RowChunk|SupportPart|GroupShape|SourceRow|SourceRows|Block))\d+(?:Port0)?',
    'Grid/Cells': r'(GFO\d+)R\d+To\d+',
    'Integer/Parameters': r'.*Shard\d+(InvChecks|Kernel|PivotCols|ModRows|Value)\d+',
}
for family,pattern in patterns.items():
    for p in sorted((root/'Erdos931'/family).rglob('*.lean')):
        m = re.fullmatch(pattern, p.stem)
        if not m:
            continue
        s = p.read_text()
        if family == 'FourThree' and ('def ' in s or 'private ' in s):
            continue
        h,body = s.split(section)
        assert h.startswith('module\npublic import ')
        parts[p] = h,body
        buckets[family,p.parent,m[1]].append(p)

for (family,directory,tag),paths in sorted(buckets.items()):
    integer = family == 'Integer/Parameters'
    limit = 4 if integer else 3 if family == 'Grid/Cells' else (
        16 if tag.endswith(('PortEnum','RowChunk','BlockChunk','SupportPart')) else 6)
    groups = []
    if tag.endswith('BlockChunk'):
        sub = {module(p):module(q) for p,q in mapping.items()}
        for p in paths:
            h,b = parts[p]
            parts[p] = re.sub(r'public import ([\w.]+)', lambda m: 'public import '+sub.get(m[1],m[1]),h),b
    for p in sorted(paths,key=key):
        if groups:
            prev = groups[-1][-1]
            expected = ('module\npublic import '+module(prev.relative_to(root))+'\n'
                        if integer else parts[prev][0])
            if (parts[p][0] == expected and len(groups[-1]) < limit and
                sum(parts[x][1].count('\n') for x in groups[-1]+[p]) < 9400):
                groups[-1].append(p)
                continue
        groups.append([p])
    for group in groups:
        if len(group) == 1:
            continue
        target = group[0]
        bodies = []
        for p in group:
            mapping[p.relative_to(root)] = target.relative_to(root)
            b = parts[p][1]
            if integer:
                # Share the two identical anonymous local instances within each group.
                head, sep, content = b.partition('local instance : NeZero 1009 := ⟨by decide⟩\n')
                core, end, tail = content.rpartition('\nend\nend Conjectures.')
                assert sep and end, p
                if p == target:
                    pre, post = head + sep, end + tail
                assert head + sep == pre and end + tail == post, p
                b = core
            bodies.append(b.strip('\n'))
        combined = '\n\n'.join(bodies)
        if integer:
            combined = pre + '\n' + combined + post.rstrip('\n')
        grouped[target] = parts[target][0] + section + '\n' + combined + '\n'

renames = {module(p):module(q) for p,q in mapping.items()}
def rewrite(s):
    seen = set()
    def sub(m):
        name = renames.get(m[1], m[1])
        if name in seen:
            return ''
        seen.add(name)
        return 'public import '+name+'\n'
    return re.sub(r'^public import ([\w.]+)\n',sub,s,flags=re.M)

for p in (root/'Erdos931').rglob('*.lean'):
    old = p.read_text()
    new = rewrite(grouped.get(p,old))
    if new != old:
        assert len(new.splitlines()) <= 10000
        p.write_text(new)
for p,q in mapping.items():
    if p != q:
        (root/p).unlink()
(root/'verification/groups.tsv').write_text(''.join(f'{p}\t{q}\n' for p,q in mapping.items()))
print(len(mapping), 'files in', len(grouped), 'groups')
