"""Run at repository root with Python 3.12 and Lean 4.36 on PATH."""
from pathlib import Path
import hashlib, json, re, subprocess as sp, sys
assert __debug__
base='5a23c229b093f99e21ba0fd27596555d49b29bca'
def mod(p):
    return p[:-5].replace('/','.')
def headers(files):
    parsed=json.loads(sp.check_output(['lean','-j1','--deps-json','--stdin'],input=''.join(p+'\n' for p in files),text=True))
    for row in parsed['imports']:
        assert not row['errors'] and row['result']['isModule']
        yield row['result']['imports']
def sha(f):
    return hashlib.sha256(Path(f).read_bytes()).hexdigest()
old=Path(sys.argv[1]).resolve()
assert sp.check_output(['git','-C',old,'rev-parse','HEAD'],text=True).strip()==base
sp.run(['git','-C',old,'diff','--exit-code','HEAD','--quiet'],check=True)
orig=sp.check_output(['git','-C',old,'ls-files','*.lean'],text=True).splitlines()
moves=dict(line.split('\t') for line in Path('verification/moves.tsv').read_text().splitlines())
new=[moves.get(p,p) for p in orig]
assert len(orig)==len(set(new))==5977 and len(moves)==5227 and moves.keys()<=set(orig)
assert set(new)=={str(p) for p in Path('.').rglob('*.lean') if '.lake' not in p.parts}
mapping={mod(p):mod(q) for p,q in zip(orig,new)}
pattern=re.compile(rb'^((?:(?:public|meta|private)[ \t]+)*import[ \t]+(?:all[ \t]+)?)([\w.]+)',re.M)
for p,q in zip(orig,new):
    src=(old/p).read_bytes()
    expected=pattern.sub(lambda m:m[1]+mapping.get(m[2].decode(),m[2].decode()).encode(),src)
    assert expected==Path(q).read_bytes() and len(expected.splitlines())<=10000,q
graph={}
for p,q,a,b in zip(orig,new,headers([str(old/p) for p in orig]),headers(new),strict=True):
    for imp in a:
        imp['module']=mapping.get(imp['module'],imp['module'])
    assert a==b,q
    graph[mod(q)]={i['module'] for i in b if i['module'] in mapping.values()}
visited=set()
def visit(m):
    if m in visited:return
    visited.add(m)
    for n in graph[m]:visit(n)
visit('Erdos931')
assert len(visited)==5976 and sum(map(len,graph.values()))==11703
for f in ['Challenge.lean','LICENSE','NOTICE','lean-toolchain','lake-manifest.json','formalization.yaml','comparator.json','.github/workflows/full.yml']:
    assert sha(f)==sha(old/f),f
assert re.sub(rb'^roots = .*$',b'roots = ["Erdos931"]',(old/'lakefile.toml').read_bytes(),flags=re.M)==Path('lakefile.toml').read_bytes()
print('Verified 5977 sources, 5227 moves, 5976 solution modules and 11703 edges')
