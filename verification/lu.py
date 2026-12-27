"""Reconstruct packed LU columns and the calls to their verified checker."""
from pathlib import Path
import ast, re, sys
assert __debug__
lib=Path('Erdos931/Integer')
pkg=lib/'Parameters'
module='Erdos931.Integer.IntegerLUFast'

def mkCache(base,upper):
    n,cols=re.search(r'def colsList : List \(Col (\d+)\) :=\s*\[(.*?)\n\]',base,re.S).groups()
    cols=re.findall(r'⟨\s*(\d+)\s*,\s*(\d+)\s*,\s*(\d+)\s*,\s*by decide\s*⟩',cols)
    piv=ast.literal_eval(re.search(r'def pivL : List Nat := (\[.*\])',base)[1])
    uc=ast.literal_eval(re.search(r'def uCols .*? := (\[.*?\n\])',upper,re.S)[1])
    assert len(piv)==len(uc)
    chunks=[]
    for pj,xs in zip(piv,uc):
        assert 1<=len(xs)<=256 and all(0<=a<=1024 and 0<=i<=255 for i,a in xs)
        assert all(i<j for (i,_),(j,_) in zip(xs,xs[1:]))
        v=sum(x << (40*(255-j)) for j,x in xs)
        shift=(v & -v).bit_length()-1
        assert shift>=0
        chunks.append(f'    (Nat.shiftLeft {hex(v >> shift)} {shift}, ⟨{", ".join(cols[pj])}, by decide⟩)')
    return f'\ndef packedColumns : List (Nat × GeneralFirstOrder.Col {n}) := [\n'+',\n'.join(chunks)+'''\n]

theorem packedColumns_ok : IntegerLUFast.validCache colsList pivL uCols packedColumns = true := by
  decide +kernel

'''

def addCache(src,p):
    t=src[p]
    base=src[p.with_name(p.name.replace('UCols','Base'))]
    cache=mkCache(base,t)
    marker=re.search(r'^def uCols .*? := (\[.*?\n\])\n',t,re.S|re.M).end()
    t=t[:marker]+cache+t[marker:]
    return re.sub(r'^module\n',f'module\npublic import {module}\n',t,count=1)

def addRow(m):
    decl,qual,num=m[0],m[1],m[2]
    fast=decl.replace('checkLURowAt_','packedRow_').replace('checkLUSparseRowAux','IntegerLUFast.checkRow')
    fast=fast.replace('colsList rs','rs').replace('pivL uCols','packedColumns')
    assert all(x in fast for x in ('packedColumns','IntegerLUFast.checkRow'))
    return decl+'\n'+fast+f'''
{qual}theorem packedRow_sound_{num} (i : Nat) (h : packedRow_{num} i = true) :
    checkLURowAt_{num} i = true := by
  unfold checkLURowAt_{num}
  exact IntegerLUFast.checkRow_sound packedColumns_ok h

'''

def addChunk(m):
    old,amount,num,start=m[1],m[2],m[3],m[4]
    return old+f'\n  IntegerLUFast.chunk packedRow_sound_{num} {start} {amount} (by decide +kernel)'

def adapt(t):
    t,defs=re.subn(r'^(private |)def checkLURowAt_(\d+) .*\n.*\n  checkLUSparseRowAux .*\n.*\n',addRow,t,flags=re.M)
    t,chks=re.subn(r'^(    \(\(List.range (\d+)\).all fun off => checkLURowAt_(\d+) \((\d+) \+ off\)\) = true :=) by decide \+kernel$',addChunk,t,flags=re.M)
    if 'def checkLURowAt_' in t: assert defs==1
    if 'luChk_' in t and 'by decide +kernel' in t and 'checkLURowAt_' in t and 'theorem luChk_' in t:
        assert chks==len(re.findall(r'theorem luChk_\d+_\d+.*?\n.*?\) = true :=\n  IntegerLUFast.chunk',t))
    return t,defs,chks

def generate(root):
    src={p.relative_to(root):p.read_text() for p in sorted((root/pkg).rglob('IntegerMulti*.lean'))}
    dst={}
    assert not (root/lib/'IntegerLUFast.lean').exists()
    rows=checks=caches=0
    for p,t in src.items():
        if 'def uCols : List (List (Nat × Nat))' in t and p.stem.endswith(('Base','UCols')):
            t=addCache(src,p)
            caches+=1
        if 'checkLURowAt_' in t:
            t,ds,cs=adapt(t)
            rows+=ds
            checks+=cs
        if src[p]!=t:dst[p]=t
    assert (caches,rows,checks)==(15,124,393),(caches,rows,checks)

    for path, content in dst.items():
        assert len(content.splitlines()) <= 10000
        (root/path).write_text(content)
    print(caches,'LU caches,',rows,'row functions,',checks,'checks')

generate(Path(sys.argv[1]))
