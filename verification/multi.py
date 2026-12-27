"""Pack each ordinary Multi system's modular kernel vectors at radix 2^30."""
import ast,re,sys
from pathlib import Path
from collections import defaultdict
assert __debug__
pkg=Path('Erdos931/Integer/Parameters')
helper='Erdos931.Integer.IntegerMultiProducts'
vector=re.compile(r'^def kernel(\d+)List : List Nat := (\[.*\])$',re.M)
check=re.compile(r'^(private theorem ker(\d+)_c(\d+) : (.*) = true :=) by decide \+kernel$',re.M)

def share(name,source,vs,blocks):
    k,l=re.search(r'IntegerMultiK(\d+)L(\d+)D',name).groups()
    ns=re.search(r'^namespace (\S+)$',source,re.M)[1]
    base=re.search(r'^public import (\S+Base)$',source,re.M)[1]
    assert sorted(vs)==list(range(len(vs)))
    vectors=[vs[i] for i in sorted(vs)]
    n=len(vectors[0])
    assert all(len(v)==n and all(0<=x<1009 for x in v) for v in vectors)
    values=[sum(x<<(30*i) for i,x in enumerate(col)) for col in zip(*vectors)]
    assert all([(v>>(30*i))%2**30 for v in values]==vec for i,vec in enumerate(vectors))
    data=',\n  '.join(map(str,vectors))
    s=f'''module
public import {base}
public import {helper}

@[expose] public section

namespace {ns}
open GeneralFirstOrder IntegerMultiChecks IntegerPackedChecks
noncomputable section

def packedKernels : List (List Nat) := [
  {data}
]
private def packedValues : List Nat := {values}

private theorem packedValues_ok : encode {n} packedKernels = packedValues := by decide +kernel
private theorem packedVectors_ok :
    (packedKernels.all fun z => Nat.beq z.length {n} && z.all (fun x => decide (x < 1009))) = true := by decide +kernel
private theorem packedColumnsBound :
    (colsList.all fun m => decide (m.u < 65536 ∧ m.v < 65536)) = true := by decide +kernel
'''
    total=0
    for i,term in enumerate(blocks):
        indexed=re.fullmatch(r'\(\(List.range (\d+)\).all fun off => checkKerAt_0 \((\d+) \+ off\)\)',term)
        if indexed:
            count,start=indexed.groups()
            xs=f'(List.range {count})'
            row=f'(repSpecsList.getD ({start} + off) ⟨0,0,0,0,0,0,0⟩)'
            fn=f'(fun off => {row})'
            result=f'({xs}.all fun off => IntegerMultiProducts.rowOK {k} {l} colsList packedKernels[j] {row})'
        else:
            start,count=re.fullmatch(rf'checkKernelSpecChunk {k} {l} colsList kernel0List \(repSpecsList.drop (\d+) \|>.take (\d+)\)',term).groups()
            xs=f'(repSpecsList.drop {start} |>.take {count})'
            fn='id'
            result=f'checkKernelSpecChunk {k} {l} colsList packedKernels[j] {xs}'
        assert int(start)==total
        total+=int(count)
        s+=f'''
theorem kernelBlock{i} (j : Nat) (hj : j < packedKernels.length) :
    {result} = true :=
  IntegerMultiProducts.block {k} {l} colsList packedValues packedKernels {xs}
    {fn} (by decide) (by decide : {n} ≤ 1000) colsList_len
    packedColumnsBound packedVectors_ok packedValues_ok (by decide +kernel) j hj
'''
    assert total+len(vs)==n,(name,total,n,len(vs))
    return s+f'\nend\nend {ns}\n\n#print axioms {ns}.kernelBlock0\n'

def generate(root):
    groups=defaultdict(dict)
    for path in sorted((root/pkg).rglob('IntegerMulti*Ker*.lean')):
        src=path.read_text(encoding='utf-8')
        if check.search(src):groups[path.stem.split('Ker')[0]][path]=src
    out={};checks=nv=0
    for stem,srcs in groups.items():
        first=next(iter(srcs))
        target=first.with_name(stem+'KerProducts.lean')
        assert not target.exists()
        module='.'.join(target.relative_to(root).with_suffix('').parts)
        vs={};common=None
        for p,s in srcs.items():
            for j,v in vector.findall(s):
                assert int(j) not in vs
                vs[int(j)]=ast.literal_eval(v)
                blocks=[(int(i),re.sub(r'kernel\d+List','kernel0List',re.sub(r'checkKerAt_\d+','checkKerAt_0',body))) for _,jj,i,body in check.findall(s) if jj==j]
                assert blocks and [i for i,_ in blocks]==list(range(len(blocks)))
                terms=[term for _,term in blocks]
                if common is None:common=terms
                assert terms==common
            changed,n=check.subn(r'\1\n  kernelBlock\3 \2 (by decide)',s)
            assert n==len(vector.findall(s))*len(common)
            checks+=n
            out[p]=changed.replace('module\n',f'module\npublic import {module}\n',1)
        out[target]=share(stem,srcs[first],vs,common)
        nv+=len(vs)
    assert (len(groups),len(out),checks,nv)==(14,86,640,96)
    assert all(len(src.splitlines())<=10000 for src in out.values())
    print(len(groups),'systems',len(out),'paths',checks,'chunks',nv,'vectors')
    return out

if __name__=='__main__':
    for p,s in generate(Path(sys.argv[1])).items():
        p.write_bytes(s.encode('utf-8'))
