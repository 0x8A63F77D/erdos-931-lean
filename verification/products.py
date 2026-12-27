"""Regroup the ordinary matrix product checks without changing a matrix or vector."""
from pathlib import Path
import re,sys
assert __debug__
prefix='Erdos931.Integer.Ordinary.IntegerOrdinaryProducts'
kernel=re.compile(r'(?m)^(theorem kernel(\d+)_ok : reduceMat 1009 rowMatrix \*ᵥ kernel\2=0 :=)\n  kernel_of_check _ _ \(by decide \+kernel\)\n\n')
old='  inverse_of_check _ _ (by decide +kernel)'
new='  IntegerOrdinaryProducts.inverse _ _ (by decide +kernel)'

def system(s):
    assert s.count(old)==1
    s=s.replace(old,new)
    pairs=kernel.findall(s)
    defs=re.findall(r'(?m)^def kernel(\d+) : Fin (\d+)→ZMod 1009 :=',s)
    numbers=[str(i) for i in range(len(defs))]
    assert numbers and [i for _,i in pairs]==[i for i,_ in defs]==numbers
    n=defs[0][1]
    assert all(N==n for _,N in defs)
    names=', '.join('kernel'+i for i in numbers)
    proofs=f'''private def productVectors : List (Fin {n} → ZMod 1009) := [{names}]

private theorem productVectors_ok :
    ∀ z ∈ productVectors, reduceMat 1009 rowMatrix *ᵥ z = 0 :=
  IntegerOrdinaryProducts.kernels _ _ (by decide +kernel)

'''
    proofs+=''.join(f'{goal}\n  IntegerOrdinaryProducts.kernelAt productVectors_ok {i} (by decide)\n\n' for goal,i in pairs)
    s=kernel.sub('',s)
    assert s.count('\ndef system :')==1
    return s.replace('\ndef system :','\n'+proofs+'def system :')

def generate(root):
    out={}
    for path in sorted((root/'Erdos931/Integer/Ordinary').glob('IntegerOrdinaryBatch*.lean')):
        if not 2<=int(re.search(r'Batch(\d+)',path.name)[1])<=17:continue
        src=path.read_text(encoding='utf-8')
        if old not in src:continue
        head,*systems=re.split(r'(?m)(?=^namespace Conjectures\.Erdos\.P931\.IntegerK\d+L\d+D\d+$)',src)
        assert head.startswith('module\n') and systems
        head=head.replace('module\n',f'module\npublic import {prefix}\n',1)
        dst=head+''.join(system(s) for s in systems)
        assert len(dst.splitlines())<=10000 and 'kernel_of_check _ _' not in dst
        out[path]=dst
    assert (len(out),sum(s.count(new) for s in out.values()),sum(s.count('IntegerOrdinaryProducts.kernelAt') for s in out.values()))==(30,45,164)
    return out

if __name__=='__main__':
    for path,src in generate(Path(sys.argv[1])).items():
        path.write_bytes(src.encode('utf-8'))
    print('30 ordinary batches, 45 inverse checks, 164 kernel vectors')
