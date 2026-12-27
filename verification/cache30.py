"""Reuse exact 30-bit factor tables for cases 1, 11 and 12 after thirty.py."""
from math import comb
from pathlib import Path
import argparse
import re

PROOFS = """
/- The three smaller cases share n = 15. Each factor table depends on only
a few coordinates. Compute it once per distinct key and prove each value. -/
def tableU (i h : ℕ) : ℕ := table 64 (U ⟨i,h,0,false,0,0,0,0,0⟩)
def tableV (d j : ℕ) : ℕ := table 32 (V d ⟨0,0,j,false,0,0,0,0,0⟩)
def tableS (p : ℤ) (q l : ℕ) : ℕ := table 32 (S 15 ⟨0,0,0,false,0,0,p,q,l⟩)

theorem cached {w i d : ℕ} {r : RowSpec53} {f : ℕ → ℕ → ℕ → ℕ} {a b c : ℕ}
    (hu : tableU r.iIdx r.r = a) (hv : tableV d r.a = b)
    (hs : tableS r.p r.q r.c = c) (he : product w i (f a b c) = true) :
    product w i (f (table 64 (U r)) (table 32 (V d r)) (table 32 (S 15 r))) = true := by
  have au : table 64 (U r) = a := hu
  have av : table 32 (V d r) = b := hv
  have as' : table 32 (S 15 r) = c := hs
  rw [au, av, as']
  exact he

"""

def pack(xs):
    return hex(sum((x%1009) << (10*i) for i,x in enumerate(xs)))

def run(source, output):
    src=source/'Erdos931/FiveThree'
    module=src/'FiveThreePackedChecks30.lean'
    cases={}
    rows=[]
    for case,w,d in [(1,367,7),(11,343,3),(12,372,3)]:
        data=(src/f'Case{case}/FiveThreeCase{case}Data.lean').read_text()
        raw=data.split(f'def case{case}Rows : List RowSpec53 := [')[1].split(']')[0]
        specs=[]
        for spec in re.findall(r'⟨([^⟨⟩]+)⟩',raw):
            i,r,a,_,_,_,p,q,c=(int(x.strip()) if x.strip() not in ('true','false') else 0 for x in spec.split(','))
            specs.append(((i,r),(d,a),(p,q,c)))
        assert len(specs)==w
        rows.extend(specs)
        cases[case] = specs
    extra=PROOFS
    def factor(label,j,calc):
        nonlocal extra
        names={}
        for idx,args in enumerate(sorted(set(row[j] for row in rows))):
            name=f'tab{label}{idx}'
            val=pack(calc(*args))
            argstr=' '.join(str(x) if x>=0 else f'({x})' for x in args)
            extra+=f'theorem {name} : table{label} {argstr} = {val} := by decide +kernel\n'
            names[args]=name
        extra+='\n'
        return names
    u=factor('U',0,lambda i,r:[0 if j<r else comb(j,r)*(2*i)**(j-r) for j in range(64)])
    v=factor('V',1,lambda d,a:[0 if a<j//2 else 4**(j//2)*comb(max(0,d-j//2),a-j//2) for j in range(32)])
    s=factor('S',2,lambda p,q,h:[0 if j<h else comb(j,h)*p**(j-h)*q**max(15-j,0) for j in range(32)])
    close='end Conjectures.Erdos.P931.Packed53.Width30'
    original=module.read_text()
    assert original.count(close)==1 and 'theorem cached' not in original
    changes={module:original.replace(close,extra+close)}
    for case,specs in cases.items():
        seen=set()
        def proof(m):
            i=int(m[2])
            assert i not in seen
            seen.add(i)
            a,b,c=specs[i]
            return m[1]+f'(cached {u[a]} {v[b]} {s[c]} (by decide +kernel))'
        for f in sorted((src/f'Case{case}').glob('*Check*.lean')):
            text,count=re.subn(r'^(theorem case\d+Row_(\d+)_ok .* := case\d+Product )\(by decide \+kernel\)$',proof,f.read_text(),flags=re.M)
            assert count > 0
            namespace='namespace Conjectures.Erdos.P931\n'
            changes[f]=text.replace(namespace,namespace+'open Packed53.Width30\n',1)
        assert seen==set(range(len(specs)))
    for f,text in changes.items():
        assert len(text.splitlines())<=10000
        dest=output/f.relative_to(source)
        dest.parent.mkdir(exist_ok=True,parents=True)
        dest.write_text(text)
    print('Checked table references for',len(rows),'rows and',len(u)+len(v)+len(s),'distinct factors')

if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('output',type=Path)
    a=p.parse_args()
    run(a.source,a.output)
