"""Produce checked 30-bit variant from existing 32-bit lemmas."""
import argparse
from collections import Counter
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
from five import verify_row
from ranges import INTERVAL, dispatch

def shared(t):
    # Preserve the 32-bit proof structure. The quotient masks change
    # from 22 to 20 bits, and the limb base changes from 2^32 to 2^30.
    lemmas = t[t.index('/-- One at the bottom'):t.index('end Conjectures.Erdos.P931.Packed53')]
    lemmas += t[t.index('/-- One 32-bit slot'):t.index('/-- All pivot coordinates')]
    for a,b in [('4294967296','1073741824'),('4294967295','1073741823'),
                ('4194304','1048576'),('4194303','1048575'),('22','20'),('32','30')]:
        lemmas = lemmas.replace(a,b)
    return '''module
public import Erdos931.FiveThree.FiveThreePackedChecks

@[expose] public section

/-!
The smaller inverse certificates in cases 1, 11 and 12 use the original
30-bit limbs. Here the product quotient occupies at most 20 bits per slot.
The remaining 10 bits suffice for multiplication by 1009 and the diagonal
correction. These lemmas conclude the same checks as the direct evaluation.
-/

namespace Conjectures.Erdos.P931.Packed53.Width30

''' + lemmas + '''end Conjectures.Erdos.P931.Packed53.Width30

#print axioms Conjectures.Erdos.P931.Packed53.Width30.product_sound
#print axioms Conjectures.Erdos.P931.Packed53.Width30.bound_at
'''


CASE1 = """
private theorem case1Bounds_eq (w x : ℕ) :
    checkLimbBound 1009 w x = checkLimbBoundB 30 1073741824 1009 w x := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => rw [checkLimbBound, checkLimbBoundB, ih]

private theorem case1Checks_eq (w i j x : ℕ) :
    checkLimbs 1009 w i j x = checkLimbsB 30 1073741824 1009 w i j x := by
  induction w generalizing j x with
  | zero => rfl
  | succ w ih => rw [checkLimbs, checkLimbsB, ih]

theorem case1Bound {i : ℕ} (h : i < 367) :
    checkLimbBound 1009 367 (case1NPacked.getD i 0) = true := by
  rw [case1Bounds_eq]
  exact Width30.bound_at case1InverseBounds case1NPacked_length h

"""

def compact(x, k):
    width = 30 * k
    mask = 1023 * ((1 << width) - 1) // (2**30 - 1)
    y = sum(((x >> (i * width)) & mask) << (10 * i) for i in range(3))
    assert x == sum(((y >> (10 * i)) & mask) << (i * width) for i in range(3))
    return hex(y)

def case_source(src, case):
    c = f'case{case}'
    root = f'FiveThreeCase{case}'
    files = src/f'Case{case}'
    f = files/(root+'Data.lean')
    text = f.read_text()
    n,d = 15,7 if case==1 else 3
    w = {1:367,11:343,12:372}[case]
    k = (w+2)//3
    piv_name = 'case1Low367' if case==1 else c+'PivLow'
    cols = text.split(f'def {c}Low : List Mono3 := [')[1].split(']')[0]
    cols = [tuple(map(int,m)) for m in re.findall(r'⟨(\d+),\s*(\d+),\s*(\d+)⟩',cols)]
    # Only case 11 omits a non-final column from its pivot prefix.
    piv = cols[:342]+cols[343:] if case==11 else cols[:w]
    rows = text.split(f'def {c}Rows : List RowSpec53 := [')[1].split(']')[0]
    specs = [tuple(int(x.strip()) if x.strip() not in ('true','false') else 0 for x in m.split(',')) for m in re.findall(r'⟨([^⟨⟩]+)⟩',rows)]
    assert len(specs) == len(piv) == w
    text = text.replace('public import Erdos931.FiveThree.FiveThreeGenBridge','public import Erdos931.FiveThree.FiveThreePackedChecks30')
    defs = []
    def inverse(m):
        j = len(defs)
        name = f'{c}Inverse{j}'
        defs.append(f'def {name} : ℕ := Packed53.Width30.spread30 {k} (nat_lit {compact(int(m[0],16),k)})')
        return name
    text = re.sub('0x[0-9a-f]+',inverse,text)
    assert len(defs) == w
    start = text.index(f'def {c}NPacked :')
    if text[:start].rstrip().endswith('-/'):
        start = text.rindex('/--',0,start)
    text = text[:start]+'\n'.join(defs)+'\n\n'+text[start:]
    extra = """
open Packed53

/- The following expansion is proved equal to the abstract dot product.
It uses the original order of pivots and 30-bit inverse rows. -/
"""
    nxt = '0'
    for i in reversed(range(0,w,48)):
        extra += f'noncomputable def {c}Dot{i} (a b c : ℕ) : ℕ :=\n'
        for j,(u,v,s) in enumerate(piv[i:i+48],i):
            extra += f'  Nat.add (scale (mul3 a b c ⟨{u},{v},{s}⟩) {c}Inverse{j}) (\n'
        extra += '    '+nxt+')'*min(48,w-i)+'\n\n'
        nxt = f'{c}Dot{i} a b c'
    extra += f"""set_option maxRecDepth 10000 in
theorem {c}Dot_eq (a b c : ℕ) :
    dot a b c {piv_name} {c}NPacked = {c}Dot0 a b c := by rfl

theorem {c}PivFits : {piv_name}.all fits = true := by decide +kernel

theorem {c}InverseBounds : {c}NPacked.all (Width30.bound {w}) = true := by decide +kernel
"""
    if case==1:
        extra += CASE1
        predicate = 'checkLimbs'
        bridge = '  rw [case1Checks_eq]\n'
        bound = 'case1Bound (by decide)'
    else:
        predicate = 'checkLimbsB 30 1073741824'
        bridge = ''
        bound = f'Packed53.Width30.bound_at {c}InverseBounds {c}NPacked_length (by decide)'
    extra += f"""
theorem {c}Product {{i : ℕ}} {{r : RowSpec53}}
    (he : Width30.product {w} i ({c}Dot0 (table 64 (U r)) (table 32 (V {d} r)) (table 32 (S {n} r))) = true) :
    {predicate} 1009 {w} i 0
      (spComb 0 ({piv_name}.map (entryMod53 1009 {n} {d} r)) {c}NPacked) = true := by
{bridge}  rw [dot_eq {c}PivFits, {c}Dot_eq]
  exact Width30.product_sound he

"""
    yield f, text.replace('end Conjectures.Erdos.P931',extra+'end Conjectures.Erdos.P931')
    seen = set()
    def replace(m):
        head, name, number, values, theorem, rhs = m.groups()
        i = int(number)
        assert i not in seen and i < w
        seen.add(i)
        row = list(map(int,values.split(',')))
        assert len(row) == w and all(0<=v<1009 for v in row)
        verify_row(specs[i],piv,n,d,sum(v<<(10*j) for j,v in enumerate(row)))
        assert rhs.startswith(f'{piv_name}.map (entryMod53 1009 {n} {d} ({c}Rows.getD {i} ')
        return head+rhs+'\n'+theorem+'rfl'
    for f in sorted(files.glob('*Check*.lean')):
        text = f.read_text()
        text,nr = re.subn(r'^(def (case\d+MRow_(\d+)) : List ℕ := )\[([\d, ]+)\]\n(theorem \2_bind : \2 = (.*) := )by decide \+kernel$',replace,text,flags=re.M)
        text,nb = re.subn(r'^(theorem case\d+NBound_\d+_ok .* := )by decide \+kernel$',lambda m:m[1]+bound,text,flags=re.M)
        text,np = re.subn(r'^(theorem case\d+Row_\d+_ok .* := )by decide \+kernel$',lambda m:m[1]+c+'Product (by decide +kernel)',text,flags=re.M)
        assert nr==nb==np and nr>0
        yield f,text
    assert seen == set(range(w))
    f = files/(root+'.lean')
    text,count = INTERVAL.subn(dispatch, f.read_text())
    leaves = re.findall(r'Packed53.rangeOne (\w+)',text)
    assert count==18 and len(set(leaves))==len(leaves)==3*w
    text = text.replace('each ~31–39s, ~2.92–3.04 GiB RSS','30-bit limbs')
    yield f,text
    print(f'{c} checked {w} matrix rows, {w} inverse rows and {3*w} dispatch leaves')

def run(source, output):
    src = source/'Erdos931'/'FiveThree'
    changes = {src/'FiveThreePackedChecks30.lean': shared((src/'FiveThreePackedChecks.lean').read_text())}
    for i in (1,11,12):
        changes.update(case_source(src,i))
    for f,text in changes.items():
        assert len(text.splitlines())<=10000
        if f.exists():
            old = f.read_text()
            # Existing row and assembly statements retain their exact type text.
            sig = re.compile(r'^(?:private )?theorem .*? :=', flags=re.M|re.S)
            assert not (Counter(sig.findall(old)) - Counter(sig.findall(text))), f
        file = output/f.relative_to(source)
        file.parent.mkdir(parents=True,exist_ok=True)
        file.write_text(text)

if __name__=='__main__':
    assert __debug__
    p=argparse.ArgumentParser(description='Specialize 30-bit FiveThree checks after five.py and ranges.py')
    p.add_argument('source',type=Path)
    p.add_argument('output',type=Path)
    a=p.parse_args()
    run(a.source,a.output)
