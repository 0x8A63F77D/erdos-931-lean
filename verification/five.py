"""Rewrite 32-bit FiveThree rows. Reads a pristine tree, writes changed files only."""
from pathlib import Path
import argparse
from math import comb
import re

def compact(x, k):
    width = 32 * k
    mask = 1023 * ((1 << width) - 1) // (2**32 - 1)
    y = sum(((x >> (i * width)) & mask) << (10 * i) for i in range(3))
    restored = sum(((y >> (10 * i)) & mask) << (i * width) for i in range(3))
    assert restored == x
    return hex(y)

def verify_row(spec, piv, n, d, packed):
    i, r, a, _, _, _, p, q, c = spec
    us = [0 if u < r else comb(u, r) * (2*i)**(u-r) % 1009 for u in range(64)]
    vs = [0 if a < v else 4**v * comb(max(d-v,0), a-v) % 1009 for v in range(16)]
    ss = [0 if s < c else comb(s,c) * p**(s-c) * q**max(n-s,0) % 1009 for s in range(32)]
    # Group four 10-bit entries as five little-endian bytes.
    acc = bytearray()
    lane = 0
    for j,(u,v,s) in enumerate(piv):
        lane |= us[u] * vs[v//2] * ss[s] % 1009 << (10*(j%4))
        if j%4 == 3:
            acc.extend(lane.to_bytes(5,'little'))
            lane = 0
    acc.extend(lane.to_bytes(5,'little'))
    assert int.from_bytes(acc,'little') == packed

def transform(src, out, case):
    c = f'case{case}'
    dir = src / f'Case{case}'
    target = out / dir.name
    target.mkdir(parents=True, exist_ok=True)
    root = f'FiveThreeCase{case}'
    data = (dir / (root+'Data.lean')).read_text()
    w = int(re.search(r'PivLow : List Mono3 := .*?\.take (\d+)\n',data)[1])
    n,d = map(int,re.search(r'entryMod53 1009 (\d+) (\d+)',(dir / (root+'Check0.lean')).read_text()).groups())
    piv = [tuple(map(int,m)) for m in re.findall(r'⟨(\d+),\s*(\d+),\s*(\d+)⟩',data.split(f'def {c}Low_t_0_2')[0])[:w]]
    assert len(piv) == w
    specs = [tuple(int(x.strip()) if x.strip() not in ('true','false') else 0 for x in m.split(',')) for m in re.findall(r'⟨([^⟨⟩]+(?:true|false)[^⟨⟩]+)⟩',data.split(f'def {c}Rows_p0')[1].split(f'def {c}Rows_t_')[0])]
    assert len(specs) == w
    k = (w+2)//3
    count = 0
    def put(f, text):
        assert len(text.splitlines()) <= 10000
        (target / f.name).write_text(text)
    def start(text):
        return text.replace('namespace Conjectures.Erdos.P931\n','namespace Conjectures.Erdos.P931\nnoncomputable section\n').replace('end Conjectures.Erdos.P931','end\nend Conjectures.Erdos.P931')
    for f in sorted(dir.glob('*N[0-9].lean')):
        defs = []
        def replace(m):
            nonlocal count
            name = f'{c}Inverse{count}'
            count += 1
            defs.append(f'noncomputable def {name} : ℕ := Packed53.spread32 {k} (nat_lit {compact(int(m[0],16),k)})')
            return name
        text = re.sub('0x[0-9a-f]+', replace, start(f.read_text()))
        text = text.replace('module\n','module\npublic import Erdos931.FiveThree.FiveThreePackedChecks\n')
        text = text.replace('noncomputable section\n','noncomputable section\n\n'+'\n'.join(defs)+'\n\n')
        put(f, text)
    assert count == w
    f = dir / (root+'NAll.lean')
    text = """
open Packed53

/- Specialize dot to this case once. The equality below checks all coordinates,
inverse rows, and their order by definitional equality. -/
"""
    nxt = '0'
    for i in reversed(range(0,w,48)):
        text += f'noncomputable def {c}Dot{i} (a b c : ℕ) : ℕ :=\n'
        for j,(u,v,s) in enumerate(piv[i:i+48],i):
            text += f'  Nat.add (scale (mul3 a b c ⟨{u},{v},{s}⟩) {c}Inverse{j}) (\n'
        text += '    '+nxt+')'*min(48,w-i)+'\n\n'
        nxt = f'{c}Dot{i} a b c'
    text += f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem {c}Dot_eq (a b c : ℕ) :
    dot a b c {c}PivLow {c}NPacked = {c}Dot0 a b c := by rfl

theorem {c}PivFits : {c}PivLow.all fits = true := by decide +kernel

theorem {c}InverseBounds : {c}NPacked.all (bound {w}) = true := by decide +kernel

theorem {c}Product {{i : ℕ}} {{r : RowSpec53}}
    (he : product {w} i ({c}Dot0 (table 64 (U r)) (table 32 (V {d} r)) (table 32 (S {n} r))) = true) :
    checkLimbsB 32 4294967296 1009 {w} i 0
      (spComb 0 ({c}PivLow.map (entryMod53 1009 {n} {d} r)) {c}NPacked) = true := by
  apply product_dot {c}PivFits
  rwa [{c}Dot_eq]

"""
    put(f, start(f.read_text()).replace('end\nend Conjectures.Erdos.P931',text+'end\nend Conjectures.Erdos.P931'))
    seen = set()
    def new_row(m):
        prefix, name, index, width, packed, thm, rhs = m.groups()
        i = int(index)
        assert i not in seen and w == int(width)
        seen.add(i)
        verify_row(specs[i],piv,n,d,int(packed,16))
        assert rhs.startswith(f'{c}PivLow.map (entryMod53 1009 {n} {d} ({c}Rows.getD {i} ')
        return prefix+rhs+'\n'+thm+'rfl'
    for f in sorted(dir.glob('*Check*.lean')):
        text = re.sub(r'^(def (case\d+MRow_(\d+)) : List ℕ := )unpackRow53 (\d+) (0x[0-9a-f]+)\n(theorem \2_bind : \2 = (.*) := ).*',new_row,f.read_text(),flags=re.M)
        text = text.replace('Packed53.bound_sound (by decide +kernel)',f'Packed53.bound_at {c}InverseBounds {c}NPacked_length (by decide)')
        text = text.replace('Packed53.product_sound (by decide +kernel)',f'{c}Product (by decide +kernel)')
        assert 'unpackRow53' not in text and 'Packed53.bind_packed' not in text
        put(f,text)
    assert seen == set(range(w))
    print(c,w,'inverse rows reconstructed and matrix rows checked',flush=True)

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('output',type=Path)
    parser.add_argument('cases',nargs='*',type=int)
    args=parser.parse_args()
    path=Path('Erdos931/FiveThree')
    src=args.source/path
    out=args.output/path
    out.mkdir(exist_ok=True,parents=True)
    shared=src/'FiveThreePackedChecks.lean'
    extra=Path(__file__).with_name('extra.lean.txt').read_text()
    assert 'def spread32' not in shared.read_text()
    (out/shared.name).write_text(shared.read_text()+extra)
    for case in args.cases or range(2,11):
        transform(src,out,case)
