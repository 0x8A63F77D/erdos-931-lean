"""Certify shared U, V and S factors, row slices and batches of product checks.

The extra facts live with the pivot / inverse specialization in NAll.
Lean checks every table and slice. A batch proof is a conjunction of
exact row checks. The original individual row theorems project its leaves.
"""
import sys
from pathlib import Path
import re
from math import comb
fallback='⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩'
def values(spec,n,d):
    i,r,a,_,_,_,p,q,c=[int(k.strip()) if k.strip() not in ('true','false') else 0 for k in spec.split(',')]
    us = [0 if u < r else comb(u, r) * (2*i)**(u-r) % 1009 for u in range(64)]
    vs = [0 if a < v else 4**v * comb(max(d-v,0), a-v) % 1009 for v in range(16) for _ in range(2)]
    ss = [0 if s < c else comb(s,c) * p**(s-c) * q**max(n-s,0) % 1009 for s in range(32)]
    return [hex(sum(y<<(10*j) for j,y in enumerate(row))) for row in [us,vs,ss]]
def specialize(root,case,batch=10):
    path=Path(root)/f'Erdos931/FiveThree/Case{case}'
    f=f'FiveThreeCase{case}'
    c=f'case{case}'
    data=(path/(f+'Data.lean')).read_text()
    w=int(re.search(r'PivLow : List Mono3 := .*?\.take (\d+)\n',data)[1])
    n,d=map(int,re.search(r'entryMod53 1009 (\d+) (\d+)',(path/(f+'Check0.lean')).read_text()).groups())
    specs=re.findall(r'⟨([^⟨⟩]+(?:true|false)[^⟨⟩]+)⟩',data.split(f'def {c}Rows_p0')[1])[:w]
    assert len(specs)==w
    common=f'''
open Packed53

theorem {c}BatchSplit {{a b : Bool}} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

theorem {c}ProductAt {{start len : ℕ}} {{ys : List RowSpec53}}
    (h : ({c}Rows.drop start).take len = ys)
    (j : ℕ) (hj : j < len) (r : RowSpec53)
    (hr : ys.getD j {fallback} = r)
    {{a b e : ℕ}}
    (hu : table 64 (U r) = a)
    (hv : table 32 (V {d} r) = b)
    (hs : table 32 (S {n} r) = e)
    (he : product {w} (start + j) ({c}Dot0 a b e) = true) :
    checkLimbsB 32 4294967296 1009 {w} (start + j) 0
      (spComb 0 ({c}PivLow.map (entryMod53 1009 {n} {d} ({c}Rows.getD (start + j) {fallback}))) {c}NPacked) = true := by
  apply {c}Product
  rw [← h, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hj, List.getElem?_drop,
      ← List.getD_eq_getElem?_getD] at hr
  rw [hr, hu, hv, hs]
  exact he

'''
    indices=range(w)
    refs={}
    tables={}
    cache={}
    for part in range((w+159)//160):
        j=part*160
        common+=f'set_option maxRecDepth 5000 in\ntheorem {c}Segment{part} : ({c}Rows.drop {j}).take {min(160,w-j)} = {c}Rows_p{part} := by rfl\n'
    for i in indices:
        fields=specs[i].split(',')
        tables[i]=values(specs[i],n,d)
        refs[i]=[]
        for l,(fn,coords) in enumerate([('64 (U',(0,1)),(f'32 (V {d}',(2,)),(f'32 (S {n}',(6,7,8))]):
            key=l,tuple(fields[j] for j in coords)
            if key not in cache:
                name=f'{c}Factor{l}_{i}'
                cache[key]=(name,tables[i][l])
                common+=f'theorem {name} : table {fn} ⟨{specs[i]}⟩) = {tables[i][l]} := by decide +kernel\n'
            assert cache[key][1]==tables[i][l]
            refs[i].append(cache[key][0])
    def rewrite(s):
        ids=[int(v) for v in re.findall(r'theorem '+c+r'Row_(\d+)_ok :',s)]
        if not ids:
            assert c+"Product (by decide +kernel)" not in s
            return s
        proofs={}
        extra=''
        for x in range(0,len(ids),batch):
            part=ids[x:x+batch]
            if len(part)==1:
                proofs[part[0]]='(by decide +kernel)'
                continue
            label=f'{c}ProductBatch{part[0]}'
            forms=[f'(Packed53.product {w} {i} ({c}Dot0 {" ".join(tables[i])}))' for i in part]
            def tree(term,items):
                if len(items)==1:
                    proofs[items[0]]=term
                    return forms[part.index(items[0])]
                j=len(items)//2
                return '('+tree(f'({c}BatchSplit {term}).1',items[:j])+' && '+tree(f'({c}BatchSplit {term}).2',items[j:])+')'
            extra+=f'set_option maxHeartbeats 2000000 in\ntheorem {label} : {tree(label,part)} = true := by decide +kernel\n'
        def sub(m):
            i=int(m[2])
            return m[1]+f'{c}ProductAt {c}Segment{i//160} {i%160} (by decide) ⟨{specs[i]}⟩ rfl {" ".join(refs[i])} {proofs[i]}'
        s,k=re.subn(r'^(theorem '+c+r'Row_(\d+)_ok : .*? := )'+c+r'Product \(by decide \+kernel\)',sub,s,flags=re.M)
        assert k==len(ids)>0
        return s.replace('namespace Conjectures.Erdos.P931\n','namespace Conjectures.Erdos.P931\n'+extra,1)
    all_file=path/(f+'NAll.lean')
    end='end\nend Conjectures.Erdos.P931'
    old=all_file.read_text()
    assert old.count(end)==1
    all_file.write_text(old.replace(end,common+'\n'+end))
    covered=[]
    for source in sorted(path.glob(f+'Check*.lean')):
        s=source.read_text()
        new=rewrite(s)
        old_rows=re.findall(r'^theorem '+c+r'Row_(\d+)_ok : .*? :=',s,re.M)
        covered.extend(map(int,old_rows))
        # The new proof terms change no matrix row or original statement.
        assert re.findall(r'^theorem '+c+r'Row_\d+_ok : .*? :=',s,re.M)==re.findall(r'^theorem '+c+r'Row_\d+_ok : .*? :=',new,re.M)
        assert len(new.splitlines())<=10000
        source.write_text(new)
    assert sorted(covered)==list(indices)
    assert len(all_file.read_text().splitlines())<=10000
    print(c, len(cache), "checked factors for", w, "row products")

if __name__=='__main__':
    assert __debug__
    for case in range(2,11):
        specialize(sys.argv[1],case)
