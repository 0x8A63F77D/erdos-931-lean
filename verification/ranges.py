"""Replace FiveThree interval proofs with range lemmas after applying five.py."""
from pathlib import Path
import argparse
import re

LEAN = """
namespace Conjectures.Erdos.P931.Packed53

theorem rangeSplit {P : Nat → Prop} {a b : Nat} (m : Nat)
    (hl : ∀ i, a ≤ i → i < m → P i) (hr : ∀ i, m ≤ i → i < b → P i) :
    ∀ i, a ≤ i → i < b → P i := by
  intro i ha hb
  exact if h : i < m then hl i ha h else hr i (Nat.le_of_not_lt h) hb

theorem rangeOne {P : Nat → Prop} {a : Nat} (h : P a) :
    ∀ i, a ≤ i → i < a+1 → P i := by
  intro i ha hb
  rwa [Nat.le_antisymm (Nat.le_of_lt_succ hb) ha]

end Conjectures.Erdos.P931.Packed53
"""

INTERVAL = re.compile(
    r'(theorem (case\d+)(NBound|MRow_bind|Row_ok)_c\d+ \(i : ℕ\) '
    r'\(h1 : (\d+) ≤ i\) \(h2 : i < (\d+)\) :\n.*? := by\n)'
    r'  exact .*?\n(?=\n)',re.S)

def dispatch(m):
    head, c, mode, low, high = m.groups()
    leaves = []
    def tree(a,b,depth):
        if b == a + 1:
            name = dict(NBound=f'{c}NBound_{a}_ok',MRow_bind=f'{c}MRow_{a}_bind',Row_ok=f'{c}Row_{a}_ok')[mode]
            leaves.append(name)
            return f'(Packed53.rangeOne {name})'
        mid = (a+b)//2
        indent = ' '*(4+2*depth)
        return (f'(Packed53.rangeSplit {mid}\n'
                f'{indent}{tree(a,mid,depth+1)}\n'
                f'{indent}{tree(mid,b,depth+1)})')
    proof = tree(int(low),int(high),0)
    assert leaves == re.findall(r'; exact (case\w+)\)',m[0])
    return head + '  revert i\n  exact ' + proof+'\n'

def run(src,out):
    top = Path('Erdos931/FiveThree')
    main = top / 'FiveThreePackedChecks.lean'
    text = (src/main).read_text()
    assert 'theorem rangeSplit' not in text and 'def spread32' in text
    changes = {main: text + LEAN}
    names = []
    for i in range(2,11):
        for f in (src/top/f'Case{i}').glob('*.lean'):
            t = f.read_text()
            if '_c0 (' not in t and 'NBound_c' not in t: continue
            new,n = INTERVAL.subn(dispatch,t)
            if n:
                assert n%3 == 0 and len(new.splitlines())<=10000
                names.extend(re.findall(r'Packed53.rangeOne (\w+)',new))
                changes[f.relative_to(src)] = new
    assert len(names) == len(set(names)) == 13184*3, len(names)
    for path,data in changes.items():
        (out/path).parent.mkdir(parents=True,exist_ok=True)
        (out/path).write_text(data)
    print(len(names),'individual row proofs preserved across',len(changes)-1,'files')

if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    run(args.source,args.output)
