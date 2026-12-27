"""Generate two fixed-column sums. Lean compares each with its original for every ray."""
from pathlib import Path
import re
from math import gcd
import sys

assert __debug__

def unroll(s):
    n = re.search(r'def top : Term (\d+)',s)[1]
    vals = re.findall(r'⟨⟨(\d+),(\d+),(\d+),by decide⟩,(-?\d+)⟩',s)
    assert len(vals) == s.count('⟨⟨') > 0
    chunks = ''
    for tag,ty,op,name in [('bound','ℕ','Nat.add','wt'),('sum','ℤ','Int.add','pt')]:
        tail = '0'
        for start in reversed(range(0,len(vals),32)):
            terms = vals[start:start+32]
            chunks += f'def {tag}{start} (a : Ray) : {ty} :=\n'
            for u,v,w,c in terms:
                chunks += f'  {op} ({name} a {u} {v} {w} ({c})) (\n'
            chunks += '    '+tail+')'*len(terms)+'\n'
            tail = f'{tag}{start} a'
    return f'''
section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def fac (a : Ray) (u v s : ℕ) (c : ℤ) : ℤ :=
  c * ((fastChoose u a.r * fastChoose v a.d * fastChoose s a.t * a.y^(s-a.t) * a.x^({n}-s) : ℕ):ℤ)
def wt (a : Ray) (u v s : ℕ) (c : ℤ) : ℕ :=
  (fac a u v s c).natAbs * (I.labelMax^(u-a.r) * I.derivMax^(s-a.t)) *
    (J.labelMax^(v-a.d) * J.derivMax^({n}-s))
def pt (a : Ray) (u v s : ℕ) (c : ℤ) : ℤ :=
  fac a u v s c * pack base (moment (u-a.r) (s-a.t)) I.pts *
    pack (base ^ I.pts.length) (moment (v-a.d) ({n}-s)) J.pts

''' + chunks + '''
def quick (a : Ray) : Bool := decide (bound0 a < base) && (sum0 a == 0)
theorem quick_eq (a : Ray) : quick a = check I J base (top :: terms) a := by
  have b : bound0 a = upper I J a (top :: terms) := by rfl
  have e : sum0 a = tensor base I.pts J.pts (scalar a) (left a) (right a) (top :: terms) := by rfl
  unfold quick check
  rw [b,e]
theorem verify {xs : List Ray} (h : xs.all quick = true) :
    xs.all (check I J base (top :: terms)) = true := by rwa [← funext quick_eq]
end
'''

root = Path(sys.argv[1])/'Erdos931/Grid/Cells'
count = 0
split = sorted(root.glob('*/*Data.lean')) + [root/'C011To020/GFO013Lite.lean']
for path in split:
    s = path.read_text()
    assert 'def quick' not in s and '\ntheorem leftBound' in s
    path.write_text(s.replace('\ntheorem leftBound',unroll(s)+'\ntheorem leftBound'))
    for p in path.parent.glob(path.stem[:-4]+'R*To*.lean'):
        text, hits = re.subn(r'^(theorem ray.* := )by decide \+kernel$',r'\1verify (by decide +kernel)',
                             p.read_text(), flags=re.M)
        if p.stem == 'GFO013R000To007':
            # This group wraps the eight singleton equations in GFO013Eight.
            assert hits == 0 and text.count('simp only [List.all_cons,ray') == 8
            continue
        assert hits
        count += hits
        p.write_text(text)
eight = root/'C011To020/GFO013Eight.lean'
text, hits = re.subn(r'^(theorem ray\d+ : .* := )by decide \+kernel$',
                     r'\1by rw [← quick_eq]; decide +kernel', eight.read_text(), flags=re.M)
assert hits == 8
eight.write_text(text)
print(count + hits, 'specialized ray proofs')


def expand(s):
    """Unroll the two axis packs, checked by quick_eq on an arbitrary ray."""
    ix=''
    for name,b in [('I','base'),('J','(base ^ I.pts.length)')]:
      row=re.search(f'def {name} : Axis := ⟨(.*)⟩',s)[1]
      vals=re.findall('⟨(-?\\d+),(-?\\d+)⟩',row)
      assert len(vals)==row.count('⟨')>0
      ix+=f'def packed{name} (u v : ℕ) : ℤ :=\n'
      for a,d in vals:
        ix+=f'  Int.add (Int.mul (({a}:ℤ)^u) (({d}:ℤ)^v)) (Int.mul {b} (\n'
      ix+='    0'+'))'*len(vals)+'\n'
    s=s.replace('def pt (a',ix+'def pt (a')
    s=s.replace('pack base (moment (u-a.r) (s-a.t)) I.pts','packedI (u-a.r) (s-a.t)')
    s=re.sub(r'pack \(base \^ I.pts.length\) \(moment \(v-a.d\) \((\d+)-s\)\) J.pts',r'packedJ (v-a.d) (\1-s)',s)
    return s


def work(n, a, b):
    # Count the rays used by this cell, solely to choose the expansion threshold.
    return sum(max(0, n - (a+r)*x - (b+d)*y)
               for x in range(1, n+1) for y in range(1, n+1) if gcd(x, y) == 1
               for r in range(n-a*x-b*y) for d in range(n-(a+r)*x-b*y))


cells = rays = 0
for path in split:
    path.write_text(expand(path.read_text()))
for path in sorted(root.glob('*/GFO???.lean')):
    s = path.read_text()
    if 'def top' not in s:
        continue
    size = work(*map(int, re.search(r'rays (\d+) (\d+) (\d+)', s).groups()))
    if size * s.count('⟨⟨') < 300:
        continue
    new = s.replace('\ntheorem leftBound', unroll(s)+'\ntheorem leftBound')
    new, hits = re.subn(r'^(.*theorem (?:full|(?:first|last)Rays(?:Prefix|Suffix)?) : .*? := by\n)  decide \+kernel$',
                        r'\1  exact verify (by decide +kernel)', new, flags=re.M)
    assert hits in (1, 2, 4), path
    path.write_text(expand(new))
    cells += 1
    rays += size
assert (cells, rays) == (76, 722)
print(cells, 'single-file cells with', rays, 'rays')
