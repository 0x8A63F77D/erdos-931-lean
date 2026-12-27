"""Generate two fixed-column sums. Lean compares each with its original for every ray."""
from pathlib import Path
import re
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
for path in sorted(root.glob('*/*Data.lean')):
    s = path.read_text()
    assert 'def quick' not in s and '\ntheorem leftBound' in s
    path.write_text(s.replace('\ntheorem leftBound',unroll(s)+'\ntheorem leftBound'))
    for p in path.parent.glob(path.stem[:-4]+'R*To*.lean'):
        text, hits = re.subn(r'^(theorem ray.* := )by decide \+kernel$',r'\1verify (by decide +kernel)',
                             p.read_text(), flags=re.M)
        assert hits
        count += hits
        p.write_text(text)
print(count, 'specialized ray proofs')
