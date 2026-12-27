from pathlib import Path
import re,sys
def lemma(c):
 return f"""
theorem {c}PortEval (i : ℕ) (e : {c.capitalize()}RowKey × List (ℕ × ℤ))
    (h : {c}LookupB {c}BTable e.1 = e.2)
    (v : decide ({c}BValue e.2 ({c}LookupBlock {c}BlockCache i) = 0) = true) :
    {c}RowOk (i, e.1) = true := by
  unfold {c}RowOk {c}RowValue
  simp only [h]
  exact v

"""
def rewrite(s,c):
 pattern=r' := by\n  change decide \('+c+r'BValue .*?\n    \('+c+r'LookupBlock '+c+r'BlockCache (\d+)\) = 0\) = true\n  rw \['+c+r'PortBLookup(\d+)\]\n  decide \+kernel'
 text,n=re.subn(pattern,rf' :=\n  {c}PortEval \1 {c}BEntry\2 {c}PortBLookup\2 (by decide +kernel)',s)
 assert n==s.count('  change decide'),n
 return text
if __name__ == '__main__':
    root = Path(sys.argv[1])/'Erdos931/FourThree'
    for family in ('First','Case2','Case3'):
        c = family.lower()
        join = root/family/'Core'/f'FourThree{family}PortBJoin.lean'
        text = join.read_text()
        end = 'end Conjectures.Erdos.P931.FourThree'
        assert text.count(end) == 1 and 'PortEval' not in text
        join.write_text(text.replace(end,lemma(c)+end))
        count = 0
        for p in (root/family/'PortValues').glob('*.lean'):
            result = rewrite(p.read_text(),c)
            count += result.count(c+'PortEval ')
            p.write_text(result)
        print(family, count, 'row checks')
