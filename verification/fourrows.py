"""Certify ordered and unordered sparse row products in FourThree."""
from pathlib import Path
import re
import sys

HELPERS = """

/-- Read successive sparse coordinates from the most recent list suffix.
An out-of-order term restarts from the original list. -/
def sparseWalk (cs : List ℤ) : List (ℕ × ℤ) → ℕ → List ℤ → ℤ
  | [], _, _ => 0
  | (j, v) :: ts, i, suffix =>
    let ys := if i ≤ j then suffix.drop (j-i) else cs.drop j
    Int.add (Int.mul (ys.headD 0) v) (sparseWalk cs ts j ys)

theorem sparseWalk_spec (cs : List ℤ) (ts : List (ℕ × ℤ)) (i : ℕ) (a : ℤ) :
    ts.foldl (fun acc p => acc + cs.getD p.1 0 * p.2) a =
      a + sparseWalk cs ts i (cs.drop i) := by
  induction ts generalizing i a with
  | nil => simp [sparseWalk]
  | cons p ts ih =>
    rcases p with ⟨j,v⟩
    have d : (if i ≤ j then (cs.drop i).drop (j-i) else cs.drop j) = cs.drop j := by
      split
      · rename_i h
        rw [List.drop_drop, Nat.add_sub_of_le h]
      · rfl
    have e : (cs.drop j).headD 0 = cs.getD j 0 := by
      rw [List.headD_eq_head?_getD, List.head?_drop, List.getD_eq_getElem?_getD]
    rw [List.foldl_cons, ih j, sparseWalk]
    simp only [d, e]
    exact Int.add_assoc _ _ _

def sparseRow (cs : List ℤ) (ts : List (ℕ × ℤ)) : Bool :=
  decide (sparseWalk cs ts 0 cs = 0)

theorem sparseRow_zero {cs : List ℤ} {ts : List (ℕ × ℤ)} (h : sparseRow cs ts = true) :
    ts.foldl (fun acc p => acc + cs.getD p.1 0 * p.2) 0 = 0 := by
  have hv : sparseWalk cs ts 0 cs = 0 := of_decide_eq_true h
  rw [sparseWalk_spec _ _ 0, List.drop_zero, hv, Int.zero_add]

theorem sparseRow_split {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

#print axioms sparseRow_zero
"""

# Preserve each original statement and derive it by projecting the
# corresponding Boolean leaf. Group only rows of the same block.
PORT = re.compile(
    r'^(theorem (\w+PortValue(\d+)_\d+_\d+) : .*? :=)'
    r'(?: by\n  unfold .*?\n  apply decide_eq_true\n  rw \[show .*? = \w+BEntry(\d+)\.1 from rfl, \w+PortBLookup\4\]\n  decide \+kernel'
    r'|\n  \w+PortEval \3 \w+BEntry(\d+) \w+PortBLookup\5 \(by decide \+kernel\))$', re.M)
SOURCE = re.compile(
    r'^(theorem (\w+SourceBlock(\d+)RowsPart\d+Item\d+) : .*? :=)'
    r'(\n  \w+RowOK_of_entry .*? \w+BEntry(\d+) \w+BEntryMem\5\n    \(by decide\)) \(by decide \+kernel\)$', re.M)


def project(c, items, proof, outputs):
    if len(items) == 1:
        name, bi, entry = items[0]
        outputs[name] = f'(sparseRow_zero {proof})'
        return f'(sparseRow ({c}LookupBlock {c}BlockCache {bi}) {c}BEntry{entry}.2)'
    i = len(items)//2
    left = project(c, items[:i], f'(sparseRow_split {proof}).1', outputs)
    right = project(c, items[i:], f'(sparseRow_split {proof}).2', outputs)
    return f'({left} && {right})'


def rows(text, c, port, size=8):
    pattern = PORT if port else SOURCE
    count = len(re.findall(r'^theorem \w+' + ('PortValue' if port else 'SourceBlock') +
                           (r'\d+_\d+_\d+ :' if port else r'\d+RowsPart\d+Item\d+ :'), text, re.M))
    batches = []
    for m in pattern.finditer(text):
        bi, entry = m[3], m[5] or m[4]
        if not batches or len(batches[-1]) == size or batches[-1][-1][1] != bi:
            batches.append([])
        batches[-1].append((m[2], bi, entry))
    extra, proofs = {}, {}
    for items in batches:
        name = items[0][0]
        label = name + '_batch'
        check = project(c, items, label, proofs)
        extra[name] = f'private theorem {label} :\n    {check} = true := by decide +kernel\n\n'
    assert len(proofs) == count == sum(map(len, batches))
    def replace(m):
        name = m[2]
        if port:
            bi, entry = m[3], m[5] or m[4]
            term = (f'\n  {c}PortEval {bi} {c}BEntry{entry} {c}PortBLookup{entry} '
                    f'(decide_eq_true {proofs[name]})')
        else:
            term = m[4] + ' ' + proofs[name]
        return extra.get(name, '') + m[1] + term
    return pattern.sub(replace, text), count


def join_rows(text):
    # The first four blocks originally nested Boolean proofs in a
    # different order than List.append. Use the membership proof of
    # subsequent blocks to avoid reducing the full row table again.
    def replace(m):
        name = m[2]
        parts = re.findall(name + r'Part(\d+)', m[4])
        assert list(map(int, parts)) == list(range(len(parts))) and parts
        body = ('  apply List.all_eq_true.mpr\n  intro p hp\n'
                f'  unfold case6RowsForBlock{m[3]} at hp\n')
        for p in reversed(parts[1:]):
            body += (f'  rcases or_comm.mp (List.mem_append.mp hp) with hPart{p} | hp\n'
                     f'  · exact List.all_eq_true.mp {name}Part{p} p hPart{p}\n')
        return m[1] + body + f'  exact List.all_eq_true.mp {name}Part0 p hp'
    out, n = re.subn(
        r'^(theorem (case6SourceBlock([0-3])(?:Rows|Keys)) :\n.*\n  apply case6RangeCheck_one\n  change .*\n)'
        r'  simp only \[case6RowsForBlock\3,List.all_append\]\n  exact (.*)$',
        replace, text, flags=re.M)
    assert n == 8
    return out


def run(root):
    base = root / 'Erdos931/FourThree'
    shared = base / 'FourThreeTerms.lean'
    text = shared.read_text()
    end = 'end Conjectures.Erdos.P931.FourThree'
    assert text.count(end) == 1 and 'sparseWalk' not in text
    changes = {shared: text.replace(end, HELPERS + end)}
    for family, expected in [('First',1208), ('Case2',1226), ('Case3',2202), ('Case4',2650),
                             ('Case5',2586), ('Case6',1622), ('Case7',2794)]:
        port = family in ('First', 'Case2', 'Case3')
        count = 0
        for path in sorted((base/family).glob('PortValues/*.lean' if port else 'Source/*SourceRows*.lean')):
            old = path.read_text()
            new, n = rows(old, family.lower(), port)
            if path.name == 'FourThreeCase6SourceRows0.lean':
                new = join_rows(new)
            heads = r'^(?:theorem |#print axioms ).*?(?= :=|$)'
            assert re.findall(heads, old, re.M) == re.findall(heads, new, re.M)
            if n:
                count += n
                changes[path] = new
        print(family, count, 'products')
        assert count == expected, (family, count, expected)
    for path, new in changes.items():
        assert len(new.splitlines()) <= 10000, path
        path.write_bytes(new.encode())


if __name__ == '__main__':
    assert __debug__
    run(Path(sys.argv[1]))
