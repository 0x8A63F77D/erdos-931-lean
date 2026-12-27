"""Derive each FourThree coordinate chunk from a full checked block."""
from pathlib import Path
import re
import sys

HELPERS = """
/-- Multiply the natural factors before casting and multiplying a signed
coefficient. The equality below is valid for arbitrary input lists. -/
def blockFactor (n i r m u q : ℕ) : ℤ :=
  if Nat.ble r u && Nat.ble q m && Nat.ble q n then
    Int.ofNat (Nat.mul (Nat.mul (Nat.choose u r) (Nat.pow i (u-r)))
      (Nat.mul (Nat.pow 4 q) (Nat.choose (n-q) (m-q))))
  else 0

def blockContract {k : ℕ} (n i r m : ℕ) : List (Col k × ℤ) → ℤ
  | [] => 0
  | (a,v) :: es => Int.add (Int.mul v (blockFactor n i r m a.u (a.v / 2)))
    (blockContract n i r m es)

theorem blockContract_spec {k : ℕ} (n i r m : ℕ) (es : List (Col k × ℤ)) (a : ℤ) :
    es.foldl (fun acc e =>
      let x := e.1
      let q := x.v / 2
      acc + if r ≤ x.u ∧ q ≤ m ∧ q ≤ n then
        e.2 * (Nat.choose x.u r : ℤ) * (i : ℤ)^(x.u-r) * 4^q *
          (Nat.choose (n-q) (m-q) : ℤ)
      else 0) a = a + blockContract n i r m es := by
  induction es generalizing a with
  | nil => simp [blockContract]
  | cons e es ih =>
    rcases e with ⟨x,v⟩
    rw [List.foldl_cons, ih, blockContract]
    have mul : (if r ≤ x.u ∧ x.v/2 ≤ m ∧ x.v/2 ≤ n then
        v * (Nat.choose x.u r : ℤ) * (i : ℤ)^(x.u-r) * 4^(x.v/2) *
          (Nat.choose (n-x.v/2) (m-x.v/2) : ℤ)
      else 0) = Int.mul v (blockFactor n i r m x.u (x.v/2)) := by
      unfold blockFactor
      simp only [Bool.and_eq_true, Nat.ble_eq, and_assoc]
      split
      · change _ = v * (((Nat.choose x.u r * i ^ (x.u-r)) *
          (4 ^ (x.v/2) * Nat.choose (n-x.v/2) (m-x.v/2)) : ℕ) : ℤ)
        simp [Nat.cast_mul, Nat.cast_pow, mul_assoc]
      · exact (Int.mul_zero v).symm
    dsimp only
    rw [mul]
    exact Int.add_assoc _ _ _

#print axioms blockContract_spec
"""

END = 'end Conjectures.Erdos.P931.FourThree'


def specialize(c, n, tables):
    # Carry over the top correction, including Case6's q=1 branch.
    raw = tables[tables.index(f'def {c}RawBlock '):tables.index(f'def {c}BlockIndex ')]
    old = f'{c}RawContraction i r m g'
    assert raw.count(old) == 1
    new = raw.replace(f'def {c}RawBlock', f'noncomputable def {c}FastBlock').replace(
        old, f'blockContract {n} i r m g.entries')
    return '\n' + new + f"""theorem {c}FastBlock_eq (i r m : ℕ) : {c}RawBlock i r m = {c}FastBlock i r m := by
  unfold {c}RawBlock {c}FastBlock {c}RawContraction
  simp only [blockContract_spec {n}, Int.zero_add]

theorem {c}FastBlock_sound (bi : ℕ) (h : {c}LookupBlock {c}BlockCache bi =
    {c}FastBlock ({c}BlockParam bi).1 ({c}BlockParam bi).2.1 ({c}BlockParam bi).2.2) :
    {c}BlockOk bi = true := by
  unfold {c}BlockOk
  dsimp only
  rw [{c}FastBlock_eq, h]
  exact decide_eq_true rfl

#print axioms {c}FastBlock_sound
"""


def one(c):
    return f"""
theorem {c}FastBlock_one (bi : ℕ) (h : {c}BlockOk bi = true) :
    {c}RangeCheck {c}BlockOk bi 1 = true := by
  change ({c}BlockOk bi && true) = true
  rw [h]
  rfl
"""


def coordinates(c, width):
    return f"""
theorem {c}Coordinates_of_block (bi start count : ℕ) (h : {c}BlockOk bi = true)
    (bound : start + count ≤ {width}) :
    {c}RangeCheck ({c}BlockCoordinateOK bi) start count = true := by
  let p := {c}BlockParam bi
  have eq : {c}LookupBlock {c}BlockCache bi = {c}RawBlock p.1 p.2.1 p.2.2 := of_decide_eq_true h
  apply List.all_eq_true.mpr
  intro j hj
  have lt : start + j < {c}Groups.length := by
    rw [{c}GroupsLength]
    exact lt_of_lt_of_le (Nat.add_lt_add_left (List.mem_range.mp hj) start) bound
  change decide (({c}LookupBlock {c}BlockCache bi).getD (start+j) 0 =
    {c}GroupBlock p.1 p.2.1 p.2.2 ({c}Groups.getD (start+j) ⟨0,0,[]⟩)) = true
  apply decide_eq_true
  rw [eq]
  exact {c}RawBlock_getD_nat p.1 p.2.1 p.2.2 (start+j) lt

#print axioms {c}Coordinates_of_block
"""


def rewrite(c, text, width, seen):
    if not width:
        def row(m):
            i = int(m[2])
            assert i not in seen
            seen[i] = 1
            return f'{m[1]}\n  {c}FastBlock_one {i} ({c}FastBlock_sound {i} (by decide +kernel))'
        return re.subn(rf'^(theorem {c}(?:Port)?BlockOne(\d+) : {c}RangeCheck {c}BlockOk \2 1 = true :=) by decide \+kernel$',
                       row, text, flags=re.M)

    def chunk(m):
        bi, lo, count = map(int, (m[2], m[3], m[4]))
        assert seen.get(bi, 0) == lo
        seen[bi] = lo + count
        proof = f'{c}Block{bi}FastCheck'
        extra = ''
        if lo == 0:
            extra = (f'private theorem {proof} : {c}BlockOk {bi} = true :=\n'
                     f'  {c}FastBlock_sound {bi} (by decide +kernel)\n\n')
        return extra + m[1] + f'\n  {c}Coordinates_of_block {bi} {lo} {count} {proof} (by decide)'
    return re.subn(rf'^(theorem {c}Block(\d+)CoordChunk\d+ :\n    {c}RangeCheck \({c}BlockCoordinateOK \2\) (\d+) (\d+) = true :=) by\n  decide \+kernel$',
                   chunk, text, flags=re.M)


CASES = [('First',6,126,0), ('Case2',6,126,0), ('Case3',5,132,0), ('Case4',5,144,92),
         ('Case5',6,154,70), ('Case6',4,100,77), ('Case7',5,144,92)]


def run(root):
    base = root / 'Erdos931/FourThree'
    changes = {}
    def add(p, fragment):
        t = p.read_text()
        if p.name == 'FourThreeFirstBlockBase.lean':
            assert END not in t
            changes[p] = t + fragment
        else:
            assert t.count(END) == 1
            changes[p] = t.replace(END, fragment + '\n' + END)

    shared = base/'FourThreeTerms.lean'
    assert 'blockContract_spec' not in shared.read_text()
    add(shared, HELPERS)
    for family,n,blocks,width in CASES:
        c = family.lower()
        d = base/family
        prefix = 'FourThree'+family
        tb = d/'Core'/(prefix+'TablesBase.lean')
        if not tb.exists():
            tb = d/'Core'/(prefix+'Tables.lean')
        part = specialize(c, n, tb.read_text())
        if width:
            add(d/'Core'/(prefix+'AllBlockCore.lean'), coordinates(c, width))
        else:
            part += one(c)
        add(d/'Block'/(prefix+'BlockBase.lean'), part)
        seen = {}
        count = 0
        for path in sorted((d/'Block').glob('*.lean')):
            text = path.read_text()
            out, hits = rewrite(c, text, width, seen)
            if hits:
                heads = r'^(?:theorem |#print axioms ).*?(?= :=|$)'
                assert re.findall(heads, text, re.M) == re.findall(heads, out, re.M)
                changes[path] = out
                count += hits
        assert seen == {i: width or 1 for i in range(blocks)}, (family,len(seen),count)
        print(family, blocks, 'full blocks,', count, 'original checks')
    for path, text in changes.items():
        assert len(text.splitlines()) <= 10000, path
        path.write_bytes(text.encode())


if __name__ == '__main__':
    assert __debug__
    run(Path(sys.argv[1]))
