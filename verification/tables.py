"""Specialize FourThree's cached integer literals and omit their executable code.

The signed numeral spelling, list structure, kernel checks and theorem bodies
are preserved. Only caches containing large literals and definitions using
them transitively receive a noncomputable annotation.
"""
import re
import sys
from pathlib import Path

# Number of entries (including zero) and nonzero literals, by cache.
COUNTS = {
    'First': (6426, 5671), 'Case2': (7182, 6387), 'Case3': (11088, 10104),
    'Case4': (13248, 11717), 'Case5': (10780, 9740), 'Case6': (7700, 7040),
    'Case7': (13248, 12148),
}
LARGE = r'(?:0x[0-9a-f]{100,}|[0-9]{100,})'
WRAPPED = re.compile(r'\(Int\.ofNat \(nat_lit (' + LARGE + r')\)\)')


def transform(root, family):
    c = family.lower()
    prefix = 'FourThree' + family
    base = root / 'Erdos931/FourThree' / family
    row = re.compile(r'^def (' + c + r'BlockRow\d+)(Part\d+)? : List ℤ := (\[[^\]]*\]|[^\n]+)$', re.M)
    changed_rows = set()
    entries = literals = 0

    def cache(m):
        nonlocal entries, literals
        name, part, value = m.groups()
        if value.startswith('['):
            # Keep the sign outside Int.ofNat and leave zeros unchanged.
            numbers = re.findall(r'-?' + LARGE + r'|0', value)
            assert ''.join(value.split()) == '[' + ','.join(numbers) + ',]'
            entries += len(numbers)
            new, n = re.subn(LARGE, r'(Int.ofNat (nat_lit \g<0>))', value)
            assert n == len(numbers) - numbers.count('0')
            if not n:
                return m[0]
            literals += n
            changed_rows.add(name)
            return 'noncomputable ' + m[0][:m.start(3) - m.start()] + new
        assert not part and all(x.startswith(name + 'Part') for x in value.split(' ++ '))
        return ('noncomputable ' if name in changed_rows else '') + m[0]

    def edit(folder, suffix, *defs, rows=False):
        path = base / folder / (prefix + suffix + '.lean')
        old = path.read_text(encoding='utf-8')
        new = row.sub(cache, old) if rows else old
        for d in defs:
            decl = 'def ' + c + d + ' '
            assert new.count('\n' + decl) == 1, (path, decl)
            new = new.replace('\n' + decl, '\nnoncomputable ' + decl)
        # Inverting the two edits must recover every byte of the original.
        assert WRAPPED.sub(r'\1', new).replace('\nnoncomputable def ', '\ndef ') == old
        path.write_text(new, encoding='utf-8')

    split = family in ('Case4', 'Case5', 'Case7')
    if split:
        for i in range(4):
            edit('Core', f'TablesPart{i}', rows=True)
    edit('Core', 'Tables', 'BlockCache', 'BlockOk', rows=not split)
    assert (entries, literals) == COUNTS[family], (family, entries, literals)
    edit('Row', 'Rows', 'RowValue', 'RowOk')
    if family in ('First', 'Case2', 'Case3'):
        edit('Row', 'RowSmoke', 'RowCheckAt', 'RowSlice')
    else:
        edit('Core', 'AllBlockCore', 'BlockCoordinateOK')
        edit('Source', 'SourceDefs', 'ActualBlockRowsOK')
        if family == 'Case6':
            edit('Core', 'Q1Core', 'Block1CoordinateOK')
    print(family, entries, 'entries,', literals, 'large literals')


if __name__ == '__main__':
    assert __debug__
    for name in COUNTS:
        transform(Path(sys.argv[1]), name)
