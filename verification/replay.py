"""Reconstruct generated changes from the Git base in a temporary directory."""
import subprocess as sp
import sys
import tempfile
from pathlib import Path

assert __debug__
BASE = '39b8982bf9e5ee37fb534ca0e59d4d1323b40332'
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        with sp.Popen(['git', 'archive', BASE, 'Erdos931', 'verification'], cwd=ROOT,
                      stdout=sp.PIPE) as p:
            sp.run(['tar', '-x', '-C', tmp], stdin=p.stdout, check=True)
        assert p.returncode == 0
        for name, args in [('group', [work]), ('grid', [work]), ('port', [work]), ('jet', [work]),
                           ('jetfold', [work]), ('lu', [work]),
                           ('five', [work, work]), ('ranges', [work, work]),
                           ('thirty', [work, work]), ('cache30', [work, work]),
                           ('factors', [work]), ('tables', [work]), ('ordinary', [work])]:
            sp.run([sys.executable, HERE / (name + '.py'), *args], check=True)
        def sources(tree):
            return {p.relative_to(tree) for p in (tree/'Erdos931').rglob('*.lean')}
        paths = sources(work)
        new = {Path('Erdos931/Integer') / f for f in ('IntegerLUFast.lean', 'IntegerDense.lean')}
        assert paths | new == sources(ROOT)
        paths.add(Path('verification/groups.tsv'))
        manual = {Path('Erdos931/Integer') / f for f in ('IntegerFastChecks.lean', 'IntegerMultiChecks.lean')}
        for path in sorted(paths - manual):
            assert (work/path).read_bytes() == (ROOT/path).read_bytes(), path
        print('Generated changes reproduced. Inspect separately with git diff', BASE, '--', *sorted(manual | new))
        sp.run(['git','diff','--exit-code',BASE,'--','OAI','Challenge.lean','Erdos931.lean',
                '.github','lakefile.toml','lean-toolchain','lake-manifest.json',
                'comparator.json','formalization.yaml','NOTICE','LICENSE'],cwd=ROOT,check=True)

if __name__ == '__main__':
    main()
