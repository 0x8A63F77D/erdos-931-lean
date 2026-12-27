"""Reconstruct generated changes from the Git base in a temporary directory."""
import subprocess as sp
import sys
import tempfile
from pathlib import Path

assert __debug__
BASE = '39b8982bf9e5ee37fb534ca0e59d4d1323b40332'
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent

# New general lemmas and changes made outside the generators.
INTEGER = Path('Erdos931/Integer')
NEW = {INTEGER / f for f in (
    'IntegerLUFast.lean', 'IntegerDense.lean', 'IntegerShardCover.lean',
    'Ordinary/IntegerOrdinaryProducts.lean', 'IntegerMultiProducts.lean',
    'Ordinary/IntegerOrdinaryCover.lean',
)}
MANUAL = {INTEGER / f for f in (
    'IntegerFastChecks.lean', 'IntegerMultiChecks.lean', 'IntegerKernelLift.lean',
)}


def generate(work):
    for name in (
        'group', 'grid', 'port', 'jet', 'jetfold', 'lu', 'five', 'ranges',
        'thirty', 'cache30', 'factors', 'tables', 'ordinary',
        'fourrows', 'fourblocks', 'fourenum', 'shards', 'shardcover', 'products', 'cover', 'multi', 'prime',
    ):
        args = [work, work] if name in ('five', 'ranges', 'thirty', 'cache30') else [work]
        sp.run([sys.executable, HERE / (name + '.py'), *args], check=True)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        with sp.Popen(['git', 'archive', BASE, 'Erdos931', 'verification'], cwd=ROOT,
                      stdout=sp.PIPE) as p:
            sp.run(['tar', '-x', '-C', tmp], stdin=p.stdout, check=True)
        assert p.returncode == 0
        generate(work)
        def sources(tree):
            return {p.relative_to(tree) for p in (tree/'Erdos931').rglob('*.lean')}
        paths = sources(work)
        assert paths.isdisjoint(NEW) and paths | NEW == sources(ROOT)
        paths.add(Path('verification/groups.tsv'))
        for path in sorted(paths - MANUAL):
            assert (work/path).read_bytes() == (ROOT/path).read_bytes(), path
        print('Generated changes reproduced. Inspect separately with git diff', BASE, '--', *sorted(MANUAL | NEW))
        sp.run(['git','diff','--exit-code',BASE,'--','OAI','Challenge.lean','Erdos931.lean',
                '.github','lakefile.toml','lean-toolchain','lake-manifest.json',
                'comparator.json','formalization.yaml','NOTICE','LICENSE'],cwd=ROOT,check=True)

if __name__ == '__main__':
    main()
