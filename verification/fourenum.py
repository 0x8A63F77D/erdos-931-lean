"""Factor the invariant row guard and compute the exact initial segment of c."""
from pathlib import Path
import re
import sys

HELPERS = """

/-- The last index of each enumerated row runs through a strict initial
segment, in the original order. -/
theorem blockInitial {α : Type} (m n : ℕ) (value : ℕ → α) :
    (List.range (min m n)).map value =
      (List.range m).flatMap (fun i => if i < n then [value i] else []) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, ← ih]
    by_cases h : m < n
    · rw [min_eq_left (show m+1 ≤ n by omega), min_eq_left (show m ≤ n by omega),
          List.range_succ, List.map_append]
      simp [h]
    · rw [min_eq_right (show n ≤ m+1 by omega), min_eq_right (show n ≤ m by omega)]
      simp [h]

def boundedBlockRows {α : Type} (valid : Prop) [Decidable valid] (fCap cCap limit : ℕ)
    (cost : ℕ → ℕ) (entry : ℕ → ℕ → α) : List α :=
  if valid then
    (List.range fCap).flatMap fun f =>
      (List.range (min cCap (limit - cost f))).map (entry f)
  else []

theorem boundedBlockRows_eq {α : Type} (valid : Prop) [Decidable valid] (fCap cCap limit : ℕ)
    (cost : ℕ → ℕ) (entry : ℕ → ℕ → α) :
    boundedBlockRows valid fCap cCap limit cost entry =
      ((List.range fCap).flatMap fun f =>
        (List.range cCap).flatMap fun c =>
          if valid ∧ c + cost f < limit then [entry f c] else []) := by
  unfold boundedBlockRows
  by_cases h : valid
  · have e : ∀ c f : ℕ, c < limit - cost f ↔ c + cost f < limit := by
      intros
      omega
    simp only [h, ite_true, true_and, blockInitial, e]
  · simp [h]

#print axioms boundedBlockRows_eq
"""

END = 'end Conjectures.Erdos.P931.FourThree'


def specialize(s, c):
    # Read the numerical bounds, weight, gcd and positivity conditions
    # from the original formula. Equality is proved for arbitrary bi.
    block = s.split(f'def {c}GenRowsBlock')[1].split('\n\n')[0]
    prefix, body = block.split('        (List.range ', 1)
    fcap, ccap = re.findall(r'(\d+)\)\.flatMap', body)
    raw = s.split(f'def {c}IsRow ')[1].split(':=\n')[1].split('\n\n')[0]
    valid, cost = raw.strip().split(' ∧\n  c + ')
    expr, bound = cost.split(' < ')
    cond = ' '.join(valid.split())
    text = f"""
def {c}BoundedRows{prefix}        boundedBlockRows ({cond})
          {fcap} {ccap} {bound} (fun f => {expr})
          (fun f c => ({c}BlockIndex i r m,
            ⟨i, {c}Branch mid, x, y, c, f⟩))

theorem {c}BoundedRows_eq (bi : ℕ) : {c}GenRowsBlock bi = {c}BoundedRows bi := by
  simp only [{c}GenRowsBlock, {c}BoundedRows, boundedBlockRows_eq, {c}IsRow, and_assoc, Nat.add_assoc]
"""
    if c in ('first', 'case2', 'case3'):
        text += f"""
theorem {c}BoundedRows_check (bi : ℕ) {{xs : List (ℕ × {c.capitalize()}RowKey)}}
    (e : {c}RowBlockSlice bi = xs)
    (h : decide (xs = {c}BoundedRows bi) = true) : {c}RowBlockCheck bi = true := by
  unfold {c}RowBlockCheck
  rw [e, {c}BoundedRows_eq]
  exact h
"""
    else:
        text += f"""
theorem {c}BoundedRows_check (bi : ℕ)
    (h : decide ({c}ActualRowsBlock bi = {c}BoundedRows bi) = true) :
    {c}RangeCheck {c}RowBlockCheck bi 1 = true := by
  change ({c}RowBlockCheck bi && true) = true
  rw [Bool.and_true]
  unfold {c}RowBlockCheck
  rw [{c}BoundedRows_eq]
  exact h
"""
    return text + f'\n#print axioms {c}BoundedRows_check\n'


def run(root):
    base = root / 'Erdos931/FourThree'
    changes = {}
    shared = base/'FourThreeTerms.lean'
    src = shared.read_text()
    assert src.count(END) == 1 and 'boundedBlockRows' not in src
    changes[shared] = src.replace(END, HELPERS + '\n' + END)
    families = ['First'] + [f'Case{i}' for i in range(2,8)]
    for family, count in zip(families, [126,126,132,144,154,100,144]):
        c = family.lower()
        directory = base/family
        defs = directory/'Source'/f'FourThree{family}SourceDefs.lean'
        text = defs.read_text()
        assert text.count(END) == 1
        changes[defs] = text.replace(END, specialize(text,c) + '\n' + END)
        port = family in ('First', 'Case2', 'Case3')
        if port:
            pat = (rf'^(theorem {c}Enum(\d+) : {c}RowBlockCheck \2 = true :=) by\n'
                   rf'  unfold {c}RowBlockCheck\n  rw \[{c}SliceAt\2\]\n  decide \+kernel$')
            glob = 'PortEnum/*.lean'
        else:
            pat = (rf'^(theorem {c}SourceBlock(\d+)Enum :\n'
                   rf'    {c}RangeCheck {c}RowBlockCheck \2 1 = true :=) by decide \+kernel$')
            glob = 'Source/*SourceRows*.lean'
        seen = []
        def replace(m):
            seen.append(int(m[2]))
            arg = f' {c}SliceAt{m[2]}' if port else ''
            return f'{m[1]}\n  {c}BoundedRows_check {m[2]}{arg} (by decide +kernel)'
        for p in sorted(directory.glob(glob)):
            original = p.read_text()
            changed, n = re.subn(pat, replace, original, flags=re.M)
            if n:
                changes[p] = changed
        assert sorted(seen) == list(range(count)), (family, len(seen))
        print(family, len(seen), 'block enumerations')
    for path, data in changes.items():
        assert len(data.splitlines()) <= 10000, path
        path.write_bytes(data.encode())


if __name__ == '__main__':
    assert __debug__
    run(Path(sys.argv[1]))
