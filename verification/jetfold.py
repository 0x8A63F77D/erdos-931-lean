"""Unroll fixed Jet input lists while preserving all blockSlice statements."""
from pathlib import Path
import re
import sys

assert __debug__
SHARED = """
namespace Conjectures.Erdos.P931.JetThirdCore.Specialized

/- Keep both folds polymorphic in the combining operation. This lets the
kernel check the literal arguments once per data set. The computation proof
then instantiates the operation at the required Taylor type and coordinate. -/
def evalLabel (i j a b u v : ℕ) (c r : ℤ) : ℤ :=
  let m := Nat.mul (lowLabel i u a) (lowLabel j v b)
  bif Nat.beq m 0 then r else Int.add (Int.mul c (.ofNat m)) r
def applyLabel (f : ℕ → ℕ → ℤ → ℤ → ℤ) : List ZXYTerm → ℤ
  | [] => 0
  | t :: ts => f t.a t.b t.coefficient (applyLabel f ts)
theorem smallBlock_apply (i j a b : ℕ) (ts : List ZXYTerm) :
    smallBlock i j a b ts = applyLabel (evalLabel i j a b) ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [smallBlock, applyLabel, ← ih]
    unfold evalLabel
    dsimp only
    cases h : Nat.beq (Nat.mul (lowLabel i t.a a) (lowLabel j t.b b)) 0 with
    | true => rw [ite_eq_left (show (lowLabel i t.a a * lowLabel j t.b b == 0) = true from h)]; rfl
    | false => rw [ite_eq_right (Bool.eq_false_iff.mp (show (lowLabel i t.a a * lowLabel j t.b b == 0) = false from h))]; rfl

def stepSpec (t : TaylorType) (a b : ℕ) (z : Coord) (e : JetExp) (k : (ℕ → ℕ → ℤ → ℤ → ℤ) → ℤ) (v : ℕ) (r : ℤ) :=
  let x := packedEntry v z
  if x = 0 then r else k (evalLabel t.i t.j a b) *
    clearedJetScale e t.p12 t.r12 * x + r
def step (t : TaylorType) (a b : ℕ) (z : Coord) (e : JetExp) (k : (ℕ → ℕ → ℤ → ℤ → ℤ) → ℤ) (v : ℕ) (r : ℤ) :=
  let j := Nat.mul 18 (Nat.add (Nat.add z.a (Nat.mul 12 z.b)) (Nat.mul 72 z.c))
  let y := Nat.mod (Nat.shiftRight v j) 262144
  bif Nat.beq y 131072 then r else
    Int.add (Int.mul (Int.mul (k (evalLabel t.i t.j a b)) (clearedJetScale e t.p12 t.r12))
      (Int.sub (.ofNat y) 131072)) r

theorem step_eq (t : TaylorType) (a b : ℕ) (z : Coord) (e : JetExp)
    (k : (ℕ → ℕ → ℤ → ℤ → ℤ) → ℤ) (v : ℕ) (r : ℤ) :
    step t a b z e k v r = stepSpec t a b z e k v r := by
  unfold step stepSpec packedEntry
  let y := v >>> (18 * (z.a + 12*z.b + 72*z.c)) % 262144
  change (bif Nat.beq y 131072 then r else
    k (evalLabel t.i t.j a b) * clearedJetScale e t.p12 t.r12 * ((y:ℤ) - 131072) + r) =
    if (y:ℤ) - 131072 = 0 then r else _
  cases h : Nat.beq y 131072 with
  | true =>
    have := Nat.beq_eq.mp h
    rw [ite_eq_left (by omega : (y:ℤ) - 131072 = 0)]
    rfl
  | false =>
    have hne : y ≠ 131072 := fun h' => Bool.noConfusion ((Nat.beq_eq.mpr h').symm.trans h)
    rw [ite_eq_right (by omega : ¬ (y:ℤ) - 131072 = 0)]
    rfl

def folded (f : JetExp → ((ℕ → ℕ → ℤ → ℤ → ℤ) → ℤ) → ℕ → ℤ → ℤ) : List CachedZGroup → ℤ
  | [] => 0
  | g :: gs => f g.source.exponent (fun op => applyLabel op g.source.terms) g.table.packed (folded f gs)

theorem step_spec (t : TaylorType) (a b : ℕ) (z : Coord) (gs : List CachedZGroup) (hb : t.i ≤ 1 ∧ t.j ≤ 1) :
    projectionValue (blockProjection gs t a b) z = folded (step t a b z) gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [folded, ← ih]
    change projectionValue (⟨blockLabel g.source.terms t.i t.j a b * clearedJetScale g.source.exponent t.p12 t.r12, g.table.packed⟩ :: blockProjection gs t a b) z = _
    rw [blockLabel, ite_eq_left hb, smallBlock_apply, step_eq]
    rfl

end Conjectures.Erdos.P931.JetThirdCore.Specialized
"""

PROOF = """
theorem agrees (f : JetExp → ((ℕ → ℕ → ℤ → ℤ → ℤ) → ℤ) → ℕ → ℤ → ℤ) :
    folded f WITNESS = p0 f := by rfl

theorem checkProj (t : TaylorType) (hb : t.i ≤ 1 ∧ t.j ≤ 1) (a b : ℕ) (z : Coord) :
    projectionValue (blockProjection WITNESS t a b) z = p0 (step t a b z) := by rw [step_spec t a b z _ hb, agrees]
theorem fastProj {t : TaylorType} {a b start n : ℕ}
    (hb : t.i ≤ 1 ∧ t.j ≤ 1)
    (h : rangeCheck (fun i => decide (p0 (step t a b (blockCoordAt t a b i)) = 0)) start n = true) :
    blockSlice WITNESS t a b start n = true := by
  simpa only [blockSlice, checkProj t hb] using h
"""

def specialize(cached):
    source = cached.read_text()
    witness = re.search(r'def (\w+CachedGroups) : List CachedZGroup',source)[1]
    tables = re.findall(r'⟨(\w+G\d+),(table\d+)⟩',source)
    data = '\n'.join(f.read_text() for f in sorted(cached.parent.glob('*Data*.lean')))
    groups = dict(re.findall(r'def (\w+G\d+) : ZJetGroup := .*?\[(.*?)\]\s*⟩',data,re.S))
    assert len(tables) == len(groups) == 170
    ns = 'Conjectures.Erdos.P931.JetThirdCore.Specialized.'+witness[:-12]
    source = source.replace('module\n','module\npublic import Erdos931.Triple.Jets.JetThirdBlockCheck\n',1)
    source += f'\nnamespace {ns}\nnoncomputable section\n'
    source += 'set_option maxRecDepth 16000\nset_option maxHeartbeats 4000000\n\n'
    for g,_ in tables:
        raw = groups[g]
        terms = re.findall(r'⟨(\d+), (\d+), (-?\d+)⟩',raw)
        assert len(terms) == raw.count('⟨')
        op = 'f' if terms else '_f'
        source += f'def l{g} ({op} : ℕ → ℕ → ℤ → ℤ → ℤ) : ℤ :=\n'
        source += ''.join(f'  f {u} {v} ({c}) (\n' for u,v,c in terms)
        source += '    0'+')'*len(terms)+'\n'
    tail = '0'
    for i in reversed(range(0,len(tables),15)):
        chunk = tables[i:i+15]
        source += f'def p{i} (f : JetExp → ((ℕ → ℕ → ℤ → ℤ → ℤ) → ℤ) → ℕ → ℤ → ℤ) : ℤ :=\n'
        for g,t in chunk:
            source += f'  f {g}.exponent l{g} {t}.packed (\n'
        source += '  '+tail+')'*len(chunk)+'\n'
        tail = f'p{i} f'
    source += PROOF.replace('WITNESS',witness)+f'\nend\nend {ns}\n'
    assert len(source.splitlines()) <= 10000
    cached.write_text(source)
    count = 0
    for p in sorted(cached.parent.glob('*Type*Part*.lean')):
        s,n = re.subn(r'^(theorem .* : blockSlice '+witness+r' .* := )by decide \+kernel$',
                       r'\1Specialized.'+witness[:-12]+'.fastProj (by decide) (by decide +kernel)',
                       p.read_text(),flags=re.M)
        if n:
            p.write_text(s)
            count += n
    print(witness,count)
    return count

root = Path(sys.argv[1])/'Erdos931/Triple/Jets'
common = root/'JetThirdBlockCheck.lean'
assert 'def evalLabel' not in common.read_text()
common.write_text(common.read_text()+SHARED)
total = sum(specialize(f) for f in sorted(root.rglob('*Cached.lean')))
print(total)
