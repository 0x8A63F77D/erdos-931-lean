"""Generate derived Jet lookup tables and check them against the sparse source."""
import re
from pathlib import Path
def fix_cache(s):
 assert '  packed : ℕ' not in s
 s=s.replace('  rows : List Entry\n  deriving Repr\n\ndef tableValid', '''  packed : ℕ
  rows : List Entry
  deriving Repr

/-- A cached signed 18-bit value. The origin of each slot is 2^17.
The complete table is checked against the sparse list on every coordinate
used below. No injectivity or size assumption is needed. -/
def packedEntry (packed : ℕ) (z : Coord) : ℤ :=
  (((packed >>> (18 * (z.a + 12*z.b + 72*z.c))) % 262144 : ℕ) : ℤ) - 131072

def tableValid''')
 s=s.replace('    decide (t.rows = rawSparseRows t.exponent t.tail)', '''    decide (t.rows = rawSparseRows t.exponent t.tail) &&
    (weightedCoords 12).all (fun z => decide (packedEntry t.packed z = lookupEntry t.rows z))''')
 s=s.replace('have hh := Bool.and_eq_true_iff.mp h','have hh := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1')
 s=s.replace('structure CachedZGroup where','''theorem packedLookup_sound (t : JetTable) (h : tableValid t = true)
    (z : Coord) (hz : z ∈ weightedCoords 12) :
    packedEntry t.packed z =
      shiftedSparseCoeff t.exponent.k z.a z.b z.c (compactTail t.exponent) := by
  have hp := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 z hz
  exact (of_decide_eq_true hp).trans (tableLookup_sound t h z hz)

structure CachedZGroup where''')
 s=s.replace('lookupEntry g.table.rows z','packedEntry g.table.packed z').replace('have hlookup := tableLookup_sound','have hlookup := packedLookup_sound')
 return s.replace('#print axioms Conjectures.Erdos.P931.JetThirdCore.fastRow_eq',
   '#print axioms Conjectures.Erdos.P931.JetThirdCore.packedLookup_sound\n'
   '#print axioms Conjectures.Erdos.P931.JetThirdCore.fastRow_eq')

def fix_block(s):
 begin=s.index('structure ProjectionTerm')
 end=s.index('def blockCoordAt')
 return s[:begin]+'''/-- Small natural multipliers for the two centered labels. -/
def lowLabel (i a u : ℕ) : ℕ :=
  if i == 0 then if a == u then 1 else 0 else a.choose u

theorem lowLabel_eq (i a u : ℕ) (hi : i ≤ 1) :
    (lowLabel i a u : ℤ) = labelFactorFast i a u := by
  rcases show i = 0 ∨ i = 1 by omega with rfl | rfl
  · by_cases h : a = u <;> simp [lowLabel, labelFactorFast, h]
  · simp [lowLabel, labelFactorFast]

def smallBlock (i j a₀ b₀ : ℕ) : List ZXYTerm → ℤ
  | [] => 0
  | t :: ts =>
    let v := lowLabel i t.a a₀ * lowLabel j t.b b₀
    let rest := smallBlock i j a₀ b₀ ts
    if v == 0 then rest else t.coefficient * v + rest

theorem smallBlock_eq (i j a₀ b₀ : ℕ) (ts : List ZXYTerm) (hi : i ≤ 1) (hj : j ≤ 1) :
    smallBlock i j a₀ b₀ ts = labelBlockZ ts i j a₀ b₀ := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h (v : ℕ) (x : ℤ) : (if v == 0 then x else t.coefficient * v + x) =
        t.coefficient * v + x := by
      by_cases hv : v = 0 <;> simp [hv]
    change _ = labelCoeffZ t i j a₀ b₀ + labelBlockZ ts i j a₀ b₀
    simp only [smallBlock, h, ih]
    simp only [Nat.cast_mul, lowLabel_eq _ _ _ hi, lowLabel_eq _ _ _ hj,
      labelFactorFast_sound, labelCoeffZ]
    ring

def blockLabel (ts : List ZXYTerm) (i j a₀ b₀ : ℕ) : ℤ :=
  if i ≤ 1 ∧ j ≤ 1 then smallBlock i j a₀ b₀ ts else labelBlockZFast ts i j a₀ b₀

theorem blockLabel_eq (ts : List ZXYTerm) (i j a₀ b₀ : ℕ) :
    blockLabel ts i j a₀ b₀ = labelBlockZ ts i j a₀ b₀ := by
  unfold blockLabel
  split
  · next h => exact smallBlock_eq i j a₀ b₀ ts h.1 h.2
  · exact labelBlockZFast_sound ts i j a₀ b₀

structure ProjectionTerm where
  weight : ℤ
  packed : ℕ
  deriving Repr

def blockProjection (gs : List CachedZGroup) (t : TaylorType) (a₀ b₀ : ℕ) :
    List ProjectionTerm :=
  gs.map (fun g => ⟨blockLabel g.source.terms t.i t.j a₀ b₀ *
    clearedJetScale g.source.exponent t.p12 t.r12, g.table.packed⟩)

def projectionValue : List ProjectionTerm → Coord → ℤ
  | [], _ => 0
  | p :: ps, z =>
    let v := packedEntry p.packed z
    let rest := projectionValue ps z
    if v = 0 then rest else p.weight * v + rest

theorem projectionValue_cons (p : ProjectionTerm) (ps : List ProjectionTerm) (z : Coord) :
    projectionValue (p :: ps) z =
      p.weight * packedEntry p.packed z + projectionValue ps z := by
  by_cases h : packedEntry p.packed z = 0 <;> simp [projectionValue, h]

theorem proj_eq_fast (gs : List CachedZGroup) (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord) :
    projectionValue (blockProjection gs t a₀ b₀) z =
      fastRowZ gs t.i t.j t.p12 t.r12 a₀ b₀ z := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change projectionValue (⟨blockLabel g.source.terms t.i t.j a₀ b₀ *
      clearedJetScale g.source.exponent t.p12 t.r12, g.table.packed⟩ ::
      blockProjection gs t a₀ b₀) z =
      fastTermZ g t.i t.j t.p12 t.r12 a₀ b₀ z +
        fastRowZ gs t.i t.j t.p12 t.r12 a₀ b₀ z
    rw [projectionValue_cons, ih, fastTermZ_sound]
    simp only [blockLabel_eq, mul_assoc]

'''+s[end:]

def add_table(m):
 data=[tuple(map(int,x)) for x in re.findall(r'⟨⟨(\d+), (\d+), (\d+)⟩, (-?\d+)⟩',m[2])]
 coeff=[131072]*288
 for a,b,c,v in data:
  i=a+12*b+72*c
  assert 0<=a<12 and 0<=b<6 and 0<=c<4 and 0<=v+131072<262144 and coeff[i]==131072
  coeff[i]+=v
 packed=sum(x<<(18*i) for i,x in enumerate(coeff))
 return m[1]+'  0x'+format(packed,'x')+',\n'+m[2]+'⟩'

def fix_table(s):
 t,n=re.subn(r'(def table\d+ : JetTable := ⟨⟨[^\n]+\n[^\n]*\n)([^\n]*)⟩$',add_table,s,flags=re.M)
 assert n==10
 assert re.sub(r'^  0x[a-f0-9]+,\n','',t,flags=re.M)==s
 return t

if __name__=='__main__':
 import sys
 root=Path(sys.argv[1])/'Erdos931/Triple/Jets'
 files={'JetThirdFastCache':fix_cache,'JetThirdBlockCheck':fix_block}
 files.update({'JetThirdTablePart'+str(i):fix_table for i in range(17)})
 new={}
 for name,fn in files.items():
  path=root/(name+'.lean')
  s=path.read_text()
  new[path]=fn(s)
  assert [line for line in s.splitlines() if line.startswith('#print axioms')] == [
   line for line in new[path].splitlines() if line.startswith('#print axioms') and 'packedLookup_sound' not in line]
  assert 0<len(new[path].splitlines())<=10000
 for path,s in new.items():path.write_text(s)
