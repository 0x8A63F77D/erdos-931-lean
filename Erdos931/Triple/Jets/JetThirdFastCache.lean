module
public import Erdos931.Triple.Jets.JetThirdWitnessCore

/-!
A single exact sparse Taylor table can be shared by all slope
witnesses and all residue scales. The table is checked against
the literal polynomial coefficients. It is not a hash.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore

def rawSparseRows (e : JetExp) (tail : List JetMonomial) : List Entry :=
  (weightedCoords 12).filterMap (fun z =>
    let v := shiftedSparseCoeff e.k z.a z.b z.c tail
    if v = 0 then none else some ⟨z,v⟩)

def lookupEntry : List Entry → Coord → ℤ
  | [], _ => 0
  | x::xs, z => if x.coordinate = z then x.value else lookupEntry xs z

theorem lookup_sparse_map (cs : List Coord) (f : Coord → ℤ) (z : Coord) :
    lookupEntry (cs.filterMap (fun a =>
      if f a = 0 then none else some ⟨a,f a⟩)) z =
      if z ∈ cs then f z else 0 := by
  induction cs with
  | nil => simp [lookupEntry]
  | cons a cs ih =>
    by_cases h0 : f a = 0
    · simp only [List.filterMap_cons, h0, ite_true]
      rw [ih]
      by_cases hz : a = z
      · subst a
        simp [h0]
      · simp [Ne.symm hz]
    · simp only [List.filterMap_cons, h0, ite_false, lookupEntry]
      by_cases hz : a = z
      · subst a
        simp
      · simp [hz, Ne.symm hz, ih]

structure JetTable where
  exponent : JetExp
  tail : List JetMonomial
  packed : ℕ
  rows : List Entry
  deriving Repr

/-- A cached signed 18-bit value. The origin of each slot is 2^17.
The complete table is checked against the sparse list on every coordinate
used below. No injectivity or size assumption is needed. -/
def packedEntry (packed : ℕ) (z : Coord) : ℤ :=
  (((packed >>> (18 * (z.a + 12*z.b + 72*z.c))) % 262144 : ℕ) : ℤ) - 131072

def tableValid (t : JetTable) : Bool :=
  decide (t.tail = compactTail t.exponent) &&
    decide (t.rows = rawSparseRows t.exponent t.tail) &&
    (weightedCoords 12).all (fun z => decide (packedEntry t.packed z = lookupEntry t.rows z))

theorem tableLookup_sound (t : JetTable) (h : tableValid t = true)
    (z : Coord) (hz : z ∈ weightedCoords 12) :
    lookupEntry t.rows z =
      shiftedSparseCoeff t.exponent.k z.a z.b z.c (compactTail t.exponent) := by
  unfold tableValid at h
  have hh := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1
  rw [of_decide_eq_true hh.2]
  unfold rawSparseRows
  rw [lookup_sparse_map, ite_eq_left hz, of_decide_eq_true hh.1]

theorem packedLookup_sound (t : JetTable) (h : tableValid t = true)
    (z : Coord) (hz : z ∈ weightedCoords 12) :
    packedEntry t.packed z =
      shiftedSparseCoeff t.exponent.k z.a z.b z.c (compactTail t.exponent) := by
  have hp := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 z hz
  exact (of_decide_eq_true hp).trans (tableLookup_sound t h z hz)

structure CachedZGroup where
  source : ZJetGroup
  table : JetTable
  deriving Repr

def cachedGroupValid (g : CachedZGroup) : Bool :=
  decide (g.table.exponent = g.source.exponent) && tableValid g.table

/-- Collapse the centered-label binomial factor without materializing
zero products at X=0 or Y=0. The fallback also handles every integer
label, so the optimization does not weaken the semantics. -/
def labelFactorFast (i : ℤ) (a u : ℕ) : ℤ :=
  if i = 0 then if a = u then 1 else 0
  else if i = 1 then a.choose u else (a.choose u : ℤ)*i^(a-u)

theorem labelFactorFast_sound (i : ℤ) (a u : ℕ) :
    labelFactorFast i a u = (a.choose u : ℤ)*i^(a-u) := by
  unfold labelFactorFast
  by_cases hi : i = 0
  · subst i
    rw [ite_eq_left rfl]
    by_cases h : a = u
    · subst a
      simp
    · rw [ite_eq_right h]
      by_cases hlt : a < u
      · rw [Nat.choose_eq_zero_of_lt hlt]
        simp
      · have hn : a-u ≠ 0 := by omega
        rw [zero_pow hn, mul_zero]
  · rw [ite_eq_right hi]
    by_cases h : i = 1
    · subst i
      simp
    · rw [ite_eq_right h]

def labelCoeffZFast (t : ZXYTerm) (i j : ℤ) (a₀ b₀ : ℕ) : ℤ :=
  let a := labelFactorFast i t.a a₀
  let b := labelFactorFast j t.b b₀
  if a = 0 ∨ b = 0 then 0 else t.coefficient*a*b

theorem labelCoeffZFast_sound (t : ZXYTerm) (i j : ℤ) (a₀ b₀ : ℕ) :
    labelCoeffZFast t i j a₀ b₀ = labelCoeffZ t i j a₀ b₀ := by
  unfold labelCoeffZFast labelCoeffZ
  simp only [labelFactorFast_sound]
  split_ifs with h
  · rcases h with ha | hb
    · calc
        0 = t.coefficient * ((t.a.choose a₀ : ℤ)*i^(t.a-a₀)) *
            ((t.b.choose b₀ : ℤ)*j^(t.b-b₀)) := by simp [ha]
        _ = _ := by ring
    · calc
        0 = t.coefficient * ((t.a.choose a₀ : ℤ)*i^(t.a-a₀)) *
            ((t.b.choose b₀ : ℤ)*j^(t.b-b₀)) := by simp [hb]
        _ = _ := by ring
  · ring

def labelBlockZFast (ts : List ZXYTerm) (i j : ℤ) (a₀ b₀ : ℕ) : ℤ :=
  (ts.map (fun t => labelCoeffZFast t i j a₀ b₀)).sum

theorem labelBlockZFast_sound (ts : List ZXYTerm) (i j : ℤ) (a₀ b₀ : ℕ) :
    labelBlockZFast ts i j a₀ b₀ = labelBlockZ ts i j a₀ b₀ := by
  simp only [labelBlockZFast,labelBlockZ,labelCoeffZFast_sound]

def fastTermZ (g : CachedZGroup) (i j p12 r12 : ℤ)
    (a₀ b₀ : ℕ) (z : Coord) : ℤ :=
  let v := packedEntry g.table.packed z
  if v = 0 then 0 else
    labelBlockZFast g.source.terms i j a₀ b₀ * (clearedJetScale g.source.exponent p12 r12*v)

theorem fastTermZ_sound (g : CachedZGroup) (i j p12 r12 : ℤ)
    (a₀ b₀ : ℕ) (z : Coord) :
    fastTermZ g i j p12 r12 a₀ b₀ z =
    labelBlockZ g.source.terms i j a₀ b₀ *
      (clearedJetScale g.source.exponent p12 r12*packedEntry g.table.packed z) := by
  unfold fastTermZ
  simp only [labelBlockZFast_sound]
  split_ifs with h
  · simp [h]
  · rfl

def fastRowZ (gs : List CachedZGroup) (i j p12 r12 : ℤ)
    (a₀ b₀ : ℕ) (z : Coord) : ℤ :=
  (gs.map (fun g => fastTermZ g i j p12 r12 a₀ b₀ z)).sum

/-- A cached check uses the identical source polynomial as exactRowZ.
All cache entries are independently justified. -/
theorem fastRow_eq (gs : List CachedZGroup)
    (hgs : gs.all cachedGroupValid = true)
    (i j p12 r12 : ℤ) (a₀ b₀ : ℕ) (z : Coord) (hz : z ∈ weightedCoords 12) :
    fastRowZ gs i j p12 r12 a₀ b₀ z =
      exactRowZ (gs.map CachedZGroup.source) i j p12 r12 a₀ b₀ z := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hg := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hgs g (by simp))
    have ht : gs.all cachedGroupValid = true := List.all_eq_true.mpr
      (fun f hf => List.all_eq_true.mp hgs f (by simp [hf]))
    have gh : g.table.exponent = g.source.exponent := of_decide_eq_true hg.1
    have hlookup := packedLookup_sound g.table hg.2 z hz
    rw [gh] at hlookup
    change fastTermZ g i j p12 r12 a₀ b₀ z +
        fastRowZ gs i j p12 r12 a₀ b₀ z =
      labelBlockZ g.source.terms i j a₀ b₀ *
        cachedEntry g.source.exponent (compactTail g.source.exponent) p12 r12 z +
        exactRowZ (gs.map CachedZGroup.source) i j p12 r12 a₀ b₀ z
    rw [fastTermZ_sound, hlookup, ih ht]
    rfl

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.lookup_sparse_map
#print axioms Conjectures.Erdos.P931.JetThirdCore.tableLookup_sound
#print axioms Conjectures.Erdos.P931.JetThirdCore.packedLookup_sound
#print axioms Conjectures.Erdos.P931.JetThirdCore.fastRow_eq
