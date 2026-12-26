module
public import Conjectures.Erdos.P931.JetThirdSparse

/-!
# Exact local types and shared jet cache tests for two triples.
A measured test of a subset of cache columns is not the rank
of either local interpolation matrix.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore

def jetExponents : List JetExp :=
  ((List.range 20).flatMap (fun k =>
    (List.range 2).flatMap (fun ell =>
      (List.range 4).flatMap (fun m =>
        (List.range 4).map (fun u => ⟨k,ell,m,u⟩))))).filter
      (fun e => decide (e.k+3*e.ell+5*e.m+5*e.u ≤ 19))

theorem jetExponents_count : jetExponents.length = 170 := by decide +kernel

theorem jetExponents_complete (e : JetExp)
    (h : e.k+3*e.ell+5*e.m+5*e.u ≤ 19) (hl : e.ell ≤ 1) :
    e ∈ jetExponents := by
  rcases e with ⟨k,ell,m,u⟩
  change k+3*ell+5*m+5*u ≤ 19 at h
  change ell ≤ 1 at hl
  unfold jetExponents
  apply List.mem_filter.mpr
  refine ⟨?_, by simp [h]⟩
  exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (by omega),
    List.mem_flatMap.mpr ⟨ell,List.mem_range.mpr (by omega),
      List.mem_flatMap.mpr ⟨m,List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨u,List.mem_range.mpr (by omega),rfl⟩⟩⟩⟩

/-- The factor 12^19 suffices for the residue weight of every
admissible jet monomial. -/
theorem scaleExponentBound (e : JetExp)
    (h : e.k+3*e.ell+5*e.m+5*e.u ≤ 19) :
    e.leadingExponent+e.residueExponent ≤ 19 := by
  unfold JetExp.leadingExponent JetExp.residueExponent
  omega

structure TaylorType where
  i : ℕ
  j : ℕ
  x : ℕ
  y : ℕ
  deriving DecidableEq, Repr

def TaylorType.p (t : TaylorType) : ℚ := (3*(t.i : ℚ)-1)/t.x
def TaylorType.r (t : TaylorType) : ℚ := t.p*t.y/(3*(t.j : ℚ)-1)
def TaylorType.threshold (t : TaylorType) : ℤ :=
  21 - (if t.r = 1 then 2 else 0) -
    (6-(t.i : ℤ))*(t.x : ℤ) - (4-(t.j : ℤ))*(t.y : ℤ)

def TaylorType.blockHeight (t : TaylorType) (a₀ b₀ : ℕ) : ℕ :=
  (t.threshold - ((2-(t.i : ℤ))*(t.x : ℤ))*(a₀ : ℤ) -
    ((2-(t.j : ℤ))*(t.y : ℤ))*(b₀ : ℤ)).toNat

structure Coord where
  a : ℕ
  b : ℕ
  c : ℕ
  deriving Repr, DecidableEq

def weightedCoords (h : ℕ) : List Coord :=
  (List.range h).flatMap (fun c =>
    (List.range h).flatMap (fun b =>
      (List.range (h-2*b-3*c)).map (fun a => ⟨a,b,c⟩)))

/-- The actual finite types in the triple formula, including the
unreduced pair (2,2) in three types. -/
def localTypes : List TaylorType :=
  ((List.range 2).flatMap (fun i =>
    (List.range 2).flatMap (fun j =>
      (List.range 3).flatMap (fun x =>
        (List.range 5).map (fun y => ⟨i,j,x+1,y+1⟩))))).filter
      (fun t => decide (0 < t.threshold))

def localBlocks (t : TaylorType) : List (ℕ × ℕ) :=
  let h := t.threshold.toNat
  ((List.range h).flatMap (fun a₀ =>
    (List.range h).map (fun b₀ => (a₀,b₀)))).filter
      (fun ab => decide (0 < t.blockHeight ab.1 ab.2))

theorem localCounts :
    localTypes.length = 25 ∧
    (localTypes.map (fun t => (localBlocks t).length)).sum = 312 ∧
    (localTypes.map (fun t => ((localBlocks t).map (fun ab =>
      (weightedCoords (t.blockHeight ab.1 ab.2)).length)).sum)).sum = 3420 := by
  decide +kernel

structure Entry where
  coordinate : Coord
  value : ℤ
  deriving Repr, DecidableEq

def cachedEntry (e : JetExp) (cache : List JetMonomial) (p12 r12 : ℤ)
    (z : Coord) : ℤ :=
  clearedJetScale e p12 r12 * shiftedSparseCoeff e.k z.a z.b z.c cache

/-- Every cached entry is literally the scaled jet part of
the factorized row; X/Y binomial factors are the separate exact contraction. -/
theorem cachedEntry_sound (e : JetExp) (ms : List JetMonomial)
    (hc : ms = compactTail e) (p12 r12 : ℤ) (p r : ℚ)
    (hp : (p12 : ℚ) = 12*p) (hr : (r12 : ℚ) = 12*r)
    (h : e.leadingExponent+e.residueExponent ≤ 19) (z : Coord) :
    (cachedEntry e ms p12 r12 z : ℚ) =
      12^19 * jetScale e p r * coeff3 (jetPoly e) z.a z.b z.c := by
  unfold cachedEntry
  push_cast
  rw [clearedJetScale_sound e p12 r12 p r hp hr h, cachedTail_coeff_sound e ms hc]

/-- Keep the coordinates as well as the nonzero entries: this is
an exact sparse list, not a digest. -/
def cachedRows (e : JetExp) (cache : List JetMonomial)
    (p12 r12 : ℤ) (h : ℕ) : List Entry :=
  (weightedCoords h).filterMap (fun z =>
    let v := cachedEntry e cache p12 r12 z
    if v = 0 then none else some ⟨z,v⟩)

end Conjectures.Erdos.P931.JetThirdCore

#print axioms Conjectures.Erdos.P931.JetThirdCore.jetExponents_complete
#print axioms Conjectures.Erdos.P931.JetThirdCore.localCounts
#print axioms Conjectures.Erdos.P931.JetThirdCore.cachedEntry_sound
