module
public import Erdos931.Triple.Jets.JetThirdFastCoverage

/-!
Local block checks share a label contraction. Each integer check is
one small window of the true weighted Taylor coordinates. A Boolean
window theorem is composed by proof, rather than re-evaluated.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore

/-- Small natural multipliers for the two centered labels. -/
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

def blockCoordAt (t : TaylorType) (a₀ b₀ i : ℕ) : Coord :=
  (weightedCoords (t.blockHeight a₀ b₀))[i]?.getD ⟨0,0,0⟩

def blockSlice (gs : List CachedZGroup) (t : TaylorType) (a₀ b₀ start n : ℕ) : Bool :=
  let ps := blockProjection gs t a₀ b₀
  rangeCheck (fun i => decide (projectionValue ps (blockCoordAt t a₀ b₀ i) = 0)) start n

theorem blockSlice_join (gs : List CachedZGroup) (t : TaylorType) (a₀ b₀ s n m : ℕ)
    (h₁ : blockSlice gs t a₀ b₀ s n = true)
    (h₂ : blockSlice gs t a₀ b₀ (s+n) m = true) :
    blockSlice gs t a₀ b₀ s (n+m) = true :=
  rangeCheck_join (fun i => decide (projectionValue (blockProjection gs t a₀ b₀) (blockCoordAt t a₀ b₀ i) = 0)) s n m h₁ h₂

def blockCheck (gs : List CachedZGroup) (t : TaylorType) (a₀ b₀ : ℕ) : Bool :=
  blockSlice gs t a₀ b₀ 0 (weightedCoords (t.blockHeight a₀ b₀)).length

theorem blockCheck_of_slice (gs : List CachedZGroup) (t : TaylorType) (a₀ b₀ n : ℕ)
    (hlen : (weightedCoords (t.blockHeight a₀ b₀)).length = n)
    (h : blockSlice gs t a₀ b₀ 0 n = true) :
    blockCheck gs t a₀ b₀ = true := by
  unfold blockCheck
  rw [hlen]
  exact h

theorem blockCheck_sound (gs : List CachedZGroup) (t : TaylorType) (a₀ b₀ : ℕ)
    (h : blockCheck gs t a₀ b₀ = true) (z : Coord)
    (hz : z ∈ weightedCoords (t.blockHeight a₀ b₀)) :
    fastRowZ gs t.i t.j t.p12 t.r12 a₀ b₀ z = 0 := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hz
  have hAt : blockCoordAt t a₀ b₀ i = z := by
    unfold blockCoordAt
    rw [List.getElem?_eq_getElem hi]
    exact he
  have hh := rangeCheck_sound
    (fun j => decide (projectionValue (blockProjection gs t a₀ b₀)
      (blockCoordAt t a₀ b₀ j) = 0)) 0
    (weightedCoords (t.blockHeight a₀ b₀)).length h i hi
  simp only [zero_add, hAt] at hh
  rw [← proj_eq_fast gs t a₀ b₀ z]
  exact of_decide_eq_true hh

def typeCheck (gs : List CachedZGroup) (t : TaylorType) : Bool :=
  (localBlocks t).all (fun ab => blockCheck gs t ab.1 ab.2)

def allBlocksCheck (gs : List CachedZGroup) : Bool :=
  localTypes.all (fun t => typeCheck gs t)

theorem allTaylor_blocks (gs : List CachedZGroup)
    (hgs : gs.all cachedGroupValid = true)
    (hweight : ∀ g ∈ gs.map CachedZGroup.source,
      g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19)
    (hc : allBlocksCheck gs = true)
    (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) (hz : z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀) :
    coeff3 (coeff2 (fullExpansion ((gs.map CachedZGroup.source).map ZJetGroup.toQ)
      t.i t.j t.p t.r) a₀ b₀) z.a z.b z.c = 0 := by
  have ht := localTypes_complete t hi hj hx hy hh
  have hscale := scaledTypes t ht
  have hab := localBlocks_complete t a₀ b₀ hi hj hx hy (by omega)
  have hz' := weightedCoords_complete _ z hz
  have htc := List.all_eq_true.mp hc t ht
  have hbc := List.all_eq_true.mp htc (a₀,b₀) hab
  have hfast := blockCheck_sound gs t a₀ b₀ hbc z hz'
  have hmax : t.blockHeight a₀ b₀ ≤ 12 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp localBlocksMax t ht) (a₀,b₀) hab)
  have hz12 := weightedCoords_complete 12 z (by omega)
  rw [fastRow_eq gs hgs t.i t.j t.p12 t.r12 a₀ b₀ z hz12] at hfast
  have hs := exactRowZ_sound (gs.map CachedZGroup.source) t.i t.j t.p12 t.r12 t.p t.r
    hscale.1 hscale.2 hweight a₀ b₀ z hfast
  push_cast at hs
  exact hs

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.proj_eq_fast
#print axioms Conjectures.Erdos.P931.JetThirdCore.blockSlice_join
#print axioms Conjectures.Erdos.P931.JetThirdCore.allTaylor_blocks
