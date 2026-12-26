module
public import Conjectures.Erdos.P931.JetThirdCoverage
public import Conjectures.Erdos.P931.JetThirdFastCache

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore

theorem localBlocksMax :
    localTypes.all (fun t => (localBlocks t).all (fun ab =>
      decide (t.blockHeight ab.1 ab.2 ≤ 12))) = true := by decide +kernel

theorem localRowData (r : LocalRow) (hr : r ∈ localRows) :
    r.t ∈ localTypes ∧ r.z ∈ weightedCoords 12 := by
  unfold localRows at hr
  obtain ⟨t,ht,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨ab,hab,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hr
  have hmax : t.blockHeight ab.1 ab.2 ≤ 12 :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp localBlocksMax t ht) ab hab)
  refine ⟨ht,weightedCoords_complete 12 z ?_⟩
  have hwt := weightedCoords_sound _ z hz
  omega

def fastRowValue (gs : List CachedZGroup) (r : LocalRow) : ℤ :=
  fastRowZ gs r.t.i r.t.j r.t.p12 r.t.r12 r.a₀ r.b₀ r.z

def fastCheckRows (gs : List CachedZGroup) (start n : ℕ) : Bool :=
  rangeCheck (fun i => decide (fastRowValue gs (localRowAt i) = 0)) start n

theorem fastCheckRows_join (gs : List CachedZGroup) (s n m : ℕ)
    (h₁ : fastCheckRows gs s n = true)
    (h₂ : fastCheckRows gs (s+n) m = true) :
    fastCheckRows gs s (n+m) = true :=
  rangeCheck_join _ s n m h₁ h₂

theorem fastCheckRows_all_sound (gs : List CachedZGroup)
    (hgs : gs.all cachedGroupValid = true)
    (hc : fastCheckRows gs 0 3420 = true) (r : LocalRow) (hr : r ∈ localRows) :
    rowValue (gs.map CachedZGroup.source) r = 0 := by
  obtain ⟨i,hi,he⟩ := localRowAt_mem r hr
  rw [localRows_count] at hi
  have hh := rangeCheck_sound (fun i => decide (fastRowValue gs (localRowAt i) = 0)) 0 3420 hc i hi
  simp only [zero_add, he] at hh
  have hfast := of_decide_eq_true hh
  unfold fastRowValue at hfast
  rw [fastRow_eq gs hgs r.t.i r.t.j r.t.p12 r.t.r12 r.a₀ r.b₀ r.z (localRowData r hr).2] at hfast
  exact hfast

theorem allTaylor_fast (gs : List CachedZGroup)
    (hgs : gs.all cachedGroupValid = true)
    (hweight : ∀ g ∈ gs.map CachedZGroup.source,
      g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19)
    (hc : fastCheckRows gs 0 3420 = true)
    (t : TaylorType) (a₀ b₀ : ℕ) (z : Coord)
    (hi : t.i ≤ 1) (hj : t.j ≤ 1) (hx : 0 < t.x) (hy : 0 < t.y)
    (hh : 0 < t.threshold) (hz : z.a+2*z.b+3*z.c < t.blockHeight a₀ b₀) :
    coeff3 (coeff2 (fullExpansion ((gs.map CachedZGroup.source).map ZJetGroup.toQ)
      t.i t.j t.p t.r) a₀ b₀) z.a z.b z.c = 0 := by
  have ht := localTypes_complete t hi hj hx hy hh
  have hscale := scaledTypes t ht
  have hrow := fastCheckRows_all_sound gs hgs hc ⟨t,a₀,b₀,z⟩
    (localRows_complete t a₀ b₀ z hi hj hx hy hh hz)
  have hs := exactRowZ_sound (gs.map CachedZGroup.source) t.i t.j t.p12 t.r12 t.p t.r
    hscale.1 hscale.2 hweight a₀ b₀ z hrow
  push_cast at hs
  exact hs

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.fastCheckRows_join
#print axioms Conjectures.Erdos.P931.JetThirdCore.allTaylor_fast
