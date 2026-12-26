module
public import Erdos931.Geometry.Interior.StrictInteriorPoleRatios
public import Erdos931.Geometry.Interior.StrictInteriorLongLate

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

/-- Actual normalized strict-interior maps in the long-late regime
cannot satisfy the small-prime degree lower bound. This leaves exactly
that independent degree bound as the input to the length exclusion. -/
theorem strictInterior_longLate_exclusion (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (hk : 25≤k) (hl : 10≤l)
    (hgeom : StrictInteriorGeometry F G k l)
    (hlarge : 4*(l-3)<F.M) : False := by
  classical
  have hk' : comparableCenterGrid k = strictAPLabels (K:=ℂ) k :=
    StrictInteriorGeometry.centeredLabels_eq k (by omega)
  have hl' : comparableCenterGrid l = strictAPLabels (K:=ℂ) l :=
    StrictInteriorGeometry.centeredLabels_eq l (by omega)
  have he := hgeom.exceptional_subset F G k l
  rw [hk',hl'] at he
  have hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1 :=
    (Finset.card_le_card he).trans (by simp)
  have hlo : ((k:ℤ)-1)*(F.M:ℤ)<(l:ℤ)*G.M := by
    have hh : (((k-1:ℕ):ℤ)*(F.M:ℤ))<(l:ℤ)*(G.M:ℤ) := by exact_mod_cast hgeom.lowerWindow
    rw [Nat.cast_sub (show 1≤k by omega),Nat.cast_one] at hh
    exact hh
  have hhi : ((l:ℤ)-1)*(G.M:ℤ)<(k:ℤ)*F.M := by
    have hh : (((l-1:ℕ):ℤ)*(G.M:ℤ))<(k:ℤ)*(F.M:ℤ) := by exact_mod_cast hgeom.upperWindow
    rw [Nat.cast_sub (show 1≤l by omega),Nat.cast_one] at hh
    exact hh
  exact strictCubic_longLate_exclusion k l F G hk hl hlo hhi hgeom.samePoles hj
    (hgeom.infinity_ratio F G k l) (hgeom.finite_ratio F G k l) hgeom.primitive hlarge

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_longLate_exclusion
