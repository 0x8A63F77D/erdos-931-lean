module
public import Erdos931.Geometry.Disks.P931StrictDiskAnchorAdapter
public import Erdos931.Geometry.Disks.StrictDiskBoundaryRejection

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

/-- Actual normalized geometry supplies the exceptional set and its
size, shared marked fibers, and common finite poles for the local
late-side boundary rejection. -/
theorem StrictInteriorGeometry.disk_lateBoundaryReject
    (F G : InfinityPoleMap ℂ) (k l p cq : ℕ) (hgeom : StrictInteriorGeometry F G k l)
    (O : ValuationSubring ℂ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    (hp : 3≤p) (hclasses : strictThreeSmallClasses l p cq)
    (hcq : p*cq<k) (hD : G.M<p*p) :
    StrictDiskLateBoundaryReject O F.map.num F.map.denom G.map.num G.map.denom := by
  classical
  apply strictDisk_lateBoundaryReject_actual O p k l cq hp F G {0} ?_ (by simp) ?_ hclasses hcq hD
  · rw [←hgeom.samePoles]
    exact hgeom.polesAtZero
  · intro a ha
    rw [strictDisk_centeredLabel_set O k,strictDisk_centeredLabel_set O l]
    exact hgeom.outsideZero a (by simpa using ha)

/-- Actual early-side prime-to-p boundary rejection on the same
normalized marked geometry, no assumed local sharing. -/
theorem StrictInteriorGeometry.disk_earlyBoundaryReject
    (F G : InfinityPoleMap ℂ) (k l p cp : ℕ) (hgeom : StrictInteriorGeometry F G k l)
    (O : ValuationSubring ℂ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    (hp : 3≤p) (hclasses : strictThreeSmallClasses k p cp) (hcp : cp<l)
    (x τ c : ℂ) (hτ : τ≠0) (hc : c≠0)
    (U V : O[X])
    (hU : U.map O.subtype=Polynomial.C c*(F.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hV : V.map O.subtype=Polynomial.C c*(F.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hUr : U.map (IsLocalRing.residue O)≠0) (hVr : V.map (IsLocalRing.residue O)≠0)
    (f : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (U.map (IsLocalRing.residue O)) /
      algebraMap _ _ (V.map (IsLocalRing.residue O)))
    (hd : 0<max f.num.natDegree f.denom.natDegree)
    (hprime : ¬p∣max f.num.natDegree f.denom.natDegree) :
    strictDiskGaussRat O x (O.valuation τ) G.map.num G.map.denom≤1 := by
  classical
  apply strictDisk_earlyBoundaryReject_actual O p k l cp hp F G {0}
    hgeom.polesAtZero (by simp) ?_ hclasses hcp x τ c hτ hc U V hU hV hUr hVr f hf hd hprime
  intro a ha
  rw [strictDisk_centeredLabel_set O k,strictDisk_centeredLabel_set O l]
  exact hgeom.outsideZero a (by simpa using ha)

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.StrictInteriorGeometry.disk_lateBoundaryReject
#print axioms P931.UpstreamCurve.StrictInteriorGeometry.disk_earlyBoundaryReject
