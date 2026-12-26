module
public import Erdos931.Geometry.Disks.P931StrictDiskBoundaryAdapter
public import Erdos931.Geometry.Disks.P931StrictDiskChargeAdapter
public import Erdos931.Geometry.Disks.StrictDiskSelectedWitness

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

/-- The actual small-prime disk inequality in the original strict
interior geometry. The residue valuation exists at every prime;
the selected boundary witness, finite disk grid, degree charge and
local comparison all use the actual normalized maps. No assumed
disk-tree, height comparison, Nagura or Sabatino input. -/
theorem strictInterior_smallPrimeDiskInequality
    (F G : InfinityPoleMap ℂ) (k l : ℕ) (hl : 3≤l) (_hlk : l≤k)
    (hgeom : StrictInteriorGeometry F G k l) :
    strictSmallPrimeDiskInequality k l F.M G.M := by
  classical
  intro p cp cq hp hp3 hpk hkclasses hlclasses hcq hcp hD hslopes
  obtain ⟨O,hchar,hac⟩ := strictDisk_exists_residue_field (K:=ℂ) p hp
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (IsLocalRing.ResidueField O) p := hchar
  let _ : IsAlgClosed (IsLocalRing.ResidueField O) := hac
  have H := hgeom.disk_lateBoundaryReject F G k l p cq O hp3 hlclasses hcq hD
  apply strictInterior_disk_charge F G k l p O hp hgeom H
  dsimp only
  intro ρ n hGlobal v hv
  obtain ⟨hP,hQ,hU,hV,hFP,hGP⟩ := strictDisk_originalAnchors_contains O F G
    (strictDiskCenteredLabels O k) (strictDiskCenteredLabels O l)
  exact strictDisk_selected_witness_actual O p k l cp hp3 hpk hl F G {0} hgeom.polesAtZero
    hgeom.samePoles (by simp)
    (fun a ha=>by
      rw [strictDisk_centeredLabel_set O k,strictDisk_centeredLabel_set O l]
      exact hgeom.outsideZero a (by simpa using ha))
    hkclasses hcp hslopes
    (strictDiskOriginalAnchors O F G (strictDiskCenteredLabels O k) (strictDiskCenteredLabels O l))
    hP hQ hU hV hFP hGP ρ n hGlobal v hv

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_smallPrimeDiskInequality
