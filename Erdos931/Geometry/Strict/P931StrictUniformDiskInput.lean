module
public import Erdos931.Geometry.Disks.P931StrictDiskComplete
public import Erdos931.Geometry.Strict.P931StrictLengthDispatch

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve

/-- The previously isolated universal disk input is now a theorem
of the actual normalized geometry. -/
theorem strictUniformDiskInput : StrictUniformDiskInput := by
  intro F G k l hl hlk hgeom
  exact strictInterior_smallPrimeDiskInequality F G k l hl hlk hgeom

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictUniformDiskInput
