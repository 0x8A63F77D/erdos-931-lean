module
public import Conjectures.Erdos.P931.IntegerHundredAcrossFields
public import Conjectures.Erdos.P931.IntegerTenCovered

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerCenteredDispatch

theorem knownHundredCovered : KnownHundred := by
  intro k l d hm F G hF hG hj hD
  exact verifiedHundredAcrossFields k l d hm ℂ F G hF hG hj hD

theorem integerFamilyCovered : P931.UpstreamCurve.OrdinaryIntegerTheoremFamily :=
  directIntegerTheoremFamily knownHundredCovered pendingTenCovered

end Conjectures.Erdos.P931.IntegerCenteredDispatch
#print axioms Conjectures.Erdos.P931.IntegerCenteredDispatch.knownHundredCovered
#print axioms Conjectures.Erdos.P931.IntegerCenteredDispatch.integerFamilyCovered
