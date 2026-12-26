module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum71 : case3RowBlockCheck 71 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt71]
  decide +kernel
#print axioms case3Enum71

end Conjectures.Erdos.P931.FourThree
