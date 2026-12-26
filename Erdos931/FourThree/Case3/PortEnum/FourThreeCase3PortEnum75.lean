module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum75 : case3RowBlockCheck 75 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt75]
  decide +kernel
#print axioms case3Enum75

end Conjectures.Erdos.P931.FourThree
