module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum28 : case3RowBlockCheck 28 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt28]
  decide +kernel
#print axioms case3Enum28

end Conjectures.Erdos.P931.FourThree
