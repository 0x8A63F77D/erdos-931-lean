module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum17 : case3RowBlockCheck 17 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt17]
  decide +kernel
#print axioms case3Enum17

end Conjectures.Erdos.P931.FourThree
