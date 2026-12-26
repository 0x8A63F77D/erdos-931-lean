module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum116 : case3RowBlockCheck 116 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt116]
  decide +kernel
#print axioms case3Enum116

end Conjectures.Erdos.P931.FourThree
