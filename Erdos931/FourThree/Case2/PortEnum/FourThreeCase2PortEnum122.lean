module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum122 : case2RowBlockCheck 122 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt122]
  decide +kernel
#print axioms case2Enum122

end Conjectures.Erdos.P931.FourThree
