module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum112 : case2RowBlockCheck 112 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt112]
  decide +kernel
#print axioms case2Enum112

end Conjectures.Erdos.P931.FourThree
