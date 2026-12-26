module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum13 : case2RowBlockCheck 13 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt13]
  decide +kernel
#print axioms case2Enum13

end Conjectures.Erdos.P931.FourThree
