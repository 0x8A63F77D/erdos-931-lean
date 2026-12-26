module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum42 : case2RowBlockCheck 42 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt42]
  decide +kernel
#print axioms case2Enum42

end Conjectures.Erdos.P931.FourThree
