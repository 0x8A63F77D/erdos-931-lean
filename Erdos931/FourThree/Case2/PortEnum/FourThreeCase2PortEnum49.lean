module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum49 : case2RowBlockCheck 49 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt49]
  decide +kernel
#print axioms case2Enum49

end Conjectures.Erdos.P931.FourThree
