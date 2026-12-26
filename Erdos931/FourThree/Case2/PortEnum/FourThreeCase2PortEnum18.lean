module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum18 : case2RowBlockCheck 18 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt18]
  decide +kernel
#print axioms case2Enum18

end Conjectures.Erdos.P931.FourThree
