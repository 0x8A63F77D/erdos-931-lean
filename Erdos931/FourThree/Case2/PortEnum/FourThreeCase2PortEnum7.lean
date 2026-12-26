module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum7 : case2RowBlockCheck 7 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt7]
  decide +kernel
#print axioms case2Enum7

end Conjectures.Erdos.P931.FourThree
