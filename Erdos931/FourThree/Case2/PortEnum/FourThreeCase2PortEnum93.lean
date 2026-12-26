module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum93 : case2RowBlockCheck 93 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt93]
  decide +kernel
#print axioms case2Enum93

end Conjectures.Erdos.P931.FourThree
