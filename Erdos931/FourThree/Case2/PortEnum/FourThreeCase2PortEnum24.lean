module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum24 : case2RowBlockCheck 24 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt24]
  decide +kernel
#print axioms case2Enum24

end Conjectures.Erdos.P931.FourThree
