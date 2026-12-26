module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum124 : case2RowBlockCheck 124 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt124]
  decide +kernel
#print axioms case2Enum124

end Conjectures.Erdos.P931.FourThree
