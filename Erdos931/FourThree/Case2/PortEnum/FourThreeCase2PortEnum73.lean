module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum73 : case2RowBlockCheck 73 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt73]
  decide +kernel
#print axioms case2Enum73

end Conjectures.Erdos.P931.FourThree
