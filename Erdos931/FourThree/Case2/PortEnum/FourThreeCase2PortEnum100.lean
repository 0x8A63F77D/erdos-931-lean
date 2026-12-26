module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum100 : case2RowBlockCheck 100 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt100]
  decide +kernel
#print axioms case2Enum100

end Conjectures.Erdos.P931.FourThree
