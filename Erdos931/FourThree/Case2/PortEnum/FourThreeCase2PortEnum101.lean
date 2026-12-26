module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum101 : case2RowBlockCheck 101 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt101]
  decide +kernel
#print axioms case2Enum101

end Conjectures.Erdos.P931.FourThree
