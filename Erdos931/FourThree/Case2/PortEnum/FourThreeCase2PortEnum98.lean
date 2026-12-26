module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum98 : case2RowBlockCheck 98 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt98]
  decide +kernel
#print axioms case2Enum98

end Conjectures.Erdos.P931.FourThree
