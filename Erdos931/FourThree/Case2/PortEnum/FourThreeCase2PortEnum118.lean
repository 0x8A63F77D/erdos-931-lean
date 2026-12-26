module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum118 : case2RowBlockCheck 118 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt118]
  decide +kernel
#print axioms case2Enum118

end Conjectures.Erdos.P931.FourThree
