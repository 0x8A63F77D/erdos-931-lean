module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum102 : case2RowBlockCheck 102 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt102]
  decide +kernel
#print axioms case2Enum102

end Conjectures.Erdos.P931.FourThree
