module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum66 : case2RowBlockCheck 66 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt66]
  decide +kernel
#print axioms case2Enum66

end Conjectures.Erdos.P931.FourThree
