module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum50 : case2RowBlockCheck 50 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt50]
  decide +kernel
#print axioms case2Enum50

end Conjectures.Erdos.P931.FourThree
