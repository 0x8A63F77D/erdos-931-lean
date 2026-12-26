module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum71 : case2RowBlockCheck 71 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt71]
  decide +kernel
#print axioms case2Enum71

end Conjectures.Erdos.P931.FourThree
