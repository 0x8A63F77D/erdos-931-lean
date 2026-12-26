module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum80 : case2RowBlockCheck 80 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt80]
  decide +kernel
#print axioms case2Enum80

end Conjectures.Erdos.P931.FourThree
