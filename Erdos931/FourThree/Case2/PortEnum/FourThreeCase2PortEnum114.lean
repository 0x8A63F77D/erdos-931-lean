module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum114 : case2RowBlockCheck 114 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt114]
  decide +kernel
#print axioms case2Enum114

end Conjectures.Erdos.P931.FourThree
