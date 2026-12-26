module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum125 : case2RowBlockCheck 125 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt125]
  decide +kernel
#print axioms case2Enum125

end Conjectures.Erdos.P931.FourThree
