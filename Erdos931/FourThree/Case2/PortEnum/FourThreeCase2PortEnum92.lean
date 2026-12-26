module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum92 : case2RowBlockCheck 92 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt92]
  decide +kernel
#print axioms case2Enum92

end Conjectures.Erdos.P931.FourThree
