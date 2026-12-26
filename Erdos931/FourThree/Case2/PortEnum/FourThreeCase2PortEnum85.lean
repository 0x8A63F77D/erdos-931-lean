module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum85 : case2RowBlockCheck 85 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt85]
  decide +kernel
#print axioms case2Enum85

end Conjectures.Erdos.P931.FourThree
