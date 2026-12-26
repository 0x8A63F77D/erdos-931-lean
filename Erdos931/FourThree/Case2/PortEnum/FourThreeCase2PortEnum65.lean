module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum65 : case2RowBlockCheck 65 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt65]
  decide +kernel
#print axioms case2Enum65

end Conjectures.Erdos.P931.FourThree
