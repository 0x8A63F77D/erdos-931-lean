module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum84 : case2RowBlockCheck 84 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt84]
  decide +kernel
#print axioms case2Enum84

end Conjectures.Erdos.P931.FourThree
