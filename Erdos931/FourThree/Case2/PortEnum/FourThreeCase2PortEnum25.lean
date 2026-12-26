module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum25 : case2RowBlockCheck 25 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt25]
  decide +kernel
#print axioms case2Enum25

end Conjectures.Erdos.P931.FourThree
