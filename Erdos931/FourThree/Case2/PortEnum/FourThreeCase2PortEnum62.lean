module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum62 : case2RowBlockCheck 62 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt62]
  decide +kernel
#print axioms case2Enum62

end Conjectures.Erdos.P931.FourThree
