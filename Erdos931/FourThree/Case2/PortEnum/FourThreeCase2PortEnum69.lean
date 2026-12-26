module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum69 : case2RowBlockCheck 69 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt69]
  decide +kernel
#print axioms case2Enum69

end Conjectures.Erdos.P931.FourThree
