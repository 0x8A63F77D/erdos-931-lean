module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum103 : case2RowBlockCheck 103 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt103]
  decide +kernel
#print axioms case2Enum103

end Conjectures.Erdos.P931.FourThree
