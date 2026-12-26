module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum51 : case2RowBlockCheck 51 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt51]
  decide +kernel
#print axioms case2Enum51

end Conjectures.Erdos.P931.FourThree
