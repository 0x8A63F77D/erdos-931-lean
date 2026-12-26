module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum91 : case2RowBlockCheck 91 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt91]
  decide +kernel
#print axioms case2Enum91

end Conjectures.Erdos.P931.FourThree
