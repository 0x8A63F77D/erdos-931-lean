module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum37 : case2RowBlockCheck 37 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt37]
  decide +kernel
#print axioms case2Enum37

end Conjectures.Erdos.P931.FourThree
