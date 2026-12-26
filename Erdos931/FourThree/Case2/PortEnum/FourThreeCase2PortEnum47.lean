module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum47 : case2RowBlockCheck 47 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt47]
  decide +kernel
#print axioms case2Enum47

end Conjectures.Erdos.P931.FourThree
