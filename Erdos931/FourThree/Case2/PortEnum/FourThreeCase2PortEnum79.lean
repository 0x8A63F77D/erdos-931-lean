module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum79 : case2RowBlockCheck 79 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt79]
  decide +kernel
#print axioms case2Enum79

end Conjectures.Erdos.P931.FourThree
