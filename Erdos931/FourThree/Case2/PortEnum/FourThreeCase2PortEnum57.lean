module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum57 : case2RowBlockCheck 57 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt57]
  decide +kernel
#print axioms case2Enum57

end Conjectures.Erdos.P931.FourThree
