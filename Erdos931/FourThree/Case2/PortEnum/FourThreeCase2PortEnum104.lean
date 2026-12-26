module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum104 : case2RowBlockCheck 104 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt104]
  decide +kernel
#print axioms case2Enum104

end Conjectures.Erdos.P931.FourThree
