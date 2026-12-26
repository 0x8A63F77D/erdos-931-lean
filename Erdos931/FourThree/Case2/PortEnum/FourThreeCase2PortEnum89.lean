module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum89 : case2RowBlockCheck 89 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt89]
  decide +kernel
#print axioms case2Enum89

end Conjectures.Erdos.P931.FourThree
