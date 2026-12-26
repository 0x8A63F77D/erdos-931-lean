module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum70 : case2RowBlockCheck 70 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt70]
  decide +kernel
#print axioms case2Enum70

end Conjectures.Erdos.P931.FourThree
