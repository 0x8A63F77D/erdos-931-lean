module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum68 : case2RowBlockCheck 68 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt68]
  decide +kernel
#print axioms case2Enum68

end Conjectures.Erdos.P931.FourThree
