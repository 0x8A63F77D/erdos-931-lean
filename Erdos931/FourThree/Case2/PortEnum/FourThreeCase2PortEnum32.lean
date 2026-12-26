module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum32 : case2RowBlockCheck 32 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt32]
  decide +kernel
#print axioms case2Enum32

end Conjectures.Erdos.P931.FourThree
