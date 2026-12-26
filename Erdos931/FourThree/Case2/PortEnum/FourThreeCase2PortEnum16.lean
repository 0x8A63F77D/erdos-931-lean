module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum16 : case2RowBlockCheck 16 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt16]
  decide +kernel
#print axioms case2Enum16

end Conjectures.Erdos.P931.FourThree
