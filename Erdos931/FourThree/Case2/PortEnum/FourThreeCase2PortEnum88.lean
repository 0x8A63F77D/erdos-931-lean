module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum88 : case2RowBlockCheck 88 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt88]
  decide +kernel
#print axioms case2Enum88

end Conjectures.Erdos.P931.FourThree
