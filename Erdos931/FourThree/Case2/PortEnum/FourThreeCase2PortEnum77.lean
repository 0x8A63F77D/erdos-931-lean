module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum77 : case2RowBlockCheck 77 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt77]
  decide +kernel
#print axioms case2Enum77

end Conjectures.Erdos.P931.FourThree
