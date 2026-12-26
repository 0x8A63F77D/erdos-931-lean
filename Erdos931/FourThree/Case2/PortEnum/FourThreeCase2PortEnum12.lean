module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum12 : case2RowBlockCheck 12 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt12]
  decide +kernel
#print axioms case2Enum12

end Conjectures.Erdos.P931.FourThree
