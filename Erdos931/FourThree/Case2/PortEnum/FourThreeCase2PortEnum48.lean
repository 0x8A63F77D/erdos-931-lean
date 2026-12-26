module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum48 : case2RowBlockCheck 48 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt48]
  decide +kernel
#print axioms case2Enum48

end Conjectures.Erdos.P931.FourThree
