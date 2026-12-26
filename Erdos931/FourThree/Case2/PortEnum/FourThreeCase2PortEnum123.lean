module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum123 : case2RowBlockCheck 123 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt123]
  decide +kernel
#print axioms case2Enum123

end Conjectures.Erdos.P931.FourThree
