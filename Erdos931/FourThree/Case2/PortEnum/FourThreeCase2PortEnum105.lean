module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum105 : case2RowBlockCheck 105 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt105]
  decide +kernel
#print axioms case2Enum105

end Conjectures.Erdos.P931.FourThree
