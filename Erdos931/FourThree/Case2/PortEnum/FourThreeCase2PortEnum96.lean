module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum96 : case2RowBlockCheck 96 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt96]
  decide +kernel
#print axioms case2Enum96

end Conjectures.Erdos.P931.FourThree
