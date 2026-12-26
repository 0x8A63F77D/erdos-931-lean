module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum109 : case2RowBlockCheck 109 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt109]
  decide +kernel
#print axioms case2Enum109

end Conjectures.Erdos.P931.FourThree
