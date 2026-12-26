module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum107 : case2RowBlockCheck 107 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt107]
  decide +kernel
#print axioms case2Enum107

end Conjectures.Erdos.P931.FourThree
