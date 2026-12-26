module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum72 : case2RowBlockCheck 72 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt72]
  decide +kernel
#print axioms case2Enum72

end Conjectures.Erdos.P931.FourThree
