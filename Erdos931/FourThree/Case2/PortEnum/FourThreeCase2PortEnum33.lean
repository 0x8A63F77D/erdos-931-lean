module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum33 : case2RowBlockCheck 33 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt33]
  decide +kernel
#print axioms case2Enum33

end Conjectures.Erdos.P931.FourThree
