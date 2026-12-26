module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum82 : case2RowBlockCheck 82 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt82]
  decide +kernel
#print axioms case2Enum82

end Conjectures.Erdos.P931.FourThree
