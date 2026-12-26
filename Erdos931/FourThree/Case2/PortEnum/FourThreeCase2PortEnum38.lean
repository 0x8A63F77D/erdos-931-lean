module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum38 : case2RowBlockCheck 38 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt38]
  decide +kernel
#print axioms case2Enum38

end Conjectures.Erdos.P931.FourThree
