module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum97 : case2RowBlockCheck 97 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt97]
  decide +kernel
#print axioms case2Enum97

end Conjectures.Erdos.P931.FourThree
