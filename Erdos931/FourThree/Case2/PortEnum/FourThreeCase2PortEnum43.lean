module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum43 : case2RowBlockCheck 43 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt43]
  decide +kernel
#print axioms case2Enum43

end Conjectures.Erdos.P931.FourThree
