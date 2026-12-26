module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum60 : case2RowBlockCheck 60 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt60]
  decide +kernel
#print axioms case2Enum60

end Conjectures.Erdos.P931.FourThree
