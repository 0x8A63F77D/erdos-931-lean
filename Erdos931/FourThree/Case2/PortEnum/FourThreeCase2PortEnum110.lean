module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum110 : case2RowBlockCheck 110 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt110]
  decide +kernel
#print axioms case2Enum110

end Conjectures.Erdos.P931.FourThree
