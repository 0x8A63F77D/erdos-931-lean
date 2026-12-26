module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum59 : case2RowBlockCheck 59 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt59]
  decide +kernel
#print axioms case2Enum59

end Conjectures.Erdos.P931.FourThree
