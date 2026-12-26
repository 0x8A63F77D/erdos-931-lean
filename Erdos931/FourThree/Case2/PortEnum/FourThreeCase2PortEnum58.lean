module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum58 : case2RowBlockCheck 58 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt58]
  decide +kernel
#print axioms case2Enum58

end Conjectures.Erdos.P931.FourThree
