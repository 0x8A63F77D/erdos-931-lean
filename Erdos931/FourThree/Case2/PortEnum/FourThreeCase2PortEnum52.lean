module
public import Erdos931.FourThree.Case2.Core.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum52 : case2RowBlockCheck 52 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt52]
  decide +kernel
#print axioms case2Enum52

end Conjectures.Erdos.P931.FourThree
