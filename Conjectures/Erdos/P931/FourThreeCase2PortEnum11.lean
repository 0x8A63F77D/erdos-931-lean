module
public import Conjectures.Erdos.P931.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum11 : case2RowBlockCheck 11 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt11]
  decide +kernel
#print axioms case2Enum11

end Conjectures.Erdos.P931.FourThree
