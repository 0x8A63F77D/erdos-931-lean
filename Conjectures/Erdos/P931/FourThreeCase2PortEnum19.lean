module
public import Conjectures.Erdos.P931.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum19 : case2RowBlockCheck 19 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt19]
  decide +kernel
#print axioms case2Enum19

end Conjectures.Erdos.P931.FourThree
