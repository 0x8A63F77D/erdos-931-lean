module
public import Conjectures.Erdos.P931.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum81 : case2RowBlockCheck 81 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt81]
  decide +kernel
#print axioms case2Enum81

end Conjectures.Erdos.P931.FourThree
