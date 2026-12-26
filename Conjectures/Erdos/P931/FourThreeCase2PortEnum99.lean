module
public import Conjectures.Erdos.P931.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum99 : case2RowBlockCheck 99 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt99]
  decide +kernel
#print axioms case2Enum99

end Conjectures.Erdos.P931.FourThree
