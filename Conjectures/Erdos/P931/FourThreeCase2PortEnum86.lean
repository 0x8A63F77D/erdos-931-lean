module
public import Conjectures.Erdos.P931.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum86 : case2RowBlockCheck 86 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt86]
  decide +kernel
#print axioms case2Enum86

end Conjectures.Erdos.P931.FourThree
