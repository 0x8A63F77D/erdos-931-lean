module
public import Conjectures.Erdos.P931.FourThreeCase2PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2Enum119 : case2RowBlockCheck 119 = true := by
  unfold case2RowBlockCheck
  rw [case2SliceAt119]
  decide +kernel
#print axioms case2Enum119

end Conjectures.Erdos.P931.FourThree
