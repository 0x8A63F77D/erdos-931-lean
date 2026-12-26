module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum106 : case3RowBlockCheck 106 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt106]
  decide +kernel
#print axioms case3Enum106

end Conjectures.Erdos.P931.FourThree
