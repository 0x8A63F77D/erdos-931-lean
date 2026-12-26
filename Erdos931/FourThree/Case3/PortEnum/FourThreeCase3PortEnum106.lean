module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum106 : case3RowBlockCheck 106 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt106]
  decide +kernel
#print axioms case3Enum106

end Conjectures.Erdos.P931.FourThree
