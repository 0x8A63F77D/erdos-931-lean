module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum76 : case3RowBlockCheck 76 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt76]
  decide +kernel
#print axioms case3Enum76

end Conjectures.Erdos.P931.FourThree
