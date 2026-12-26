module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum46 : case3RowBlockCheck 46 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt46]
  decide +kernel
#print axioms case3Enum46

end Conjectures.Erdos.P931.FourThree
