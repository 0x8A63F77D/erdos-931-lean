module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum122 : case3RowBlockCheck 122 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt122]
  decide +kernel
#print axioms case3Enum122

end Conjectures.Erdos.P931.FourThree
