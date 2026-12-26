module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum14 : case3RowBlockCheck 14 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt14]
  decide +kernel
#print axioms case3Enum14

end Conjectures.Erdos.P931.FourThree
