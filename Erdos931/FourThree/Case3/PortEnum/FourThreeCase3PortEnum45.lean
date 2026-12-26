module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum45 : case3RowBlockCheck 45 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt45]
  decide +kernel
#print axioms case3Enum45

end Conjectures.Erdos.P931.FourThree
