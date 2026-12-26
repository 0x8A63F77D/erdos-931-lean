module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum3 : case3RowBlockCheck 3 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt3]
  decide +kernel
#print axioms case3Enum3

end Conjectures.Erdos.P931.FourThree
