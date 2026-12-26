module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum2 : case3RowBlockCheck 2 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt2]
  decide +kernel
#print axioms case3Enum2

end Conjectures.Erdos.P931.FourThree
