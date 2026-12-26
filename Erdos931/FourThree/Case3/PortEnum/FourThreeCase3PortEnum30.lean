module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum30 : case3RowBlockCheck 30 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt30]
  decide +kernel
#print axioms case3Enum30

end Conjectures.Erdos.P931.FourThree
