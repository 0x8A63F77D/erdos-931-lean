module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum74 : case3RowBlockCheck 74 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt74]
  decide +kernel
#print axioms case3Enum74

end Conjectures.Erdos.P931.FourThree
