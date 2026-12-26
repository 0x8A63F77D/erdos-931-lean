module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum0 : case3RowBlockCheck 0 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt0]
  decide +kernel
#print axioms case3Enum0

end Conjectures.Erdos.P931.FourThree
