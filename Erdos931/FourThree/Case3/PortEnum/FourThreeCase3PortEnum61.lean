module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum61 : case3RowBlockCheck 61 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt61]
  decide +kernel
#print axioms case3Enum61

end Conjectures.Erdos.P931.FourThree
