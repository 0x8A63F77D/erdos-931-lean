module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum23 : case3RowBlockCheck 23 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt23]
  decide +kernel
#print axioms case3Enum23

end Conjectures.Erdos.P931.FourThree
