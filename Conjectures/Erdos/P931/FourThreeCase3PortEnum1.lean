module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum1 : case3RowBlockCheck 1 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt1]
  decide +kernel
#print axioms case3Enum1

end Conjectures.Erdos.P931.FourThree
