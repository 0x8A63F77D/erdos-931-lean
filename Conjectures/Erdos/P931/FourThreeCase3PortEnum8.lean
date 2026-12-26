module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum8 : case3RowBlockCheck 8 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt8]
  decide +kernel
#print axioms case3Enum8

end Conjectures.Erdos.P931.FourThree
