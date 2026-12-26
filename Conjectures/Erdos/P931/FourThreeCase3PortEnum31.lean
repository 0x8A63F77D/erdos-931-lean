module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum31 : case3RowBlockCheck 31 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt31]
  decide +kernel
#print axioms case3Enum31

end Conjectures.Erdos.P931.FourThree
