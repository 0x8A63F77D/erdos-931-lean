module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum54 : case3RowBlockCheck 54 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt54]
  decide +kernel
#print axioms case3Enum54

end Conjectures.Erdos.P931.FourThree
