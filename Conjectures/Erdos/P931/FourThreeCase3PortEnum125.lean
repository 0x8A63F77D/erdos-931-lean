module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum125 : case3RowBlockCheck 125 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt125]
  decide +kernel
#print axioms case3Enum125

end Conjectures.Erdos.P931.FourThree
