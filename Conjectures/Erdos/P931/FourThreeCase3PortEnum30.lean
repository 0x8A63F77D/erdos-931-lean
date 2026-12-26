module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum30 : case3RowBlockCheck 30 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt30]
  decide +kernel
#print axioms case3Enum30

end Conjectures.Erdos.P931.FourThree
