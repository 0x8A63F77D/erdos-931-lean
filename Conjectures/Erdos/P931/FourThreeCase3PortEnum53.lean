module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum53 : case3RowBlockCheck 53 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt53]
  decide +kernel
#print axioms case3Enum53

end Conjectures.Erdos.P931.FourThree
