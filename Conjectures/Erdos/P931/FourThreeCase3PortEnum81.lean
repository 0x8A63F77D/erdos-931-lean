module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum81 : case3RowBlockCheck 81 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt81]
  decide +kernel
#print axioms case3Enum81

end Conjectures.Erdos.P931.FourThree
