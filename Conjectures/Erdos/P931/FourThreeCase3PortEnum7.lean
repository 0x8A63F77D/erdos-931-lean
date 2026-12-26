module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum7 : case3RowBlockCheck 7 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt7]
  decide +kernel
#print axioms case3Enum7

end Conjectures.Erdos.P931.FourThree
