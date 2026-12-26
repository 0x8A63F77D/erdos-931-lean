module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum111 : case3RowBlockCheck 111 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt111]
  decide +kernel
#print axioms case3Enum111

end Conjectures.Erdos.P931.FourThree
