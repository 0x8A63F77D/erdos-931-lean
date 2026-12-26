module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum73 : case3RowBlockCheck 73 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt73]
  decide +kernel
#print axioms case3Enum73

end Conjectures.Erdos.P931.FourThree
