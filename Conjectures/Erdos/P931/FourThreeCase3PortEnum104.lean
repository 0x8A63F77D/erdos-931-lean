module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum104 : case3RowBlockCheck 104 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt104]
  decide +kernel
#print axioms case3Enum104

end Conjectures.Erdos.P931.FourThree
