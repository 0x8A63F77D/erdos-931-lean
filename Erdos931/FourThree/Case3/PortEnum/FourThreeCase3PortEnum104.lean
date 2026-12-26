module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum104 : case3RowBlockCheck 104 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt104]
  decide +kernel
#print axioms case3Enum104

end Conjectures.Erdos.P931.FourThree
