module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum93 : case3RowBlockCheck 93 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt93]
  decide +kernel
#print axioms case3Enum93

end Conjectures.Erdos.P931.FourThree
