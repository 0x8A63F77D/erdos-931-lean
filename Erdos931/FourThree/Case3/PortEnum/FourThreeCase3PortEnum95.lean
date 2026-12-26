module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum95 : case3RowBlockCheck 95 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt95]
  decide +kernel
#print axioms case3Enum95

end Conjectures.Erdos.P931.FourThree
