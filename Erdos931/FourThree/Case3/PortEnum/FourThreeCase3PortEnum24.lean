module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum24 : case3RowBlockCheck 24 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt24]
  decide +kernel
#print axioms case3Enum24

end Conjectures.Erdos.P931.FourThree
