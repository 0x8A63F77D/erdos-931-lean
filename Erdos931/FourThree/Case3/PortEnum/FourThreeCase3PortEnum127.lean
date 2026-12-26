module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum127 : case3RowBlockCheck 127 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt127]
  decide +kernel
#print axioms case3Enum127

end Conjectures.Erdos.P931.FourThree
