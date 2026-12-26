module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum108 : case3RowBlockCheck 108 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt108]
  decide +kernel
#print axioms case3Enum108

end Conjectures.Erdos.P931.FourThree
