module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum113 : case3RowBlockCheck 113 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt113]
  decide +kernel
#print axioms case3Enum113

end Conjectures.Erdos.P931.FourThree
