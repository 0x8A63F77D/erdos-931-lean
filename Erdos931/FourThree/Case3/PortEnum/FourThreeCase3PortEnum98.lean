module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum98 : case3RowBlockCheck 98 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt98]
  decide +kernel
#print axioms case3Enum98

end Conjectures.Erdos.P931.FourThree
