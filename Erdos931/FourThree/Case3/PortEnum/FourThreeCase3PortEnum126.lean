module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum126 : case3RowBlockCheck 126 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt126]
  decide +kernel
#print axioms case3Enum126

end Conjectures.Erdos.P931.FourThree
