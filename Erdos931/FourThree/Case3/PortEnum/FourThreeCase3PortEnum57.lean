module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum57 : case3RowBlockCheck 57 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt57]
  decide +kernel
#print axioms case3Enum57

end Conjectures.Erdos.P931.FourThree
