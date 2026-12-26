module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum94 : case3RowBlockCheck 94 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt94]
  decide +kernel
#print axioms case3Enum94

end Conjectures.Erdos.P931.FourThree
