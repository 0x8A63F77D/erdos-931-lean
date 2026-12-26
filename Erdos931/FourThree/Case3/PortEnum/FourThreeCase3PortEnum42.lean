module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum42 : case3RowBlockCheck 42 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt42]
  decide +kernel
#print axioms case3Enum42

end Conjectures.Erdos.P931.FourThree
