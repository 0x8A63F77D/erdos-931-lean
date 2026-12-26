module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum112 : case3RowBlockCheck 112 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt112]
  decide +kernel
#print axioms case3Enum112

end Conjectures.Erdos.P931.FourThree
