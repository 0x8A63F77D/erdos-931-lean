module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum13 : case3RowBlockCheck 13 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt13]
  decide +kernel
#print axioms case3Enum13

end Conjectures.Erdos.P931.FourThree
