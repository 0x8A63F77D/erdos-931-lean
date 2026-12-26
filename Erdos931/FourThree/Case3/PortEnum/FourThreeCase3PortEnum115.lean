module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum115 : case3RowBlockCheck 115 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt115]
  decide +kernel
#print axioms case3Enum115

end Conjectures.Erdos.P931.FourThree
