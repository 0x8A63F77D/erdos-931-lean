module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum11 : case3RowBlockCheck 11 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt11]
  decide +kernel
#print axioms case3Enum11

end Conjectures.Erdos.P931.FourThree
