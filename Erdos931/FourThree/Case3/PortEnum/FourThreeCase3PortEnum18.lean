module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum18 : case3RowBlockCheck 18 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt18]
  decide +kernel
#print axioms case3Enum18

end Conjectures.Erdos.P931.FourThree
