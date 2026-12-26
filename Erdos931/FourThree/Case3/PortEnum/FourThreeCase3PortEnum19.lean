module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum19 : case3RowBlockCheck 19 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt19]
  decide +kernel
#print axioms case3Enum19

end Conjectures.Erdos.P931.FourThree
