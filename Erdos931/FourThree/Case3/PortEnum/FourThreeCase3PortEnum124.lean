module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum124 : case3RowBlockCheck 124 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt124]
  decide +kernel
#print axioms case3Enum124

end Conjectures.Erdos.P931.FourThree
