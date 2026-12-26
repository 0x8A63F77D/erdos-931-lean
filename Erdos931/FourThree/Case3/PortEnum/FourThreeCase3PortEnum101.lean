module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum101 : case3RowBlockCheck 101 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt101]
  decide +kernel
#print axioms case3Enum101

end Conjectures.Erdos.P931.FourThree
