module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum25 : case3RowBlockCheck 25 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt25]
  decide +kernel
#print axioms case3Enum25

end Conjectures.Erdos.P931.FourThree
