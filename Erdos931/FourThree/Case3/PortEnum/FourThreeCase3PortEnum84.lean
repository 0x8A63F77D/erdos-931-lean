module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum84 : case3RowBlockCheck 84 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt84]
  decide +kernel
#print axioms case3Enum84

end Conjectures.Erdos.P931.FourThree
