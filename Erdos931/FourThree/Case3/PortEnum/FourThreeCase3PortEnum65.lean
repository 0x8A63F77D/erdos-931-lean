module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum65 : case3RowBlockCheck 65 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt65]
  decide +kernel
#print axioms case3Enum65

end Conjectures.Erdos.P931.FourThree
