module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum38 : case3RowBlockCheck 38 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt38]
  decide +kernel
#print axioms case3Enum38

end Conjectures.Erdos.P931.FourThree
