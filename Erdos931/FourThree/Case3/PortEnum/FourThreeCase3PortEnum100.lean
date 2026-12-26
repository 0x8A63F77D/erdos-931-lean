module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum100 : case3RowBlockCheck 100 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt100]
  decide +kernel
#print axioms case3Enum100

end Conjectures.Erdos.P931.FourThree
