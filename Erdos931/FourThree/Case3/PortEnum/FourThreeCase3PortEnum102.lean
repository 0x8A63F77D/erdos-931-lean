module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum102 : case3RowBlockCheck 102 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt102]
  decide +kernel
#print axioms case3Enum102

end Conjectures.Erdos.P931.FourThree
