module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum34 : case3RowBlockCheck 34 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt34]
  decide +kernel
#print axioms case3Enum34

end Conjectures.Erdos.P931.FourThree
