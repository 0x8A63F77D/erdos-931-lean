module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum41 : case3RowBlockCheck 41 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt41]
  decide +kernel
#print axioms case3Enum41

end Conjectures.Erdos.P931.FourThree
