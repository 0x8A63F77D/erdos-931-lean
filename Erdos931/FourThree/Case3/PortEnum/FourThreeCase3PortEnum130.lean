module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum130 : case3RowBlockCheck 130 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt130]
  decide +kernel
#print axioms case3Enum130

end Conjectures.Erdos.P931.FourThree
