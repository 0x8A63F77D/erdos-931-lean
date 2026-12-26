module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum125 : case3RowBlockCheck 125 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt125]
  decide +kernel
#print axioms case3Enum125

end Conjectures.Erdos.P931.FourThree
