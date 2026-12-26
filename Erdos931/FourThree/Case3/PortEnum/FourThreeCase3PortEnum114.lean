module
public import Erdos931.FourThree.Case3.Core.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum114 : case3RowBlockCheck 114 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt114]
  decide +kernel
#print axioms case3Enum114

end Conjectures.Erdos.P931.FourThree
