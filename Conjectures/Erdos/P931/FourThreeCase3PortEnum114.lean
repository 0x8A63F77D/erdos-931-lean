module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum114 : case3RowBlockCheck 114 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt114]
  decide +kernel
#print axioms case3Enum114

end Conjectures.Erdos.P931.FourThree
