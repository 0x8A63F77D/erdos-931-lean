module
public import Conjectures.Erdos.P931.FourThreeCase3PortSlices

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3Enum56 : case3RowBlockCheck 56 = true := by
  unfold case3RowBlockCheck
  rw [case3SliceAt56]
  decide +kernel
#print axioms case3Enum56

end Conjectures.Erdos.P931.FourThree
